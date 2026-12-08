# Host-side ExUnit pre-compilation for beamc crater (run as `mix run <this> OUTDIR TERMFILE [EXCLUDE_TAG...]`
# with MIX_ENV=test inside the package checkout). Evaluates test/test_helper.exs once to
# capture its ExUnit configuration, then compiles every test/**/*_test.exs into .beam files
# so the closed-world entry never loads .exs at runtime.
[outdir, term_file | exclude_tags] = System.argv()
exclude_tags = Enum.map(exclude_tags, &String.to_atom/1)
File.mkdir_p!(outdir)
ExUnit.start(autorun: false, exclude: exclude_tags)
before = MapSet.new(for {m, _} <- :code.all_loaded(), do: m)
helper = "test/test_helper.exs"
# Compile (not just evaluate) the helper: modules it defines (e.g. StreamData generators,
# test stores) are written as .beam files like the tests themselves.
if File.exists?(helper) do
  for {module, binary} <- Code.compile_file(helper) do
    File.write!(Path.join(outdir, Atom.to_string(module) <> ".beam"), binary)
  end
end
ExUnit.configure(autorun: false)

# test_helper.exs also has side effects the suite depends on (Logger.configure/1,
# :logger handler levels, Application.put_env/3, ensure_all_started/1, ...). Mix runs
# them before every test run; the closed world cannot evaluate .exs, so its top-level
# expressions other than module definitions and file loading are compiled into
# BeamcCraterTestHelper.run/0, which the entry calls before ExUnit.run on both engines.
skip_form? = fn
  {:defmodule, _, _} -> true
  {:defprotocol, _, _} -> true
  {:defimpl, _, _} -> true
  {{:., _, [{:__aliases__, _, [:Code]}, f]}, _, _}
  when f in [:require_file, :compile_file, :eval_file, :load_file] -> true
  _ -> false
end

helper_module =
  if File.exists?(helper) do
    forms =
      case Code.string_to_quoted!(File.read!(helper), file: helper) do
        {:__block__, _, forms} -> forms
        form -> [form]
      end

    body = Enum.reject(forms, skip_form?)

    if body == [] do
      nil
    else
      quoted =
        quote do
          defmodule BeamcCraterTestHelper do
            @moduledoc false
            def run do
              unquote({:__block__, [], body})
              :ok
            end
          end
        end

      # A top-level form that only compiles at the top level of a script (a module
      # attribute, defmacro, ...) cannot move into run/0: then the side effects are not
      # replayed (recorded in the prep term) instead of failing the whole package.
      try do
        for {module, binary} <- Code.compile_quoted(quoted, helper) do
          File.write!(Path.join(outdir, Atom.to_string(module) <> ".beam"), binary)
        end

        BeamcCraterTestHelper
      rescue
        e ->
          IO.puts(:stderr, "crater: test_helper side effects not replayed: " <>
            Exception.message(e))
          {:not_replayed, Exception.message(e)}
      end
    end
  end

{helper_module, helper_error} =
  case helper_module do
    {:not_replayed, msg} -> {nil, msg}
    m -> {m, nil}
  end

in_memory =
  for {m, path} <- :code.all_loaded(),
      not MapSet.member?(before, m),
      not is_list(path) or path == [],
      do: m

config =
  ExUnit.configuration()
  |> Keyword.take([:exclude, :include, :timeout, :assert_receive_timeout,
                   :refute_receive_timeout, :capture_log, :max_cases])
  |> Keyword.update(:exclude, exclude_tags, &Enum.uniq(List.wrap(&1) ++ exclude_tags))

# Files test_helper.exs pulled in with Code.require_file (shared generators, case templates)
# only exist in memory: compile them to .beam too so the closed world is complete.
cwd = File.cwd!()
helper_files =
  Code.required_files()
  |> Enum.filter(&String.starts_with?(&1, cwd <> "/test/"))
  |> Enum.reject(&String.ends_with?(&1, "/test_helper.exs"))
  |> Enum.map(&Path.relative_to(&1, cwd))

files = (helper_files ++ Path.wildcard("test/**/*_test.exs")) |> Enum.uniq() |> Enum.sort()

{:ok, modules, _} =
  Kernel.ParallelCompiler.compile_to_path(files, outdir, return_diagnostics: true)

tests =
  modules
  |> Enum.filter(&function_exported?(&1, :__ex_unit__, 0))
  |> Enum.sort()

app = if Code.ensure_loaded?(Mix.Project), do: Mix.Project.config()[:app], else: nil

term = %{
  app: app,
  modules: tests,
  exunit_config: config,
  test_helper_module: helper_module,
  test_helper_replayed: helper_error == nil,
  test_helper_error: helper_error,
  in_memory_helper_modules: Enum.sort(in_memory),
  files: files
}

File.write!(term_file, :io_lib.format(~c"~p.~n", [term]))
IO.puts("CRATER_PREP_DONE #{length(tests)} modules")
