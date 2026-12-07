# Host-side ExUnit pre-compilation for beamc crater (run as `mix run --no-start <this> OUTDIR TERMFILE`
# with MIX_ENV=test inside the package checkout). Evaluates test/test_helper.exs once to
# capture its ExUnit configuration, then compiles every test/**/*_test.exs into .beam files
# so the closed-world entry never loads .exs at runtime.
[outdir, term_file] = System.argv()
File.mkdir_p!(outdir)
ExUnit.start(autorun: false)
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

in_memory =
  for {m, path} <- :code.all_loaded(),
      not MapSet.member?(before, m),
      not is_list(path) or path == [],
      do: m

config =
  ExUnit.configuration()
  |> Keyword.take([:exclude, :include, :timeout, :assert_receive_timeout,
                   :refute_receive_timeout, :capture_log, :max_cases])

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
  in_memory_helper_modules: Enum.sort(in_memory),
  files: files
}

File.write!(term_file, :io_lib.format(~c"~p.~n", [term]))
IO.puts("CRATER_PREP_DONE #{length(tests)} modules")
