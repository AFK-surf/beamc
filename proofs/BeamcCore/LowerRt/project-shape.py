"""Keep the generated production shape checker, reusing extracted Opt SSA types."""

import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
from project_common import EXTERNAL


def main():
    generated = Path(sys.argv[1])
    output = Path(sys.argv[2])
    namespace = "namespace BeamcCore.LowerRt\n\n"
    end = "end BeamcCore.LowerRt\n"
    stubs = EXTERNAL.findall((generated / "FunsExternal_Template.lean").read_text())
    assert stubs == ["alloc.string.String.Insts.CoreConvertFromShared0Str.from"], stubs
    header, body = (generated / "Funs.lean").read_text().split(namespace, 1)
    shared = {
        "CompileError.new",
        "lower_rt.err",
        "lower_rt.instr_defs",
        "lower_rt.instr_side_exit",
        "lower_rt.instr_uses",
        "lower_rt.push_all",
        "lower_rt.push_all_loop",
        "lower_rt.push_all_loop.body",
        "lower_rt.term_uses",
        "lower_rt.term_uses_loop",
        "lower_rt.term_uses_loop.body",
        "lower_rt.val_type",
        "ssa.ENTRY_NO_BLOCKS",
        "ssa.ENTRY_OK",
        "ssa.ENTRY_PARAM_ARITY",
        "ssa.ENTRY_PARAM_RANGE",
        "ssa.ENTRY_PARAM_TYPE",
        "ssa.ValType.Insts.CoreCmpPartialEqValType.eq",
    }
    chunks = re.split(r"(?=^/-- \[)", body.removesuffix(end), flags=re.M)
    definitions = []
    projected = set()
    for chunk in chunks:
        if not chunk.strip():
            continue
        match = re.search(r"^(?:@\[[^\n]+\] )?def ([^\s]+)", chunk, re.M)
        assert match, chunk
        declaration = match[1]
        if declaration in shared:
            projected.add(declaration)
            continue
        assert declaration.startswith("lower_rt."), declaration
        definitions.append("\n".join(line.rstrip() for line in chunk.rstrip().splitlines()))
    assert projected == shared, projected
    assert any("def lower_rt.verify_function_shape\n" in item for item in definitions)
    imports = "public import BeamcCore.LowerRt.Types\npublic import BeamcCore.LowerRt.FunsExternal\n"
    assert header.count(imports) == 1
    header = header.replace(imports, "public import BeamcCore.LowerRt.Funs\n")
    header = header.split("/- You can remove the following line", 1)[0]
    output.write_text(
        header + namespace + "open BeamcCore.Opt\n\n" + "\n\n".join(definitions) + "\n\n" + end
    )


if __name__ == "__main__":
    main()
