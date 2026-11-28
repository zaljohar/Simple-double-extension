"""Check kernel reports and the frozen reference files, then emit S1–S7."""

from pathlib import Path
import json
import re
import subprocess
import sys


def main():
    report, output = map(Path, sys.argv[1:])
    output.unlink(missing_ok=True)
    subprocess.run(["sha256sum", "-c", "specification.sha256"], check=True)
    allowed = set(json.loads(Path("comparator.json").read_text())["permitted_axioms"])
    claims = {
        "S1": ("Scoped syntax and capture avoidance", (
            "DESTReference.eval_rename", "DESTReference.eval_atVar",
            "DESTSemantic.first_language_translation", "DESTHC.ren_eval", "DESTHC.repCode_correct",
        )),
        "S2": ("Original closed axiom fidelity", (
            "DESTSemantic.first_extensionality_correct", "DESTSemantic.second_extensionality_correct",
            "DESTSemantic.comprehension_correct", "DESTSemantic.uniformity_correct",
            "DESTSemantic.self_test_correct", "DESTHC.closed_satisfies_iff_original",
        )),
        "S3": ("All finite parameter contexts and first-language formulas", (
            "DESTSemantic.unary_translation", "DESTReference.eval_close", "DESTHC.U_unique",
        )),
        "S4": ("One nonempty model on the full HC carrier", (
            "DESTHC.countable_ext", "DESTHC.H_uncountable", "DESTHC.U_countable",
            "DESTHC.D_card", "DESTHC.code_injective", "DESTHC.extension_assignment",
            "DESTHC.HC_model", "DESTHC.audit_same_model", "DESTHC.audit_set_codes",
        )),
        "S5": ("Both induction schemes and derived Infinity", (
            "DESTSemantic.zero_correct", "DESTSemantic.succ_correct",
            "DESTHC.natural_exact", "DESTHC.omega_inductive", "DESTHC.closed_induction_correct",
            "DESTHC.first_wf", "DESTSemantic.setInduction_correct",
            "DESTOriginal.exists_uniform_omega",
        )),
        "S6": ("Frozen specification and allowed foundational axioms", ()),
        "S7": ("Closed satisfaction and consistency in the declared calculi", (
            "DESTReference.soundness", "DESTHC.HC_satisfies", "DESTHC.HC_satisfiesTI",
            "DESTHC.HC_consistent", "DESTHC.HC_consistentTI",
        )),
    }
    text = report.read_text()
    if re.search(r"\berror:|sorryAx|declaration uses .sorry.", text):
        raise SystemExit("Kernel report contains an error or a proof admission")
    pattern = re.compile(
        r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",
        re.MULTILINE,
    )
    seen = {}
    for name, axioms in pattern.findall(text):
        deps = {axiom.strip() for axiom in axioms.split(",") if axiom.strip()}
        if deps - allowed:
            raise SystemExit(f"{name}: unpermitted axioms {sorted(deps - allowed)}")
        seen[name] = deps
    expected = {name for _, names in claims.values() for name in names}
    if expected - seen.keys():
        raise SystemExit(f"Missing kernel axiom reports: {sorted(expected - seen.keys())}")
    rows = ["check\tresult\tscope\tevidence"]
    for check, (scope, names) in claims.items():
        evidence = "; ".join(names) or f"{len(seen)} permitted axiom reports; specification.sha256"
        rows.append(f"{check}\tPASS\t{scope}\t{evidence}")
    output.write_text("\n".join(rows) + "\n")


if __name__ == "__main__":
    main()
