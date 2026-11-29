"""Fail closed on missing axiom evidence or nonstandard assumptions."""
import json, pathlib, re, subprocess, sys
report = pathlib.Path(sys.argv[1]).read_text()
output = pathlib.Path(sys.argv[2])
output.unlink(missing_ok=True)
checks = json.loads(pathlib.Path('scripts/audit-targets-uv.json').read_text())
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for stage, desc, names in checks:
    for name in names:
        m = re.search(rf"['`]?{re.escape(name)}['`]?\s+depends on axioms:\s*\[([^\]]*)\]", report, re.S)
        if m:
            deps = {x.strip().strip("'`") for x in m[1].split(',') if x.strip()}
            if deps - allowed:
                raise SystemExit(f'{name}: forbidden axioms {deps - allowed}')
        elif not re.search(rf"['`]?{re.escape(name)}['`]?\s+does not depend on any axioms", report):
            raise SystemExit(f'{name}: missing kernel axiom report')
subprocess.run(['sha256sum', '-c', 'specification.sha256'], check=True)
output.parent.mkdir(parents=True, exist_ok=True)
output.write_text('check\tresult\tscope\tevidence\n'+''.join(f'{k}\tPASS\t{d}\t'+ '; '.join(ns)+'\n' for k,d,ns in checks))
print('Formal audit receipts complete; prose fidelity still requires independent review.')
