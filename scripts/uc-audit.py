"""Require every new theorem's axiom report, not just a subset or old results."""
from pathlib import Path
import re, sys
report = Path(sys.argv[1]).read_text()
source = Path('UCVerificationAudit.lean').read_text()
expected = set(re.findall(r'^#print axioms (\S+)', source, re.M))
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
actual = {}
for m in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", report, re.S):
    actual[m[1]] = set(x.strip() for x in (m[2] or '').split(',') if x.strip())
missing = expected - set(actual)
if missing:
    raise SystemExit('Missing axiom reports: '+', '.join(sorted(missing)))
for name in sorted(expected):
    extra = actual[name]-allowed
    if extra:
        raise SystemExit(f'Forbidden dependencies in {name}: {extra}')
print(f'{len(expected)} partial theorem axiom reports checked. RankFramesExist remains a hypothesis.')
