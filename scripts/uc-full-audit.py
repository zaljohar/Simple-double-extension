"""Check all axiom reports and the formal obligations for the seven V3 audits."""
from pathlib import Path
import re
import subprocess
import sys

report = Path(sys.argv[1]).read_text()
source = Path('UCFullVerificationAudit.lean').read_text()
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
print(f'{len(expected)} theorem axiom reports checked for the unconditional Lean endpoints.')

if len(sys.argv) == 3:
    output = Path(sys.argv[2])
    output.unlink(missing_ok=True)
    for manifest in ('specification.sha256', 'baseline.sha256', 'uc-specification.sha256',
                     'RANK_FRAME_V3_STATEMENTS.sha256'):
        subprocess.run(['sha256sum', '-c', manifest], check=True)

    direct = 'DESTUC.RankConstruction.Direct.'
    rank = 'DESTUC.RankConstruction.'
    checks = [
        ('Frozen theory and closed sentences', [
            'DESTOriginalClosed.satisfies_iff_original', 'DESTStrength.first_only_eval',
            'DESTUC.subF_correct', 'DESTUC.uv_correct', 'DESTUC.up_correct',
            'DESTUC.uc2_correct', 'DESTUC.satisfies_iff_theory',
        ]),
        ('Ordinary base and finite reflection', [
            direct + 'ordinary_base', rank + 'Shift.reflecting_shifted_stages',
            rank + 'Shift.bounded_rep', rank + 'Reflection.representative_in_smaller_rank',
        ]),
        ('Countable closure and support refinement', [
            direct + 'index_uncountable', direct + 'fiber_uncountable',
            direct + 'thin_uncountable', direct + 'FiniteHull.closed',
            direct + 'codes_exist', direct + 'Codes.nat_large',
            direct + 'Codes.descending_large', rank + 'Chain.not_false',
            rank + 'Chain.large_ultra',
        ]),
        ('Quotient and restricted Łoś transfer', [
            direct + 'CodeQuot.order', direct + 'CodeQuot.all_fin',
            direct + 'Codes.los', direct + 'Codes.trace_of_large',
            direct + 'Codes.frame',
        ]),
        ('Rank frame, reservoir, and finite-fragment model', [
            direct + 'Codes.frame', 'DESTUC.RankFrame.hull_data',
            'DESTUC.RankFrame.cut_collection', 'DESTUC.RankFrame.collection_data',
            'DESTUC.RankFrame.fragment_model', 'DESTUC.finite_assignment_range',
            'DESTUC.fragment_model_of_data',
        ]),
        ('Standard omega and full-language induction in each fragment', [
            rank + 'Shift.standard_nat', direct + 'Base.natTest_recover',
            direct + 'Codes.nat_large', direct + 'Codes.frame', 'DESTUC.standard_induction',
        ]),
        ('Unconditional Lean model and syntactic consistency', [
            'DESTUC.rankFramesExist', 'DESTUC.finite_proof_support',
            'DESTReference.soundness', 'DESTSet.embed_correct',
            'DESTUC.consistent_of_rank_frames', 'DESTUC.model_of_rank_frames',
            'DESTUC.consistent_UV_UP_UC2', 'DESTUC.model_UV_UP_UC2',
        ]),
    ]
    rows = ['audit\tresult\tscope\tverified_declarations']
    for i, (scope, required) in enumerate(checks, 1):
        missing = set(required) - expected
        if missing:
            raise SystemExit(f'S{i} is missing formal obligations: {sorted(missing)}')
        print(f'S{i} PASS — {scope}')
        rows.append(f'S{i}\tPASS\t{scope}\t' + '; '.join(required))
    output.write_text('\n'.join(rows) + '\n', encoding='utf-8')
