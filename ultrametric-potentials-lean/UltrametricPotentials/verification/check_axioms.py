"""Check that the full set of declared Task B results passed the axiom audit."""
from pathlib import Path
import re
import sys

checks = Path('verification/TransportAxioms.lean').read_text()
expected = set(re.findall(r'^#print axioms (\S+)', checks, flags=re.MULTILINE))
log = Path(sys.argv[1]).read_text()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
found = set()
for name, deps in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log):
    present = {s.strip() for s in deps.split(',') if s.strip()}
    if present - allowed:
        raise SystemExit(f'Unexpected axiom in {name}, {present - allowed}')
    found.add(name)
found.update(re.findall(r"'([^']+)' does not depend on any axioms", log))
if found != expected or len(expected) != 69:
    raise SystemExit(f'Incomplete audit, differing names {found ^ expected}')
print(f'Axiom audit passed for {len(found)} Task B declarations.')
