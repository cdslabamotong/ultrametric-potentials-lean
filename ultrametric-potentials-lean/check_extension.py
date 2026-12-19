"""From UltrametricPotentials, run lake env python3 ../check_extension.py."""
from pathlib import Path
import re, subprocess, sys

def validate(output):
    exp = set(re.findall(r'^#print axioms (\S+)',Path('../CheckVerification.lean').read_text(),re.M))
    allowed={'propext','Classical.choice','Quot.sound'}
    names=set()
    for name,deps in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output):
        actual={d.strip() for d in deps.split(',') if d.strip()}
        if not actual <= allowed:
            raise ValueError((name, actual-allowed))
        names.add(name)
    names.update(re.findall(r"'([^']+)' does not depend on any axioms",output))
    if names != exp or len(names)!=117:
        raise ValueError(f"Incomplete audit, found {len(names)} names, difference {exp^names}")
    print('Validated transitive axiom reports for all',len(names),'theorems in the extended audit.')

def main():
    for src,dest in [('Check7.lean','Check7'),('../CheckDraft22.lean','CheckDraft22'),('../CheckVerification.lean','CheckVerification')]:
        data=subprocess.check_output(['lean','-j3','-DwarningAsError=true',src])
        if data != Path('../checks',dest+'.txt').read_bytes():
            raise SystemExit('Output mismatch for '+src)
        print('Matched',src,flush=True)
    validate(data.decode())
if __name__=='__main__':
    main()
