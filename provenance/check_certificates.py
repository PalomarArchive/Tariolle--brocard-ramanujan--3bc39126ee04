"""Regenerate in a temporary directory, never over the prepared modules."""
from pathlib import Path
import tempfile, hashlib, subprocess, sys
here=Path(__file__).resolve().parent
def port(s):
 if s.startswith('module\n'): return s
 lines=s.splitlines(keepends=True)
 i=0
 while i < len(lines) and lines[i].startswith("import "):
  lines[i]="public "+lines[i]
  i+=1
 return "module\n\n"+''.join(lines[:i])+"\n@[expose] public section\n\n"+''.join(lines[i:]).lstrip()

with tempfile.TemporaryDirectory() as tmp:
    subprocess.run([sys.executable,str(here/'make_certificate.py')],cwd=tmp,check=True)
    records=(here/'certificate-sha256.txt').read_text().splitlines()
    if len(records)!=43: raise ValueError('Expected 43 files')
    for line in records:
        h,p=line.split()
        raw=(Path(tmp)/p).read_bytes()
        if hashlib.sha256(raw).hexdigest()!=h: raise ValueError('Raw digest mismatch: '+p)
        if port(raw.decode())!=(here.parent/p).read_text(encoding="utf-8"):
            raise ValueError('Ported certificate differs: '+p)
    print("All 43 raw digests and all 43 ported certificate sources match.")

