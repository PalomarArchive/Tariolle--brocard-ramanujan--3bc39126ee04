"""Check that OAI/ is the recorded upstream subset plus the recorded port patch.

Copies OAI/ to a temporary directory, reverses provenance/oai-port-v4.36.0.patch
there with `git apply -R`, and compares every resulting file with the Git blob
hashes in provenance/oai-blobs.txt (openai/math at
d8a83e95f2784780115951f4e26343f0de305676, lean/ directory).
"""
from pathlib import Path
import hashlib, shutil, subprocess, sys, tempfile

here = Path(__file__).resolve().parent
root = here.parent
patch = here / "oai-port-v4.36.0.patch"


def blob(data: bytes) -> str:
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


expected = {}
for line in (here / "oai-blobs.txt").read_text(encoding="utf-8").splitlines():
    h, p = line.split()
    expected[p] = h

with tempfile.TemporaryDirectory() as tmp:
    shutil.copytree(root / "OAI", Path(tmp) / "OAI")
    subprocess.run(["git", "apply", "-R", "--whitespace=nowarn", str(patch)],
                   cwd=tmp, check=True)
    found = {p.relative_to(tmp).as_posix(): p for p in Path(tmp, "OAI").rglob("*")
             if p.is_file()}
    if set(found) != set(expected):
        extra = sorted(set(found) - set(expected))
        missing = sorted(set(expected) - set(found))
        sys.exit(f"File set differs. Extra: {extra[:5]} Missing: {missing[:5]}")
    bad = [p for p, f in found.items() if blob(f.read_bytes()) != expected[p]]
    if bad:
        sys.exit(f"{len(bad)} upstream blob mismatches, e.g. {bad[:5]}")

changed = sum(1 for l in patch.read_text(encoding="utf-8").splitlines()
              if l.startswith("diff --git "))
print(f"All {len(expected)} upstream blobs are restored by reversing the "
      f"{changed}-file port patch.")
