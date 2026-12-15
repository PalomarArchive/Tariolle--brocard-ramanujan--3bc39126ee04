#!/usr/bin/env bash
# Local preflight, not a Palomar submission. Run under Linux with user namespaces.
set -euo pipefail
cd "$(dirname "$0")"
command -v bwrap >/dev/null
prefix=$(lean --print-prefix)
for tool in leanexport leanchecker con-ron nanoda_bin; do
  test -x "$prefix/bin/$tool" || { echo "Missing $tool for this toolchain" >&2; exit 1; }
done
lake exe cache get
lake build Challenge Solution
cfg=$(mktemp)
trap 'rm -f "$cfg"' EXIT
# The local check adds checker paths to a temporary copy. They must never
# appear in the comparator.json submitted to Palomar.
python3 - "$prefix" "$cfg" <<'PY'
import json,sys
from pathlib import Path
src = json.loads(Path("comparator.json").read_text())
assert "external_kernels" not in src
bin = Path(sys.argv[1]) / "bin"
src["external_kernels"] = {"nanoda":[str(bin/"nanoda_bin")], "con-ron":[str(bin/"con-ron")]}
Path(sys.argv[2]).write_text(json.dumps(src))
PY
lake comparator --config "$cfg"
