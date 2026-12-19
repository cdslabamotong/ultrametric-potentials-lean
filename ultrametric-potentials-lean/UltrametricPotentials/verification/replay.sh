#!/usr/bin/env bash
# After lake build, run lake env bash verification/replay.sh from the project root.
set -euo pipefail
ulimit -c 0
roots=$(python3 -c 'import json; print(*json.loads(open("lakefile.toml").read().split("roots = ")[1]))')
read -r -a modules <<< "$roots"
LEAN_ABORT_ON_PANIC=1 lean -j1 -DwarningAsError=true --run verification/ReplayProject.lean "${modules[@]}"
