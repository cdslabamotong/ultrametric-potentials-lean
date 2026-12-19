#!/usr/bin/env bash
# Run in the project directory under lake env after building the library.
set -euo pipefail
ulimit -c 0
export LEAN_ABORT_ON_PANIC=1
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
export LEAN_PATH="$tmp:$LEAN_PATH"
lean --version
for name in WPaths WSeam WComparison WLength WTopology WGrid WRegions WBoundary Wolenski WExamples TraceObstruction TransportPlans TransportGluing TransportMetric TransportComparison TransportExcess TransportTraces TransportGap TransportObstruction
do
  lean -j3 -DwarningAsError=true -o "$tmp/$name.olean" "$name.lean"
  printf 'Compiled %s.lean with warnings treated as errors\n' "$name"
done
lean -j3 -DwarningAsError=true CheckWolenski.lean
lean -j3 -DwarningAsError=true CheckTransport.lean
lean -j3 -DwarningAsError=true verification/TransportAxioms.lean | tee "$tmp/axioms.txt"
python3 verification/check_axioms.py "$tmp/axioms.txt"
bash verification/replay.sh
