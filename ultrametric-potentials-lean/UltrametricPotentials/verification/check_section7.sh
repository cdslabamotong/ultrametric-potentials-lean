#!/usr/bin/env bash
# From the project directory after lake build, use
# lake env bash verification/check_section7.sh
set -euo pipefail
temp_dir="$(mktemp -d)"
trap 'rm -f "$temp_dir/network-audit-output.txt" "$temp_dir/kernel-replay.txt"; rmdir "$temp_dir"' EXIT
lean -j1 -DwarningAsError=true Check7.lean
lean -j1 -DwarningAsError=true NetworkAudit.lean > "$temp_dir/network-audit-output.txt"
cmp network-audit-output.txt "$temp_dir/network-audit-output.txt"
echo "Section 7 audit matches the archived report."
bash verification/replay.sh | tee "$temp_dir/kernel-replay.txt"
cmp verification/kernel-replay.txt "$temp_dir/kernel-replay.txt"
echo "Kernel replay matches the archived report."
