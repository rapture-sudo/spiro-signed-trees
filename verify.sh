#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lake build
lake env lean --trust=0 Audit.lean
# Replay one group at a time so memory consumption stays bounded.
# Only the Lean compiler's internal executable copies of recursive
# definitions are expected to be outside the logical environment.
if [[ "${1:-}" == "--replay" ]]; then
  modules=(Spiro)
  for file in Spiro/*.lean; do
    name=${file%.lean}
    modules+=("${name//\//.}")
  done
  for (( i=0; i<${#modules[@]}; i+=3 )); do
    lake env lean --run Replay.lean "${modules[@]:i:3}"
  done
fi
