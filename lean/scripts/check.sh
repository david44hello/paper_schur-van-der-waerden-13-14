#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail

lean_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
repo_root=$(cd -- "$lean_dir/.." && pwd)

cd "$repo_root"
if [[ -f lean/FROZEN_STATEMENTS_SHA256SUMS ]]; then
  sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
fi

cd "$lean_dir"
# Scan local Lean sources (excluding RegistryChallenge.lean's intentional open sorrys)
forbidden='sorry|admit|sorryAx|native_decide|implemented_by|extern|unsafe|debug[.]skipKernelTC|csimp'
if rg -n -w --glob '*.lean' --glob '!.lake/**' --glob '!.git/**' --glob '!RegistryChallenge.lean' "$forbidden" .; then
  echo "ERROR: forbidden construct found in Lean proof sources." >&2
  exit 1
fi
if rg -n -w --glob '*.lean' --glob '!.lake/**' --glob '!.git/**' 'axiom' .; then
  echo "ERROR: custom axiom found in Lean sources." >&2
  exit 1
fi

lake build
bin="$(lean --print-prefix)/bin"
PATH="$bin:/usr/bin:/bin:$PATH" lake --no-cache comparator
lake env lean PrintAxioms.lean
echo "CHECK_SH_PASS"
