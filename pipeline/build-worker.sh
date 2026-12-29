#!/usr/bin/env bash
# Build from a Linux Lean distribution that matches this folder's lean-toolchain.
set -euo pipefail
cd "$(dirname "$0")"
prefix=$(realpath "$1")
test -x "$prefix/bin/lean"
"$prefix/bin/lean" --version | grep -q 'version 4.33.1, .*linux'
tar --exclude='*.a' --exclude='*.o' -cf - Dockerfile Replay.lean Guard.lean \
    -C "$prefix" bin lib LICENSE LICENSES \
  | docker build --network=none --tag riemann8k-replay:4.33.1 -
