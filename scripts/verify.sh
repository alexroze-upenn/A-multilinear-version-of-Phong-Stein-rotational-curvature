#!/usr/bin/env bash
# Run from any directory; use only the pinned Lake environment.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
for audit in MultilinearRotationalCurvature/*Audit.lean; do
  lake env lean "$audit"
done
