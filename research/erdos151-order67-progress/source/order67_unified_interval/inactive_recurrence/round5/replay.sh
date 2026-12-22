#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --check Inputs.sha256
python3 -B Replay.py
python3 -B Compare.py
