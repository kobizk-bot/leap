#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
node test/number/generate.mjs
lake build numberHardware numberNode
lake exe numberHardware
lake exe numberNode
