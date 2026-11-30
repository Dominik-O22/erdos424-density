#!/usr/bin/env bash
# Korsky's theorem (positive lower density), formalised by Boris Alexeev and Codex, is an input of this proof. Its repository has no licence file,
# so it is not copied here: this script downloads it at a pinned commit and only renames its namespace.
set -euo pipefail
cd "$(dirname "$0")"
url=https://raw.githubusercontent.com/plby/lean-proofs/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos424.lean
curl -fsSL "$url" -o /tmp/Erdos424.korsky.lean
echo "6e0d8229b3e93f17e071868e51125c613ab48fbda19d2531135586bd707a0637  /tmp/Erdos424.korsky.lean" | sha256sum -c -
python3 - <<'PY'
t = open('/tmp/Erdos424.korsky.lean').read()
t = t.replace('namespace Erdos424', 'namespace Korsky424', 1).replace('end Erdos424', 'end Korsky424')
t = t.replace('alias _root_.Erdos424.erdos_424_lower_density := _root_.Erdos424.erdos_424', '')
t = t.replace('_root_.Erdos424.', '_root_.Korsky424.')
open('E424/Korsky.lean', 'w').write(t)
PY
