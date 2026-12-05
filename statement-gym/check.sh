#!/usr/bin/env bash
# check.sh <file.lean>...  —  typecheck statements against the Mathlib already built for
# isp-hilbert-spaces (Lean v4.34.1 + mathlib d13f23b7). No Lake, no download, no build.
#
# Why not `lake env lean`: Lake 5 on Windows returns an empty LEAN_PATH (same root cause as
# the broken `lake exe cache get`), so the path is assembled by hand.

set -u
# `pwd -W` (Git Bash) is required: plain `pwd` yields /d/... which the Windows lean.exe
# cannot resolve, and it then reports "unknown module prefix 'Mathlib'".
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -W)"
ROOT="$(dirname "$HERE")"
ISP="$ROOT/formal-math/isp-hilbert-spaces"
TC="D:/LeanTools/elan/toolchains/leanprover--lean4---v4.34.1"

[ -x "$TC/bin/lean.exe" ] || { echo "toolchain not found: $TC" >&2; exit 2; }
[ -d "$ISP/.lake/build/lib/lean" ] || { echo "mathlib build not found under: $ISP/.lake" >&2; exit 2; }

LP="$ISP/.lake/build/lib/lean"
for p in "$ISP"/.lake/packages/*/.lake/build/lib/lean; do
  [ -d "$p" ] && LP="$LP;$p"
done
LP="$LP;$TC/lib/lean"

LP="$HERE;$LP"

export LEAN_PATH="$LP"

# `lean foo.lean` writes no olean unless `-o` is given, so a later rep could not `import`
# an earlier one. Each file is compiled to `<name>.olean` beside its source; the gym
# directory is on LEAN_PATH above, which is what makes the import resolve.
status=0
for f in "$@"; do
  case "$f" in
    *.lean) "$TC/bin/lean.exe" -o "${f%.lean}.olean" "$f" || status=$? ;;
    *)      "$TC/bin/lean.exe" "$f" || status=$? ;;
  esac
done
exit "$status"
