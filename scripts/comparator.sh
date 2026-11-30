#!/usr/bin/env bash
# Runs comparator (https://github.com/leanprover/comparator) on this development. Comparator checks that the
# library `Praxis` proves the theorems of Challenge.lean exactly as stated there, using only the axioms that
# comparator.json permits, and that Lean's kernel and nanoda (https://github.com/ammkrn/nanoda_lib) both accept
# the proofs. The first run builds pinned versions of the tools in ~/.cache/praxis-lean-comparator.
set -euo pipefail

root="$(CDPATH='' cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)"
# Comparator's sandboxed build of Praxis may write to .lake, so the tools live outside the project.
tools="$HOME/.cache/praxis-lean-comparator"

# comparator at tag v4.33.0, whose lake-manifest.json pins lean4export, and nanoda_lib at master of 2026-11-30.
comparator_rev=3927ad383f208ae977c340a91c48ac9b497d2097
nanoda_rev=7aa17cf6d5aca6a298db935f5a317076db2d1e25

for tool in git curl lean lake cargo rustc which; do
  command -v "$tool" >/dev/null || { echo "comparator.sh: $tool is not installed" >&2; exit 1; }
done

# Every run resets the comparator and nanoda checkouts to their pinned revisions, so the tools are built from them.
checkout() { # url revision directory
  [ -d "$3/.git" ] || git clone --quiet --no-checkout "$1" "$3"
  git -C "$3" cat-file -e "$2^{commit}" 2>/dev/null || git -C "$3" fetch --quiet origin
  git -C "$3" checkout --quiet --force --detach "$2"
}

mkdir -p "$tools"

# lean4export reads this development's .olean files, so comparator and lean4export are built with its toolchain.
checkout https://github.com/leanprover/comparator "$comparator_rev" "$tools/comparator"
cp "$root/lean-toolchain" "$tools/comparator/lean-toolchain"
dep="$tools/comparator/.lake/packages/lean4export"
[ ! -d "$dep/.git" ] || git -C "$dep" diff --quiet HEAD -- ||
  { echo "comparator.sh: $dep has local changes" >&2; exit 1; }
(cd "$tools/comparator" && lake build comparator lean4export)

# nanoda's default stack of 32 MiB per checking thread overflows on these proofs, and comparator passes no stack
# size, so nanoda is built with a default of 2 GiB. The stack size changes no check.
checkout https://github.com/ammkrn/nanoda_lib "$nanoda_rev" "$tools/nanoda_lib"
util="$tools/nanoda_lib/src/util.rs"
old='pub(crate) const fn default_stack_size_bytes() -> usize { 32 * 1024 * 1024 }'
new='pub(crate) const fn default_stack_size_bytes() -> usize { 2048 * 1024 * 1024 }'
tmp="$(mktemp "$util.XXXXXX")"
awk -v old="$old" -v new="$new" '$0 == old { $0 = new } { print }' "$util" > "$tmp"
if [ "$(grep -cxF "$new" "$tmp")" = 1 ]; then
  mv "$tmp" "$util"
else
  rm -f "$tmp"
  echo "comparator.sh: could not raise nanoda's stack size in $util" >&2
  exit 1
fi
host="$(cd "$tools/nanoda_lib" && rustc -vV | sed -n 's/^host: //p')"
(cd "$tools/nanoda_lib" && cargo build --release --quiet --locked --target "$host" --target-dir target)

cd "$root"
lake exe cache get

# Comparator runs its builds of Challenge and Praxis, lean4export, and nanoda through landrun, which sandboxes them on
# Linux as far as the kernel's Landlock support allows. A COMPARATOR_LANDRUN already set is kept; without landrun,
# comparator's fake-landrun.sh runs those steps unsandboxed. Comparator gets the toolchain's bin directory first on
# PATH and the LEAN_PATH of `lake env`, but not the PATH of `lake env`, which starts inside .lake; lean4export and
# nanoda are passed by their full paths.
if [ -n "${COMPARATOR_LANDRUN:-}" ]; then
  :
elif command -v landrun >/dev/null; then
  COMPARATOR_LANDRUN="$(command -v landrun)"
else
  echo "comparator.sh: landrun is not installed, so comparator runs without a sandbox" >&2
  COMPARATOR_LANDRUN="$tools/comparator/scripts/fake-landrun.sh"
fi
PATH="$(lean --print-prefix)/bin:$PATH"
LEAN_PATH="$(unset LEAN_PATH; lake env | sed -n 's/^LEAN_PATH=//p')"
export PATH LEAN_PATH COMPARATOR_LANDRUN
export COMPARATOR_LEAN4EXPORT="$tools/comparator/.lake/packages/lean4export/.lake/build/bin/lean4export"
export COMPARATOR_NANODA="$tools/nanoda_lib/target/$host/release/nanoda_bin"
exec "$tools/comparator/.lake/build/bin/comparator" comparator.json
