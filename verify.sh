#!/usr/bin/env bash
# Run leanprover/comparator against this repository's `comparator/` workspace, mirroring
# lean-eval's own CI check: a Challenge.lean of placeholder statements, a Submission.lean that
# delegates to the real `ListColoring` library, and the real comparator (statement match +
# permitted-axiom check + kernel replay via lean4export, in a landrun sandbox).
#
# DEVIATION from lean-eval: the second, independent nanoda kernel is NOT run. lean-eval's
# WorkspaceTest harness forces `enable_nanoda := true`; here the comparator is invoked directly on
# `comparator/config.json`, which sets it to false. The k = 3 height-three certificate
# (`Grid3/Three/Cert/Data/`, 43,736 `decide +kernel` records) makes the export close to 1 GB, and
# the comparator replays it sequentially through each kernel; two replays plus the build exceed
# GitHub's six-hour job limit (run 34082945506, 2026-09-07). Lean's own kernel replay is kept.
#
# Tool pins: comparator at its v4.35.0 toolchain bump (e3dcf30, 2026-10-12) and lean4export at
# its v4.35.0 tag, matching the workspace toolchain. (Before 2026-10-01 these mirrored
# lean-eval's ci.yml at Lean v4.33.0.) Upstream pins lean4export by SHA and copies the workspace
# `lean-toolchain` over it, which is what makes lean4export able to read this toolchain's `.olean`s.
#
# Script adapted from github.com/rkirov/jacobian-fable (verify.sh), which in turn came from
# github.com/rkirov/jacobian-claude.
set -euo pipefail

# Pinned tool revisions (bump together with the workspace toolchain).
COMPARATOR_REV=e3dcf3083fc53d44b27a4431fabf7d43181583f5   # toolchain v4.35.0
LEAN4EXPORT_REV=5a9a355dc6c5fd82b69058d433e2ae2e8dfbf8fe  # = refs/tags/v4.35.0
LANDRUN_REV=5ed4a3db3a4ad930d577215c6b9abaa19df7f99f

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
WS="$HERE/comparator"
TOOLCHAIN_TAG=$(sed -e 's/^leanprover\/lean4://' "$WS/lean-toolchain" | tr -d '[:space:]')
WORK="${COMPARATOR_WORK:-$HOME/.cache/graph-coloring-comparator/$TOOLCHAIN_TAG}"
mkdir -p "$WORK"

clone_at() { # repo dir rev
  if [ ! -d "$2" ]; then
    git clone "$1" "$2"
    (cd "$2" && git checkout --detach "$3")
  fi
}

clone_at https://github.com/leanprover/comparator "$WORK/comparator" "$COMPARATOR_REV"
clone_at https://github.com/leanprover/lean4export "$WORK/lean4export" "$LEAN4EXPORT_REV"
# lean4export must be built with the toolchain that produced the `.olean`s it reads
# (upstream does exactly this `cp`).
cp "$WS/lean-toolchain" "$WORK/lean4export/lean-toolchain"
# comparator's own pinned toolchain at $COMPARATOR_REV is v4.35.0, the workspace's. Should they
# diverge again: upstream builds comparator with its OWN toolchain; by default we build it with the
# workspace toolchain instead, to avoid
# installing a third full Lean toolchain on a disk-constrained machine. comparator only reads
# the export produced by lean4export and replays it in-process, so its own build toolchain is
# not part of the check. Set COMPARATOR_OWN_TOOLCHAIN=1 to restore upstream's exact recipe.
if [ "${COMPARATOR_OWN_TOOLCHAIN:-0}" != "1" ]; then
  cp "$WS/lean-toolchain" "$WORK/comparator/lean-toolchain"
fi
(cd "$WORK/comparator" && lake build comparator)
(cd "$WORK/lean4export" && lake build lean4export)

# landrun sandbox binary, wrapped to grant the dynamic loader the read+exec paths its
# -ldd resolution can miss.
#
# lean-eval's README is explicit that landrun must come from the PINNED COMMIT, not from a
# tagged release: "tagged releases through v0.1.15 lack fixes comparator needs".
if [ ! -x "$WORK/landrun-bin" ]; then
  if command -v go >/dev/null 2>&1; then
    GOBIN="$WORK/gobin" go install "github.com/zouuup/landrun/cmd/landrun@$LANDRUN_REV"
    cp "$WORK/gobin/landrun" "$WORK/landrun-bin"
  else
    echo "verify.sh: no 'go' toolchain found; falling back to the landrun v0.1.14 release." >&2
    echo "verify.sh: WARNING - upstream considers released landrun binaries insufficient, so" >&2
    echo "verify.sh: this run is NOT equivalent to lean-eval's. Install Go to fix." >&2
    curl -sL -o "$WORK/landrun-bin" \
      https://github.com/Zouuup/landrun/releases/download/v0.1.14/landrun-linux-amd64
  fi
  chmod +x "$WORK/landrun-bin"
fi
EXTRA=""
for d in /lib64 /lib /usr/lib /nix/store; do
  [ -e "$d" ] && EXTRA="$EXTRA --rox $d"
done
printf '#!/usr/bin/env bash\nexec "%s/landrun-bin"%s "$@"\n' "$WORK" "$EXTRA" \
  > "$WORK/landrun"
chmod +x "$WORK/landrun"
export COMPARATOR_LANDRUN="$WORK/landrun"
export PATH="$WORK/lean4export/.lake/build/bin:$WORK:$PATH"
export COMPARATOR_BIN="$WORK/comparator/.lake/build/bin/comparator"

# Reuse the root's package tree rather than materialising a second Mathlib. This has to be a
# symlink and not `packagesDir = "../.lake/packages"` in the workspace lakefile: a registry
# verifier prepares fresh build directories and confines the build's writes to the selected
# project, so a packagesDir pointing above it turns the first dependency fetch into a write
# outside the project. `.lake/` is git-ignored and a submitted snapshot excludes symbolic links,
# so this is local convenience only and never reaches a verifier.
if [ -d "$HERE/.lake/packages" ] && [ ! -e "$WS/.lake/packages" ]; then
  mkdir -p "$WS/.lake"
  ln -s ../../.lake/packages "$WS/.lake/packages"
fi

# Build the workspace (Challenge spec, Submission → library) and invoke the comparator directly
# on the committed config (`enable_nanoda: false`), the way lean-eval's WorkspaceTest would except
# for the nanoda override; `lake env` supplies LEAN_PATH for lean4export.
#
# COMPARATOR_CONFIG selects the config (default config.json); CI runs one shard per job, with
# configs written by comparator/shard.py (see its docstring for why that checks the same thing).
# The two modules to build are read from the config: thresholds.json has a challenge of its own.
cd "$WS"
CONFIG="${COMPARATOR_CONFIG:-config.json}"
MODULES=$(python3 -c 'import json, sys
c = json.load(open(sys.argv[1]))
print(c["challenge_module"], c["solution_module"])' "$CONFIG")
# shellcheck disable=SC2086
lake build $MODULES
exec lake env "$COMPARATOR_BIN" "$CONFIG"
