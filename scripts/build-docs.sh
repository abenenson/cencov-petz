#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

package=cencov-petz
library=CencovPetz
toolchain=$(cat lean-toolchain)
version=${toolchain#*:}

mkdir -p docbuild
cp lean-toolchain docbuild/lean-toolchain
cat > docbuild/lakefile.toml <<EOF
name = "docbuild"
reservoir = false
version = "0.1.0"
packagesDir = "../.lake/packages"

[[require]]
name = "$package"
path = "../"

[[require]]
scope = "leanprover"
name = "doc-gen4"
rev = "$version"
EOF

(
  cd docbuild
  MATHLIB_NO_CACHE_ON_UPDATE=1 lake update "$package"
  source_uri_targets=()
  if [[ ${DOCGEN_SRC:-github} == github ]]; then
    # Register the package source lookups before doc-gen4 schedules module docs.
    for source_package in "$package" mathlib batteries Qq aesop proofwidgets \
        importGraph LeanSearchClient plausible; do
      source_uri_targets+=("@$source_package:srcUri.github")
    done
  fi
  LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}" lake build "${source_uri_targets[@]}" "$library:docs"
)

mkdir -p public-docs/docs
cp -a docbuild/.lake/build/doc/. public-docs/docs/
