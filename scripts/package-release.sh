#!/bin/sh
# Package a ratchet release tarball.
#
# Headline binary: ratchet-frontend (the Variant B CL
# frontend), plus the cargo-ratchet wrapper.
#
# Usage: scripts/package-release.sh <version> <target> [bin_dir] [out_dir]
#   version  e.g. v0.1.0 (leading v kept in the tarball name)
#   target   e.g. x86_64-unknown-linux-gnu, aarch64-apple-darwin
#   bin_dir  directory holding ratchet-frontend + cargo-ratchet
#            (default frontend/target/release)
#   out_dir  where the tarball + .sha256 land (default dist)
#
# The tarball contains a single top-level directory
# ratchet-<version>-<target>/ with both binaries, the
# frontend README, and the license files.
set -eu

version=${1:?usage: package-release.sh <version> <target> [bin_dir] [out_dir]}
target=${2:?usage: package-release.sh <version> <target> [bin_dir] [out_dir]}
bin_dir=${3:-frontend/target/release}
out_dir=${4:-dist}

root=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
name="ratchet-${version}-${target}"
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT

mkdir -p "$stage/$name" "$out_dir"
for bin in ratchet-frontend cargo-ratchet; do
    if [ ! -f "$bin_dir/$bin" ]; then
        echo "error: $bin_dir/$bin not found (build release first)" >&2
        exit 1
    fi
    cp "$bin_dir/$bin" "$stage/$name/$bin"
    chmod +x "$stage/$name/$bin"
done
cp "$root/frontend/README.md" "$stage/$name/README-frontend.md"
cp "$root/LICENSE-MIT" "$root/LICENSE-APACHE" "$stage/$name/"

tarball="$out_dir/$name.tar.gz"
tar -czf "$tarball" -C "$stage" "$name"

# sha256 sidecar, portable across GNU coreutils / macOS.
if command -v sha256sum >/dev/null 2>&1; then
    (cd "$out_dir" && sha256sum "$name.tar.gz" > "$name.tar.gz.sha256")
else
    (cd "$out_dir" && shasum -a 256 "$name.tar.gz" > "$name.tar.gz.sha256")
fi

echo "$tarball"
echo "$tarball.sha256"
