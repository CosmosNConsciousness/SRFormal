#!/usr/bin/env bash
# Install Agda 2.8.0 for the Stage 8 development (Ubuntu 24.04, as root).
# Run it only in a session that needs Agda; it is not part of the environment setup.
#
#   usage: agda/install.sh [INSTALL_DIR]        (default INSTALL_DIR: /opt/agda/bin)
#
# Steps (the ones that worked in this repository's cloud sessions):
#   1. GHC 9.4.7 and cabal-install 3.8.1 from apt;
#   2. cabal: Hackage over HTTPS, and Hackage's current root keys (Ubuntu's cabal 3.8.1 ships an
#      older key list and rejects the current signed index);
#   3. Agda 2.8.0 from Hackage (about 20 minutes on 4 cores).
set -euo pipefail
DEST="${1:-/opt/agda/bin}"
if [ -x "$DEST/agda" ] && "$DEST/agda" --version | grep -q "2.8.0"; then
  echo "Agda 2.8.0 already in $DEST"; exit 0
fi
export DEBIAN_FRONTEND=noninteractive
apt-get update -qq
apt-get install -y -qq ghc cabal-install zlib1g-dev libncurses-dev

CFG="$HOME/.cabal/config"
[ -f "$CFG" ] || cabal user-config init -f >/dev/null
# Hackage over HTTPS
sed -i 's#url: http://hackage.haskell.org/#url: https://hackage.haskell.org/#' "$CFG"
# Hackage's root keys (from https://hackage.haskell.org/root.json, threshold 3)
KEYS="fe331502606802feac15e514d9b9ea83fee8b6ffef71335479a2e68d84adc6b0,1ea9ba32c526d1cc91ab5e5bd364ec5e9e8cb67179a471872f6e26f0ae773d42,0a5c7ea47cd1b15f01f5f51a33adda7e655bc0f0b0615baa8e271f4c3351e21d,51f0161b906011b52c6613376b1ae937670da69322113a246a09f807c62f6921,c7de58fc6a224b92b5b513f26fbb8b370f2d97c7cfe0075a951314a55734be93,d26e46f3b631aae1433b89379a6c68bd417eb5d1c408f0643dcc07757fece522"
if grep -q "^  -- secure: True" "$CFG"; then
  python3 - "$CFG" "$KEYS" <<'PY'
import sys
p, keys = sys.argv[1], sys.argv[2]
s = open(p).read()
s = s.replace("  -- secure: True\n  -- root-keys:\n  -- key-threshold: 3",
              "  secure: True\n  root-keys: " + keys + "\n  key-threshold: 3")
open(p, "w").write(s)
PY
fi
cabal update

mkdir -p "$DEST"
BUILD_DIR="$(mktemp -d)"
(cd "$BUILD_DIR" && cabal install Agda-2.8.0 --installdir="$DEST" --install-method=copy -j)
"$DEST/agda" --version
echo "Add $DEST to PATH, then run agda/build.sh"
