#!/usr/bin/env bash
# Build the project and print the example ketubah.
# Works on macOS and Linux. On Windows, use WSL or see README.
set -e
cd "$(dirname "$0")"

if ! command -v lake >/dev/null 2>&1; then
  if [ -x "$HOME/.elan/bin/lake" ]; then
    export PATH="$HOME/.elan/bin:$PATH"
  else
    echo "Lean is not installed. It is installed with 'elan', the official Lean installer:"
    echo "  https://github.com/leanprover/elan"
    read -r -p "Install it now? [y/N] " answer
    case "$answer" in
      [yY]*)
        curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
          | sh -s -- -y --default-toolchain none
        export PATH="$HOME/.elan/bin:$PATH"
        ;;
      *) echo "Stopped. Install elan, then run this script again."; exit 1 ;;
    esac
  fi
fi

echo "Building (the first run downloads Lean and takes a few minutes)..."
lake build
echo
lake exe ketubah
