#!/usr/bin/env python3
"""
check_tex_parity.py
Automated consistency check of selected manuscript constants, witness entries,
canonical author branding, and formatting rules between paper/main.tex and
verify/verify_zero_float.py.
"""

import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TEX_PATH = os.path.join(ROOT, "paper", "main.tex")

sys.path.insert(0, os.path.join(ROOT, "verify"))
import verify_zero_float as vzf


def main():
    with open(TEX_PATH, "r", encoding="utf-8") as fh:
        tex = fh.read()

    # 1. Canonical author check (zero accented Lluís / Llu\'is)
    assert "Lluis Eriksson" in tex, "Missing canonical author 'Lluis Eriksson'"
    for bad_author in ("Lluís", r"Llu\'is", r"Llu\'{\i}s", r"Llu\'\is"):
        assert bad_author not in tex, f"Forbidden accented author form: {bad_author}"

    # 2. Zero textual dashes ('--', '---', en-dash, em-dash) outside comments
    for lineno, line in enumerate(tex.splitlines(), 1):
        code = line.split("%", 1)[0]
        assert "\u2013" not in code, f"Line {lineno}: Unicode en-dash found"
        assert "\u2014" not in code, f"Line {lineno}: Unicode em-dash found"
        assert "--" not in code, f"Line {lineno}: ASCII '--' dash found: {line}"

    # 3. Verify key constants, certificate counts, and witness values appear verbatim
    required_strings = [
        "170",
        "42",
        "39",
        "22",
        "160",
        "2{,}011",
        "65{,}536",
        "1096",
        "1764",
        "-18084",
        "-2",
        "-512",
        "-7248",
        "21170459740576",
        "215649304",
        "0.7861513778",
        "0.6823278038",
        "0.6922460707",
        "0.7373527058",
        "0.4559331317",
        "6823278/10^{7}",
        "6823279/10^{7}",
        "455933/10^{6}",
        "455934/10^{6}",
    ]
    for s in required_strings:
        assert s in tex, f"Missing required constant/certificate string in paper/main.tex: {s}"

    # 4. Verify all 4 integer witnesses match verify_zero_float.py entry-for-entry
    for wname in ("W_V1", "W_V3", "W_V5", "W_V6"):
        W = vzf.WITNESSES[wname]
        for row in W:
            row_pat = " & ".join(str(x) for x in row)
            assert row_pat in tex, f"Witness {wname} row '{row_pat}' not found verbatim in paper/main.tex"

    # 5. Verify honest Lean axiom disclosure
    lower_tex = tex.lower()
    for banned in ("axiom-free", "axiom free", "zero axioms", "no axioms"):
        assert banned not in lower_tex, f"Forbidden Lean axiom claim '{banned}' found in paper/main.tex"

    print("TEX_PARITY_ALL_PASS")


if __name__ == "__main__":
    main()
