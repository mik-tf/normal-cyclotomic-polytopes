#!/usr/bin/env python3
"""Entrypoint wrapper for generating all vector figures from root make_figures.py.

Generates:
- figures/fig1_eight_octants.pdf
- figures/fig2_extenders_graphs.pdf
- figures/fig3_even_verification_ladder.pdf
- intro/figures/fig1_eight_octants.pdf
"""
from pathlib import Path
import runpy

if __name__ == "__main__":
    root_script = Path(__file__).resolve().parent.parent / "make_figures.py"
    runpy.run_path(str(root_script), run_name="__main__")
