# Complete characterization of normal cyclotomic polytopes

Author: Michaël Perreault (ORCID [0009-0003-0017-7658](https://orcid.org/0009-0003-0017-7658))

Archived at Zenodo: [doi:10.5281/zenodo.24963996](https://doi.org/10.5281/zenodo.24963996)

Version 1.1, 2026-12-19.

## Main Theorem

For every positive integer $m \ge 1$, the cyclotomic polytope $C_m = \mathrm{conv}(\mu_m) \subset \mathbb{Z}[\zeta_m] \otimes \mathbb{R} \cong \mathbb{R}^{\varphi(m)}$ is normal (has the integer decomposition property) **if and only if** $m$ has at most two distinct odd prime factors, answering the normality question raised by Beck and Hoşten (2006) in connection with Parker's conjecture.

- **At most two distinct odd prime factors** ($m = 1, 2^a, p^b, 2^a p^b, p^b q^c, 2^a p^b q^c$): $C_m$ is normal (Beck and Hoşten 2006, Theorem 7, Lemma 11, and Theorem 13).
- **Odd $m$ with at least three distinct odd prime factors**: $C_m$ is not normal (companion papers [doi:10.5281/zenodo.24940663](https://doi.org/10.5281/zenodo.24940663) and [doi:10.5281/zenodo.24962130](https://doi.org/10.5281/zenodo.24962130)).
- **Even $m$ with at least three distinct odd prime factors** (starting at $C_{210} = C_{2 \cdot 3 \cdot 5 \cdot 7}$): proved not normal in this work via Signed Lemma E, the Universal 8-Octant Even Splicing Theorem (common denominator $84$, uniform off-support bound $|Y| \le 6/7$), and Even Free-Sum and Tensor Lifting.

## Repository Contents

| Path | Description |
|---|---|
| `paper.md` | Full research manuscript (with complete integer tables, proofs, and verification tables) |
| `intro/intro.md` | Accessible companion introduction (*Which cyclotomic polytopes are normal?*) |
| `lean/` | Standalone Lean 4 (`v4.36.0`, zero external dependencies) formalization of the combinatorial core (`lean/EvenBeckHosten/Core.lean`, `lean/AxiomCheck.lean`, 18 theorems including rank uniqueness for all $a, b, c$; CRT box-model equivalence and Beck and Hoşten's Corollary 9 remain in the written paper) |
| `code/verify_even_universal.py` | Pure-integer, zero-float exact $\mathbb{Q}(\zeta_m)$ verifier across 12 cases ($C_{210}$ to $C_{2002}$, free-sum lifts $C_{420}, C_{630}, C_{1050}, C_{1260}$, and tensor lift $C_{2310}$) |
| `code/even_verification_results.json` | Machine-readable output of all 12/12 exact zero-float checks |
| `make_figures.py` | Script regenerating all vector PDF figures in `figures/` and `intro/figures/` |
| `PROVENANCE.md` | Timeline, verification summary, and SHA-256 checksums |

## Reproducing the Machine Checks

### 1. Lean 4 (`v4.36.0`, zero external dependencies)

```bash
cd lean
lake build
lake env lean AxiomCheck.lean
```

All 18 theorems compile with 0 errors, 0 warnings, 0 `sorry`, and standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only.

### 2. Zero-float exact $\mathbb{Q}(\zeta_m)$ verification

```bash
python3 code/verify_even_universal.py
```

Verifies all 12/12 cases in exact power-basis arithmetic modulo $\Phi_m(x)$ using `sympy` exact rationals (`DomainMatrix` over `QQ`, zero floats).

## Licences

- Paper, introductory text, figures, and verification data: CC BY 4.0 ([LICENSE-paper.md](LICENSE-paper.md)).
- Lean 4 and Python code: MIT ([LICENSE](LICENSE)).
