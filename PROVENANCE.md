# Provenance of "Complete characterization of normal cyclotomic polytopes"

Author: Michaël Perreault (Independent researcher, ORCID https://orcid.org/0009-0003-0017-7658)
Date: 2026-12-19

## Timeline

| Date | Step |
|---|---|
| 2026-12-08 | Discovery of the first non-normal even cyclotomic polytope witness at `C_210 = C_{2*3*5*7}` (`|S| = 31`, `rank = 30`, `h = 14`, denominators dividing 7, off-support maximum `6/7`) via Signed Lemma E for centrally symmetric polytopes. |
| 2026-12-08 | Construction of three 2D parity-balanced extenders `(B_U, E_U)` (`5x7`, denom 3), `(B_V, E_V)` (`3x7`, denom 4), and `(B_W, E_W)` (`3x5`, denom 3) with connected complement bipartite graphs `G_{T_U}, G_{T_V}, G_{T_W}` and single corner vector `q_tot = (1, 0, -1, 0, 0)`, yielding the Universal 8-Octant Even Splicing Theorem for all odd `P >= 3, Q >= 5, R >= 7`. |
| 2026-12-08 | Complete lifting closure via exact free-sum prime-power decomposition `Phi_{r k_0}(x) = Phi_{k_0}(x^r)` and odd-prime tensor lifting without any smallest-prime restriction, completing the full characterization of normal cyclotomic polytopes for every positive integer `m >= 1`. |
| 2026-12-08 | Machine-checked formalization of all 18 core algebraic theorems in Lean 4 `v4.36.0` (`lean/EvenBeckHosten/Core.lean`, zero external dependencies, zero `sorry`, standard axioms only), independent 12/12 zero-float exact `Q(zeta_m)` verification up to `C_2002` (`phi = 720`) and `C_2310` (`phi = 480`), vector figures (`make_figures.py`), manuscript (`paper.md`), and companion introduction (`intro/intro.md`). |
| 2026-12-19 | Version 1.1 errata and clarity revision: corrected the `C_105` face minimum cited from [Per26a] (`min Y = -2`), refined Beck and Hosten (2006) framing, clarified Lean 4 combinatorial-core scope vs written CRT box-model equivalence and Corollary 9, standardized page-1 front matter, added prose between Tables 1/3 and Figures 1/3, and added the Version history section after References. |

## Verification Summary

- **Lean 4 (`lean/`):** Built with Lean 4 `v4.36.0` (zero external dependencies). `lake build && lake env lean AxiomCheck.lean` verified 18/18 theorems with 0 errors, 0 warnings, 0 `sorry`, and standard axioms `propext`, `Classical.choice`, `Quot.sound` only.
- **Zero-float exact verification (`code/verify_even_universal.py`):** Passed 12/12 exact `Q(zeta_m)` checks on `C_210`, `C_330`, `C_390`, `C_462`, `C_770`, `C_910`, `C_2002` (`phi = 720, |S| = 179, h = 84`), free-sum lifts `C_420`, `C_630`, `C_1050`, `C_1260`, and tensor lift `C_2310` (`phi = 480`), all with `sum(a_v) = 0`, `rank = |S| - 1`, and off-support maximum `6/7`.

## SHA-256 Checksums

| Artifact | SHA-256 |
|---|---|
| `paper.md` | `983cb7aa83582ba25418f9fa48a8549d98272e4d38d1ec1cdf6618e529c55699` |
| `intro/intro.md` | `8b49a111888e7db0e3bfda7c62eb07acec0fff9fb68fb2511269062202582b1a` |
| `code/verify_even_universal.py` | `2179562b5b157ba8943412b8584d9cf748e62aed4c8c9d707b94a9d04f21ddf1` |
| `code/even_verification_results.json` | `1caf7bad37a91f7e46173a55b5aa2bd9c552be961b584da4c8673e754cfbef05` |
| `lean/EvenBeckHosten/Core.lean` | `7c396f0519cd350bdc099a32d51acbc4f6828b4cba589c6a2d36fb1defc57e6b` |
| `lean/AxiomCheck.lean` | `a655b7e3810015c723bf6688cf6384fe9c657824f110ae436cc0808c3bc860c0` |
