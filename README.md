# Unconditional Average Non-Vanishing Beyond 50.051% for Dirichlet $`L`$-Functions via Spectral Tail Dispersion

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25633928.svg)](https://doi.org/10.5281/zenodo.25633928)

**Author:** Leonardo Arzeno ([ORCID: 0009-0006-0536-4673](https://orcid.org/0009-0006-0536-4673))  
**Date:** December 25, 2026  
**Zenodo:** [10.5281/zenodo.25633928](https://doi.org/10.5281/zenodo.25633928) (v1.0.0; all versions: [10.5281/zenodo.25633927](https://doi.org/10.5281/zenodo.25633927))  
**GitHub Release:** [v1.0.0](https://github.com/LeonardoArzeno/average-nonvanishing-beyond-50-051/releases/tag/v1.0.0)  
**MSC 2020:** Primary 11M06, 11M20; Secondary 11L05, 11F72, 11N36

## Main Results

For a parity $`j \in \{0, 1\}`$, let $`\kappa_{\mathrm{avg}}(Q; j)`$ be the proportion of primitive Dirichlet characters $`\chi \bmod q`$ with $`\chi(-1) = (-1)^j`$ and $`L(\frac12, \chi) \neq 0`$, averaged smoothly over the moduli $`q \asymp Q`$ with the weight $`q/\varphi(q)`$. No form of GRH is assumed.

- **Theorem 1.1 (average non-vanishing beyond 50.051%).**
  For each parity $`j`$ and every fixed $`\varepsilon > 0`$, for all sufficiently large $`Q`$,
  $$\kappa_{\mathrm{avg}}(Q; j) \;\ge\; \frac{82048564169473752585}{163927805503029425741} - \varepsilon \;=\; 0.5005164625\ldots - \varepsilon \;>\; 50.051\% .$$
  With the elementary tail bound alone (no spectral theory) the bound is $`\frac{1863144864196875}{3723216528414637} - \varepsilon > 50.041\%`$, and under Selberg's eigenvalue conjecture it is $`\frac{2021362761635}{4038009257852} - \varepsilon > 50.058\%`$. The earlier bound $`50.02269\%`$ is that of the author's preprint [10.5281/zenodo.25574550](https://doi.org/10.5281/zenodo.25574550).

- **Corollary 1.2 (fixed slack).**
  At the fixed lengths $`(\theta_1, \theta_2) = (\frac{999999}{1000000}, \frac{239}{1000})`$, with no limit $`\rho \to 0^+`$, one has $`\kappa_{\mathrm{avg}}(Q; j) \ge 0.50051136\ldots - o(1)`$; the exact rational value is in the paper.

- **Theorem 1.3 (asymmetric cross moment).**
  Let $`\theta \in [0, \frac16]`$ be an admissible Ramanujan–Selberg exponent for $`\mathrm{GL}_2`$ over $`\mathbb{Q}`$, let $`\theta_1 \in (\frac12, 1)`$ and
  $$0 \;<\; \theta_3 \;<\; \frac{3 - 4\theta}{12(1 - \theta)} .$$
  Then the cross moment of $`|L(\frac12, \chi)|^2`$ against the Iwaniec–Sarnak mollifier $`M_1(\chi)`$ of length $`Q^{\theta_1}`$ and the conjugate of the Bui piece $`\psi_{\mathrm{B}}(\chi)`$ of length $`Q^{\theta_3}`$ has the expected asymptotic formula, also when the combined length $`Q^{\theta_1 + \theta_3}`$ exceeds $`Q`$. With the Kim–Sarnak bound $`\theta = \frac{7}{64}`$ the range is $`\theta_3 < \frac{41}{171}`$; with $`\theta = \frac19`$ it is $`\theta_3 < \frac{23}{96}`$; under Selberg's conjecture ($`\theta = 0`$) it is $`\theta_3 < \frac14`$. The range in the earlier preprint is $`\theta_3 < \frac{2}{11}`$.

### Method

- **Stage I (elementary).** Keeping the joint constraint $`a s \le Q^{\theta_3}`$ on the two variables of the Bui piece inside the large-$`v`$ and small-$`v`$ tail bounds of the earlier preprint gives $`\delta_0 = \theta_1 + \theta_3 - 1 < \frac29`$ with Weil's bound only.
- **Stage II (spectral).** Vaughan's identity for $`\mu(r_1)`$; the Bui variable $`a`$ absorbed into $`m_2' = m_2 a`$; Cauchy–Schwarz over $`(m_2', w')`$ and Poisson summation in $`w'`$; then the Kuznetsov formula with the large sieve inequalities of Deshouillers–Iwaniec, and Pascadi's large sieve for exceptional Maass forms on the side of the smooth variable.

### Progression

| Tail bound | Ceiling for the length exponent of the Bui piece | Linear polynomials | Degree $`(4, 4)`$ |
|---|---|---|---|
| Iwaniec–Sarnak; Conrey–Iwaniec–Soundararajan | `0` | `50.00000%` | `50.00000%` |
| Elementary, uncoupled (`zenodo.25574550`) | $`\frac17`$ | `50.00855%` | — |
| Refined, uncoupled (`zenodo.25574550`) | $`\frac{2}{11}`$ | `50.01786%` | `50.02269%` |
| **This paper: elementary, coupled** | $`\frac29`$ | `50.03302%` | `50.04127%` |
| **This paper: spectral, fixed slack** | $`\frac{239}{1000}`$ | `50.04125%` | `50.05114%` |
| **This paper: spectral, $`\theta = \frac{7}{64}`$** | $`\frac{41}{171}`$ | `50.04169%` | `50.05165%` |
| This paper: spectral under Selberg's conjecture ($`\theta = 0`$) | $`\frac14`$ | `50.04739%` | `50.05840%` |

## Scope and Dependencies

- **Status.** This is a preprint; it has not been peer-reviewed.
- **Earlier preprint.** The bulk of the asymptotic large sieve, the opening of the tail (Poisson summation for primitive characters and orthogonality of the root numbers) and the evaluation of the main terms are taken from the author's preprint [10.5281/zenodo.25574550](https://doi.org/10.5281/zenodo.25574550), which is submitted and not yet peer-reviewed.
- **Published results used.** Conrey–Iwaniec–Soundararajan (asymptotic large sieve), Bui 2012 (quadratic form of the two-piece mollifier), Deshouillers–Iwaniec 1982 (Kuznetsov formula and large sieve inequalities), Pascadi, *Forum Math. Pi* 14 (2026), e8 (Theorem 2 and Corollary 16 in the numbering of `arXiv:2404.04239`), and Kim–Sarnak 2003 ($`\theta = \frac{7}{64}`$).
- **What the Lean file covers.** The four bounds over the whole 7-dimensional polytope of exponents, the admissibility predicates, the closed formula for linear polynomials, and the four rational certificates of degree $`(4, 4)`$. The dispersion, Kuznetsov and large sieve arguments are proved in the manuscript, not in Lean.

## Repository Contents

- `paper/average_nonvanishing_41_171.tex` and `.pdf` — the manuscript (13 pages).
- `scripts/verify_average_nonvanishing_41_171.py` and `_output.txt` — Python script (SymPy, NumPy, SciPy/HiGHS): Vaughan's identity for $`\mu(n)`$, $`n \le 500`$; the elementary threshold $`\delta_0 < \frac29`$; Lemma 4.2 on 457 explicit tuples; linear programs over the 8 Type I and 16 Type II branches of the exponent polytope for $`\theta \in \{0, \frac{7}{64}, \frac19, \frac16\}`$; an exact check of the Type I bound in Region 3; a numerical check of the bound for the zero frequency $`k = 0`$ on three configurations; exact evaluation of the four certificates of degree $`(4, 4)`$ and of the closed formula for linear polynomials.
- `lean/AverageNonvanishing41_171.lean` and `_compile.log` — Lean 4 + Mathlib, 14 theorems, no `sorry`, standard axioms only:
  - over the whole polytope of exponents: `type1_all_regimes`, `type2_diag_all_regimes`, `type2_ramanujan_all_regimes`, `type2_all_regimes`;
  - admissibility and closed formula: `elementary_two_ninths_admissible`, `general_spectral_admissible`, `kim_sarnak_41_171`, `kim_shahidi_23_96`, `selberg_one_fourth`, `bui_linear_closed_form`;
  - rational certificates: `cert_elementary_2_9`, `cert_unconditional_41_171`, `cert_fixed_slack_239_1000`, `cert_selberg_1_4`.

### Checksums (MD5)

| File | MD5 |
|---|---|
| `paper/average_nonvanishing_41_171.pdf` | `9932a4aa2a604f79ba01c518174169a7` |
| `paper/average_nonvanishing_41_171.tex` | `cd83f83d76c79ec0830b67fb572d4cb7` |
| `scripts/verify_average_nonvanishing_41_171.py` | `75a55cc599b943a40a489874002333dd` |
| `scripts/verify_average_nonvanishing_41_171_output.txt` | `7c7176ee48bef2a86f957b7f689711bd` |
| `lean/AverageNonvanishing41_171.lean` | `3161969cccfbeba741a0d3416b6ede38` |
| `lean/AverageNonvanishing41_171_compile.log` | `94b03ea138066d2e1fe5e36ef395b14b` |

## Reproduction

```bash
python scripts/verify_average_nonvanishing_41_171.py
pdflatex -interaction=nonstopmode paper/average_nonvanishing_41_171.tex
lake env lean lean/AverageNonvanishing41_171.lean
```
