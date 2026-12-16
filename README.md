# Polynomial Last-Iterate Convergence in Harmonic Games

[GitHub release v1.0.0](https://github.com/zianyan233/harmonic-games-sublinear-ftrl-plus/releases/tag/v1.0.0) · [Zenodo archive (version DOI)](https://doi.org/10.5281/zenodo.25277085)

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.33.1-4B5563)](lean/lean-toolchain)
[![MIT](https://img.shields.io/badge/Code-MIT-blue)](LICENSE)
[![CC BY 4.0](https://img.shields.io/badge/Paper-CC%20BY%204.0-lightgrey)](LICENSE)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0002--0915--1481-A6CE39)](https://orcid.org/0009-0002-0915-1481)

**Yuanhongde Wang** · Independent preprint · 16 December 2026  
[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Problem source](TARGET.md) · [Adversarial review](REVIEW.md) · [Verification status](STATUS.md)

**The linear-rate conjecture is false.** Six players with two actions each give a uniform harmonic game in which Extra-Step FTRL approaches the Nash set at rate $n^{-1/4}$. The sum of unilateral deviation gains decays at rate $n^{-3/4}$.

Legacci, Mertikopoulos, Papadimitriou, Piliouras and Pradelski conjectured a linear rate for extrapolated FTRL in [NeurIPS 2024, §5, p. 10](https://proceedings.neurips.cc/paper_files/paper/2024/file/df5a8051be8bf4eaaabceb67c6d48332-Paper-Conference.pdf#page=10). The example satisfies the hypotheses of their convergence theorem. The field has a singular zero at the selected equilibrium, outside the nondegeneracy hypothesis of [Lazarsfeld et al., Assumption 5](https://arxiv.org/abs/2610.18560v1).

The counterexample concerns the rate only. It does not challenge qualitative Nash convergence, regret guarantees or the conditional linear-rate theorem.

## The example

Each binary strategy is the mean of a sign. Group the six means into three pairs $a,b,c$ and write $J(x,y)=(-y,x)$. The pure payoff of player $i$ equals its sign times the corresponding coordinate of

$$
F(a,b,c)=\big(\langle b,c\rangle Ja,\ \langle c,a\rangle Jb,\ \langle a,b\rangle Jc\big).
$$

Each field coordinate is a sum of products of opponents' coordinates. The two payoffs in each pair cancel. The full Nash set consists of the profiles with at least one zero pair. On the diagonal $(z,z,z)$ the distance to that set is exactly $\|z\|_2$ and the field in each block is $\|z\|_2^2 Jz$.

The score starts at zero and each pair uses a quadratic regularizer centered at $(1/2,0)$. For $\eta=1/128$, distance $D_n$ in signed means after $n$ updates satisfies

$$
16+\tfrac12\eta^2n \le D_n^{-4} \le 16+8\eta^2n,
\qquad D_n\sim(2\eta^2n)^{-1/4}.
$$

**Theorem 3** extends the example to $4k+2$ players. For every positive integer $k$ the distance exponent is $1/(4k)$, including with entropy and with any fixed common extrapolation coefficient from zero to one. Consequently no positive power of $1/n$ bounds the entire class with an exponent independent of the game size.

## What is verified

| Artifact | Scope |
| --- | --- |
| [Lean 4 proof](lean/HarmonicRates.lean) · [build log](lean/build.log) | Six-player mixed extension, harmonicity, payoff bound, curvature, admissible step, Nash set, choice and score updates, nearest distance, two-sided all-time bounds, failure of geometric convergence |
| [Exact verifier](verification/verify.py) · [payoff table](verification/game.csv) · [run log](verify.log) | All pure deviations, direct symbolic interpolation, polynomial identities, Bernstein certificates on the full interval, rational replay through three updates |
| [Paper](paper/main.pdf) | Full argument including sharp asymptotics, gap bounds and the general family. Those additional conclusions are analytic proofs outside the Lean scope. |

## Reproduce

Run the following from the repository root. The checks use Python 3.12 with SymPy 1.14.0, Lean 4.33.1 with Mathlib v4.33.1, and pdfLaTeX. On a fresh checkout, fetch the pinned dependencies and Mathlib cache first.

```bash
python3 -m pip install -r verification/requirements.txt
python3 verification/verify.py | diff -u verify.log -
python3 verification/verify.py --emit | diff -u verification/game.csv -
(cd lean && lake exe cache get)
bash lean/build.sh
(cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)
```

The Lean script rebuilds the proof module, checks all 13 declarations in [Probe.lean](lean/Probe.lean) against the recorded axiom report and fails on warnings. The main theorem is `HarmonicRates.counterexample`. The proof and probes use the pinned dependency revisions in the Lake manifest. To check the distributed files before rebuilding, run `sha256sum -c SHA256SUMS`.

## Citation and license

See [CITATION.cff](CITATION.cff) and [LICENSE](LICENSE). Code and verification data use MIT. The manuscript and original prose use CC BY 4.0. AI tools assisted with the construction and proofs, drafting, formalization, verification and internal review. This was not external peer review. No priority claim is made.
