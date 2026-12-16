# Mathematical result and verification scope

**Negative resolution.** The linear last-iterate rate conjectured by Legacci et al. in [NeurIPS 2024, §5](https://proceedings.neurips.cc/paper_files/paper/2024/file/df5a8051be8bf4eaaabceb67c6d48332-Paper-Conference.pdf#page=10) fails in a six-player binary uniform harmonic game. At fixed learning rate $1/128$, Extra-Step FTRL has distance $\Theta(n^{-1/4})$ to the entire Nash set and total unilateral improvement $\Theta(n^{-3/4})$. This is consistent with their qualitative convergence theorem.

* [Target and literature check](TARGET.md) · [Complete proof](paper/main.pdf) · [Adversarial self-review](REVIEW.md)
* [Lean 4.33.1 and Mathlib](lean/HarmonicRates.lean) · [Axiom report](lean/build.log). The main theorem is `HarmonicRates.counterexample`. The six-player proof verifies the run and excludes even eventual geometric decay in squared distance. All 13 axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The build had zero errors, zero warnings and no proof placeholders.
* [Exact checks](verification/verify.py) · [Verification log](verify.log). The verifier covers the pure game, mixed interpolation, recurrence, interval bounds and rational replay.
* The sharp asymptotic constant, gap estimates and extension to arbitrarily small polynomial exponents are paper proofs. The extension covers all fixed common extrapolation parameters and two regularizer families.

AI tools assisted with the construction and proofs, drafting, formalization, verification and internal review. This was not external peer review. The result concerns the rate conjecture, not qualitative convergence. The example violates the nonsingularity hypothesis of Lazarsfeld et al. (Assumption 5), so their conditional theorem is unaffected. No claim of priority is made.
