# Locked target · Lane 60 · 15 December 2026

Davide Legacci, Panayotis Mertikopoulos, Christos Papadimitriou, Georgios Piliouras and Bary Pradelski, [*No-Regret Learning in Harmonic Games: Extrapolation in the Face of Conflicting Interests*](https://proceedings.neurips.cc/paper_files/paper/2024/hash/df5a8051be8bf4eaaabceb67c6d48332-Abstract-Conference.html), Advances in Neural Information Processing Systems **37**, NeurIPS 2024, main conference track, pp. 123637–123674, [DOI 10.52202/079017-3931](https://doi.org/10.52202/079017-3931), §5 “Concluding remarks”, [proceedings PDF p. 10](https://proceedings.neurips.cc/paper_files/paper/2024/file/df5a8051be8bf4eaaabceb67c6d48332-Paper-Conference.pdf#page=10), second paragraph. PDF SHA-256 `9a6a8d04f251e04a9325f1321827f95484a8ac73274e939c66dab4c73a35e6b4`.

The complete conjecture clause verbatim, joining the line break and stopping before the authors' motivation, is

> Inspired by Wei et al. [62], we conjecture that the convergence rate of (FTRL+) in harmonic games is linear

The object is the last iterate's convergence to Nash equilibrium in Theorem 4. Linear means geometric decay, allowing constants and an initial transient depending on the instance. The class includes Extra-Step FTRL (14b) under (13a), (15), the zero-score convention of §4.2 and the small fixed learning rates of Theorem 4. We will test distance to the entire Nash set as well as deviation gains. The time-average CCE result is separate.

## Status at selection

I checked the sprint exclusion list and other lane targets. Searches for the paper, the conjecture, sublinear rates and counterexamples in harmonic games located a closely related conditional result. [Lazarsfeld et al., arXiv:2610.18560v1](https://arxiv.org/abs/2610.18560v1), Assumption 5, Remark 3.5 and Theorem 4.1, impose a first-order nondegeneracy condition. Their [November discussion](https://acceptodds.com/papers/iclr2027-3090) distinguishes this condition from the unrestricted case. I found no resolution for general harmonic games. A literature search cannot guarantee priority.
