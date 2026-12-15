# Adversarial review

This is a self-review of the counterexample and the strengthening in the [paper](paper/main.pdf). It records possible failure modes and how each was tested.

## Is the question already answered?

The [NeurIPS 2024 paper](https://proceedings.neurips.cc/paper_files/paper/2024/file/df5a8051be8bf4eaaabceb67c6d48332-Paper-Conference.pdf#page=10) explicitly conjectures linear convergence after distinguishing equilibrium convergence from empirical CCE guarantees. Its Theorem 4 has no nonsingularity hypothesis. The related [Lazarsfeld et al. preprint](https://arxiv.org/pdf/2610.18560v1) does have one in Assumption 5. The November [author discussion](https://acceptodds.com/papers/iclr2027-3090) also discusses the distinction between dissipation and an error bound. A search for nonlinear harmonic games, sublinear convergence, FTRL, the authors' names and counterexamples found no proof or disproof of the unrestricted conjecture. This does not certify priority.

The effective dual restriction in Assumption 5 matters. A zero derivative in an irrelevant direction would prove little. Here antisymmetric diagonal scores span a plane of payoff directions, since the fields at repeated $(x,0)$ and repeated $(0,y)$ supply both axes. The score translating the prior to the center belongs to that plane. At the center the response is locally affine and the field has zero derivative in every direction. Thus restricting to the effective space still leaves a singular zero. The entropy version has the same issue.

## Could the game fail to be a finite harmonic game?

* **Own-strategy dependence.** A literal two-player cubic field would fail the finite-game test. The dot product for one pair is taken between the two *other* pairs. Each scalar uses only the partner and opponents, with distinct players in each monomial. Lean checks all six coordinate substitutions and integrates the pure fields against the six independent sign distributions. The separate Python verifier fixes each pure action and sums directly over the other five players.
* **Zero sum versus harmonicity.** Zero sum alone would be insufficient. The payoff at the opposite sign is exactly the negative of the current payoff, so the sum of the two deviation losses is twice the payoff. The harmonic cancellation holds pair by pair with unit action weights. The CSV verifier checks all deviations, including staying put.
* **Boundary equilibria.** A boundary player might play a best response with a nonzero field. Yet every improvement is nonnegative and the sum is the sum of absolute fields. Alternatively, deviating to mean zero secures zero payoff for both members of a pair, whose payoffs sum to zero. Best responses therefore force both payoffs and both fields to vanish.

## Is the initialization admissible?

* **Uniform strategies would be stationary.** The actual initial scores, including the previous half-step, are zero. The fixed regularizer is $h_\beta(x)=(x-\beta)^2/2$ in mean coordinates. Its minimizer has mean $\beta$. Neither equation (6) nor (7) nor (17) of the source requires a permutation-invariant penalty. This is a quadratic regularizer centered at a prior.
* **Possible factor of two.** With signs ordered as minus, plus, the score vector $(-q,q)$ pairs with the probability vector to give $qx$. An increment of $\eta(-F_i,F_i)$ adds exactly $\eta F_i$ to the scalar score. Probability-vector $\ell^1$ distance equals the absolute change in the signed mean. This gives $K_i=1$. Two triple products give $G_i\le 6$ by telescoping. With mass two and six players the allowable bound is at least $1/96$.
* **Wrong base for the update.** The leading payoff is added to the old base score. Using the leading score as the origin would change the sign and order of radial drift. The Lean predicate `ExtraStep` and the independent rational replay both use the base score twice.
* **Clipping.** Induction from squared radius $1/4$ gives a leading squared radius at most $17/64$ and a positive, nonincreasing next base squared radius. Thus clipping cannot invalidate the proposed recursion at either stage.

## Could an asymmetric equilibrium be exponentially close?

For three pairs, nonzero blocks at an equilibrium would give three mutually orthogonal nonzero planar vectors. Lean uses the vanishing Gram determinant to exclude this. Every equilibrium erases at least one block. Erasing exactly one block and keeping the other two gives a closest point. The resulting equality for squared distance is formalized by both a universal lower bound and a witness. For more than three pairs we do not require this description of all equilibria. If none of the blocks vanishes, an orthogonal pair alone costs at least one squared radius by the identity in Lemma 4.

## Does the recurrence really exclude linear convergence?

* The loss of squared radius comes from the polynomial $1-t+t^2+3t^3+t^4$ with $t=\eta^2 s^2$, where $s$ is already the squared radius. Confusing $s$ with the radius gives the wrong exponent. The verifier obtains this factor by substituting the field interpolated from the table. Bernstein coefficients certify both inequalities for the reciprocal increments on the whole interval, including the endpoint zero after clearing denominators.
* A ratio approaching one would not by itself exclude all useful convergence interpretations without control of the sequence. Here two-sided finite-time bounds hold for every step. The Lean contradiction even allows a fresh comparison equilibrium at each sufficiently late time. Geometric decay of ordinary distance implies geometric decay of squared distance. Norm equivalence, squaring and the constant conversion to probabilities preserve the conclusion.
* A geometric gap might conceivably coexist with slow motion. The exact gap is between three and $3\sqrt{2}$ times the distance cubed. The leading iterates also have the same distance asymptotic. The result concerns last iterates and leaves the source's regret and convergence theorems intact.

## Does the extension silently assume its trajectory stays local?

The initial offset is chosen in a positive sublevel below the minimum on a closed annulus. The bound on the previous leading score holds initially with zero error. The local estimates first put the proposed leading and updated scores inside twice the current radius. They give a positive lower bound on the new radius and propagate the history estimate. The energy identity then excludes the annulus. This order of argument avoids assuming locality at the next step. For entropy, the Hessian estimate uses the smooth dual function near zero. The original entropy penalty needs differentiability only at a choice, which is interior. The exponent family allows the number of players to grow. It does not address the sharp worst-case exponent at a fixed player count.

## Verification boundary

The [Lean source](lean/HarmonicRates.lean) works directly in the signed-mean model at $\eta=1/128$. The analytic conversion of the reciprocal bounds to the asymptotic equivalent, the gap estimates, and the extrapolation and entropy extension are paper arguments. The finite replay checks exact identities and the first few iterates, with the unbounded-time conclusion supplied by the proofs. No finite numerical trace is used as a convergence proof.
