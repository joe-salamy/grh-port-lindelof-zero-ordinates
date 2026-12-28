# The Lindelöf Hypothesis for Zeta Zero Ordinates, unconditional (arXiv:2505.14228)

This unit ports the formalization of Ramūnas Garunkštis, Athanasios Sourmelidis and Jörn Steuding,
*The Lindelöf Hypothesis for Zeta Zero Ordinates* (`arXiv:2505.14228v1`,
DOI `10.1007/s11139-025-01208-1`), namely **Corollary 1, all parts**, together with the package's
headline corollary statements in `Unconditional.lean`.

## Statement in words

Write `gamma` for the positive ordinates of the nontrivial zeros `rho = beta + i gamma` of the
Riemann zeta function, counted with multiplicity, and consider the exponential sum
`S(x, tau) = sum_{0 < gamma < x} gamma ^ (-i tau)`.
Let `D(x, tau) = S(2x, tau) - S(x, tau) = sum_{x <= gamma < 2x} gamma ^ (-i tau)` be the dyadic
finite difference.

**Corollary 1, all parts.** Let `0 < c < 1`. On the Riemann Hypothesis:
1. (Small shift) There is `C_1 > 0` such that for `x >= 2`, `1 <= |tau| <= c x log 2`,
   `|D(x,tau)| <= C_1 * (x log x / |tau| + (log x)^2)`.
2. (Large shift) For every `eps > 0` there are `delta > 0` and `C_2 > 0` such that for `x >= 2`,
   `c x log 2 <= |tau| <= delta x log x`,
   `|D(x,tau)| <= C_2 * x^(1/2 + eps)`.
3. (Threshold large shift) For every `eps > 0` there are `delta > 0` and `X_0 >= 2` such that for
   `x >= X_0` and `c x log 2 <= |tau| <= delta x log x`,
   `|D(x,tau)| <= x^(1/2 + eps)`.

`Claim.lean` also states the package's eight companion formulations: the unconditional identity
identifying the shifted sum `sum (i(1/2 - rho))^(-i tau)` with the positive-ordinate sum, the
unrestricted-`x` small-shift form, the little-`o` and explicit `x^(1/2 + o(1))` forms of Part 2,
and the boundary-overlap compatibility at `|tau| = c x log 2`.

## How the hypothesis is discharged

The source formalization keeps the Riemann Hypothesis as an explicit parameter
`(hRH : RiemannHypothesis)` in its `*_of_rh` theorems. `ClaimProof.lean` applies them to the
unconditional Lean theorem
`OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis : RiemannHypothesis` from the
proved OAI development (`OAI.NumberTheory.ExtendedRiemannHypothesis.Main`, imported in
`ClaimProof.lean` only). The resulting theorems depend only on `propext`, `Quot.sound` and
`Classical.choice`.

The statement in `Claim.lean` uses Mathlib-only definitions: zeros of `riemannZeta` in the open
critical strip `0 < Re rho < 1`, weighted by their analytic multiplicity
`analyticOrderNatAt riemannZeta rho`. `ClaimProof.Bridge` proves these agree with the source's
multiplicity-expanded index type `Complex.ZetaZeroIdx` (via multiplicity equalities for the entire
completion `xi` and `riemannZeta`), and `ClaimProof.lean` rewrites the bounds through that bridge.

## Source credit and licences

The proof is ported from `google-deepmind/formal-papers-2025`, commit
`fde6d4f5b0e0d4fd44b90146a5cc341c0dfcb504`, package `arxiv/2505.14228` (Apache-2.0; see
`ClaimProof/LICENSE-formal-papers-2025` and `ClaimProof/NOTICE-formal-papers-2025`). Its import
closure uses `google-deepmind/formal-papers` at commit
`73c76b4ba5589d4214cc55baeacc7d3984d29c86` (PaperLib, Apache-2.0; see
`ClaimProof/LICENSE-formal-papers`) and `TauCetiProject/TauCeti` at commit
`d91980bdc255e6e50506be147ad9bcb88eb9fcc0` (Apache-2.0; see `ClaimProof/LICENSE-TauCeti`).
The formalization of the paper was produced by Google DeepMind's Lean formalization effort.

## Note on the paper's statements

The source package's README documents three discrepancies in the published preprint
(`arXiv:2505.14228v1`) and formalizes sharp repairs with counterexamples:
- Theorem 1 needs adjusted boundary terms at `tau = 0` and `x = 1`;
- Theorem 2, Part 2 has the opposite sign for the prime-power main term;
- Section 6's contour shift uses `T = tau^2` where `T = 2|tau|` is required.

The ported Corollary 1 (our target) is stated and proved in the package's repaired signs and
formulations; in particular the small-shift bound at `tau = 0` is excluded by the paper itself
(`1 <= |tau|`), and the sign correction in Theorem 2 does not affect Corollary 1, which only uses
triangle-inequality bounds. No weakening of Corollary 1 or of the companion formulations was made.

## Provenance

The conditional argument is ported from https://github.com/google-deepmind/formal-papers-2025 at commit fde6d4f5b0e0d4fd44b90146a5cc341c0dfcb504. Took 11 modules of the package arxiv/2505.14228 (Apache-2.0), with the modules they import from google-deepmind/formal-papers at 73c76b4ba5589d4214cc55baeacc7d3984d29c86 (PaperLib, Apache-2.0) and TauCetiProject/TauCeti at d91980bdc255e6e50506be147ad9bcb88eb9fcc0 (Apache-2.0). Changes to the 435 vendored files: imports and module headers rewritten, set_option lines added, '@[expose] public section' added to nine TauCeti files, and one private PaperLib theorem made public. The source's Unconditional.lean was not taken: ClaimProof.lean instead applies the source's conditional theorems to the RH proof in OAI.NumberTheory.ExtendedRiemannHypothesis.Main. Bridge.lean is new and shows that the Mathlib-only sums in Claim.lean equal the source's sums over a multiplicity-indexed set of zeros. Its licence and notices are in `ClaimProof/`.
