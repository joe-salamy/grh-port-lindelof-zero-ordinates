module

public import Mathlib

@[expose] public section

/-! Statement of record (Palomar's Challenge): Corollary 1 and the headline bounds of
Ramūnas Garunkštis, Athanasios Sourmelidis and Jörn Steuding, *The Lindelöf Hypothesis for Zeta
Zero Ordinates* (`arXiv:2505.14228`), WITHOUT their Riemann Hypothesis hypothesis.

Under the Riemann Hypothesis, the paper proves bounds for the exponential sums over ordinates
`γ` of nontrivial zeros of the Riemann zeta function, together with the identity identifying the
shifted sum with the ordinate sum. Here the sums are stated in Mathlib terms: `ζ` is `riemannZeta`,
the nontrivial zeros are its zeros in the open critical strip `0 < Re ρ < 1`, counted with
analytic multiplicity `analyticOrderNatAt riemannZeta ρ`. The hypothesis is discharged
unconditionally in `ClaimProof.lean`. -/

open Complex
open Classical
open scoped BigOperators

/-- Dyadic sum over ordinates of nontrivial zeros of `riemannZeta`, counted with multiplicity:
`∑_{x ≤ γ < y} γ ^ (-i τ)`. -/
noncomputable def zetaZeroOrdDyadicSum (x y τ : ℝ) : ℂ :=
  ∑ᶠ ρ : ℂ,
    if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ x ≤ ρ.im ∧ ρ.im < y then
      (analyticOrderNatAt riemannZeta ρ : ℂ) * (ρ.im : ℂ) ^ (-(τ : ℂ) * I)
    else 0

/-- Shifted sum over nontrivial zeros of `riemannZeta`, counted with multiplicity:
`∑_{x ≤ γ < y} (i (1/2 - ρ)) ^ (-i τ)`. -/
noncomputable def shiftedZetaZeroSum (x y τ : ℝ) : ℂ :=
  ∑ᶠ ρ : ℂ,
    if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ x ≤ ρ.im ∧ ρ.im < y then
      (analyticOrderNatAt riemannZeta ρ : ℂ) * (I * ((1 / 2 : ℂ) - ρ)) ^ (-(τ : ℂ) * I)
    else 0

/-- Under the Riemann Hypothesis, the shifted zero sum agrees with the ordinate sum. -/
theorem shiftedZetaZeroSum_eq_zetaZeroOrdDyadicSum (x y τ : ℝ) :
    shiftedZetaZeroSum x y τ = zetaZeroOrdDyadicSum x y τ := by
  sorry

/-- Corollary 1, Part 1, with the `x ≥ 1` restriction of the paper's proof made explicit. -/
theorem exists_norm_zetaZeroOrdDyadicSum_le_small_tau_unrestricted
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x τ : ℝ,
      1 ≤ |τ| → |τ| ≤ c * x * Real.log 2 →
        ‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤
          C * (x * Real.log x / |τ| + (Real.log x) ^ 2) := by
  sorry

/-- Corollary 1, Part 1 (`2 ≤ x`, `1 ≤ |τ| ≤ c x log 2`). -/
theorem exists_norm_zetaZeroOrdDyadicSum_le_small_tau
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x τ : ℝ,
      2 ≤ x → 1 ≤ |τ| → |τ| ≤ c * x * Real.log 2 →
        ‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤
          C * (x * Real.log x / |τ| + (Real.log x) ^ 2) := by
  sorry

/-- Corollary 1, Part 2 (`c x log 2 ≤ |τ| ≤ δ x log x`, uniform `(ε, δ)` form). -/
theorem exists_norm_zetaZeroOrdDyadicSum_le_large_tau
    {c : ℝ} (hc0 : 0 < c) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ x τ : ℝ,
      2 ≤ x → c * x * Real.log 2 ≤ |τ| → |τ| ≤ δ * x * Real.log x →
        ‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤ C * x ^ (1 / 2 + ε) := by
  sorry

/-- Corollary 1, Part 2 (threshold `X₀ ≤ x` form). -/
theorem exists_threshold_norm_zetaZeroOrdDyadicSum_le_large_tau
    {c : ℝ} (hc0 : 0 < c) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ X₀ : ℝ, 0 < δ ∧ 2 ≤ X₀ ∧ ∀ x τ : ℝ,
      X₀ ≤ x → c * x * Real.log 2 ≤ |τ| → |τ| ≤ δ * x * Real.log x →
        ‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤ x ^ (1 / 2 + ε) := by
  sorry

/-- Corollary 1, Part 2, filter / `IsLittleO` formulation. -/
theorem norm_zetaZeroOrdDyadicSum_le_rpow_eventually_isLittleO
    {c : ℝ} (hc0 : 0 < c) {τ : ℝ → ℝ}
    (hτ_lo : ∀ᶠ x in Filter.atTop, c * x * Real.log 2 ≤ |τ x|)
    (hτ_hi : τ =o[Filter.atTop] fun x ↦ x * Real.log x) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x in Filter.atTop,
      ‖zetaZeroOrdDyadicSum x (2 * x) (τ x)‖ ≤ x ^ (1 / 2 + ε) := by
  sorry

/-- Corollary 1, Part 2, explicit `x ^ (1/2 + o(1))` exponent formulation. -/
theorem exists_littleO_exponent_zetaZeroOrdDyadicSum
    {c : ℝ} (hc0 : 0 < c) {τ : ℝ → ℝ}
    (hτ_lo : ∀ᶠ x in Filter.atTop, c * x * Real.log 2 ≤ |τ x|)
    (hτ_hi : τ =o[Filter.atTop] fun x ↦ x * Real.log x) :
    ∃ η : ℝ → ℝ, Filter.Tendsto η Filter.atTop (nhds 0) ∧
      ∀ᶠ x in Filter.atTop, ‖zetaZeroOrdDyadicSum x (2 * x) (τ x)‖ ≤ x ^ (1 / 2 + η x) := by
  sorry

/-- Corollary 1, all parts combined. -/
theorem corollary1
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ x τ : ℝ,
      2 ≤ x → 1 ≤ |τ| → |τ| ≤ c * x * Real.log 2 →
        ‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤
          C₁ * (x * Real.log x / |τ| + (Real.log x) ^ 2)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ C₂ : ℝ, 0 < δ ∧ 0 < C₂ ∧ ∀ x τ : ℝ,
      2 ≤ x → c * x * Real.log 2 ≤ |τ| → |τ| ≤ δ * x * Real.log x →
        ‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤ C₂ * x ^ (1 / 2 + ε)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ X₀ : ℝ, 0 < δ ∧ 2 ≤ X₀ ∧ ∀ x τ : ℝ,
      X₀ ≤ x → c * x * Real.log 2 ≤ |τ| → |τ| ≤ δ * x * Real.log x →
        ‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤ x ^ (1 / 2 + ε)) := by
  sorry

/-- Corollary 1, compatibility on the overlapping boundary `|τ| = c x log 2`. -/
theorem corollary1_overlap_compatible_unconditional
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧
      (∀ x τ : ℝ, X₀ ≤ x → |τ| = c * x * Real.log 2 →
        2 ≤ x ∧ 1 ≤ |τ| ∧ |τ| ≤ c * x * Real.log 2 ∧ |τ| ≤ δ * x * Real.log x ∧
        x * Real.log x / |τ| + (Real.log x) ^ 2 ≤
          (1 / (c * (Real.log 2) ^ 2) + 1) * (Real.log x) ^ 2) ∧
      (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ x τ : ℝ, X₀ ≤ x → |τ| = c * x * Real.log 2 →
        ‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤ C₁ * (Real.log x) ^ 2) := by
  sorry
