module

public import Mathlib
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Main
public import ClaimProof.Bridge

@[expose] public section

/-! Proofs: the same declarations as `Claim.lean` (same names, same types), proved.

The bounds are ported from the formalization of Garunkštis--Sourmelidis--Steuding,
`arXiv:2505.14228` (`google-deepmind/formal-papers-2025`, commit
`fde6d4f5b0e0d4fd44b90146a5cc341c0dfcb504`), together with the PaperLib and TauCeti modules it
uses. Their conditional statements `*_of_rh` take `RiemannHypothesis` as a parameter; here the
hypothesis is discharged by `OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis`.
`ClaimProof.Bridge` identifies the Mathlib-only definitions of `Claim.lean` with the ported
source definitions. -/

open Complex Filter Asymptotics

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

namespace Papers.arxiv_2505_14228
end Papers.arxiv_2505_14228

/-- The Mathlib-only dyadic zero sum agrees with the ported source definition. -/
theorem zetaZeroOrdDyadicSum_eq_source (x y τ : ℝ) :
    zetaZeroOrdDyadicSum x y τ =
      Papers.arxiv_2505_14228.zetaZeroOrdDyadicSum x y τ := by
  rw [Papers.arxiv_2505_14228.zetaZeroOrdDyadicSum_def]
  exact (ClaimProofBridge.sum_zetaZeroIdx_eq_finsum x y
    (fun z : ℂ => (z.im : ℂ) ^ (-(τ : ℂ) * I))).symm

/-- The Mathlib-only shifted zero sum agrees with the ported source definition. -/
theorem shiftedZetaZeroSum_eq_source (x y τ : ℝ) :
    shiftedZetaZeroSum x y τ =
      Papers.arxiv_2505_14228.shiftedZetaZeroSum x y τ := by
  rw [Papers.arxiv_2505_14228.shiftedZetaZeroSum_def]
  exact (ClaimProofBridge.sum_zetaZeroIdx_eq_finsum x y
    (fun z : ℂ => (I * ((1 / 2 : ℂ) - z)) ^ (-(τ : ℂ) * I))).symm

private abbrev hRH : RiemannHypothesis :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

theorem shiftedZetaZeroSum_eq_zetaZeroOrdDyadicSum (x y τ : ℝ) :
    shiftedZetaZeroSum x y τ = zetaZeroOrdDyadicSum x y τ := by
  rw [shiftedZetaZeroSum_eq_source, zetaZeroOrdDyadicSum_eq_source]
  exact Papers.arxiv_2505_14228.shiftedZetaZeroSum_eq_zetaZeroOrdDyadicSum_of_rh hRH x y τ

theorem exists_norm_zetaZeroOrdDyadicSum_le_small_tau_unrestricted
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x τ : ℝ,
      1 ≤ |τ| → |τ| ≤ c * x * Real.log 2 →
        ‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤
          C * (x * Real.log x / |τ| + (Real.log x) ^ 2) := by
  obtain ⟨C, hC, hbd⟩ :=
    Papers.arxiv_2505_14228.exists_norm_zetaZeroOrdDyadicSum_le_of_rh_small_tau_unrestricted
      hRH hc0 hc1
  refine ⟨C, hC, fun x τ h1 h2 => ?_⟩
  rw [zetaZeroOrdDyadicSum_eq_source]
  exact hbd x τ h1 h2

theorem exists_norm_zetaZeroOrdDyadicSum_le_small_tau
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x τ : ℝ,
      2 ≤ x → 1 ≤ |τ| → |τ| ≤ c * x * Real.log 2 →
        ‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤
          C * (x * Real.log x / |τ| + (Real.log x) ^ 2) := by
  obtain ⟨C, hC, hbd⟩ :=
    Papers.arxiv_2505_14228.exists_norm_zetaZeroOrdDyadicSum_le_of_rh_small_tau hRH hc0 hc1
  refine ⟨C, hC, fun x τ hx h1 h2 => ?_⟩
  rw [zetaZeroOrdDyadicSum_eq_source]
  exact hbd x τ hx h1 h2

theorem exists_norm_zetaZeroOrdDyadicSum_le_large_tau
    {c : ℝ} (hc0 : 0 < c) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ x τ : ℝ,
      2 ≤ x → c * x * Real.log 2 ≤ |τ| → |τ| ≤ δ * x * Real.log x →
        ‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤ C * x ^ (1 / 2 + ε) := by
  obtain ⟨δ, C, hδ, hC, hbd⟩ :=
    Papers.arxiv_2505_14228.exists_norm_zetaZeroOrdDyadicSum_le_of_rh_large_tau
      hRH hc0 ε hε
  refine ⟨δ, C, hδ, hC, fun x τ hx h1 h2 => ?_⟩
  rw [zetaZeroOrdDyadicSum_eq_source]
  exact hbd x τ hx h1 h2

theorem exists_threshold_norm_zetaZeroOrdDyadicSum_le_large_tau
    {c : ℝ} (hc0 : 0 < c) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ X₀ : ℝ, 0 < δ ∧ 2 ≤ X₀ ∧ ∀ x τ : ℝ,
      X₀ ≤ x → c * x * Real.log 2 ≤ |τ| → |τ| ≤ δ * x * Real.log x →
        ‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤ x ^ (1 / 2 + ε) := by
  obtain ⟨δ, X₀, hδ, hX₀, hbd⟩ :=
    Papers.arxiv_2505_14228.exists_threshold_norm_zetaZeroOrdDyadicSum_le_of_rh_large_tau
      hRH hc0 ε hε
  refine ⟨δ, X₀, hδ, hX₀, fun x τ hx h1 h2 => ?_⟩
  rw [zetaZeroOrdDyadicSum_eq_source]
  exact hbd x τ hx h1 h2

theorem norm_zetaZeroOrdDyadicSum_le_rpow_eventually_isLittleO
    {c : ℝ} (hc0 : 0 < c) {τ : ℝ → ℝ}
    (hτ_lo : ∀ᶠ x in Filter.atTop, c * x * Real.log 2 ≤ |τ x|)
    (hτ_hi : τ =o[Filter.atTop] fun x ↦ x * Real.log x) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x in Filter.atTop,
      ‖zetaZeroOrdDyadicSum x (2 * x) (τ x)‖ ≤ x ^ (1 / 2 + ε) := by
  intro ε hε
  filter_upwards [Papers.arxiv_2505_14228.norm_zetaZeroOrdDyadicSum_le_rpow_eventually_of_rh_isLittleO
      hRH hc0 hτ_lo hτ_hi ε hε] with x hx
  rw [zetaZeroOrdDyadicSum_eq_source]
  exact hx

theorem exists_littleO_exponent_zetaZeroOrdDyadicSum
    {c : ℝ} (hc0 : 0 < c) {τ : ℝ → ℝ}
    (hτ_lo : ∀ᶠ x in Filter.atTop, c * x * Real.log 2 ≤ |τ x|)
    (hτ_hi : τ =o[Filter.atTop] fun x ↦ x * Real.log x) :
    ∃ η : ℝ → ℝ, Filter.Tendsto η Filter.atTop (nhds 0) ∧
      ∀ᶠ x in Filter.atTop, ‖zetaZeroOrdDyadicSum x (2 * x) (τ x)‖ ≤ x ^ (1 / 2 + η x) := by
  obtain ⟨η, hη, hbd⟩ :=
    Papers.arxiv_2505_14228.exists_littleO_exponent_zetaZeroOrdDyadicSum_of_rh
      hRH hc0 hτ_lo hτ_hi
  refine ⟨η, hη, ?_⟩
  filter_upwards [hbd] with x hx
  rw [zetaZeroOrdDyadicSum_eq_source]
  exact hx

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
  obtain ⟨h1, h2, h3⟩ :=
    Papers.arxiv_2505_14228.corollary1_conditional hRH hc0 hc1
  simp_rw [zetaZeroOrdDyadicSum_eq_source] at h1 h2 h3 ⊢
  exact ⟨h1, h2, h3⟩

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
  have h := Papers.arxiv_2505_14228.corollary1_overlap_compatible hRH hc0 hc1 hδ
  simp_rw [zetaZeroOrdDyadicSum_eq_source] at h ⊢
  exact h
