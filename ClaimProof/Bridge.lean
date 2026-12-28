module

public import ClaimProof.PaperLib.NumberTheory.ColossallyAbundant.ZetaZeroOrdinates
public import ClaimProof.PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserZetaLog
public import ClaimProof.PaperLib.NumberTheory.ExplicitPrimeAbundancy.CriticalZeroProportion
public import ClaimProof.Papers.arxiv_2505_14228.ConditionalBounds

import Mathlib

set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false

/-!
# Bridge between the Mathlib-only statement and the ported source definitions

The statement in `Claim.lean` expresses the zeta-zero sums as `finsum`s over zeros of
`riemannZeta` in the critical strip, weighted by `analyticOrderNatAt riemannZeta`. The ported
paper formalization expresses them as finite sums over the multiplicity-expanded index type
`Complex.ZetaZeroIdx`. This module proves the two definitions agree.
-/

public section

open Complex

namespace ClaimProofBridge

/-- The multiplicity `Complex.zetaZeroMult` of a nontrivial zero of `riemannZeta` equals its
analytic vanishing order for the entire completion `ξ`. -/
theorem zetaZeroMult_eq_analyticOrderNatAt (ρ : Complex.ZetaZeroSupport) :
    Complex.zetaZeroMult ρ =
      analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion (ρ : ℂ) := by
  have hana_all : AnalyticOnNhd ℂ TauCeti.LFunctions.zetaEntireCompletion Set.univ :=
    fun z _ ↦ TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt z
  have hana : AnalyticAt ℂ TauCeti.LFunctions.zetaEntireCompletion (ρ : ℂ) :=
    hana_all (ρ : ℂ) (Set.mem_univ _)
  have hord_ne : analyticOrderAt TauCeti.LFunctions.zetaEntireCompletion (ρ : ℂ) ≠ ⊤ := by
    intro htop
    have h0 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hana_all
      isPreconnected_univ (Set.mem_univ (ρ : ℂ)) (analyticOrderAt_eq_top.mp htop)
      (Set.mem_univ (0 : ℂ))
    simp at h0
  have hdiv : MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ (ρ : ℂ) =
      (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion (ρ : ℂ) : ℤ) := by
    rw [hana_all.meromorphicOn.divisor_apply (Set.mem_univ _), hana.meromorphicOrderAt_eq,
      ← Nat.cast_analyticOrderNatAt hord_ne]
    simp
  rw [Complex.zetaZeroMult_def, hdiv, Int.toNat_natCast]

/-- The multiplicity of a nontrivial zero of `riemannZeta` in the critical strip equals
`analyticOrderNatAt riemannZeta`. -/
theorem zetaZeroMult_eq_analyticOrderNatAt_riemannZeta (ρ : Complex.ZetaZeroSupport) :
    Complex.zetaZeroMult ρ = analyticOrderNatAt riemannZeta (ρ : ℂ) := by
  rw [zetaZeroMult_eq_analyticOrderNatAt]
  let j : Fin (Complex.zetaZeroMult ρ) := ⟨0, Complex.zetaZeroMult_pos ρ⟩
  have hstrip := Complex.zetaZeroVal_mem_criticalStrip (⟨ρ, j⟩ : Complex.ZetaZeroIdx)
  have him : (ρ : ℂ).im ≠ 0 := by
    simpa [Complex.zetaZeroVal_def] using hstrip.2.2
  exact PaperLib.NumberTheory.RiemannZeta.analyticOrderNatAt_zetaEntireCompletion_eq_riemannZeta him

/-- Core bridge: the finite sum over the multiplicity-expanded zero index `ZetaZeroIdx` equals
the `finsum` over zeros of `riemannZeta` in the critical strip weighted by analytic multiplicity. -/
theorem sum_zetaZeroIdx_eq_finsum (x y : ℝ) (f : ℂ → ℂ) :
    (∑ i ∈ (Papers.arxiv_2505_14228.finite_zetaZeroIdx_im_mem_Ico x y).toFinset,
        f (Complex.zetaZeroVal i)) =
      ∑ᶠ ρ : ℂ,
        if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ x ≤ ρ.im ∧ ρ.im < y then
          (analyticOrderNatAt riemannZeta ρ : ℂ) * f ρ
        else 0 := by
  classical
  let F : Finset Complex.ZetaZeroIdx :=
    (Papers.arxiv_2505_14228.finite_zetaZeroIdx_im_mem_Ico x y).toFinset
  let S : Finset Complex.ZetaZeroSupport := F.image (fun i : Complex.ZetaZeroIdx => i.1)
  have hFmem : ∀ i : Complex.ZetaZeroIdx,
      i ∈ F ↔ (Complex.zetaZeroVal i).im ∈ Set.Ico x y := by
    intro i
    simp only [F, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hS : F = S.sigma (fun _ : Complex.ZetaZeroSupport => Finset.univ) := by
    ext i
    constructor
    · intro hi
      rw [Finset.mem_sigma]
      exact ⟨Finset.mem_image.mpr ⟨i, hi, rfl⟩, Finset.mem_univ _⟩
    · intro hi
      rw [Finset.mem_sigma] at hi
      obtain ⟨hiS, _⟩ := hi
      obtain ⟨j, hjF, hji⟩ := Finset.mem_image.mp hiS
      rw [hFmem] at hjF ⊢
      rw [Complex.zetaZeroVal_def] at hjF ⊢
      simpa [hji] using hjF
  have hinner : ∀ a : Complex.ZetaZeroSupport,
      (∑ s ∈ (Finset.univ : Finset (Fin (Complex.zetaZeroMult a))),
          f (Complex.zetaZeroVal ⟨a, s⟩))
        = (Complex.zetaZeroMult a : ℂ) * f (a : ℂ) := by
    intro a
    have hterm : ∀ s ∈ (Finset.univ : Finset (Fin (Complex.zetaZeroMult a))),
        f (Complex.zetaZeroVal ⟨a, s⟩) = f (a : ℂ) := by
      intro s _
      rw [Complex.zetaZeroVal_def]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp [nsmul_eq_mul]
  have hLHS : (∑ i ∈ F, f (Complex.zetaZeroVal i)) =
      ∑ a ∈ S, (Complex.zetaZeroMult a : ℂ) * f (a : ℂ) := by
    rw [hS, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact hinner a
  -- properties of support zeros
  have hSprop : ∀ a ∈ S,
      riemannZeta (a : ℂ) = 0 ∧ 0 < (a : ℂ).re ∧ (a : ℂ).re < 1 ∧
        x ≤ (a : ℂ).im ∧ (a : ℂ).im < y := by
    intro a ha
    obtain ⟨i, hiF, hia⟩ := Finset.mem_image.mp ha
    have him := (hFmem i).mp hiF
    have hstrip := Complex.zetaZeroVal_mem_criticalStrip i
    have hρa : (a : ℂ) = Complex.zetaZeroVal i := by
      rw [Complex.zetaZeroVal_def, ← hia]
    have hξ0 : TauCeti.LFunctions.zetaEntireCompletion (a : ℂ) = 0 := by
      rw [hρa]
      exact Complex.zetaEntireCompletion_zetaZeroVal i
    have hre0 : 0 < (a : ℂ).re := by simpa [Complex.zetaZeroVal_def, ← hia] using hstrip.1
    have hre1 : (a : ℂ).re < 1 := by simpa [Complex.zetaZeroVal_def, ← hia] using hstrip.2.1
    have hζ0 : riemannZeta (a : ℂ) = 0 := by
      have hρ1 : (a : ℂ) ≠ 1 := by
        intro h
        rw [h, Complex.one_re] at hre1
        exact lt_irrefl _ hre1
      exact (Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hre0 hρ1).mp hξ0
    have him' : x ≤ (a : ℂ).im ∧ (a : ℂ).im < y := by
      rw [hρa]
      simpa using him
    exact ⟨hζ0, hre0, hre1, him'.1, him'.2⟩
  -- support of the finsum is contained in the image of S
  have hsupp : Function.support (fun ρ : ℂ =>
      if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ x ≤ ρ.im ∧ ρ.im < y then
        (analyticOrderNatAt riemannZeta ρ : ℂ) * f ρ
      else 0) ⊆ ↑(S.image (fun a : Complex.ZetaZeroSupport => (a : ℂ))) := by
    intro ρ hρ
    simp only [Function.mem_support] at hρ
    by_cases hP : riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ x ≤ ρ.im ∧ ρ.im < y
    · rw [if_pos hP] at hρ
      have hξ0 : TauCeti.LFunctions.zetaEntireCompletion ρ = 0 := by
        have hnot : ∀ n : ℕ, ρ ≠ -(2 * (n : ℂ)) := by
          intro n h
          have := congrArg Complex.re h
          simp at this
          linarith [hP.2.1]
        have hρ1 : ρ ≠ 1 := by
          intro h
          rw [h, Complex.one_re] at hP
          exact lt_irrefl _ hP.2.2.1
        rw [Complex.zetaEntireCompletion_eq_mul_riemannZeta hnot hρ1, hP.1]
        ring
      have hdiv : MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ ≠ 0 :=
        (Complex.divisor_zetaEntireCompletion_ne_zero_iff ρ).mpr hξ0
      let a : Complex.ZetaZeroSupport := ⟨ρ, hdiv⟩
      have hjpos : Complex.zetaZeroMult a > 0 := Complex.zetaZeroMult_pos a
      let j : Fin (Complex.zetaZeroMult a) := ⟨0, hjpos⟩
      let i : Complex.ZetaZeroIdx := ⟨a, j⟩
      have hiF : i ∈ F := by
        rw [hFmem, Complex.zetaZeroVal_def]
        simpa [i, a, j] using (show x ≤ ρ.im ∧ ρ.im < y from ⟨hP.2.2.2.1, hP.2.2.2.2⟩)
      have haS : a ∈ S := Finset.mem_image.mpr ⟨i, hiF, rfl⟩
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a, haS, ?_⟩)
      rfl
    · rw [if_neg hP] at hρ
      exact absurd rfl hρ
  have hRHS := finsum_eq_sum_of_support_subset _ hsupp
  rw [hLHS, hRHS]
  -- rewrite the image sum to a sum over S
  rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [if_pos (hSprop a ha)]
  congr 1
  have hmul := zetaZeroMult_eq_analyticOrderNatAt_riemannZeta a
  rw [← hmul]

end ClaimProofBridge
