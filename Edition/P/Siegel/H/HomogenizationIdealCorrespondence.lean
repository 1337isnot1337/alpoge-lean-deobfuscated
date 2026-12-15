/- Reading edition
Uses homogenization with respect to a nonvanishing coordinate to match irreducible closed
sets cut out by homogeneous forms with prime ideals of their affine chart, recovering each
set from its ideal.
-/

import Mathlib
import P.Siegel.A.AbstractAtypicalIntersectionFramework
set_option autoImplicit false

noncomputable section

namespace Siegel2.F

open MvPolynomial Finset

section AuxLemmas8

variable {κ : Type}

private theorem eval_smul_of_isHomogeneous {Q : MvPolynomial κ ℂ} {k : ℕ} (hQ : Q.IsHomogeneous k)
    (s : ℂ) (x : κ → ℂ) : eval (s • x) Q = s ^ k * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hDegreeSum : ∑ i ∈ d.support, d i = k := by
    have := hQ (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    hDegreeSum]
  ring

private def homogenize19 (c₀ : κ) (F : MvPolynomial κ ℂ) : MvPolynomial κ ℂ :=
  ∑ i ∈ range (F.totalDegree + 1), MvPolynomial.X c₀ ^ (F.totalDegree - i) * homogeneousComponent i F

private theorem homogenize_isHomogeneous5 (c₀ : κ) (F : MvPolynomial κ ℂ) :
    (homogenize19 c₀ F).IsHomogeneous F.totalDegree := by
  apply IsHomogeneous.sum
  intro i hi
  have hi' : i ≤ F.totalDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have := (isHomogeneous_X_pow (R := ℂ) c₀ (F.totalDegree - i)).mul
    (homogeneousComponent_isHomogeneous i F)
  rwa [Nat.sub_add_cancel hi'] at this

private theorem eval_smul_homogenize (c₀ : κ) (F : MvPolynomial κ ℂ) (s : ℂ) {y : κ → ℂ} (hy : y c₀ = 1) :
    eval (s • y) (homogenize19 c₀ F) = s ^ F.totalDegree * eval y F := by
  have hF : eval y F = ∑ i ∈ range (F.totalDegree + 1), eval y (homogeneousComponent i F) := by
    conv_lhs => rw [← sum_homogeneousComponent F]
    rw [map_sum]
  rw [hF]
  simp only [homogenize19, map_sum, map_mul, map_pow, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ F.totalDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [eval_smul_of_isHomogeneous (homogeneousComponent_isHomogeneous i F), Pi.smul_apply, hy,
    smul_eq_mul, mul_one, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi']

private theorem homogenize_mem_of_X_sub_one_mem {c₀ : κ} {P : Ideal (MvPolynomial κ ℂ)}
    (h1 : MvPolynomial.X c₀ - 1 ∈ P) {F : MvPolynomial κ ℂ} (hF : F ∈ P) : homogenize19 c₀ F ∈ P := by
  have hdiff : homogenize19 c₀ F - F = ∑ i ∈ range (F.totalDegree + 1),
      (MvPolynomial.X c₀ ^ (F.totalDegree - i) - 1) * homogeneousComponent i F := by
    simp only [homogenize19, sub_mul, one_mul, Finset.sum_sub_distrib, sum_homogeneousComponent]
  have : homogenize19 c₀ F - F ∈ P := by
    rw [hdiff]
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ ?_
    obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow (MvPolynomial.X c₀ : MvPolynomial κ ℂ) 1 (F.totalDegree - i)
    rw [one_pow] at hq
    rw [hq]
    exact Ideal.mul_mem_right _ _ h1
  simpa using P.add_mem this hF

end AuxLemmas8

section PrimeSplitting

variable {A κ : Type} {θ : A → κ → ℂ}

private theorem mem_coordForms_iff {f : A → ℂ} : f ∈ coordForm θ ↔ ∃ (k : ℕ) (P : MvPolynomial κ ℂ),
    P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ (Set.univ : Set ℂ)) ∧ f = fun τ => eval (θ τ) P :=
  Iff.rfl

private theorem eval_homogeneous_mem_coordForms {Q : MvPolynomial κ ℂ} {k : ℕ} (hQ : Q.IsHomogeneous k) :
    (fun τ => eval (θ τ) Q) ∈ coordForm θ :=
  mem_coordForms_iff.mpr ⟨k, Q, hQ, fun _ => Set.mem_univ _, rfl⟩

private theorem mem_zeroSet_iff {X : Set A} {P : Ideal (MvPolynomial κ ℂ)} {τ : A} :
    τ ∈ gradingPoly X θ P ↔ τ ∈ X ∧ ∀ Q ∈ P, ∀ k, Q.IsHomogeneous k → eval (θ τ) Q = 0 :=
  Iff.rfl

private theorem closed_zeroLocus (X : Set A) {f : A → ℂ} (hf : f ∈ coordForm θ) :
    Closed2 X (coordForm θ) {τ ∈ X | f τ = 0} :=
  ⟨{f}, Set.singleton_subset_iff.mpr hf, by ext τ; simp⟩

private theorem subset_of_closed4 {X W : Set A} {𝓕 : Set (A → ℂ)} (hW : Closed2 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun τ hτ => hτ.1

private theorem coords_eq_smul_chart {τ : A} {c₀ : κ} (h : θ τ c₀ ≠ 0) :
    θ τ = θ τ c₀ • embed2 θ c₀ τ := by
  funext c
  simp only [embed2, Pi.smul_apply, smul_eq_mul]
  field_simp

private theorem chart_base_coord_eq_one {τ : A} {c₀ : κ} (h : θ τ c₀ ≠ 0) : embed2 θ c₀ τ c₀ = 1 :=
  div_self h

private theorem mem_chartIdeal_iff {c₀ : κ} {W : Set A} {F : MvPolynomial κ ℂ} :
    F ∈ hSegment θ c₀ W ↔ ∀ τ ∈ W, θ τ c₀ ≠ 0 → eval (embed2 θ c₀ τ) F = 0 := by
  simp only [hSegment, mem_vanishingIdeal_iff, Set.mem_image, Set.mem_ofPred_eq, aeval_eq_eval]
  constructor
  · intro h τ hτ h0
    exact h _ ⟨τ, ⟨hτ, h0⟩, rfl⟩
  · rintro h _ ⟨τ, ⟨hτ, h0⟩, rfl⟩
    exact h τ hτ h0

private theorem homogeneous_mem_chartIdeal_iff {c₀ : κ} {W : Set A} {Q : MvPolynomial κ ℂ} {k : ℕ}
    (hQ : Q.IsHomogeneous k) : Q ∈ hSegment θ c₀ W ↔ ∀ τ ∈ W, θ τ c₀ ≠ 0 → eval (θ τ) Q = 0 := by
  rw [mem_chartIdeal_iff]
  refine forall₂_congr fun τ _ => imp_congr_right fun h0 => ?_
  rw [coords_eq_smul_chart h0, eval_smul_of_isHomogeneous hQ, mul_eq_zero,
    or_iff_right (pow_ne_zero _ h0)]

private theorem mem_chartIdeal_of_homogenize {c₀ : κ} {W : Set A} {F : MvPolynomial κ ℂ}
    (h : ∀ τ ∈ W, θ τ c₀ ≠ 0 → eval (θ τ) (homogenize19 c₀ F) = 0) : F ∈ hSegment θ c₀ W := by
  rw [mem_chartIdeal_iff]
  intro τ hτ h0
  have := h τ hτ h0
  rw [coords_eq_smul_chart h0, eval_smul_homogenize _ _ _ (chart_base_coord_eq_one h0)] at this
  exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ h0)

private theorem X_sub_one_mem_chartIdeal (c₀ : κ) (W : Set A) :
    (MvPolynomial.X c₀ - 1 : MvPolynomial κ ℂ) ∈ hSegment θ c₀ W := by
  rw [mem_chartIdeal_iff]
  intro τ _ h0
  simp [chart_base_coord_eq_one h0]

private theorem vanish_of_vanish_on_chart {X W : Set A} {c₀ : κ} (hW : Subvariety2 X (coordForm θ) W)
    (hc : ∃ τ ∈ W, θ τ c₀ ≠ 0) {f : A → ℂ} (hf : f ∈ coordForm θ)
    (h : ∀ τ ∈ W, θ τ c₀ ≠ 0 → f τ = 0) : ∀ τ ∈ W, f τ = 0 := by
  have hX := subset_of_closed4 hW.1
  have hc0 : (fun τ => θ τ c₀) ∈ coordForm θ := by
    simpa using eval_homogeneous_mem_coordForms (θ := θ) (isHomogeneous_X ℂ c₀)
  have hcov : W ⊆ {τ ∈ X | θ τ c₀ = 0} ∪ {τ ∈ X | f τ = 0} := by
    intro τ hτ
    by_cases h0 : θ τ c₀ = 0
    · exact Or.inl ⟨hX hτ, h0⟩
    · exact Or.inr ⟨hX hτ, h τ hτ h0⟩
  rcases hW.2.2 _ _ (closed_zeroLocus X hc0) (closed_zeroLocus X hf) hcov with h1 | h1
  · obtain ⟨τ, hτ, h0⟩ := hc
    exact absurd (h1 hτ).2 h0
  · exact fun τ hτ => (h1 hτ).2

end PrimeSplitting

section Closure

variable {A κ : Type} {θ : A → κ → ℂ}

private theorem irreducible_closure_of_prime_like (X Y : Set A) (hYX : Y ⊆ X) (hY : Y.Nonempty)
    (hirr : ∀ f ∈ coordForm θ, ∀ f' ∈ coordForm θ, (∀ τ ∈ Y, f τ * f' τ = 0) →
      (∀ τ ∈ Y, f τ = 0) ∨ ∀ τ ∈ Y, f' τ = 0) :
    Subvariety2 X (coordForm θ) {τ ∈ X | ∀ f ∈ coordForm θ, (∀ y ∈ Y, f y = 0) → f τ = 0} := by
  refine ⟨⟨{f | f ∈ coordForm θ ∧ ∀ y ∈ Y, f y = 0}, fun f hf => hf.1, ?_⟩, ?_, ?_⟩
  · ext τ
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hτ, h⟩
      exact ⟨hτ, fun f hf => h f hf.1 hf.2⟩
    · rintro ⟨hτ, h⟩
      exact ⟨hτ, fun f hf hInvariant6 => h f ⟨hf, hInvariant6⟩⟩
  · obtain ⟨y, hy⟩ := hY
    exact ⟨y, hYX hy, fun f _ h => h y hy⟩
  · rintro _ _ ⟨T₁, hT₁, rfl⟩ ⟨T₂, hT₂, rfl⟩ hsub
    by_contra hNonzero
    simp only [not_or, Set.not_subset] at hNonzero
    obtain ⟨⟨τ₁, hτ₁, hn₁⟩, ⟨τ₂, hτ₂, hn₂⟩⟩ := hNonzero
    simp only [Set.mem_ofPred_eq, not_and, not_forall] at hn₁ hn₂
    obtain ⟨f, hfMem, hf⟩ := hn₁ hτ₁.1
    obtain ⟨f', hfPrimeMem, hf'⟩ := hn₂ hτ₂.1
    have hInvariant6 : ¬ ∀ y ∈ Y, f y = 0 := fun h => hf (hτ₁.2 f (hT₁ hfMem) h)
    have hNotVanish : ¬ ∀ y ∈ Y, f' y = 0 := fun h => hf' (hτ₂.2 f' (hT₂ hfPrimeMem) h)
    refine (hirr f (hT₁ hfMem) f' (hT₂ hfPrimeMem) fun y hy => ?_).elim hInvariant6 hNotVanish
    have hy' : y ∈ {τ ∈ X | ∀ f ∈ coordForm θ, (∀ y ∈ Y, f y = 0) → f τ = 0} :=
      ⟨hYX hy, fun g _ hg => hg y hy⟩
    rcases hsub hy' with h | h
    · rw [h.2 f hfMem, zero_mul]
    · rw [h.2 f' hfPrimeMem, mul_zero]

private theorem closure_of_closed_eq {X W : Set A} (hW : Closed2 X (coordForm θ) W) :
    {τ ∈ X | ∀ f ∈ coordForm θ, (∀ y ∈ W, f y = 0) → f τ = 0} = W := by
  obtain ⟨T, hT, rfl⟩ := hW
  ext τ
  constructor
  · rintro ⟨hτ, h⟩
    exact ⟨hτ, fun f hf => h f (hT hf) fun y hy => hy.2 f hf⟩
  · rintro ⟨hτ, h⟩
    exact ⟨hτ, fun f _ hf => hf τ ⟨hτ, h⟩⟩

end Closure

section Model

variable {A κ : Type} {θ : A → κ → ℂ}

private theorem chartIdeal_prime_recovers {X : Set A} {𝒯 : Finset (Finset κ)} (hM : ImportedModel X θ 𝒯) (c₀ : κ)
    {W : Set A} (hW : Subvariety2 X (coordForm θ) W) (hc : ∃ τ ∈ W, θ τ c₀ ≠ 0) :
    (hSegment θ c₀ W).IsPrime ∧ gradingPoly X θ (hSegment θ c₀ W) = W ∧
      ∃ T ∈ 𝒯, ∏ i ∈ T, MvPolynomial.X i ∉ hSegment θ c₀ W := by
  have hX := subset_of_closed4 hW.1
  have hHomogMem : ∀ (Q : MvPolynomial κ ℂ) (k : ℕ), Q.IsHomogeneous k → Q ∈ hSegment θ c₀ W →
      ∀ τ ∈ W, eval (θ τ) Q = 0 := fun Q k hQ hQa =>
    vanish_of_vanish_on_chart hW hc (eval_homogeneous_mem_coordForms hQ) ((homogeneous_mem_chartIdeal_iff hQ).mp hQa)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, mem_chartIdeal_iff]
    obtain ⟨τ, hτ, h0⟩ := hc
    intro h
    simpa using h τ hτ h0
  · intro F G hFG
    have hScaledEvalMem : (fun τ => θ τ c₀ * eval (θ τ) (homogenize19 c₀ F)) ∈ coordForm θ := by
      simpa using eval_homogeneous_mem_coordForms (θ := θ) ((isHomogeneous_X ℂ c₀).mul (homogenize_isHomogeneous5 c₀ F))
    have hcov : W ⊆ {τ ∈ X | θ τ c₀ * eval (θ τ) (homogenize19 c₀ F) = 0} ∪
        {τ ∈ X | eval (θ τ) (homogenize19 c₀ G) = 0} := by
      intro τ hτ
      by_cases h0 : θ τ c₀ = 0
      · exact Or.inl ⟨hX hτ, by rw [h0, zero_mul]⟩
      · have h := (mem_chartIdeal_iff.mp hFG) τ hτ h0
        rw [map_mul] at h
        rcases mul_eq_zero.mp h with h | h
        · refine Or.inl ⟨hX hτ, ?_⟩
          rw [coords_eq_smul_chart h0, eval_smul_homogenize _ _ _ (chart_base_coord_eq_one h0), h, mul_zero, mul_zero]
        · refine Or.inr ⟨hX hτ, ?_⟩
          rw [coords_eq_smul_chart h0, eval_smul_homogenize _ _ _ (chart_base_coord_eq_one h0), h, mul_zero]
    rcases hW.2.2 _ _ (closed_zeroLocus X hScaledEvalMem) (closed_zeroLocus X (eval_homogeneous_mem_coordForms (homogenize_isHomogeneous5 c₀ G)))
      hcov with h1 | h1
    · exact Or.inl (mem_chartIdeal_of_homogenize fun τ hτ h0 => (mul_eq_zero.mp (h1 hτ).2).resolve_left h0)
    · exact Or.inr (mem_chartIdeal_of_homogenize fun τ hτ _ => (h1 hτ).2)
  · obtain ⟨T, hT, hFunEq⟩ := hW.1
    ext τ
    rw [mem_zeroSet_iff]
    constructor
    · rintro ⟨hMemLocus, hτ⟩
      rw [hFunEq]
      refine ⟨hMemLocus, fun f hf => ?_⟩
      obtain ⟨k, Q, hQ, -, rfl⟩ := mem_coordForms_iff.mp (hT hf)
      refine hτ Q ((homogeneous_mem_chartIdeal_iff hQ).mpr fun τ' hτ' _ => ?_) k hQ
      rw [hFunEq] at hτ'
      exact hτ'.2 _ hf
    · intro hτ
      exact ⟨hX hτ, fun Q hQa k hQ => hHomogMem Q k hQ hQa τ hτ⟩
  · obtain ⟨τ, hτ, h0⟩ := hc
    obtain ⟨T, hT, hχ⟩ := hM.ratIndicator τ (hX hτ)
    refine ⟨T, hT, fun h => hχ ?_⟩
    have := (mem_chartIdeal_iff.mp h) τ hτ h0
    simp only [map_prod, eval_X, embed2, Finset.prod_div_distrib, div_eq_zero_iff] at this
    rcases this with h | h
    · exact h
    · exact absurd h (by simp [h0])

private theorem zeroSet_of_prime_chartIdeal [Fintype κ] {X : Set A} {𝒯 : Finset (Finset κ)} (hM : ImportedModel X θ 𝒯) (c₀ : κ)
    (P : Ideal (MvPolynomial κ ℂ)) (hP : hSegment θ c₀ X ≤ P) :
    (∀ x ∈ zeroLocus ℂ P, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
      ∃ τ ∈ gradingPoly X θ P, θ τ c₀ ≠ 0 ∧ embed2 θ c₀ τ = x) ∧
    (P.IsPrime → (∃ T ∈ 𝒯, ∏ i ∈ T, MvPolynomial.X i ∉ P) →
      Subvariety2 X (coordForm θ) (gradingPoly X θ P) ∧ hSegment θ c₀ (gradingPoly X θ P) = P) := by
  have h1 : MvPolynomial.X c₀ - 1 ∈ P := hP (X_sub_one_mem_chartIdeal c₀ X)
  have hLocusProp : ∀ x ∈ zeroLocus ℂ P, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
      ∃ τ ∈ gradingPoly X θ P, θ τ c₀ ≠ 0 ∧ embed2 θ c₀ τ = x := by
    intro x hx hT
    have hEvalZero2 : ∀ F ∈ P, eval x F = 0 := fun F hF => by
      simpa [aeval_eq_eval] using hx F hF
    have hxc : x c₀ = 1 := by
      have := hEvalZero2 _ h1
      simp only [map_sub, eval_X, map_one] at this
      exact sub_eq_zero.mp this
    have hx0 : x ≠ 0 := fun h => by simp [h] at hxc
    obtain ⟨τ, hτ, s, hs, hxs⟩ := hM.image x hx0 hT fun k Q hQ hQMem =>
      hEvalZero2 Q (hP ((homogeneous_mem_chartIdeal_iff hQ).mpr fun τ hτ _ => hQMem τ hτ))
    have hInvMul : s * θ τ c₀ = 1 := by
      rw [hxs] at hxc
      simpa using hxc
    have h0 : θ τ c₀ ≠ 0 := right_ne_zero_of_mul_eq_one hInvMul
    refine ⟨τ, mem_zeroSet_iff.mpr ⟨hτ, fun Q hQ k hk => ?_⟩, h0, ?_⟩
    · have := hEvalZero2 Q hQ
      rw [hxs, eval_smul_of_isHomogeneous hk] at this
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hs)
    · funext c
      simp only [embed2, hxs, Pi.smul_apply, smul_eq_mul]
      rw [div_eq_iff h0]
      linear_combination (-θ τ c) * hInvMul
  refine ⟨hLocusProp, fun point ⟨T, hT, hχ⟩ => ?_⟩
  have hEvalVanish : ∀ τ ∈ gradingPoly X θ P, θ τ c₀ ≠ 0 → ∀ F ∈ P, eval (embed2 θ c₀ τ) F = 0 := by
    intro τ hτ h0 F hF
    have := (mem_zeroSet_iff.mp hτ).2 _ (homogenize_mem_of_X_sub_one_mem h1 hF) _ (homogenize_isHomogeneous5 c₀ F)
    rw [coords_eq_smul_chart h0, eval_smul_homogenize _ _ _ (chart_base_coord_eq_one h0)] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ h0)
  have hNullstellensatz : vanishingIdeal ℂ (zeroLocus ℂ P) = P := by
    have := point
    exact IsPrime.vanishingIdeal_zeroLocus P
  have hIdealEq : hSegment θ c₀ (gradingPoly X θ P) = P := by
    refine le_antisymm (fun F hF => ?_) fun F hF => mem_chartIdeal_iff.mpr fun τ hτ h0 => hEvalVanish τ hτ h0 F hF
    have hmem : F * ∏ i ∈ T, MvPolynomial.X i ∈ vanishingIdeal ℂ (zeroLocus ℂ P) := by
      rw [mem_vanishingIdeal_iff]
      intro x hx
      rw [aeval_eq_eval, map_mul]
      by_cases hx0 : ∏ i ∈ T, x i = 0
      · simp [map_prod, hx0]
      · obtain ⟨τ, hτ, h0, rfl⟩ := hLocusProp x hx ⟨T, hT, hx0⟩
        rw [mem_chartIdeal_iff.mp hF τ hτ h0, zero_mul]
    rw [hNullstellensatz] at hmem
    exact (point.mem_or_mem hmem).resolve_right hχ
  refine ⟨?_, hIdealEq⟩
  have hclosed : Closed2 X (coordForm θ) (gradingPoly X θ P) := by
    refine ⟨{f | ∃ Q ∈ P, ∃ k, Q.IsHomogeneous k ∧ f = fun τ => eval (θ τ) Q}, ?_, ?_⟩
    · rintro f ⟨Q, -, k, hk, rfl⟩
      exact eval_homogeneous_mem_coordForms hk
    · ext τ
      rw [mem_zeroSet_iff]
      constructor
      · rintro ⟨hτ, h⟩
        refine ⟨hτ, ?_⟩
        rintro f ⟨Q, hQ, k, hk, rfl⟩
        exact h Q hQ k hk
      · rintro ⟨hτ, h⟩
        exact ⟨hτ, fun Q hQ k hk => h _ ⟨Q, hQ, k, hk, rfl⟩⟩
  have hNonzero : (gradingPoly X θ P).Nonempty := by
    have : ∏ i ∈ T, MvPolynomial.X i ∉ vanishingIdeal ℂ (zeroLocus ℂ P) := by rwa [hNullstellensatz]
    simp only [mem_vanishingIdeal_iff, not_forall] at this
    obtain ⟨x, hx, hEval⟩ := this
    rw [aeval_eq_eval] at hEval
    simp only [map_prod, eval_X] at hEval
    obtain ⟨τ, hτ, -⟩ := hLocusProp x hx ⟨T, hT, hEval⟩
    exact ⟨τ, hτ⟩
  rw [← closure_of_closed_eq hclosed]
  refine irreducible_closure_of_prime_like X _ (subset_of_closed4 hclosed) hNonzero ?_
  intro f hf f' hf' hff'
  obtain ⟨k, F, hF, -, rfl⟩ := mem_coordForms_iff.mp hf
  obtain ⟨k', G, hG, -, rfl⟩ := mem_coordForms_iff.mp hf'
  have hFG : F * G ∈ P := by
    rw [← hIdealEq, homogeneous_mem_chartIdeal_iff (hF.mul hG)]
    intro τ hτ _
    simpa using hff' τ hτ
  rcases point.mem_or_mem hFG with h | h
  · exact Or.inl fun τ hτ => (mem_zeroSet_iff.mp hτ).2 F h k hF
  · exact Or.inr fun τ hτ => (mem_zeroSet_iff.mp hτ).2 G h k' hG

end Model

end Siegel2.F

theorem Siegel2.F.irreducible_prime_ideal_correspondence : Siegel2.F.OperatorAnticommutators := by
  intro A κ _ X θ 𝒯 hM
  exact ⟨fun Y hYX hY hirr => Siegel2.F.irreducible_closure_of_prime_like X Y hYX hY hirr, fun c₀ =>
    ⟨fun W hW hc => Siegel2.F.chartIdeal_prime_recovers hM c₀ hW hc, fun P hP => Siegel2.F.zeroSet_of_prime_chartIdeal hM c₀ P hP⟩⟩
