/- Reading edition
Proves coefficient field closure and projective normalization lemmas, then transfers a
height bound for special points from algebraic points to points of bounded degree via
specialization.
-/

import Mathlib
import P.Siegel.A.AbstractAtypicalIntersectionFramework
set_option autoImplicit false

open MvPolynomial

namespace GrowthBounds.PrimeFiltrationFamily
open Siegel2.F

lemma coeff_mul_mem2 {κ : Type} {K : Subfield ℂ} {P Q : MvPolynomial κ ℂ}
    (hP : ∀ m, P.coeff m ∈ K) (hQ : ∀ m, Q.coeff m ∈ K) (m : κ →₀ ℕ) : (P * Q).coeff m ∈ K := by
  classical
  rw [coeff_mul]
  exact sum_mem fun _ _ => mul_mem (hP _) (hQ _)

lemma coeff_prod_mem {κ ι : Type} {K : Subfield ℂ} (s : Finset ι)
    (f : ι → MvPolynomial κ ℂ) (hf : ∀ i ∈ s, ∀ m, (f i).coeff m ∈ K) (m : κ →₀ ℕ) :
    (∏ i ∈ s, f i).coeff m ∈ K := by
  classical
  exact Finset.prod_induction f (fun P => ∀ m, P.coeff m ∈ K)
    (fun _ _ ha hb => coeff_mul_mem2 ha hb)
    (fun n => by rw [coeff_one]; split_ifs; exacts [one_mem _, zero_mem _]) hf m

lemma coeff_X_mem {κ : Type} (K : Subfield ℂ) (i : κ) (m : κ →₀ ℕ) :
    (X i : MvPolynomial κ ℂ).coeff m ∈ K := by
  classical
  rw [X, coeff_monomial]
  split_ifs
  exacts [one_mem _, zero_mem _]

lemma eval_smul_homogeneous3 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (a : ℂ) (y : κ → ℂ) :
    eval (fun i => a * y i) P = a ^ k * eval y P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdk : ∑ i ∈ d.support, d i = k := by
    rw [← hP (Finsupp.mem_support_iff.mp hd)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hdk]
  ring

lemma eval_projective_eq_zero_iff {A κ : Type} {θ : A → κ → ℂ} {c₀ : κ} {τ : A}
    {P : MvPolynomial κ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (hc₀ : θ τ c₀ ≠ 0) :
    eval (embed2 θ c₀ τ) P = 0 ↔ eval (θ τ) P = 0 := by
  have h : embed2 θ c₀ τ = fun c => (θ τ c₀)⁻¹ * θ τ c := by
    funext c
    simp [embed2, div_eq_inv_mul]
  rw [h, eval_smul_homogeneous3 hP, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hc₀))]

lemma projective_ratio_eq {A κ : Type} {θ : A → κ → ℂ} {c₀ : κ} {τ : A} (hc₀ : θ τ c₀ ≠ 0)
    (a b : κ) : embed2 θ c₀ τ b / embed2 θ c₀ τ a = θ τ b / θ τ a :=
  div_div_div_cancel_right₀ hc₀ _ _

lemma of_ratio_eq {κ : Type} {E : Subfield ℂ} {d : ℕ} {x y : κ → ℂ}
    (h : ∀ a b, y b / y a = x b / x a) (hx : BoundedAlgebraicDegree E d x) : BoundedAlgebraicDegree E d y := by
  obtain ⟨L, hL, hd, hmem⟩ := hx
  exact ⟨L, hL, hd, fun a b => h a b ▸ hmem a b⟩

lemma exists_separating_polynomial {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {S : Set A} {p : A}
    (hS : Closed2 X (formsOver θ AlgNumbers) S) (hp : p ∈ X) (hpS : p ∉ S) :
    ∃ F : MvPolynomial κ ℂ, (∃ m, F.IsHomogeneous m) ∧ (∀ n, F.coeff n ∈ AlgNumbers) ∧
      (∀ τ ∈ S, eval (θ τ) F = 0) ∧ eval (θ p) F ≠ 0 := by
  obtain ⟨T, hT, rfl⟩ := hS
  have hf : ∃ f ∈ T, f p ≠ 0 := by
    by_contra h
    exact hpS ⟨hp, fun f hf => not_not.mp fun hfp => h ⟨f, hf, hfp⟩⟩
  obtain ⟨f, hfMem, hfp⟩ := hf
  obtain ⟨m, F, hmSpec3, hFc, rfl⟩ := hT hfMem
  exact ⟨F, ⟨m, hmSpec3⟩, hFc, fun τ hτ => hτ.2 _ hfMem, hfp⟩

lemma isAlgClosed_algebraicNumbers2 : IsAlgClosed AlgNumbers :=
  IsAlgClosure.isAlgClosed (R := ℚ) (K := algebraicClosure ℚ ℂ)

theorem bounded_of_degree_specialization (hK2 : OperatorAnticommutators) (hModelSpec5 : ProductExpansionNormBounds) (hP2 : BinaryPolynomial2) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 SpecialSet2 sp KernelTestBounds ζ}
    (hM : ImportedModel X θ 𝒯) (hSp : Spec X θ SpecialSet2 sp KernelTestBounds ζ) {n B d : ℕ} (hSpecialBound : ∀ p ∈ X, BoundedAlgebraicDegree ⊥ n (θ p) → ∃ N ≤ B, KernelTestBounds (sp p) N)
    {E : Subfield ℂ} (he : ∀ (x : κ → ℂ) (c₀ : κ) (G : MvPolynomial κ ℂ), x c₀ = 1 → BoundedAlgebraicDegree E d x → (∀ m, G.coeff m ∈ AlgNumbers) →
      eval x G ≠ 0 → ∃ x' ∈ zeroLocus ℂ (definingIdealOver AlgNumbers x), eval x' G ≠ 0 ∧ BoundedAlgebraicDegree ⊥ n x') {p : A} (hp : p ∈ X)
    (hSupportDeg : BoundedAlgebraicDegree E d (θ p)) : ∃ N ≤ B, KernelTestBounds (sp p) N := by
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, θ p c₀ ≠ 0 := by
    by_contra h
    exact hM.ne p hp (funext fun c => not_not.mp fun hc => h ⟨c, hc⟩)
  set 𝒮 : Set (Set A) := {S | SpecialSet2 S ∧ (∃ N ≤ B, KernelTestBounds S N) ∧ p ∉ S}
  have hfin : 𝒮.Finite := by
    refine ((Set.finite_le_nat (B)).biUnion fun N _ => hSp.fin N).subset ?_
    rintro S ⟨hS, ⟨N, hN, hMemN⟩, -⟩
    exact Set.mem_iUnion₂.mpr ⟨N, hN, hS, hMemN⟩
  have hF : ∀ S ∈ 𝒮, ∃ F : MvPolynomial κ ℂ, (∃ m, F.IsHomogeneous m) ∧
      (∀ n, F.coeff n ∈ AlgNumbers) ∧ (∀ τ ∈ S, eval (θ τ) F = 0) ∧ eval (θ p) F ≠ 0 := by
    rintro S ⟨hS, -, hpS⟩
    obtain ⟨hsub, hMemSp⟩ := hSp.sub S hS
    exact exists_separating_polynomial (((hModelSpec5 A κ X θ).1 S hsub.1).2.1 _ hMemSp) hp hpS
  choose! F hmSpec3 hFc hFAux4 hNotMem42 using hF
  obtain ⟨T, hTAdmissible, hTProperty⟩ := hM.ratIndicator p hp
  set G : MvPolynomial κ ℂ := (∏ i ∈ T, MvPolynomial.X i) * ∏ S ∈ hfin.toFinset, F S with hG
  have hGCoeffAlg : ∀ n, G.coeff n ∈ AlgNumbers :=
    coeff_mul_mem2
      (coeff_prod_mem _ _ fun i _ => coeff_X_mem _ i)
      (coeff_prod_mem _ _ fun S hS => hFc S (hfin.mem_toFinset.mp hS))
  have hEvalG : ∀ y : κ → ℂ,
      eval y G = (∏ i ∈ T, y i) * ∏ S ∈ hfin.toFinset, eval y (F S) := by
    intro y
    simp [hG, map_prod]
  set x := embed2 θ c₀ p
  have hx₀ : x c₀ = 1 := div_self hc₀
  have hDegAtX : BoundedAlgebraicDegree E d x :=
    of_ratio_eq (fun a b => projective_ratio_eq hc₀ a b) hSupportDeg
  have hGxNe : eval x G ≠ 0 := by
    rw [hEvalG]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun S hS => ?_)
    · refine Finset.prod_ne_zero_iff.mpr fun i hi => div_ne_zero ?_ hc₀
      exact Finset.prod_ne_zero_iff.mp hTProperty i hi
    · obtain ⟨m, hm⟩ := hmSpec3 S (hfin.mem_toFinset.mp hS)
      exact fun h => hNotMem42 S (hfin.mem_toFinset.mp hS) ((eval_projective_eq_zero_iff hm hc₀).1 h)
  obtain ⟨x', hPoint, hGAux2, hDegBound⟩ := he x c₀ G hx₀ hDegAtX hGCoeffAlg hGxNe
  rw [hEvalG] at hGAux2
  have := isAlgClosed_algebraicNumbers2
  have hSpTop : idealDefinedOver θ AlgNumbers X := (hSp.sub X hSp.top).2
  have hle : hSegment θ c₀ X ≤ definingIdealOver AlgNumbers x :=
    le_trans (vanishingIdeal_anti_mono (Set.image_mono fun τ hτ => ⟨hτ.1.1, hτ.2⟩))
      (le_of_eq (((hP2 A κ X θ 𝒯 hM).2 hSpTop AlgNumbers inferInstance p hp).2 c₀ hc₀).1)
  obtain ⟨p', hPMemSpec, hPAux, hPEq⟩ :=
    (((hK2 A κ X θ 𝒯 hM).2 c₀).2 _ hle).1 x' hPoint ⟨T, hTAdmissible, left_ne_zero_of_mul hGAux2⟩
  have hPMemX : p' ∈ X := hPMemSpec.1
  have hPMemSp : p' ∈ sp p := by
    obtain ⟨⟨hSpSet, hSpVanish⟩, -⟩ := hSp.least p hp
    obtain ⟨hsub, hMemSp⟩ := hSp.sub _ hSpSet
    obtain ⟨T', hT', hTSpec⟩ := ((hModelSpec5 A κ X θ).1 _ hsub.1).2.1 _ hMemSp
    rw [hTSpec] at hSpVanish ⊢
    refine ⟨hPMemX, fun f hf => ?_⟩
    obtain ⟨m, P, hPMem, hPc, rfl⟩ := hT' hf
    have hPx : eval x P = 0 := (eval_projective_eq_zero_iff hPMem hc₀).2 (hSpVanish.2 _ hf)
    exact hPMemSpec.2 P (Ideal.subset_span ⟨hPc, hPx⟩) m hPMem
  have hDegAtP : BoundedAlgebraicDegree ⊥ n (θ p') :=
    of_ratio_eq (fun a b => by rw [← hPEq, projective_ratio_eq hPAux]) hDegBound
  obtain ⟨N, hN, hNSpec⟩ := hSpecialBound p' hPMemX hDegAtP
  have hPMemSpP : p ∈ sp p' := by
    by_contra hpn
    have hmem : sp p' ∈ 𝒮 := ⟨(hSp.least p' hPMemX).1.1, ⟨N, hN, hNSpec⟩, hpn⟩
    obtain ⟨m, hm⟩ := hmSpec3 _ hmem
    have hz : eval x' (F (sp p')) = 0 := by
      rw [← hPEq]
      exact (eval_projective_eq_zero_iff hm hPAux).2 (hFAux4 _ hmem p' (hSp.least p' hPMemX).1.2)
    exact right_ne_zero_of_mul hGAux2 (Finset.prod_eq_zero (hfin.mem_toFinset.mpr hmem) hz)
  have hSpEq : sp p' = sp p :=
    le_antisymm ((hSp.least p' hPMemX).2 ⟨(hSp.least p hp).1.1, hPMemSp⟩)
      ((hSp.least p hp).2 ⟨(hSp.least p' hPMemX).1.1, hPMemSpP⟩)
  exact ⟨N, hN, hSpEq ▸ hNSpec⟩

end GrowthBounds.PrimeFiltrationFamily
