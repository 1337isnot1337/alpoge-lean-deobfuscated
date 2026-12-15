/- Reading edition
Characterizes residual independence through polynomial coefficients, constructs compatible
valuation extensions and relates valuation centers under automorphisms and changes of
valuation.
-/

import P.AdditionalResults.V.VanishingIdealsAndFieldConjugacy
import P.AdditionalResults.V.ValuationExtensionsAndInertiaActions

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext.TranscDegree
open MvPolynomial IntermediateField pairs
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] {O V : ValuationSubring Ω} {E : IntermediateField k Ω} {m : ℕ}

abbrev prob (E : IntermediateField k Ω) (O : ValuationSubring Ω) (w : ι → Ω) : Subalgebra k Ω :=
  Algebra.adjoin k (((E : Set Ω) ∩ O) ∪ Set.range w)

theorem valuation_lt_one_iff_zero_or_inv_not_mem2 {a : Ω} : V.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ V :=
  V.mem_nonunits_iff.symm.trans V.mem_nonunits_iff_or
theorem valuation_eq_one_of_mem_of_not_lt_one {a : Ω} (h : a ∈ V) (h' : ¬ V.valuation a < 1) : V.valuation a = 1 :=
  le_antisymm ((V.valuation_le_one_iff a).2 h) (not_lt.1 h')
theorem valuation_mul_lt_one_of_lt_one_of_mem2 {a b : Ω} (h : V.valuation a < 1) (h' : b ∈ V) : V.valuation (a * b) < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff b).2 h')).trans_lt h
theorem aeval_mem_valuation_subring27 {t : ι → Ω} (hO : Over k O) (ht : ∀ i, t i ∈ O) (P : MvPolynomial ι k) : aeval t P ∈ O :=
  mem_of_is_integral_adjoin_range hO ht (is_integral_adjoin_aeval t P)
theorem valuation_eq_one_of_not_mem_center {x : ι → Ω} {D : Ideal (MvPolynomial ι k)} (h : IsValuationCenter O x D) {g} (hg : g ∉ D) :
    O.valuation (aeval x g) = 1 := valuation_eq_one_of_mem_of_not_lt_one (aeval_mem_valuation_subring27 h.1 h.2.1 g) fun e => hg ((h.2.2 g).2 e)
theorem eval_lt_one_of_coeff_lt_one {x : ι → Ω} (hx : ∀ i, x i ∈ O) {P : MvPolynomial ι Ω} (h : ∀ α, O.valuation (P.coeff α) < 1) :
    O.valuation (eval x P) < 1 := by
  rw [eval_eq]
  exact O.valuation.map_sum_lt one_ne_zero fun α _ => valuation_mul_lt_one_of_lt_one_of_mem2 (h α) (prod_mem fun i _ => pow_mem (hx i) _)
theorem residually_independent_iff_eval {w : ι → Ω} : ResiduallyIndependent V E w ↔ ∀ Q : MvPolynomial ι Ω, HasCoeffsIn Q E → HasCoeffsIn Q V →
    V.valuation (eval w Q) < 1 → ∀ α, V.valuation (Q.coeff α) < 1 := by
  constructor
  · intro h Q h1 h2 h3 α
    obtain ⟨Q, rfl⟩ := coeffs_mem_iff_exists_map.1 h1
    rw [coeff_map]
    exact h Q (fun α => by have := h2 α; rwa [coeff_map] at this) (by rwa [eval_map_algebra_map_eq_aeval3] at h3) α
  · intro h Q h1 h2 α
    have := h _ (coeffs_mem_iff_exists_map.2 ⟨Q, rfl⟩) (fun α => by rw [coeff_map]; exact h1 α) (by rwa [eval_map_algebra_map_eq_aeval3]) α
    rwa [coeff_map] at this
theorem residue_eq_zero_iff_valuation_lt_one11 (a : V) : IsLocalRing.residue V a = 0 ↔ V.valuation a < 1 :=
  (IsLocalRing.residue_eq_zero_iff a).trans (V.valuation_lt_one_iff a)
def comapInclusion (E : IntermediateField k Ω) (O : ValuationSubring Ω) : O.comap (algebraMap E Ω) →+* Ω :=
  (algebraMap E Ω).comp (O.comap (algebraMap E Ω)).subtype
theorem mem_adjoin_iff_exists_eval2Hom (hO : Over k O) {w : ι → Ω} {a : Ω} : a ∈ prob E O w ↔ ∃ P, eval₂Hom (comapInclusion E O) w P = a := by
  constructor
  · intro h
    induction h using Algebra.adjoin_induction with
    | mem a h =>
      rcases h with h | ⟨i, rfl⟩
      · exact ⟨C ⟨⟨a, h.1⟩, h.2⟩, eval₂Hom_C _ _ _⟩
      · exact ⟨X i, eval₂Hom_X' _ _ _⟩
    | algebraMap c => exact ⟨C ⟨algebraMap k E c, hO c⟩, eval₂Hom_C _ _ _⟩
    | add a b _ _ h1 h2 => obtain ⟨P, rfl⟩ := h1; obtain ⟨Q, rfl⟩ := h2; exact ⟨P + Q, map_add _ _ _⟩
    | mul a b _ _ h1 h2 => obtain ⟨P, rfl⟩ := h1; obtain ⟨Q, rfl⟩ := h2; exact ⟨P * Q, map_mul _ _ _⟩
  · rintro ⟨P, rfl⟩
    induction P using MvPolynomial.induction_on with
    | C a => rw [eval₂Hom_C]; exact Algebra.subset_adjoin (Or.inl ⟨a.1.2, a.2⟩)
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p n hp => rw [map_mul, eval₂Hom_X']; exact mul_mem hp (Algebra.subset_adjoin (Or.inr ⟨n, rfl⟩))
theorem aeval_map_subtype_eq_eval2Hom (w : ι → Ω) (P) :
    aeval w (MvPolynomial.map (O.comap (algebraMap E Ω)).subtype P) = eval₂Hom (comapInclusion E O) w P := by
  rw [aeval_def, eval₂_map]; rfl
theorem mem_iff_exists_aeval_integral_coeffs (hO : Over k O) {w : ι → Ω} {a : Ω} :
    a ∈ prob E O w ↔ ∃ P : MvPolynomial ι E, (∀ α, (P.coeff α : Ω) ∈ O) ∧ a = aeval w P := by
  rw [mem_adjoin_iff_exists_eval2Hom hO]
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨_, fun α => by rw [coeff_map]; exact (P.coeff α).2, (aeval_map_subtype_eq_eval2Hom w P).symm⟩
  · rintro ⟨P, h, rfl⟩
    obtain ⟨P, rfl⟩ := exists_map_eq_of_coeff_mem_range7 (O.comap (algebraMap E Ω)).subtype P fun α => ⟨⟨_, h α⟩, rfl⟩
    exact ⟨P, (aeval_map_subtype_eq_eval2Hom w P).symm⟩
attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem is_integrally_closed_mv_polynomial {K : Type} [Field K] (A : ValuationSubring K) : IsIntegrallyClosed (MvPolynomial ι A) := by
  have hi : Function.Injective (algebraMap (MvPolynomial ι A) (MvPolynomial ι K)) :=
    map_injective _ (IsFractionRing.injective A K)
  haveI := (faithfulSMul_iff_algebraMap_injective _ _).2 hi
  haveI : IsIntegrallyClosedIn (MvPolynomial ι A) (MvPolynomial ι K) := isIntegrallyClosedIn_iff.2 ⟨hi, fun {p} hp =>
    exists_map_eq_of_coeff_mem_range7 _ p fun α => IsIntegrallyClosed.isIntegral_iff.1 (MvPolynomial.isIntegral_iff_isIntegral_coeff.1 hp α)⟩
  exact .of_isIntegrallyClosed_of_isIntegrallyClosedIn _ (MvPolynomial ι K)
theorem is_integrally_closed_adjoin_indep (hO : Over k O) {w : Fin m → Ω} (hw : AlgebraicIndependent E w) : IsIntegrallyClosed (prob E O w) := by
  haveI := is_integrally_closed_mv_polynomial (ι := Fin m) (O.comap (algebraMap E Ω))
  refine IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective ((eval₂Hom (comapInclusion E O) w).codRestrict (prob E O w)
    fun P => (mem_adjoin_iff_exists_eval2Hom hO).2 ⟨P, rfl⟩) ⟨fun P Q h => ?_, fun a => ?_⟩)
  · refine map_injective (O.comap (algebraMap E Ω)).subtype Subtype.val_injective (hw ?_)
    rw [aeval_map_subtype_eq_eval2Hom, aeval_map_subtype_eq_eval2Hom]; exact congrArg Subtype.val h
  · obtain ⟨P, hP⟩ := (mem_adjoin_iff_exists_eval2Hom hO).1 a.2
    exact ⟨P, Subtype.ext hP⟩
theorem exists_residually_independent_extension (O : ValuationSubring Ω) {w : Fin m → Ω} (hw : AlgebraicIndependent E w) :
    ∃ V : ValuationSubring Ω, (∀ a ∈ E, a ∈ V ↔ a ∈ O) ∧ (∀ a, w a ∈ V) ∧ ResiduallyIndependent V E w := by
  obtain ⟨V, h1, h2⟩ := exists_valuation_extension_sup_coeff (O.comap (algebraMap E Ω)) w hw
  refine ⟨V, fun a ha => SetLike.ext_iff.1 h1 ⟨a, ha⟩, fun a => (V.valuation_le_one_iff _).1 ?_, fun P _ h α => ?_⟩
  · have := h2 (X a)
    rw [aeval_X, support_X, Finset.sup_singleton] at this
    simp [this]
  · by_cases hα : α ∈ P.support
    · rw [h2] at h
      exact (Finset.le_sup (f := fun α => V.valuation (algebraMap E Ω (P.coeff α))) hα).trans_lt h
    · rw [notMem_support_iff.1 hα]; simp
theorem valuation_lt_one_iff_of_agree_on_field (h : ∀ a ∈ E, a ∈ V ↔ a ∈ O) {a : Ω} (ha : a ∈ E) : V.valuation a < 1 ↔ O.valuation a < 1 := by
  rw [valuation_lt_one_iff_zero_or_inv_not_mem2, valuation_lt_one_iff_zero_or_inv_not_mem2, h _ (inv_mem ha)]
theorem exists_valuation_below_of_integral [IsAlgClosed Ω] (hO : Over k O) {x : ι → Ω} (hx : ∀ i, x i ∈ O) (ha : Algebra.IsAlgebraic (coordinateField2 k x) Ω)
    (w : Fin m → MvPolynomial ι k) (hw : AlgebraicIndependent E fun a => aeval x (w a))
    (hi : ∀ j, IsIntegral (prob E O fun a => aeval x (w a)) (x j)) : ∃ V, HasResiduallyIndependentLift E O V x m ∧ ImportedBelow k x V O := by
  obtain ⟨V, h1, h2, h3⟩ := exists_residually_independent_extension O hw
  have hV : Over k V := fun a => (h1 _ (E.algebraMap_mem a)).2 (hO a)
  have hw' : ∀ a, aeval x (w a) ∈ O := fun a => aeval_mem_valuation_subring27 hO hx _
  have hn := is_integrally_closed_adjoin_indep hO hw
  have hm := fun a => mem_iff_exists_aeval_integral_coeffs (E := E) hO (w := fun a => aeval x (w a)) (a := a)
  have hE : ∀ a ∈ E, a ∈ O → a ∈ prob E O fun a => aeval x (w a) := fun a b c => Algebra.subset_adjoin (Or.inl ⟨b, c⟩)
  have hR : ∀ a, aeval x (w a) ∈ prob E O fun a => aeval x (w a) := fun a => Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)
  have hs : ∀ W : ValuationSubring Ω, (∀ a ∈ E, a ∈ O → a ∈ W) → (∀ a, aeval x (w a) ∈ W) →
      ∀ a ∈ prob E O fun a => aeval x (w a), a ∈ W := fun W b1 b2 a ha => by
    obtain ⟨P, hP, rfl⟩ := (hm a).1 ha
    rw [aeval_def, eval₂_eq]
    exact sum_mem fun α _ => mul_mem (b1 _ (P.coeff α).2 (hP α)) (prod_mem fun i _ => pow_mem (b2 i) _)
  have hsV := hs V (fun a b c => (h1 a b).2 c) h2
  have hsO := hs O (fun _ _ c => c) hw'
  generalize (prob E O fun a => aeval x (w a)) = R at *
  have e : hFlatRep k (fun r : R => (r : Ω)) = R := by
    rw [hFlatRep, show Set.range (fun x : R => (x : Ω)) = R from Subtype.range_coe]; exact Algebra.adjoin_eq R
  have e' : ∀ a : Ω, IsIntegral (hFlatRep k fun r : R => (r : Ω)) a ↔ IsIntegral R a := fun a => by rw [e]
  have hi' := fun j => (e' _).2 (hi j)
  have ha' := algebraic_over_coordinate_algebra (is_algebraic_adjoin_of_integral hi' ha)
  rw [e] at ha'
  obtain ⟨τ, t1, t2⟩ := hRelation3 R hn ha' hsV hsO fun a h hWitness => by
    obtain ⟨P, hP, rfl⟩ := (hm a).1 h
    rw [← eval_map_algebra_map_eq_aeval3]
    refine eval_lt_one_of_coeff_lt_one hw' fun α => ?_
    rw [coeff_map]
    exact (valuation_lt_one_iff_of_agree_on_field h1 (P.coeff α).2).1 (h3 P (fun α => (h1 _ (P.coeff α).2).2 (hP α)) hWitness α)
  have hTauSymmR : ∀ a ∈ R, τ.symm a = a := fun a h => τ.symm_apply_eq.2 (t1 a h).symm
  have hTauSymmE : ∀ a ∈ E, τ.symm a = a := fun a h => (O.mem_or_inv_mem a).elim (fun c => hTauSymmR a (hE a h c)) fun c =>
    inv_injective (by rw [← map_inv₀]; exact hTauSymmR _ (hE _ (inv_mem h) c))
  have hFixAux := fun a h => is_integral_of_aut_fixing_generators (k := k) (y := fun r : R => (r : Ω)) (τ := τ.symm) (fun r => hTauSymmR _ r.2) (b := a) h
  have hComapIff : ∀ a ∈ E, a ∈ V.comap (τ.symm : Ω →+* Ω) ↔ a ∈ V := fun a h => by
    show τ.symm a ∈ V ↔ _
    rw [hTauSymmE a h]
  refine ⟨V.comap (τ.symm : Ω →+* Ω), ⟨fun a h => (hComapIff a h).trans (h1 a h),
    fun j => mem_of_is_integral_adjoin_range hV (fun r => hsV _ r.2) (hFixAux _ (hi' j)), w, fun P b1 b2 α => ?_⟩, fun a h hWitness => ?_⟩
  · have first_index_card_le_two_pow_T := fun α => (hComapIff _ (P.coeff α).2).1 (b1 α)
    refine (valuation_lt_one_iff_of_agree_on_field hComapIff (P.coeff α).2).2 (h3 P first_index_card_le_two_pow_T ?_ α)
    rw [← hTauSymmR _ ((hm _).2 ⟨P, fun α => (h1 _ (P.coeff α).2).1 (first_index_card_le_two_pow_T α), rfl⟩)]
    exact (comap_valuation_lt_one_iff11 _ _ _).1 b2
  · have := t2 _ ((e' _).1 (hFixAux _ (is_integral_adjoin_trans hi' h))) ((comap_valuation_lt_one_iff11 _ _ _).1 hWitness)
    simpa using this
theorem den {x : ι → Ω} (s : Finset Ω) (hs : ∀ a ∈ s, IsAlgebraic (coordinateField2 k x) a) : ∃ g : MvPolynomial ι k, aeval x g ≠ 0 ∧
    ∀ (O : ValuationSubring Ω) (D), IsValuationCenter O x D → g ∉ D → ∀ a ∈ s, a ∈ O ∧ (a ≠ 0 → O.valuation a = 1) := by
  classical
  have H : ∀ a : Ω, IsAlgebraic (coordinateField2 k x) a → ∃ g : MvPolynomial ι k, aeval x g ≠ 0 ∧
      ∀ (O : ValuationSubring Ω) (D), IsValuationCenter O x D → g ∉ D → a ∈ O := fun a ha => by
    obtain ⟨b, h1, h2⟩ := (isAlgebraic_adjoin_iff.1 ha).exists_integral_multiple
    obtain ⟨g, hg⟩ := mem_adjoin_range_iff_exists_aeval.1 b.2
    refine ⟨g, fun e => h1 (Subtype.ext (hg.symm.trans e)), fun O D c1 c2 => ?_⟩
    have : O.valuation ((b : Ω) * a) ≤ 1 := (O.valuation_le_one_iff _).2 (mem_of_is_integral_adjoin_range c1.1 c1.2.1 h2)
    rwa [map_mul, ← hg, valuation_eq_one_of_not_mem_center c1 c2, one_mul, O.valuation_le_one_iff] at this
  choose! g h1 h2 using H
  refine ⟨∏ a ∈ s, g a * g a⁻¹, ?_, fun O D c1 c2 a ha => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun a ha => by
      rw [map_mul]; exact mul_ne_zero (h1 a (hs a ha)) (h1 _ (hs a ha).inv)
  · have finiteness_branch_of_auxiliary_results : g a * g a⁻¹ ∉ D := fun h => c2 (D.mem_of_dvd (Finset.dvd_prod_of_mem (fun a => g a * g a⁻¹) ha) h)
    have hH2Apply := h2 a (hs a ha) O D c1 fun h => finiteness_branch_of_auxiliary_results (D.mul_mem_right _ h)
    exact ⟨hH2Apply, fun h0 => valuation_eq_one_of_mem_of_not_lt_one hH2Apply fun h => (valuation_lt_one_iff_zero_or_inv_not_mem2.1 h).elim h0 fun h =>
      h (h2 _ (hs a ha).inv O D c1 fun h => finiteness_branch_of_auxiliary_results (D.mul_mem_left _ h))⟩
theorem exists_indep_polys_integral_off_locus [Infinite k] [Fintype ι] {x : ι → Ω} (ha : Algebra.IsAlgebraic (coordinateField2 k x) Ω)
    (hm : translateWitt E (Set.range x) = m) : ∃ (g : MvPolynomial ι k) (w : Fin m → MvPolynomial ι k), aeval x g ≠ 0 ∧
      (AlgebraicIndependent E fun a => aeval x (w a)) ∧ ∀ (O : ValuationSubring Ω) (D), IsValuationCenter O x D → g ∉ D →
        ∀ j, IsIntegral (prob E O fun a => aeval x (w a)) (x j) := by
  obtain ⟨c, -, hc⟩ := exists_linear_normalization (k := k) (K := E) x m hm 1 one_ne_zero
  have e : (fun a => ∑ i, c (a, i) • x i) = fun a => aeval x (∑ i, c (a, i) • X i : MvPolynomial ι k) := by
    funext a; simp
  rw [e] at hc
  have hw := algebraic_independent_of_card_le_trdeg (hm.ge.trans (trdeg_le_of_algebraic_extension (by rintro _ ⟨i, rfl⟩; exact algebraic_of_integral_over_coords (hc i))))
  choose p p1 p2 using hc
  choose q hq using fun j n => mem_adjoin_range_iff_exists_aeval.1 ((p j).coeff n).2
  have hf : (⋃ j, ⋃ n ∈ ((p j).support : Set ℕ), (fun α => ((q j n).coeff α : Ω)) '' (q j n).support).Finite :=
    Set.finite_iUnion fun j => (Finset.finite_toSet _).biUnion fun n _ => (Finset.finite_toSet _).image _
  obtain ⟨g, h1, h2⟩ := den (x := x) hf.toFinset fun a _ => ha.1 a
  refine ⟨g, _, h1, hw, fun O D c1 c2 j => ?_⟩
  obtain ⟨r, r1, -, r2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (f := algebraMap (prob E O fun a => aeval x (∑ i, c (a, i) • X i : MvPolynomial ι k)) Ω)
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => by
      rw [Polynomial.coeff_map]
      by_cases hn : n ∈ (p j).support
      · refine ⟨⟨_, (mem_iff_exists_aeval_integral_coeffs c1.1).2 ⟨q j n, fun α => ?_, rfl⟩⟩, hq j n⟩
        by_cases hα : α ∈ (q j n).support
        · exact (h2 O D c1 c2 _ (hf.mem_toFinset.2 (Set.mem_iUnion.2 ⟨j, Set.mem_biUnion hn ⟨α, hα, rfl⟩⟩))).1
        · rw [notMem_support_iff.1 hα]; exact zero_mem _
      · rw [Polynomial.notMem_support_iff.1 hn, map_zero]; exact ⟨0, map_zero _⟩) ((p1 j).map (algebraMap _ Ω))
  exact ⟨r, r2, by rw [Polynomial.eval₂_eq_eval_map, r1, ← Polynomial.eval₂_eq_eval_map, p2]⟩
theorem algebraic_independent_of_residual {w : ι → Ω} (hw : ResiduallyIndependent V E w) : AlgebraicIndependent E w := by
  refine algebraicIndependent_iff.2 fun P hP => ?_
  by_contra h0
  obtain ⟨β, h1, h2⟩ := P.support.exists_max_image (fun α => V.valuation (P.coeff α : Ω)) (support_nonempty.2 h0)
  have h3 := mem_support_iff.1 h1
  have h4 : 0 < V.valuation (P.coeff β : Ω) := zero_lt_iff.2 (by simpa using h3)
  have := hw (C (P.coeff β)⁻¹ * P) (fun α => (V.valuation_le_one_iff _).1 (by
    rw [coeff_C_mul]
    push_cast
    rw [map_mul, map_inv₀, inv_mul_le_one₀ h4]
    by_cases hα : α ∈ P.support
    · exact h2 α hα
    · rw [notMem_support_iff.1 hα]; simp)) (by rw [map_mul, hP]; simp) β
  rw [coeff_C_mul, inv_mul_cancel₀ h3] at this
  simp at this
theorem algebraic_over_residual_basis {x : ι → Ω} {u : Fin m → ι} (hw : ResiduallyIndependent V E (x ∘ u)) (hm : translateWitt E (Set.range x) = m)
    (ha : Algebra.IsAlgebraic (coordinateField2 k x) Ω) : Algebra.IsAlgebraic (E ⊔ coordinateField2 k (x ∘ u) : IntermediateField k Ω) Ω := by
  refine ⟨fun a => is_algebraic_trans_of_forall_mem (is_algebraic_of_mem_adjoin_set ?_) (ha.1 a)⟩
  intro b hb
  refine is_algebraic_of_field_subset (fun c hc => ?_) (algebraic_of_full_indep_family (algebraic_independent_of_residual hw) hm (fun i => ⟨u i, rfl⟩) hb)
  rw [← restrictScalars_adjoin_eq_sup]; exact hc
theorem compatible_lift_of_field_subset [Fintype ι] (h : ∀ a ∈ E, a ∈ O) {x : ι → Ω} (hm : translateWitt E (Set.range x) = m) {g : MvPolynomial ι k}
    (hg : aeval x g ≠ 0) : LocalRealization E O x m g := by
  have ht : ∀ a : Ω, (⊤ : ValuationSubring Ω).valuation a < 1 ↔ a = 0 := fun a => by
    rw [valuation_lt_one_iff_zero_or_inv_not_mem2]; exact or_iff_left (not_not.2 (ValuationSubring.mem_top _))
  obtain ⟨u, hu⟩ := exists_algebraic_independent_subfamily2 hm.ge
  refine ⟨⊤, ⟨fun a ha => iff_of_true (ValuationSubring.mem_top _) (h a ha), fun _ => ValuationSubring.mem_top _,
    fun a => X (u a), fun P _ hP α => ?_⟩, valuation_eq_one_of_mem_of_not_lt_one (ValuationSubring.mem_top _) fun e => hg ((ht _).1 e)⟩
  simp only [aeval_X] at hP
  rw [hu.eq_zero_of_aeval_eq_zero P ((ht _).1 hP)]
  simp
theorem center_comap_aut_iff (τ : Ω ≃ₐ[k] Ω) (x : ι → Ω) (D : Ideal (MvPolynomial ι k)) :
    IsValuationCenter (O.comap (τ : Ω →+* Ω)) x D ↔ IsValuationCenter O (τ ∘ x) D := by
  refine and_congr (forall_congr' fun c => ?_) (and_congr Iff.rfl (forall_congr' fun P => ?_))
  · show τ _ ∈ O ↔ _
    rw [τ.commutes]
  · rw [comap_valuation_lt_one_iff11, ← pairs.alg_equiv_aeval]; rfl
theorem has_compatible_galois_lift_comp {τ : Ω ≃ₐ[k] Ω} (hτ : IsStableUnder τ E) {x : ι → Ω} {g : MvPolynomial ι k}
    (h : LocalRealization E (O.comap (τ : Ω →+* Ω)) x m g) : LocalRealization E O (τ ∘ x) m g := by
  obtain ⟨V, ⟨h1, h2, w, h3⟩, h4⟩ := h
  have hE : ∀ a ∈ E, τ.symm a ∈ E := fun a ha => (hτ _).1 (by simpa using ha)
  have e : ∀ P : MvPolynomial ι k, τ.symm (aeval (τ ∘ x) P) = aeval x P := fun P => by
    rw [← pairs.alg_equiv_aeval, τ.symm_apply_apply]
  refine ⟨V.comap (τ.symm : Ω →+* Ω), ⟨fun a ha => (h1 _ (hE a ha)).trans ?_, fun j => ?_, w,
    residually_independent_iff_eval.2 fun Q b1 b2 first_index_card_le_two_pow_T α => ?_⟩, valuation_eq_one_of_mem_of_not_lt_one ?_ fun h => ?_⟩
  · show τ (τ.symm a) ∈ O ↔ _
    rw [τ.apply_symm_apply]
  · show τ.symm (τ (x j)) ∈ V
    rw [τ.symm_apply_apply]; exact h2 j
  · have := residually_independent_iff_eval.1 h3 (MvPolynomial.map (τ.symm : Ω →+* Ω) Q) (fun α => by rw [coeff_map]; exact hE _ (b1 α))
      (fun α => by rw [coeff_map]; exact b2 α) (by
        rw [show (fun a => aeval x (w a)) = τ.symm ∘ fun a => aeval (τ ∘ x) (w a) from funext fun a => (e _).symm,
          eval_map_aut_comp]
        exact (comap_valuation_lt_one_iff11 _ _ _).1 first_index_card_le_two_pow_T) α
    rw [coeff_map] at this
    exact (comap_valuation_lt_one_iff11 _ _ _).2 this
  · show τ.symm _ ∈ V
    rw [e]; exact (V.valuation_le_one_iff _).1 h4.le
  · have : V.valuation (τ.symm _) < 1 := (comap_valuation_lt_one_iff11 _ _ _).1 h
    rw [e] at this
    exact this.ne h4
theorem exists_common_center_valuation_control [PerfectField k] {x : ι → Ω} (s : Set Ω) (hs : s.Finite) (h : ∀ a ∈ s, IsPurelyInseparableOver (coordinateField2 k x) a) :
    ∃ g : MvPolynomial ι k, aeval x g ≠ 0 ∧ ∀ (O O' : ValuationSubring Ω) (D), IsValuationCenter O x D → IsValuationCenter O' x D → g ∉ D →
      ∀ a ∈ Algebra.adjoin k s, a ∈ O ∧ (O.valuation a < 1 ↔ O'.valuation a < 1) := by
  classical
  haveI : ExpChar Ω (ringExpChar k) := expChar_of_injective_algebraMap (algebraMap k Ω).injective _
  have H : ∀ a ∈ s, ∃ (γ : MvPolynomial ι k) (r : ℕ) (β : MvPolynomial ι k), aeval x γ ≠ 0 ∧
      a ^ ringExpChar k ^ r * aeval x γ = aeval x β := fun a ha => by
    obtain ⟨r, hr⟩ := h a ha
    obtain ⟨β, γ, e⟩ := (mem_adjoin_range_iff _ _ _).1 hr
    by_cases h0 : aeval x γ = 0
    · exact ⟨1, r, 0, by simp, by rw [e, h0]; simp⟩
    · exact ⟨γ, r, β, h0, by rw [e, div_mul_cancel₀ _ h0]⟩
  choose! γ hγ using H
  refine ⟨∏ a ∈ hs.toFinset, γ a, ?_, fun O O' D c1 c2 finiteness_branch_of_auxiliary_results a ha => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun a ha => by obtain ⟨_, _, h, -⟩ := hγ a (hs.mem_toFinset.1 ha); exact h
  have hD := (is_prime_and_ker_le_of_centered c1).1
  let T : Ω → ℕ → Prop := fun a r => ∃ γ ∉ D, ∃ β : MvPolynomial ι k, a ^ ringExpChar k ^ r * aeval x γ = aeval x β
  have up : ∀ a r t, T a r → T a (r + t) := by
    rintro a r t ⟨γ, h1, β, h2⟩
    exact ⟨γ ^ ringExpChar k ^ t, fun h => h1 (hD.mem_of_pow_mem _ h), β ^ ringExpChar k ^ t, by
      rw [pow_add, pow_mul, map_pow, map_pow, ← mul_pow, h2]⟩
  have hT : ∃ r, T a r := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨r, β, -, e⟩ := hγ a ha
      exact ⟨r, γ a, fun h => finiteness_branch_of_auxiliary_results (D.mem_of_dvd (Finset.dvd_prod_of_mem γ (hs.mem_toFinset.2 ha)) h), β, e⟩
    | algebraMap c => exact ⟨0, 1, (Ideal.ne_top_iff_one _).1 hD.ne_top, C c, by simp⟩
    | add a b _ _ h1 h2 =>
      obtain ⟨r, h1⟩ := h1
      obtain ⟨t, h2⟩ := h2
      obtain ⟨γ, a1, β, a2⟩ := up a r t h1
      obtain ⟨γ', b1, β', b2⟩ := up b t r h2
      refine ⟨r + t, γ * γ', fun h => (hD.mem_or_mem h).elim a1 b1, β * γ' + β' * γ, ?_⟩
      rw [add_pow_expChar_pow, map_add, map_mul, map_mul, map_mul, ← a2, ← b2, add_comm t r]; ring
    | mul a b _ _ h1 h2 =>
      obtain ⟨r, h1⟩ := h1
      obtain ⟨t, h2⟩ := h2
      obtain ⟨γ, a1, β, a2⟩ := up a r t h1
      obtain ⟨γ', b1, β', b2⟩ := up b t r h2
      refine ⟨r + t, γ * γ', fun h => (hD.mem_or_mem h).elim a1 b1, β * β', ?_⟩
      rw [mul_pow, map_mul, map_mul, ← a2, ← b2, add_comm t r]; ring
  obtain ⟨r, γ, h1, β, h2⟩ := hT
  have hq := (pow_pos (expChar_pos k (ringExpChar k)) r).ne'
  have K : ∀ O : ValuationSubring Ω, IsValuationCenter O x D → a ∈ O ∧ (O.valuation a < 1 ↔ β ∈ D) := fun O c => by
    have := congrArg O.valuation h2
    rw [map_mul, valuation_eq_one_of_not_mem_center c h1, mul_one, map_pow] at this
    rw [c.2.2, ← this, pow_lt_one_iff_of_nonneg zero_le hq, ← O.valuation_le_one_iff,
      ← pow_le_one_iff_of_nonneg zero_le hq, this, O.valuation_le_one_iff]
    exact ⟨aeval_mem_valuation_subring27 c.1 c.2.1 β, Iff.rfl⟩
  exact ⟨(K O c1).1, (K O c1).2.trans (K O' c2).2.symm⟩
theorem exists_center_of_mem (hO : Over k O) {x : ι → Ω} (hx : ∀ i, x i ∈ O) : ∃ D : Ideal (MvPolynomial ι k), IsValuationCenter O x D :=
  ⟨{ carrier := {P | O.valuation (aeval x P) < 1}
     add_mem' := fun h h' => by rw [Set.mem_setOf_eq, map_add]; exact O.valuation.map_add_lt h h'
     zero_mem' := by simp
     smul_mem' := fun c P h => by
       rw [Set.mem_setOf_eq, smul_eq_mul, map_mul, mul_comm]; exact valuation_mul_lt_one_of_lt_one_of_mem2 h (aeval_mem_valuation_subring27 hO hx c) },
    hO, hx, fun _ => Iff.rfl⟩
theorem center_of_coordinate_congruence (hO : Over k O) {x : ι → Ω} {z : ι → k} (h : ∀ i, O.valuation (x i - algebraMap k Ω (z i)) < 1) :
    IsValuationCenter O x (defectIdeal k z) := by
  have hx : ∀ i, x i ∈ O := fun i => by
    have := add_mem ((O.valuation_le_one_iff _).1 (h i).le) (hO (z i))
    rwa [sub_add_cancel] at this
  have H : ∀ P : MvPolynomial ι k, O.valuation (aeval x P - algebraMap k Ω (aeval z P)) < 1 := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      rw [map_add, map_add, map_add, add_sub_add_comm]; exact O.valuation.map_add_lt hp hq
    | mul_X p n hp =>
      have := O.valuation.map_add_lt (valuation_mul_lt_one_of_lt_one_of_mem2 hp (hx n)) (valuation_mul_lt_one_of_lt_one_of_mem2 (h n) (hO (aeval z p)))
      rw [map_mul, map_mul, map_mul, aeval_X, aeval_X]
      convert this using 2; ring
  refine ⟨hO, hx, fun P => ⟨fun hP => ?_, fun hP => ?_⟩⟩
  · have := H P
    rwa [show aeval z P = 0 from hP, map_zero, sub_zero] at this
  · have := O.valuation.map_sub_lt hP (H P)
    rw [sub_sub_cancel, valuation_lt_one_iff_zero_or_inv_not_mem2, ← map_inv₀] at this
    exact (map_eq_zero _).1 (this.resolve_right fun h => h (hO _))
theorem valuation_center_unique {x : ι → Ω} {D D' : Ideal (MvPolynomial ι k)} (h : IsValuationCenter O x D) (h' : IsValuationCenter O x D') : D = D' :=
  Ideal.ext fun P => (h.2.2 P).trans (h'.2.2 P).symm
theorem center_le_of_valuation_below {x : ι → Ω} {D D' : Ideal (MvPolynomial ι k)} (h : IsValuationCenter V x D) (h' : IsValuationCenter O x D') (hb : ImportedBelow k x V O) :
    D ≤ D' := fun P hP => (h'.2.2 P).2 (hb _ (is_integral_adjoin_aeval x P) ((h.2.2 P).1 hP))

end
end BoundContext.TranscDegree
