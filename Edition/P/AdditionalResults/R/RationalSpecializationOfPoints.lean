/- Reading edition
Specializes algebraically independent parameters to rational values avoiding a
denominator, transporting algebraic points and all their Q̄-polynomial relations while
preserving degrees, using an auxiliary inverse variable for nonvanishing.
-/

import Mathlib
import P.AdditionalResults.B.BivariateDescentToAlgebraicNumbers

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.C.Main6

open Polynomial

noncomputable section

variable {r : ℕ}

theorem exists_common_polynomial_denominator5 (t : Fin r → ℂ) (S : Finset (DescentData t)) :
    ∃ hq : MvPolynomial (Fin r) ℚ, MvPolynomial.aeval t hq ≠ 0 ∧
      ∀ c ∈ S, ∃ p : MvPolynomial (Fin r) ℚ,
        (c : ℂ) * MvPolynomial.aeval t hq = MvPolynomial.aeval t p := by
  have key : ∀ c : DescentData t, ∃ numDen2 : MvPolynomial (Fin r) ℚ × MvPolynomial (Fin r) ℚ,
      MvPolynomial.aeval t numDen2.2 ≠ 0 ∧
        (c : ℂ) * MvPolynomial.aeval t numDen2.2 = MvPolynomial.aeval t numDen2.1 := by
    intro c
    have hc := c.2
    change (c : ℂ) ∈ IntermediateField.adjoin ℚ (Set.range t) at hc
    rw [IntermediateField.mem_adjoin_iff_div] at hc
    obtain ⟨u, hu, v, hWitness, huv⟩ := hc
    rw [Algebra.adjoin_range_eq_range_aeval] at hu hWitness
    obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hu
    obtain ⟨q, rfl⟩ := (AlgHom.mem_range _).1 hWitness
    by_cases hEvalZero43 : MvPolynomial.aeval t q = 0
    · exact ⟨(0, 1), by simp, by simp [huv, hEvalZero43]⟩
    · exact ⟨(p, q), hEvalZero43, by rw [huv]; exact div_mul_cancel₀ _ hEvalZero43⟩
  choose numDen2 hpq using key
  refine ⟨∏ c ∈ S, (numDen2 c).2, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun c _ => (hpq c).1
  · intro c hc
    obtain ⟨e, he⟩ : (numDen2 c).2 ∣ ∏ c ∈ S, (numDen2 c).2 := Finset.dvd_prod_of_mem _ hc
    refine ⟨(numDen2 c).1 * e, ?_⟩
    rw [he, map_mul, map_mul, ← mul_assoc, (hpq c).2]

theorem exists_rat_eval_ne_zero (t : Fin r → ℂ) (hq : MvPolynomial (Fin r) ℚ)
    (h0 : MvPolynomial.aeval t hq ≠ 0) : ∃ a : Fin r → ℚ, MvPolynomial.eval a hq ≠ 0 := by
  by_contra hNonzero
  push Not at hNonzero
  have h1 : hq = 0 := MvPolynomial.funext fun a => by simp [hNonzero a]
  exact h0 (by simp [h1])

theorem aeval_rat_cast_eq_map_eval (a : Fin r → ℚ) (p : MvPolynomial (Fin r) ℚ) :
    MvPolynomial.aeval (fun i => ((a i : ℚ) : AlgNumbers)) p = algebraMap ℚ AlgNumbers (MvPolynomial.eval a p) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_comp_left]
  congr 1

instance algebraicNumbers_isAlgebraic : Algebra.IsAlgebraic ℚ AlgNumbers := algebraicClosure.isAlgebraic ℚ ℂ

theorem algebraicIndependent_over_qbar (t : Fin r → ℂ) (ht : AlgebraicIndependent ℚ t) : AlgebraicIndependent AlgNumbers t :=
  ht.extendScalars AlgNumbers

theorem exists_specialization_preserving_relations (t : Fin r → ℂ) (hAlgIndep15 : AlgebraicIndependent AlgNumbers t) (hq : MvPolynomial (Fin r) ℚ)
    (a : Fin r → ℚ) (hEvalNe28 : MvPolynomial.aeval t hq ≠ 0) (ha0 : MvPolynomial.eval a hq ≠ 0)
    {n : ℕ} (z : Fin n → ℂ) (f : Fin n → (DescentData t)[X]) (hMonic23 : ∀ j, (f j).Monic)
    (hEvalZero36 : ∀ j, aeval (z j) (f j) = 0)
    (hCoeffExpand : ∀ j k, ∃ p : MvPolynomial (Fin r) ℚ,
      ((f j).coeff k : ℂ) * MvPolynomial.aeval t hq = MvPolynomial.aeval t p) :
    ∃ z' : Fin n → AlgNumbers, (∀ j, ∃ g : ℚ[X], g.Monic ∧ g.natDegree = (f j).natDegree ∧
        aeval (z' j : ℂ) g = 0) ∧
      ∀ P : MvPolynomial (Fin r ⊕ Fin n) AlgNumbers, MvPolynomial.aeval (Sum.elim t z) P = 0 →
        MvPolynomial.aeval (Sum.elim (fun i => ((a i : ℚ) : ℂ)) (fun j => (z' j : ℂ))) P = 0 := by
  classical
  set h : MvPolynomial (Fin r) AlgNumbers := MvPolynomial.map (algebraMap ℚ AlgNumbers) hq with h_def
  let M : Submonoid (MvPolynomial (Fin r) AlgNumbers) := Submonoid.powers h
  let L := Localization M
  let evalAtT : MvPolynomial (Fin r) AlgNumbers →+* ℂ :=
    (MvPolynomial.aeval t : MvPolynomial (Fin r) AlgNumbers →ₐ[AlgNumbers] ℂ).toRingHom
  let evalAtA : MvPolynomial (Fin r) AlgNumbers →+* AlgNumbers :=
    (MvPolynomial.aeval (fun i => ((a i : ℚ) : AlgNumbers)) : MvPolynomial (Fin r) AlgNumbers →ₐ[AlgNumbers] AlgNumbers).toRingHom
  have hEvalH : evalAtT h = MvPolynomial.aeval t hq := MvPolynomial.aeval_map_algebraMap AlgNumbers t hq
  have hEvalMap : ∀ p : MvPolynomial (Fin r) ℚ,
      evalAtT (MvPolynomial.map (algebraMap ℚ AlgNumbers) p) = MvPolynomial.aeval t p :=
    fun p => MvPolynomial.aeval_map_algebraMap AlgNumbers t p
  have hEvalRat : ∀ p : MvPolynomial (Fin r) ℚ,
      evalAtA (MvPolynomial.map (algebraMap ℚ AlgNumbers) p) = algebraMap ℚ AlgNumbers (MvPolynomial.eval a p) := by
    intro p
    change MvPolynomial.aeval _ (MvPolynomial.map (algebraMap ℚ AlgNumbers) p) = _
    rw [MvPolynomial.aeval_map_algebraMap, aeval_rat_cast_eq_map_eval]
  have hEvalHNeZero : evalAtA h ≠ 0 := by
    rw [h_def, hEvalRat]
    exact (_root_.map_ne_zero _).2 ha0
  have hFixInj : Function.Injective evalAtT := hAlgIndep15
  have hUnitImage : ∀ y : M, IsUnit (evalAtT y) := by
    rintro ⟨y, k, rfl⟩
    simp only [map_pow]
    exact (isUnit_iff_ne_zero.2 (hEvalH ▸ hEvalNe28)).pow k
  have hUnitLift : ∀ y : M, IsUnit (evalAtA y) := by
    rintro ⟨y, k, rfl⟩
    simp only [map_pow]
    exact (isUnit_iff_ne_zero.2 hEvalHNeZero).pow k
  let ι : L →+* ℂ := IsLocalization.lift hUnitImage
  let φ : L →+* AlgNumbers := IsLocalization.lift hUnitLift
  have hι : ∀ p, ι (algebraMap (MvPolynomial (Fin r) AlgNumbers) L p) = evalAtT p := IsLocalization.lift_eq hUnitImage
  have hφ : ∀ p, φ (algebraMap (MvPolynomial (Fin r) AlgNumbers) L p) = evalAtA p := IsLocalization.lift_eq hUnitLift
  have hIotaInj : Function.Injective ι := by
    refine (IsLocalization.lift_injective_iff hUnitImage).2 fun p q => ⟨fun e => ?_, fun e => ?_⟩
    · have e2 := congrArg ι e
      rwa [hι, hι] at e2
    · rw [hFixInj e]
  letI : Algebra L ℂ := ι.toAlgebra
  have hlift : ∀ j, ∃ q : L[X], q.Monic ∧ q.natDegree = (f j).natDegree ∧
      q.map ι = (f j).map (algebraMap (DescentData t) ℂ) ∧
      ∀ k, ∃ p : MvPolynomial (Fin r) ℚ,
        q.coeff k * algebraMap (MvPolynomial (Fin r) AlgNumbers) L h = algebraMap (MvPolynomial (Fin r) AlgNumbers) L (MvPolynomial.map (algebraMap ℚ AlgNumbers) p) := by
    intro j
    have hl : (f j).map (algebraMap (DescentData t) ℂ) ∈ Polynomial.lifts ι := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro k
      obtain ⟨p, hp⟩ := hCoeffExpand j k
      refine ⟨IsLocalization.mk' L (MvPolynomial.map (algebraMap ℚ AlgNumbers) p) (⟨h, Submonoid.mem_powers h⟩ : M), ?_⟩
      have e1 := congrArg ι (IsLocalization.mk'_spec L (MvPolynomial.map (algebraMap ℚ AlgNumbers) p)
        (⟨h, Submonoid.mem_powers h⟩ : M))
      simp only [map_mul, hι, hEvalMap, hEvalH] at e1
      rw [← hp] at e1
      rw [coeff_map]
      exact mul_right_cancel₀ hEvalNe28 e1
    obtain ⟨q, hqm, hqDeg2, hqMonic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl ((hMonic23 j).map _)
    refine ⟨q, hqMonic, by rw [hqDeg2, (hMonic23 j).natDegree_map], hqm, fun k => ?_⟩
    obtain ⟨p, hp⟩ := hCoeffExpand j k
    refine ⟨p, hIotaInj ?_⟩
    simp only [map_mul, hι, hEvalMap, hEvalH]
    rw [← hp, ← coeff_map, hqm, coeff_map]
    rfl
  choose qs hqMonic hqDeg hMapEq36 hCoeffAux10 using hlift
  have hint : ∀ j, IsIntegral L (z j) := by
    intro j
    refine ⟨qs j, hqMonic j, ?_⟩
    change eval₂ ι (z j) (qs j) = 0
    rw [← eval_map, hMapEq36 j, eval_map, ← aeval_def]
    exact hEvalZero36 j
  let A : Subalgebra L ℂ := Algebra.adjoin L (Set.range z)
  haveI : Algebra.IsIntegral L A := Algebra.IsIntegral.adjoin (by rintro _ ⟨j, rfl⟩; exact hint j)
  have hAlgebraMapInj2 : Function.Injective (algebraMap L A) := fun l l' e =>
    hIotaInj (congrArg Subtype.val e)
  have hPhiSurj : Function.Surjective φ := fun q => ⟨algebraMap (MvPolynomial (Fin r) AlgNumbers) L (MvPolynomial.C q), by
    rw [hφ]; simp [evalAtA]⟩
  haveI hmax : (RingHom.ker φ).IsMaximal := RingHom.ker_isMaximal_of_surjective φ hPhiSurj
  obtain ⟨Q, hQMax, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := A) (RingHom.ker φ)
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hAlgebraMapInj2]; exact bot_le)
  haveI := hQMax
  let algToL : AlgNumbers →+* L := (algebraMap (MvPolynomial (Fin r) AlgNumbers) L).comp MvPolynomial.C
  have hφc : ∀ q, φ (algToL q) = q := fun q => by
    change φ (algebraMap (MvPolynomial (Fin r) AlgNumbers) L (MvPolynomial.C q)) = q
    rw [hφ]; simp [evalAtA]
  let ψ : AlgNumbers →+* A ⧸ Q := (Ideal.Quotient.mk Q).comp ((algebraMap L A).comp algToL)
  have hQuotientMap2 : ∀ l : L, Ideal.Quotient.mk Q (algebraMap L A l) = ψ (φ l) := by
    intro l
    change _ = Ideal.Quotient.mk Q (algebraMap L A (algToL (φ l)))
    rw [Ideal.Quotient.eq, ← map_sub, ← Ideal.mem_comap, ← Ideal.under_def, hQ, RingHom.mem_ker, map_sub, hφc, sub_self]
  letI : Algebra AlgNumbers (A ⧸ Q) := ψ.toAlgebra
  haveI : Algebra.IsIntegral AlgNumbers (A ⧸ Q) := ⟨fun u => by
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨p, hp, hpEval⟩ := Algebra.IsIntegral.isIntegral (R := L) v
    refine ⟨p.map φ, hp.map φ, ?_⟩
    have hc : (algebraMap AlgNumbers (A ⧸ Q)).comp φ = (Ideal.Quotient.mk Q).comp (algebraMap L A) :=
      RingHom.ext fun l => (hQuotientMap2 l).symm
    rw [eval₂_map, hc, ← hom_eval₂, hpEval, map_zero]⟩
  have hbij : Function.Bijective ψ := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := AlgNumbers)
  let e := RingEquiv.ofBijective ψ hbij
  let s : A →+* AlgNumbers := e.symm.toRingHom.comp (Ideal.Quotient.mk Q)
  have hs : ∀ u, ψ (s u) = Ideal.Quotient.mk Q u := fun u => e.apply_symm_apply _
  have hsL : ∀ l, s (algebraMap L A l) = φ l := fun l => hbij.1 (by rw [hs, hQuotientMap2])
  let zInA : Fin n → A := fun j => ⟨z j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  refine ⟨fun j => s (zInA j), fun j => ?_, fun P hP => ?_⟩
  ·
    have hRoot : aeval (zInA j) (qs j) = 0 := by
      apply Subtype.val_injective
      change A.val (aeval (zInA j) (qs j)) = 0
      rw [← aeval_algHom_apply]
      change eval₂ ι (z j) (qs j) = 0
      rw [← eval_map, hMapEq36 j, eval_map, ← aeval_def]
      exact hEvalZero36 j
    have hRootImage : ((qs j).map φ).eval (s (zInA j)) = 0 := by
      have hEvalMapped := congrArg s hRoot
      rw [map_zero, aeval_def, hom_eval₂, show s.comp (algebraMap L A) = φ from RingHom.ext hsL] at hEvalMapped
      rw [eval_map]
      exact hEvalMapped
    have hl : (qs j).map φ ∈ Polynomial.lifts (algebraMap ℚ AlgNumbers) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro k
      obtain ⟨p, hp⟩ := hCoeffAux10 j k
      have e1 := congrArg φ hp
      simp only [map_mul, hφ, h_def, hEvalRat] at e1
      refine ⟨MvPolynomial.eval a p / MvPolynomial.eval a hq, ?_⟩
      rw [coeff_map, map_div₀, ← e1, mul_div_cancel_right₀ _ ((_root_.map_ne_zero _).2 ha0)]
    obtain ⟨g, hgm, hgd, hgProp⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl ((hqMonic j).map φ)
    refine ⟨g, hgProp, by rw [hgd, (hqMonic j).natDegree_map, hqDeg j], ?_⟩
    rw [show ((s (zInA j) : AlgNumbers) : ℂ) = algebraMap AlgNumbers ℂ (s (zInA j)) from rfl, aeval_algebraMap_apply,
      aeval_def, ← eval_map, hgm, hRootImage, map_zero]
  ·
    let algToA : AlgNumbers →+* A := (algebraMap L A).comp algToL
    let v : Fin r ⊕ Fin n → A :=
      Sum.elim (fun i => algebraMap L A (algebraMap (MvPolynomial (Fin r) AlgNumbers) L (MvPolynomial.X i))) zInA
    have e0 : MvPolynomial.eval₂ algToA v P = 0 := by
      apply Subtype.val_injective
      change A.val.toRingHom (MvPolynomial.eval₂ algToA v P) = 0
      rw [MvPolynomial.eval₂_comp_left, ← hP, MvPolynomial.aeval_def]
      congr 1
      · ext q
        change ι (algebraMap (MvPolynomial (Fin r) AlgNumbers) L (MvPolynomial.C q)) = _
        rw [hι]
        simp [evalAtT]
      · funext i
        cases i with
        | inl i =>
          change ι (algebraMap (MvPolynomial (Fin r) AlgNumbers) L (MvPolynomial.X i)) = _
          rw [hι]
          simp [evalAtT]
        | inr j => rfl
    have e1 := congrArg s e0
    rw [MvPolynomial.eval₂_comp_left, map_zero] at e1
    have hSection : s.comp algToA = RingHom.id AlgNumbers := RingHom.ext fun q => by
      change s (algebraMap L A (algToL q)) = q
      rw [hsL, hφc]
    rw [hSection] at e1
    have e2 := congrArg (algebraMap AlgNumbers ℂ) e1
    rw [MvPolynomial.eval₂_comp_left, map_zero] at e2
    rw [← e2, MvPolynomial.aeval_def]
    congr 1
    funext i
    cases i with
    | inl i =>
      change ((a i : ℚ) : ℂ) = algebraMap AlgNumbers ℂ (s (algebraMap L A (algebraMap (MvPolynomial (Fin r) AlgNumbers) L (MvPolynomial.X i))))
      rw [hsL, hφ]
      simp [evalAtA]
    | inr j => rfl

def nonvanishingWitnessPoly (r : ℕ) (b : ℚ[X]) : MvPolynomial (Fin r ⊕ Fin 3) AlgNumbers :=
  Polynomial.aeval (MvPolynomial.X (Sum.inr 0)) (b.map (algebraMap ℚ AlgNumbers)) *
    MvPolynomial.X (Sum.inr 2) - 1

theorem aeval_nonvanishingWitnessPoly (b : ℚ[X]) (v : Fin r ⊕ Fin 3 → ℂ) :
    MvPolynomial.aeval v (nonvanishingWitnessPoly r b) = aeval (v (Sum.inr 0)) b * v (Sum.inr 2) - 1 := by
  rw [nonvanishingWitnessPoly, map_sub, map_mul, map_one, MvPolynomial.aeval_X, ← Polynomial.aeval_algHom_apply,
    MvPolynomial.aeval_X, Polynomial.aeval_map_algebraMap]

end

end ModularUnlikelyIntersections.C.Main6

namespace ModularUnlikelyIntersections.C

open Polynomial

theorem diagonal_absolute_value_estimates2 : DiagonalAbsoluteValueEstimates := by
  intro r t ht m x y hx hy hdx hdy b hb
  classical
  have hAlgIndep15 := Main6.algebraicIndependent_over_qbar t ht
  set w : ℂ := (aeval x b)⁻¹ with hwInv
  have hxi : IsIntegral (DescentData t) x := hx.isIntegral
  have hβ : IsAlgebraic (DescentData t) (aeval x b) := by
    rw [← Polynomial.aeval_map_algebraMap (DescentData t)]
    exact (adjoin_le_integralClosure hxi (Polynomial.aeval_mem_adjoin_singleton _ x)).isAlgebraic
  have hw : IsAlgebraic (DescentData t) w := hβ.inv
  let z : Fin 3 → ℂ := ![x, y, w]
  have hz : ∀ j, IsIntegral (DescentData t) (z j) := by
    intro j
    fin_cases j
    · exact hxi
    · exact hy.isIntegral
    · exact hw.isIntegral
  let f : Fin 3 → (DescentData t)[X] := fun j => minpoly (DescentData t) (z j)
  obtain ⟨hq, hEvalNe28, hS⟩ := Main6.exists_common_polynomial_denominator5 t
    (Finset.univ.biUnion fun j => (Finset.range ((f j).natDegree + 1)).image (f j).coeff)
  obtain ⟨a, ha0⟩ := Main6.exists_rat_eval_ne_zero t hq hEvalNe28
  have hCoeffExpand : ∀ j k, ∃ p : MvPolynomial (Fin r) ℚ,
      ((f j).coeff k : ℂ) * MvPolynomial.aeval t hq = MvPolynomial.aeval t p := by
    intro j k
    by_cases hk : k ≤ (f j).natDegree
    · exact hS _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
        Finset.mem_image.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hk), rfl⟩⟩)
    · refine ⟨0, ?_⟩
      rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hk)]
      simp
  obtain ⟨z', hzSpec, hP⟩ := Main6.exists_specialization_preserving_relations t hAlgIndep15 hq a hEvalNe28 ha0 z f
    (fun j => minpoly.monic (hz j)) (fun j => minpoly.aeval _ _) hCoeffExpand
  have hDegLe : ∀ j, (minpoly ℚ (z' j : ℂ)).natDegree ≤ (f j).natDegree := by
    intro j
    obtain ⟨g, hgProp, hgd, hg0⟩ := hzSpec j
    rw [← hgd]
    exact natDegree_le_natDegree (minpoly.min ℚ _ hgProp hg0)
  refine ⟨a, z' 0, z' 1, ?_, (hDegLe 0).trans hdx, (hDegLe 1).trans hdy, fun P hP0 => ?_⟩
  · intro hCase
    have e := hP (Main6.nonvanishingWitnessPoly r b) (by
      rw [Main6.aeval_nonvanishingWitnessPoly]
      simp [z, w, hb])
    rw [Main6.aeval_nonvanishingWitnessPoly] at e
    simp [hCase] at e
  · have hWitness : Sum.elim t z ∘ Sum.map id Fin.castSucc = Sum.elim t ![x, y] := by
      funext i
      rcases i with i | i
      · rfl
      · fin_cases i <;> rfl
    have hv' : (Sum.elim (fun i => ((a i : ℚ) : ℂ)) fun j => (z' j : ℂ)) ∘ Sum.map id Fin.castSucc =
        Sum.elim (fun i => ((a i : ℚ) : ℂ)) ![(z' 0 : ℂ), (z' 1 : ℂ)] := by
      funext i
      rcases i with i | i
      · rfl
      · fin_cases i <;> rfl
    have e := hP (MvPolynomial.rename (Sum.map id Fin.castSucc) P)
      (by rw [MvPolynomial.aeval_rename, hWitness]; exact hP0)
    rwa [MvPolynomial.aeval_rename, hv'] at e

theorem algebraic_degree_descends : AlgebraicDegreeDescends := degree_descends_of_specialization diagonal_absolute_value_estimates2

end ModularUnlikelyIntersections.C
