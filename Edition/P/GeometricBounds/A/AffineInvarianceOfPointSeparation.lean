/- Reading edition
Proves that translation and nonzero rescaling preserve the finite-place diameter ratio and
combines auxiliary hypotheses to establish a curve criterion.
-/

import P.GeometricBounds.S.SuperellipticHeightReductionChain

noncomputable section

namespace ArithmeticCore.MilnorWood2.Curves2

open NumberField Height Module Polynomial
open ArithmeticModel
open ArithmeticCore.MilnorWood2.ArithmeticModel

theorem point_separation_affine_invariant {E : Type} [Field E] [NumberField E] {d : ℕ}
    (α : Fin d → E) (b a : E) (ha : a ≠ 0) (v : FinitePlace E) :
    placeSeparationRatio (fun i => (α i - b) / a) v = placeSeparationRatio α v := by
  have hva : 0 < v a := FinitePlace.pos_iff.mpr ha
  have hc : 0 ≤ (v a)⁻¹ := inv_nonneg.mpr hva.le
  have hc0 : (v a)⁻¹ ≠ 0 := inv_ne_zero hva.ne'
  have key : ∀ i j, v ((α i - b) / a - (α j - b) / a) = v (α i - α j) * (v a)⁻¹ := by
    intro i j
    rw [show (α i - b) / a - (α j - b) / a = (α i - α j) / a by ring, map_div₀, div_eq_mul_inv]
  unfold placeSeparationRatio
  simp only [key]
  simp only [← Real.iSup_mul_of_nonneg hc, ← Real.iInf_mul_of_nonneg hc]
  exact mul_div_mul_right _ _ hc0

theorem curve_criterion_of_auxiliary_bounds : badPlaceBoundAssembly := by
  intro hDiscBound hProps hRootBound hCB hMAux hValIff hAEstimate F E _ _ _ _ _ d m f α hd hMulLe hinj hf
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hMulLe (by omega)
  have hInj : Function.Injective (algebraMap F E) := (algebraMap F E).injective
  have hfm : f.Monic := Polynomial.monic_of_injective hInj (by
    rw [hf]; exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (α i))
  have hFNeZero : f ≠ 0 := hfm.ne_zero
  have hroots : IsRootFactorization f α := by
    unfold IsRootFactorization; rw [hfm.leadingCoeff, map_one, C_1, one_mul]; exact hf
  have hP : ∀ β : Fin d → E, Function.Injective β →
      (∏ i, ∏ j ∈ Finset.Ioi i, (β i - β j) ^ 2) ≠ 0 :=
    fun β hβ => Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
      pow_ne_zero _ (sub_ne_zero.mpr (hβ.ne (Finset.mem_Ioi.mp hj).ne))
  obtain ⟨hDiscVal, hdisc⟩ := hDiscBound F E f d α hFNeZero hroots
  have hDiscNeZero : f.discr ≠ 0 := by
    intro h
    rw [h, map_zero, hfm.leadingCoeff, map_one, one_pow, one_mul] at hdisc
    exact hP α hinj hdisc.symm
  obtain ⟨hBadPlaces, hGood⟩ := hMAux F m f hfm (hDiscVal ▸ hMulLe) hDiscNeZero
  obtain ⟨hRootVal, -⟩ := hRootBound F E d f α hFNeZero hroots hinj
  have hCBound := hCB E d α hd hinj
  have hValProps := (hProps.2.2.1 F E).2.2
  have hTwist : ∀ w ∈ {w | ¬ HasGoodReductionAt4 f w} \ {w | ¬ HasTwistedGoodReduction m f w}, ∃ t : F, t ≠ 0 ∧ w t < 1 ∧
      ∀ v ∈ four_point_height_bound E {w}, -Real.log (v (algebraMap F E t)) ≤ Real.log (placeSeparationRatio α v) / m := by
    rintro w ⟨hBad, hwB⟩
    simp only [Set.mem_ofPred_eq, not_not] at hBad hwB
    obtain ⟨a, b, t, g, ha, ht, hg, hCoeffLe, hDiscUnit⟩ := hGood w hwB
    set ι := algebraMap F E with hι
    have ha' : ι a ≠ 0 := (map_ne_zero ι).mpr ha
    have ht' : ι t ≠ 0 := (map_ne_zero ι).mpr ht
    set β : Fin d → E := fun i => (α i - ι b) / ι a with hβ
    have hFactorEq : g.map ι = C (ι t ^ m) * ∏ i, (X - C (β i)) := by
      rw [hg, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp, hf, Polynomial.prod_comp,
        hDiscVal]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        sub_comp, X_comp, C_comp]
      have hfac : ∀ i, C (ι a) * X + C (ι b) - C (α i) = C (ι a) * (X - C (β i)) := by
        intro i
        have e : ι a * β i = α i - ι b := by simp only [hβ]; field_simp
        rw [mul_sub, ← C_mul, e, C_sub]; ring
      simp only [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← C_pow, ← mul_assoc, ← C_mul]
      congr 2
      rw [map_div₀, map_pow, map_pow]; field_simp
    have hMapLeadingCoeff2 : (g.map ι).leadingCoeff = ι t ^ m := by
      rw [hFactorEq, leadingCoeff_mul, leadingCoeff_C,
        (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (β i)).leadingCoeff, mul_one]
    have hlc : g.leadingCoeff = t ^ m :=
      hInj (by rw [← leadingCoeff_map_of_injective hInj, hMapLeadingCoeff2, map_pow])
    have hg0 : g ≠ 0 := by
      intro h; rw [h, leadingCoeff_zero] at hlc; exact pow_ne_zero m ht hlc.symm
    have hTLeOne : w t ≤ 1 := by
      have h1 := hCoeffLe g.natDegree
      rw [coeff_natDegree, hlc, map_pow] at h1
      exact (pow_le_one_iff_of_nonneg (FinitePlace.pos_iff.mpr ht).le hm0.ne').mp h1
    have hFactorization6 : IsRootFactorization g β := by
      unfold IsRootFactorization; rw [hlc, map_pow]; exact hFactorEq
    obtain ⟨-, hDiscEq⟩ := hDiscBound F E g d β hg0 hFactorization6
    rw [hlc, map_pow] at hDiscEq
    have hwt : w t < 1 := by
      refine lt_of_le_of_ne hTLeOne fun h1 =>
        hBad ⟨a, b, (a ^ f.natDegree)⁻¹, C ((t ^ m)⁻¹) * g, ha, ?_, ?_, ?_, ?_⟩
      · rw [hg, ← mul_assoc, ← C_mul]; congr 2; field_simp
      · rw [Monic, leadingCoeff_mul, leadingCoeff_C, hlc, inv_mul_cancel₀ (pow_ne_zero m ht)]
      · intro i; rw [coeff_C_mul, map_mul, map_inv₀, map_pow, h1, one_pow, inv_one, one_mul]
        exact hCoeffLe i
      · have hg1 : (C ((t ^ m)⁻¹) * g).leadingCoeff = 1 := by
          rw [leadingCoeff_mul, leadingCoeff_C, hlc, inv_mul_cancel₀ (pow_ne_zero m ht)]
        have hr1 : IsRootFactorization (C ((t ^ m)⁻¹) * g) β := by
          unfold IsRootFactorization
          rw [hg1, map_one, C_1, one_mul, Polynomial.map_mul, Polynomial.map_C, hFactorEq, ← mul_assoc,
            ← C_mul, map_inv₀, map_pow, inv_mul_cancel₀ (pow_ne_zero m ht'), C_1, one_mul]
        have hScaledNeZero : C ((t ^ m)⁻¹) * g ≠ 0 := by
          intro h; rw [h, leadingCoeff_zero] at hg1; exact zero_ne_one hg1
        obtain ⟨-, hDiscOne⟩ := hDiscBound F E _ d β hScaledNeZero hr1
        rw [hg1, map_one, one_pow, one_mul] at hDiscOne
        have hrel : g.discr = (t ^ m) ^ (2 * d - 2) * (C ((t ^ m)⁻¹) * g).discr :=
          hInj (by rw [map_mul, hDiscOne, hDiscEq, map_pow, map_pow])
        rw [hrel, map_mul, map_pow, map_pow, h1, one_pow, one_pow, one_mul] at hDiscUnit
        exact hDiscUnit
    refine ⟨t, ht, hwt, fun v hWitness => ?_⟩
    have hCoeffLeOne : ∀ i, v ((g.map ι).coeff i) ≤ 1 := fun i => by
      rw [coeff_map]; exact ((hValProps w v hWitness _).1).mpr (hCoeffLe i)
    have hRootFactor : IsRootFactorization (g.map ι) β := by
      unfold IsRootFactorization
      rw [Algebra.algebraMap_self, Polynomial.map_id, hMapLeadingCoeff2, RingHom.id_apply]; exact hFactorEq
    obtain ⟨-, hDiscMap⟩ := hDiscBound E E (g.map ι) d β (Polynomial.map_ne_zero hg0) hRootFactor
    simp only [Algebra.algebraMap_self, RingHom.id_apply, hMapLeadingCoeff2] at hDiscMap
    have hDiscValOne : v (g.map ι).discr = 1 := by
      rw [hDiscMap, ← hDiscEq]; exact ((hValProps w v hWitness _).2).mpr hDiscUnit
    have hiso := hValIff E d (g.map ι) β v hd (Polynomial.map_ne_zero hg0) hRootFactor hCoeffLeOne hDiscValOne
    rw [hMapLeadingCoeff2] at hiso
    have hαβ : placeSeparationRatio α v = placeSeparationRatio β v :=
      (point_separation_affine_invariant α (ι b) (ι a) ha' v).symm
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
    rw [hαβ, hiso, map_pow, Real.log_inv, Real.log_pow]
    exact le_of_eq (by field_simp)
  have hEstimate := hAEstimate F E ({w | ¬ HasGoodReductionAt4 f w} \ {w | ¬ HasTwistedGoodReduction m f w})
    (fun v => Real.log (placeSeparationRatio α v) / m) (hRootVal.subset Set.sdiff_subset)
    (fun v => div_nonneg (Real.log_nonneg (hCBound.1 v)) (Nat.cast_nonneg m))
    (hCBound.2.1.subset fun v hWitness => by
      rw [Function.mem_support] at hWitness
      simp only [Set.mem_ofPred_eq]
      intro h; apply hWitness; rw [h, Real.log_one, zero_div]) hTwist
  have hsum : (∑ᶠ v, Real.log (placeSeparationRatio α v) / (m : ℝ)) = localPairScore α / m := by
    simp only [localPairScore, div_eq_mul_inv, finsum_mul]
  rw [hsum] at hEstimate
  have hpos : (0 : ℝ) < finrank F E := Nat.cast_pos.mpr Module.finrank_pos
  have hS : primeSum2 ({w | ¬ HasGoodReductionAt4 f w} \ {w | ¬ HasTwistedGoodReduction m f w}) ≤
      localPairScore α / m / finrank F E := by
    rw [le_div_iff₀ hpos]; linarith
  have hsplit : primeSum2 {w | ¬ HasGoodReductionAt4 f w} =
      primeSum2 ({w | ¬ HasGoodReductionAt4 f w} ∩ {w | ¬ HasTwistedGoodReduction m f w}) +
      primeSum2 ({w | ¬ HasGoodReductionAt4 f w} \ {w | ¬ HasTwistedGoodReduction m f w}) := by
    unfold primeSum2; exact (finsum_mem_inter_add_sdiff _ hRootVal).symm
  have hAB := (hProps.1 F ({w | ¬ HasGoodReductionAt4 f w} ∩ {w | ¬ HasTwistedGoodReduction m f w}) _).2 hBadPlaces
    Set.inter_subset_right
  linarith

end ArithmeticCore.MilnorWood2.Curves2
