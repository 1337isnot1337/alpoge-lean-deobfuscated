/- Reading edition
Shows that polynomial relations at a generic cubic point hold at every characteristic-zero
point satisfying the same cubic equation, using independence below degree three.
-/

module

public import P.Arithmetic.R.RationalPolynomialBijectionReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.RationalValues2
open Polynomial IntermediateField

namespace GenericCubicCoverExists

theorem mvPolynomial_fin_three_hom_ext {S : Type*} [Semiring S] {g h : MvPolynomial (Fin 3) ℚ →+* S}
    (h₀ : g (.X 0) = h (.X 0)) (h₁ : g (.X 1) = h (.X 1)) (h₂ : g (.X 2) = h (.X 2)) : g = h :=
  MvPolynomial.ringHom_ext (fun q => RingHom.congr_fun (Subsingleton.elim
    (g.comp MvPolynomial.C) (h.comp MvPolynomial.C)) q) (fun i => by fin_cases i <;> assumption)

theorem eval2_eq_sum_range_three {K : Type} [Field K] (φ : E →+* K) (s : K) (r : E[X])
    (hr : r.degree < 3) :
    r.eval₂ φ s = ∑ i ∈ Finset.range 3, φ (r.coeff i) * s ^ i := by
  by_cases h0 : r = 0
  · simp [h0]
  exact eval₂_eq_sum_range' φ ((natDegree_lt_iff_degree_lt h0).2 hr) s

theorem cubic_cover_relation_specializes {K : Type} [Field K] [CharZero K] (f : BivariateRatPolynomial) (a b : ℚ) (hab : a ≠ b) (φ : E →+* K)
    (s : K) (hs : s ^ 3 * φ (ι (f - C (C b))) = φ (ι (f - C (C a))))
    (hind : ∀ r : E[X], r.degree < 3 → r.eval₂ φ s = 0 → r = 0) (F : Type) [Field F] [CharZero F]
    (p : Fin 3 → F) (hp : p 2 ^ 3 * (aevalAeval (p 0) (p 1) f - b) = aevalAeval (p 0) (p 1) f - a)
    (R : MvPolynomial (Fin 3) ℚ) (hR : MvPolynomial.aeval ![φ (ι (C X)), φ (ι X), s] R = 0) :
    MvPolynomial.aeval p R = 0 := by
  have hEvalSubC : ∀ c : ℚ, aevalAeval (p 0) (p 1) (f - C (C c)) = aevalAeval (p 0) (p 1) f - c := by
    intro c
    simp
  set fSubA : BivariateRatPolynomial := f - C (C a) with hAux7
  set fSubB : BivariateRatPolynomial := f - C (C b) with hCoeffBound2
  have hDenEvalNeZero2 : aevalAeval (p 0) (p 1) fSubB ≠ 0 := by
    intro h
    rw [hCoeffBound2, hEvalSubC] at h
    rw [h, mul_zero, eq_comm, sub_eq_zero] at hp
    rw [sub_eq_zero] at h
    exact hab (Rat.cast_injective (hp.symm.trans h))
  have hFSubBNeZero : fSubB ≠ 0 := by
    rintro h
    exact hDenEvalNeZero2 (by rw [h, map_zero])
  let B := Localization.Away fSubB
  let evalRingHom : BivariateRatPolynomial →+* F := (aevalAeval (p 0) (p 1) : BivariateRatPolynomial →ₐ[ℚ] F).toRingHom
  have hDenUnit2 : IsUnit (algebraMap BivariateRatPolynomial E fSubB) :=
    isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective BivariateRatPolynomial E)).2 hFSubBNeZero)
  let localizationLift : B →+* E := IsLocalization.Away.lift fSubB hDenUnit2
  let evalLift : B →+* F := IsLocalization.Away.lift (g := evalRingHom) fSubB (isUnit_iff_ne_zero.2 hDenEvalNeZero2)
  have hLiftAlgebraMap : ∀ m, localizationLift (algebraMap BivariateRatPolynomial B m) = algebraMap BivariateRatPolynomial E m := IsLocalization.Away.lift_eq fSubB hDenUnit2
  have hEvalLiftAlgMap : ∀ m, evalLift (algebraMap BivariateRatPolynomial B m) = aevalAeval (p 0) (p 1) m :=
    IsLocalization.Away.lift_eq (g := evalRingHom) fSubB _
  have hAlgebraMapInj : Function.Injective (algebraMap BivariateRatPolynomial B) :=
    IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors hFSubBNeZero)
  have hLiftInjective : Function.Injective localizationLift := by
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers fSubB)]
    intro m n
    rw [hLiftAlgebraMap, hLiftAlgebraMap, hAlgebraMapInj.eq_iff, (IsFractionRing.injective BivariateRatPolynomial E).eq_iff]
  have : Nontrivial B := localizationLift.domain_nontrivial
  let evalHom10 : MvPolynomial (Fin 3) ℚ →+* B[X] := MvPolynomial.eval₂Hom
    (C.comp ((algebraMap BivariateRatPolynomial B).comp (algebraMap ℚ BivariateRatPolynomial)))
    ![C (algebraMap BivariateRatPolynomial B (C X)), C (algebraMap BivariateRatPolynomial B X), X]
  have hK : (eval₂RingHom (φ.comp localizationLift) s).comp evalHom10 =
      (MvPolynomial.aeval ![φ (ι (C X)), φ (ι X), s]).toRingHom :=
    mvPolynomial_fin_three_hom_ext (by simp [evalHom10, hLiftAlgebraMap, ι]) (by simp [evalHom10, hLiftAlgebraMap, ι]) (by simp [evalHom10])
  have hF : (eval₂RingHom evalLift (p 2)).comp evalHom10 = (MvPolynomial.aeval p).toRingHom :=
    mvPolynomial_fin_three_hom_ext (by simp [evalHom10, hEvalLiftAlgMap]) (by simp [evalHom10, hEvalLiftAlgMap]) (by simp [evalHom10])
  let cubicPoly : B[X] := X ^ 3 - C (algebraMap BivariateRatPolynomial B fSubA * IsLocalization.Away.invSelf fSubB)
  have hCubicMonic : cubicPoly.Monic := monic_X_pow_sub_C _ (by norm_num)
  have hCubicDegree : cubicPoly.degree = 3 := by
    exact_mod_cast degree_X_pow_sub_C (by norm_num : 0 < 3)
      (algebraMap BivariateRatPolynomial B fSubA * IsLocalization.Away.invSelf fSubB)
  have hLiftInvMul : localizationLift (IsLocalization.Away.invSelf fSubB) * algebraMap BivariateRatPolynomial E fSubB = 1 := by
    rw [← hLiftAlgebraMap, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  have hEvalInvMul : evalLift (IsLocalization.Away.invSelf fSubB) * aevalAeval (p 0) (p 1) fSubB = 1 := by
    rw [← hEvalLiftAlgMap, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  have hEvalSubA : aevalAeval (p 0) (p 1) fSubA = aevalAeval (p 0) (p 1) f - a := hEvalSubC a
  have hEvalSubB : aevalAeval (p 0) (p 1) fSubB = aevalAeval (p 0) (p 1) f - b := hEvalSubC b
  have hs' : s ^ 3 * φ (algebraMap BivariateRatPolynomial E fSubB) = φ (algebraMap BivariateRatPolynomial E fSubA) := hs
  have hCubicEvalS : cubicPoly.eval₂ (φ.comp localizationLift) s = 0 := by
    have h1 : φ (localizationLift (IsLocalization.Away.invSelf fSubB)) * φ (algebraMap BivariateRatPolynomial E fSubB) = 1 := by
      rw [← map_mul, hLiftInvMul, map_one]
    simp only [cubicPoly]
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, RingHom.comp_apply, map_mul, hLiftAlgebraMap, map_mul, ← hs']
    linear_combination (-(s ^ 3)) * h1
  have hCubicEvalRoot : cubicPoly.eval₂ evalLift (p 2) = 0 := by
    simp only [cubicPoly]
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, map_mul, hEvalLiftAlgMap, hEvalSubA]
    rw [hEvalSubB] at hEvalInvMul
    rw [← hp]
    linear_combination (-(p 2 ^ 3)) * hEvalInvMul
  have hModDiv := modByMonic_add_div (evalHom10 R) cubicPoly
  have hRK : (evalHom10 R).eval₂ (φ.comp localizationLift) s = 0 := by
    have := RingHom.congr_fun hK R
    simp only [RingHom.comp_apply, coe_eval₂RingHom, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom] at this
    rw [this, hR]
  have hModEval : (evalHom10 R %ₘ cubicPoly).eval₂ (φ.comp localizationLift) s = 0 := by
    rw [← hModDiv, eval₂_add, eval₂_mul, hCubicEvalS, zero_mul, add_zero] at hRK
    exact hRK
  have hr0 : evalHom10 R %ₘ cubicPoly = 0 := by
    have hlt : ((evalHom10 R %ₘ cubicPoly).map localizationLift).degree < 3 :=
      (degree_map_le).trans_lt (hCubicDegree ▸ degree_modByMonic_lt _ hCubicMonic)
    have := hind _ hlt (by rw [eval₂_map]; exact hModEval)
    exact (Polynomial.map_eq_zero_iff hLiftInjective).1 this
  have := RingHom.congr_fun hF R
  simp only [RingHom.comp_apply, coe_eval₂RingHom, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom] at this
  rw [← this, ← hModDiv, hr0, zero_add, eval₂_mul, hCubicEvalRoot, zero_mul]

end GenericCubicCoverExists

end ArithmeticCore.Deduction2.RationalValues2
