/- Reading edition
Uses jet-order divisibility along universal affine deformations to expand the plane
discriminant into the form plus a quadratic expression in its partial derivatives with
Hessian-related coefficients modulo the singular ideal.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework
import P.GeometricBounds.A.AlgebraicTaylorExpansionsOfTernaryForms
import P.GeometricBounds.H.HomogeneousChartLinearization
import P.GeometricBounds.U.UniversalSingularChartSetup
import P.GeometricBounds.M.MovingSingularPointSpecialization

noncomputable section

open MvPolynomial

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights
open WeightBounds2 ChartLinearization UniversalSingularChart MovingSingularPoint

namespace Construction23

theorem sum_compl_singleton_fin3 {M : Type*} [AddCommMonoid M] (i : Fin 3) (f : Fin 3 → M) :
    ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), f j = f (i + 1) + f (i + 2) := by
  have hs : ({i}ᶜ : Finset (Fin 3)) = {i + 1, i + 2} := by fin_cases i <;> decide
  rw [hs, Finset.sum_pair (by fin_cases i <;> decide)]

theorem map_eval_eq_eval_map3 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : Fin 3 → R)
    (p : MvPolynomial (Fin 3) R) : φ (eval x p) = eval (φ ∘ x) (map φ p) := by
  rw [eval_map]
  show φ (eval₂ (RingHom.id R) x p) = _
  rw [eval₂_comp_left, RingHom.comp_id]

theorem eq_zero_of_pow_succ_dvd {E : UniversalCoeffRing} {n : ℕ}
    (h : (X none : ExtendedUniversalRing) ^ (n + 1) ∣ X none ^ n * rename some E) : E = 0 := by
  obtain ⟨c, hc⟩ := h
  have h1 : rename some E = X none * c := by
    apply mul_left_cancel₀ (pow_ne_zero n (X_ne_zero (none : Option UniversalVar)))
    rw [hc]; ring
  have h2 := congrArg (aeval (R := ℤ) (fun o : Option UniversalVar => o.elim (0 : UniversalCoeffRing) X)) h1
  rw [aeval_rename, map_mul, aeval_X] at h2
  have h3 : ((fun o : Option UniversalVar => o.elim (0 : UniversalCoeffRing) X) ∘ some) = X := rfl
  rw [h3, aeval_X_left_apply] at h2
  simpa using h2

def hessianEntry (i : Fin 3) (δ : ℕ) (l k : Fin 3) : UniversalCoeffRing :=
  eval (chartPoint2 i) (pderiv l (pderiv k (universalForm δ)))

theorem jet_divisibility_universalForm {i : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) {u : Fin 3 → ℤ} (hu : u i = 0) :
    (X none : ExtendedUniversalRing) ^ 2 ∣ universalShiftExt i δ u (eval (chartPoint2 i) (universalForm δ)) ∧
    (X none : ExtendedUniversalRing) ^ 3 ∣ 2 * universalShiftExt i δ u (eval (chartPoint2 i) (universalForm δ)) -
      X none ^ 2 * rename some (∑ j, ∑ k, (u j : UniversalCoeffRing) * (u k : UniversalCoeffRing) * hessianEntry i δ j k) ∧
    ∀ k, k ≠ i → ((X none : ExtendedUniversalRing) ^ 2 ∣ universalShiftExt i δ u (eval (chartPoint2 i) (pderiv k (universalForm δ))) +
      X none * rename some (∑ l, (u l : UniversalCoeffRing) * hessianEntry i δ l k) ∧
      (X none : ExtendedUniversalRing) ∣ universalShiftExt i δ u (eval (chartPoint2 i) (pderiv k (universalForm δ)))) := by
  set s : ExtendedUniversalRing := X none with hs
  set P0 : Fin 3 → ExtendedUniversalRing := fun j => rename some (chartPoint2 i j) with hP0
  set V : Fin 3 → ExtendedUniversalRing := fun j => (u j : ExtendedUniversalRing) with hV
  set B := centeredUniversalForm i δ with hBDef
  have hP : shiftedChartPoint i u = P0 + s • V := by
    funext j; simp [shiftedChartPoint, P0, V, s, smul_eq_mul, mul_comm]
  have hViZero : V i = 0 := by simp [V, hu]
  have hξ : chartPoint2 i i = 1 := by simp [chartPoint2]
  have hEvalRename : ∀ p : MvPolynomial (Fin 3) UniversalCoeffRing,
      eval P0 (map (rename (some : UniversalVar → Option UniversalVar)).toRingHom p) =
        rename some (eval (chartPoint2 i) p) := by
    intro p; exact (map_eval_eq_eval_map3 (rename (R := ℤ) (some : UniversalVar → Option UniversalVar)).toRingHom (chartPoint2 i) p).symm
  have hB0 : eval P0 B = 0 := by
    rw [hBDef, centeredUniversalForm, hEvalRename, eval_sub_initialPart_eq_zero δ _ hξ, map_zero]
  have hB1 : ∀ k, k ≠ i → eval P0 (pderiv k B) = 0 := by
    intro k hk
    rw [hBDef, centeredUniversalForm, pderiv_map, hEvalRename, eval_pderiv_sub_initialPart_eq_zero δ _ hξ hk, map_zero]
  have hSecondDeriv : ∀ l k, l ≠ i → k ≠ i → eval P0 (pderiv l (pderiv k B)) = rename some (hessianEntry i δ l k) := by
    intro l k hl hk
    rw [hBDef, centeredUniversalForm, pderiv_map, pderiv_map, hEvalRename, map_sub, map_sub,
      pderiv_pderiv_initialPart_eq_zero δ _ _ hl hk, sub_zero]
    rfl
  have hEulerSum : ∑ k, V k * eval P0 (pderiv k B) = 0 := Finset.sum_eq_zero fun k _ => by
    by_cases hk : k = i
    · rw [hk, hViZero, zero_mul]
    · rw [hB1 k hk, mul_zero]
  have e1 : s ^ 2 ∣ eval (shiftedChartPoint i u) B := by
    have h := first_order_taylor_mem_span_sq B P0 V s
    rw [Ideal.mem_span_singleton, hB0, hEulerSum, mul_zero, sub_zero, sub_zero] at h
    rwa [hP]
  have e2 : ∀ k, k ≠ i → s ∣ eval (shiftedChartPoint i u) (pderiv k B) := by
    intro k hk
    have h := eval_add_smul_sub_mem_span (pderiv k B) P0 V s
    rw [Ideal.mem_span_singleton, hB1 k hk, sub_zero] at h
    rwa [hP]
  have hDerivDvd : ∀ k, k ≠ i → s ^ 2 ∣ eval (shiftedChartPoint i u) (pderiv k B) -
      s * rename some (∑ l, (u l : UniversalCoeffRing) * hessianEntry i δ l k) := by
    intro k hk
    have h := first_order_taylor_mem_span_sq (pderiv k B) P0 V s
    have hsum : ∑ l, V l * eval P0 (pderiv l (pderiv k B)) =
        rename some (∑ l, (u l : UniversalCoeffRing) * hessianEntry i δ l k) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : l = i
      · rw [hl, hViZero, hu]; simp
      · rw [hSecondDeriv l k hl hk, map_mul, map_intCast]
    rw [Ideal.mem_span_singleton, hB1 k hk, sub_zero, hsum] at h
    rwa [hP]
  have hCubeDvd : s ^ 3 ∣ 2 * eval (shiftedChartPoint i u) B -
      s ^ 2 * rename some (∑ j, ∑ k, (u j : UniversalCoeffRing) * (u k : UniversalCoeffRing) * hessianEntry i δ j k) := by
    have h := second_order_taylor_mem_span_cube B P0 V s
    have hsum : ∑ j, ∑ k, V j * V k * eval P0 (pderiv j (pderiv k B)) =
        rename some (∑ j, ∑ k, (u j : UniversalCoeffRing) * (u k : UniversalCoeffRing) * hessianEntry i δ j k) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hj : j = i
      · rw [hj, hViZero, hu]; simp
      by_cases hk : k = i
      · rw [hk, hViZero, hu]; simp
      rw [hSecondDeriv j k hj hk, map_mul, map_mul, map_intCast, map_intCast]
    rw [Ideal.mem_span_singleton, hB0, hEulerSum, hsum] at h
    rw [hP]; simpa using h
  have hQ : ∑ j, V j * rename some (∑ l, (u l : UniversalCoeffRing) * hessianEntry i δ l j) =
      rename some (∑ j, ∑ k, (u j : UniversalCoeffRing) * (u k : UniversalCoeffRing) * hessianEntry i δ j k) := by
    simp only [V, Fin.sum_univ_three, map_add, map_mul, map_intCast]; ring
  have hAux := specialization_eval_universal_form (i := i) hδ hu
  refine ⟨?_, ?_, fun k hk => ⟨?_, ?_⟩⟩
  · rw [hAux, pow_two]
    refine dvd_add (dvd_neg.mpr (pow_two s ▸ e1)) (mul_dvd_mul_left s (Finset.dvd_sum fun j _ => ?_))
    by_cases hj : j = i
    · rw [hj, hu]; simp
    · exact dvd_mul_of_dvd_right (e2 j hj) _
  · have hsplit : 2 * universalShiftExt i δ u (eval (chartPoint2 i) (universalForm δ)) -
        s ^ 2 * rename some (∑ j, ∑ k, (u j : UniversalCoeffRing) * (u k : UniversalCoeffRing) * hessianEntry i δ j k) =
        -(2 * eval (shiftedChartPoint i u) B - s ^ 2 * rename some (∑ j, ∑ k, (u j : UniversalCoeffRing) * (u k : UniversalCoeffRing) * hessianEntry i δ j k)) +
        2 * s * ∑ j, V j * (eval (shiftedChartPoint i u) (pderiv j B) -
          s * rename some (∑ l, (u l : UniversalCoeffRing) * hessianEntry i δ l j)) := by
      rw [hAux, ← hQ]; simp only [Fin.sum_univ_three, V]; ring
    rw [hsplit]
    refine dvd_add (dvd_neg.mpr hCubeDvd) ?_
    rw [show s ^ 3 = s * s ^ 2 by ring, mul_comm 2 s, mul_assoc]
    refine mul_dvd_mul_left s (dvd_mul_of_dvd_right (Finset.dvd_sum fun j _ => ?_) _)
    by_cases hj : j = i
    · rw [hj, hViZero]; simp
    · exact dvd_mul_of_dvd_right (hDerivDvd j hj) _
  · rw [specialization_eval_partial hδ u hk]
    have := hDerivDvd k hk
    rw [show -eval (shiftedChartPoint i u) (pderiv k (centeredUniversalForm i δ)) + s * rename some (∑ l, (u l : UniversalCoeffRing) * hessianEntry i δ l k) =
      -(eval (shiftedChartPoint i u) (pderiv k B) - s * rename some (∑ l, (u l : UniversalCoeffRing) * hessianEntry i δ l k)) by ring]
    exact dvd_neg.mpr this
  · rw [specialization_eval_partial hδ u hk]
    exact dvd_neg.mpr (e2 k hk)


theorem first_order_syzygy_divisibility {W : Type*} [CommRing W] {s z0 a firstGram firstCoord3 topGram secondCoord2 H1 H2 c1 c2 : W}
    (h0 : z0 * a + (firstGram * firstCoord3 + topGram * secondCoord2) = 0) (m0 : s ^ 2 ∣ z0) (m1 : s ^ 2 ∣ firstGram + s * H1)
    (hSecondSq : s ^ 2 ∣ topGram + s * H2) (r1 : s ∣ firstCoord3 - c1) (r2 : s ∣ secondCoord2 - c2) :
    s ^ 2 ∣ s * (H1 * c1 + H2 * c2) := by
  have key : s * (H1 * c1 + H2 * c2) = z0 * a + ((firstGram + s * H1) * firstCoord3 - s * (H1 * (firstCoord3 - c1))) +
      ((topGram + s * H2) * secondCoord2 - s * (H2 * (secondCoord2 - c2))) := by linear_combination -h0
  have hs : s ^ 2 = s * s := pow_two s
  rw [key]
  refine dvd_add (dvd_add (dvd_mul_of_dvd_left m0 _) (dvd_sub (dvd_mul_of_dvd_left m1 _) ?_))
    (dvd_sub (dvd_mul_of_dvd_left hSecondSq _) ?_)
  · rw [hs]; exact mul_dvd_mul_left s (dvd_mul_of_dvd_right r1 _)
  · rw [hs]; exact mul_dvd_mul_left s (dvd_mul_of_dvd_right r2 _)

theorem second_order_syzygy_divisibility {W : Type*} [CommRing W]
    {s z0 a firstGram topGram hPowLe34 ad_mulVec_eq_zero ad_grade_two_one_eq_zero ad_grade_two_two_eq_zero Q H1 H2 c squareCoeffLeft crossCoeffLeft crossCoeffRight squareCoeffRight : W}
    (h0 : z0 * a + (firstGram * firstGram * hPowLe34 + firstGram * topGram * ad_mulVec_eq_zero + (topGram * firstGram * ad_grade_two_one_eq_zero + topGram * topGram * ad_grade_two_two_eq_zero)) = 0)
    (m0 : s ^ 3 ∣ 2 * z0 - s ^ 2 * Q) (m1 : s ^ 2 ∣ firstGram + s * H1) (hSecondSq : s ^ 2 ∣ topGram + s * H2)
    (n1 : s ∣ firstGram) (hSecondDvdS : s ∣ topGram) (hFirstSpec9 : s ∣ a - c) (hFirst13 : s ∣ hPowLe34 - squareCoeffLeft) (hCrossLeft : s ∣ ad_mulVec_eq_zero - crossCoeffLeft)
    (hCrossRight : s ∣ ad_grade_two_one_eq_zero - crossCoeffRight) (hDiagEntry : s ∣ ad_grade_two_two_eq_zero - squareCoeffRight) :
    s ^ 3 ∣ s ^ 2 * (Q * c + 2 * (H1 * H1 * squareCoeffLeft + H1 * H2 * crossCoeffLeft + H2 * H1 * crossCoeffRight + H2 * H2 * squareCoeffRight)) := by
  have hDvdMulSqLeft : ∀ {x y : W}, s ^ 2 ∣ x → s ∣ y → s ^ 3 ∣ x * y := fun hx hy => by
    rw [pow_succ]; exact mul_dvd_mul hx hy
  have hDvdMulSqRight : ∀ {x y : W}, s ∣ x → s ^ 2 ∣ y → s ^ 3 ∣ x * y := fun hx hy => by
    rw [pow_succ']; exact mul_dvd_mul hx hy
  have term : ∀ {firstValue secondValue jetSpace secondJet b β : W}, s ^ 2 ∣ firstValue + s * jetSpace → s ^ 2 ∣ secondValue + s * secondJet → s ∣ secondValue → s ∣ b - β →
      s ^ 3 ∣ -((firstValue + s * jetSpace) * (secondValue * b)) + s * (jetSpace * ((secondValue + s * secondJet) * b)) -
        s ^ 2 * (jetSpace * secondJet * (b - β)) := by
    intro firstValue secondValue jetSpace secondJet b β hj hk hbSpec hBetaSpec
    refine dvd_sub (dvd_add (dvd_neg.mpr (hDvdMulSqLeft hj (dvd_mul_of_dvd_left hbSpec _)))
      (hDvdMulSqRight (dvd_refl s) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hk _) _))) ?_
    exact hDvdMulSqLeft (dvd_refl _) (dvd_mul_of_dvd_right hBetaSpec _)
  have key : s ^ 2 * (Q * c + 2 * (H1 * H1 * squareCoeffLeft + H1 * H2 * crossCoeffLeft + H2 * H1 * crossCoeffRight + H2 * H2 * squareCoeffRight)) =
      (-((2 * z0 - s ^ 2 * Q) * a) - s ^ 2 * (Q * (a - c))) +
      2 * ((-((firstGram + s * H1) * (firstGram * hPowLe34)) + s * (H1 * ((firstGram + s * H1) * hPowLe34)) - s ^ 2 * (H1 * H1 * (hPowLe34 - squareCoeffLeft))) +
        (-((firstGram + s * H1) * (topGram * ad_mulVec_eq_zero)) + s * (H1 * ((topGram + s * H2) * ad_mulVec_eq_zero)) - s ^ 2 * (H1 * H2 * (ad_mulVec_eq_zero - crossCoeffLeft))) +
        (-((topGram + s * H2) * (firstGram * ad_grade_two_one_eq_zero)) + s * (H2 * ((firstGram + s * H1) * ad_grade_two_one_eq_zero)) - s ^ 2 * (H2 * H1 * (ad_grade_two_one_eq_zero - crossCoeffRight))) +
        (-((topGram + s * H2) * (topGram * ad_grade_two_two_eq_zero)) + s * (H2 * ((topGram + s * H2) * ad_grade_two_two_eq_zero)) - s ^ 2 * (H2 * H2 * (ad_grade_two_two_eq_zero - squareCoeffRight)))) := by
    linear_combination 2 * h0
  rw [key]
  refine dvd_add (dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_left m0 _)) (hDvdMulSqLeft (dvd_refl _) (dvd_mul_of_dvd_right hFirstSpec9 _)))
    (dvd_mul_of_dvd_right (dvd_add (dvd_add (dvd_add (term m1 m1 n1 hFirst13) (term m1 hSecondSq hSecondDvdS hCrossLeft))
      (term hSecondSq m1 n1 hCrossRight)) (term hSecondSq hSecondSq hSecondDvdS hDiagEntry)) _)

theorem sum_single_two_eq (i : Fin 3) (x y : ℤ) (u : Fin 3 → ℤ)
    (hu : u = Pi.single (i + 1) x + Pi.single (i + 2) y) (f : Fin 3 → UniversalCoeffRing) :
    ∑ l, (u l : UniversalCoeffRing) * f l = x * f (i + 1) + y * f (i + 2) := by
  subst hu
  simp [Pi.single_apply, add_mul, Finset.sum_add_distrib]

theorem double_sum_single_add_fin3 (i : Fin 3) (x y : ℤ) (u : Fin 3 → ℤ)
    (hu : u = Pi.single (i + 1) x + Pi.single (i + 2) y) (f : Fin 3 → Fin 3 → UniversalCoeffRing) :
    ∑ j, ∑ k, (u j : UniversalCoeffRing) * (u k : UniversalCoeffRing) * f j k =
      x * (x * f (i + 1) (i + 1) + y * f (i + 1) (i + 2)) +
        y * (x * f (i + 2) (i + 1) + y * f (i + 2) (i + 2)) := by
  simp only [mul_assoc, ← Finset.mul_sum, sum_single_two_eq i x y u hu]

theorem universal_discriminant_quad_decomp {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ)
    (hΔ : IsPlaneDiscriminant δ Δ) (i : Fin 3) :
    ∃ (a : UniversalCoeffRing) (b : Fin 3 → Fin 3 → UniversalCoeffRing),
      coeffInvariant Δ (universalForm δ) = eval (chartPoint2 i) (universalForm δ) * a +
        ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), ∑ k ∈ ({i}ᶜ : Finset (Fin 3)),
          eval (chartPoint2 i) (pderiv j (universalForm δ)) * eval (chartPoint2 i) (pderiv k (universalForm δ)) * b j k ∧
      ∀ l ∈ ({i}ᶜ : Finset (Fin 3)), ∀ m ∈ ({i}ᶜ : Finset (Fin 3)),
        (if l = m then a else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)),
          (b l j + b j l) * eval (chartPoint2 i) (pderiv m (pderiv j (universalForm δ))) ∈ singularIdeal i δ := by
  have hδ1 : 1 ≤ δ := by omega
  have hδ2 : 2 ≤ δ := by omega
  have hj1 : i + 1 ≠ i := by fin_cases i <;> decide
  have hj2 : i + 2 ≠ i := by fin_cases i <;> decide
  have h12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  have hui : ∀ x y : ℤ, (Pi.single (i + 1) x + Pi.single (i + 2) y : Fin 3 → ℤ) i = 0 := by
    intro x y; simp [hj1.symm, hj2.symm]
  have hD : coeffInvariant Δ (universalForm δ) ∈ singularIdeal i δ := by
    have h := sub_singularProj_mem_singularIdeal i δ (coeffInvariant Δ (universalForm δ))
    rwa [singularProj_discriminant_eq_zero hδ1 hΔ, sub_zero] at h
  obtain ⟨a, b, hab⟩ := exists_decomp_of_mem_singularIdeal hD
  rw [sum_compl_singleton_fin3] at hab
  have first : ∀ x y : ℤ,
      ((x : UniversalCoeffRing) * hessianEntry i δ (i + 1) (i + 1) + y * hessianEntry i δ (i + 2) (i + 1)) * universalShift i δ (b (i + 1)) +
      ((x : UniversalCoeffRing) * hessianEntry i δ (i + 1) (i + 2) + y * hessianEntry i δ (i + 2) (i + 2)) * universalShift i δ (b (i + 2)) = 0 := by
    intro x y
    set u : Fin 3 → ℤ := Pi.single (i + 1) x + Pi.single (i + 2) y with huDef
    have hu : u i = 0 := hui x y
    obtain ⟨m0, -, hSecondSq⟩ := jet_divisibility_universalForm hδ1 hu
    have h0 := specialization_discriminant_eq_zero hδ1 hΔ hu
    rw [hab] at h0
    simp only [map_add, map_mul] at h0
    have r1 := specialization_sub_mem_parameter_ideal i δ u (b (i + 1))
    have r2 := specialization_sub_mem_parameter_ideal i δ u (b (i + 2))
    rw [Ideal.mem_span_singleton] at r1 r2
    have hd := first_order_syzygy_divisibility h0 m0 (hSecondSq _ hj1).1 (hSecondSq _ hj2).1 r1 r2
    have h := eq_zero_of_pow_succ_dvd (n := 1) (E := (∑ l, (u l : UniversalCoeffRing) * hessianEntry i δ l (i + 1)) * universalShift i δ (b (i + 1)) +
      (∑ l, (u l : UniversalCoeffRing) * hessianEntry i δ l (i + 2)) * universalShift i δ (b (i + 2))) (by
        rw [pow_one, map_add, map_mul, map_mul]; exact hd)
    rwa [sum_single_two_eq i x y u huDef, sum_single_two_eq i x y u huDef] at h
  have hsym : hessianEntry i δ (i + 2) (i + 1) = hessianEntry i δ (i + 1) (i + 2) := by
    simp only [hessianEntry]; rw [pderiv_comm5]
  have hDetAux := universal_hessian_det_ne_zero i hδ2
  change hessianEntry i δ (i + 1) (i + 1) * hessianEntry i δ (i + 2) (i + 2) -
    hessianEntry i δ (i + 1) (i + 2) * hessianEntry i δ (i + 2) (i + 1) ≠ 0 at hDetAux
  have hFirstOneZero := first 1 0
  have hFirstZeroOne := first 0 1
  push_cast at hFirstOneZero hFirstZeroOne
  have hb1 : universalShift i δ (b (i + 1)) = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left hDetAux
    linear_combination hessianEntry i δ (i + 2) (i + 2) * hFirstOneZero - hessianEntry i δ (i + 1) (i + 2) * hFirstZeroOne
  have hb2 : universalShift i δ (b (i + 2)) = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left hDetAux
    linear_combination hessianEntry i δ (i + 1) (i + 1) * hFirstZeroOne - hessianEntry i δ (i + 2) (i + 1) * hFirstOneZero
  have hm1 : b (i + 1) ∈ singularIdeal i δ := by
    have h := sub_singularProj_mem_singularIdeal i δ (b (i + 1)); rwa [hb1, sub_zero] at h
  have hbMem : b (i + 2) ∈ singularIdeal i δ := by
    have h := sub_singularProj_mem_singularIdeal i δ (b (i + 2)); rwa [hb2, sub_zero] at h
  obtain ⟨hAlphaFst, hBetaBoundFst, hBetaLeFst⟩ := exists_decomp_of_mem_singularIdeal hm1
  obtain ⟨hAlpha, hBetaBound, hBetaLower⟩ := exists_decomp_of_mem_singularIdeal hbMem
  rw [sum_compl_singleton_fin3] at hBetaLeFst hBetaLower
  obtain ⟨a', b', hDecomp⟩ : ∃ (a' : UniversalCoeffRing) (b' : Fin 3 → Fin 3 → UniversalCoeffRing),
      coeffInvariant Δ (universalForm δ) = eval (chartPoint2 i) (universalForm δ) * a' +
        ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), ∑ k ∈ ({i}ᶜ : Finset (Fin 3)),
          eval (chartPoint2 i) (pderiv j (universalForm δ)) * eval (chartPoint2 i) (pderiv k (universalForm δ)) * b' j k := by
    refine ⟨a + eval (chartPoint2 i) (pderiv (i + 1) (universalForm δ)) * hAlphaFst +
      eval (chartPoint2 i) (pderiv (i + 2) (universalForm δ)) * hAlpha,
      fun j k => if j = i + 1 then hBetaBoundFst k else hBetaBound k, ?_⟩
    simp only [sum_compl_singleton_fin3, h12.symm, ↓reduceIte]
    rw [hab, hBetaLeFst, hBetaLower]; ring
  refine ⟨a', b', hDecomp, ?_⟩
  have second : ∀ x y : ℤ,
      ((x : UniversalCoeffRing) * (x * hessianEntry i δ (i + 1) (i + 1) + y * hessianEntry i δ (i + 1) (i + 2)) +
        y * (x * hessianEntry i δ (i + 2) (i + 1) + y * hessianEntry i δ (i + 2) (i + 2))) * universalShift i δ a' +
      2 * (((x : UniversalCoeffRing) * hessianEntry i δ (i + 1) (i + 1) + y * hessianEntry i δ (i + 2) (i + 1)) *
          ((x : UniversalCoeffRing) * hessianEntry i δ (i + 1) (i + 1) + y * hessianEntry i δ (i + 2) (i + 1)) * universalShift i δ (b' (i + 1) (i + 1)) +
        ((x : UniversalCoeffRing) * hessianEntry i δ (i + 1) (i + 1) + y * hessianEntry i δ (i + 2) (i + 1)) *
          ((x : UniversalCoeffRing) * hessianEntry i δ (i + 1) (i + 2) + y * hessianEntry i δ (i + 2) (i + 2)) * universalShift i δ (b' (i + 1) (i + 2)) +
        ((x : UniversalCoeffRing) * hessianEntry i δ (i + 1) (i + 2) + y * hessianEntry i δ (i + 2) (i + 2)) *
          ((x : UniversalCoeffRing) * hessianEntry i δ (i + 1) (i + 1) + y * hessianEntry i δ (i + 2) (i + 1)) * universalShift i δ (b' (i + 2) (i + 1)) +
        ((x : UniversalCoeffRing) * hessianEntry i δ (i + 1) (i + 2) + y * hessianEntry i δ (i + 2) (i + 2)) *
          ((x : UniversalCoeffRing) * hessianEntry i δ (i + 1) (i + 2) + y * hessianEntry i δ (i + 2) (i + 2)) * universalShift i δ (b' (i + 2) (i + 2))) = 0 := by
    intro x y
    set u : Fin 3 → ℤ := Pi.single (i + 1) x + Pi.single (i + 2) y with huDef
    have hu : u i = 0 := hui x y
    obtain ⟨-, m1, hSecondSq⟩ := jet_divisibility_universalForm hδ1 hu
    have h0 := specialization_discriminant_eq_zero hδ1 hΔ hu
    rw [hDecomp] at h0
    simp only [sum_compl_singleton_fin3, map_add, map_mul] at h0
    have hFirstSpec9 := specialization_sub_mem_parameter_ideal i δ u a'
    have hFirst13 := specialization_sub_mem_parameter_ideal i δ u (b' (i + 1) (i + 1))
    have hCrossLeft := specialization_sub_mem_parameter_ideal i δ u (b' (i + 1) (i + 2))
    have hCrossRight := specialization_sub_mem_parameter_ideal i δ u (b' (i + 2) (i + 1))
    have hDiagEntry := specialization_sub_mem_parameter_ideal i δ u (b' (i + 2) (i + 2))
    rw [Ideal.mem_span_singleton] at hFirstSpec9 hFirst13 hCrossLeft hCrossRight hDiagEntry
    have hd := second_order_syzygy_divisibility h0 m1 (hSecondSq _ hj1).1 (hSecondSq _ hj2).1 (hSecondSq _ hj1).2 (hSecondSq _ hj2).2 hFirstSpec9 hFirst13 hCrossLeft hCrossRight hDiagEntry
    have h := eq_zero_of_pow_succ_dvd (n := 2)
      (E := (∑ j, ∑ k, (u j : UniversalCoeffRing) * (u k : UniversalCoeffRing) * hessianEntry i δ j k) * universalShift i δ a' +
        2 * ((∑ l, (u l : UniversalCoeffRing) * hessianEntry i δ l (i + 1)) * (∑ l, (u l : UniversalCoeffRing) * hessianEntry i δ l (i + 1)) *
              universalShift i δ (b' (i + 1) (i + 1)) +
            (∑ l, (u l : UniversalCoeffRing) * hessianEntry i δ l (i + 1)) * (∑ l, (u l : UniversalCoeffRing) * hessianEntry i δ l (i + 2)) *
              universalShift i δ (b' (i + 1) (i + 2)) +
            (∑ l, (u l : UniversalCoeffRing) * hessianEntry i δ l (i + 2)) * (∑ l, (u l : UniversalCoeffRing) * hessianEntry i δ l (i + 1)) *
              universalShift i δ (b' (i + 2) (i + 1)) +
            (∑ l, (u l : UniversalCoeffRing) * hessianEntry i δ l (i + 2)) * (∑ l, (u l : UniversalCoeffRing) * hessianEntry i δ l (i + 2)) *
              universalShift i δ (b' (i + 2) (i + 2)))) (by
        simp only [map_add, map_mul, map_ofNat]; exact hd)
    rwa [double_sum_single_add_fin3 i x y u huDef, sum_single_two_eq i x y u huDef,
      sum_single_two_eq i x y u huDef] at h
  have hSecondOneZero := second 1 0
  have hSecondZeroOne := second 0 1
  have hSecondOneOne := second 1 1
  push_cast at hSecondOneZero hSecondZeroOne hSecondOneOne
  rw [hsym] at hSecondOneZero hSecondZeroOne hSecondOneOne hDetAux
  have hM : hessianEntry i δ (i + 1) (i + 1) * ((universalShift i δ (b' (i + 1) (i + 1)) + universalShift i δ (b' (i + 1) (i + 1))) *
        hessianEntry i δ (i + 1) (i + 2) + (universalShift i δ (b' (i + 1) (i + 2)) + universalShift i δ (b' (i + 2) (i + 1))) *
        hessianEntry i δ (i + 2) (i + 2)) +
      hessianEntry i δ (i + 1) (i + 2) * (universalShift i δ a' + (universalShift i δ (b' (i + 2) (i + 1)) + universalShift i δ (b' (i + 1) (i + 2))) *
        hessianEntry i δ (i + 1) (i + 2) + (universalShift i δ (b' (i + 2) (i + 2)) + universalShift i δ (b' (i + 2) (i + 2))) *
        hessianEntry i δ (i + 2) (i + 2)) = 0 := by
    have h2 : (2 : UniversalCoeffRing) * (hessianEntry i δ (i + 1) (i + 1) * ((universalShift i δ (b' (i + 1) (i + 1)) + universalShift i δ (b' (i + 1) (i + 1))) *
        hessianEntry i δ (i + 1) (i + 2) + (universalShift i δ (b' (i + 1) (i + 2)) + universalShift i δ (b' (i + 2) (i + 1))) *
        hessianEntry i δ (i + 2) (i + 2)) +
      hessianEntry i δ (i + 1) (i + 2) * (universalShift i δ a' + (universalShift i δ (b' (i + 2) (i + 1)) + universalShift i δ (b' (i + 1) (i + 2))) *
        hessianEntry i δ (i + 1) (i + 2) + (universalShift i δ (b' (i + 2) (i + 2)) + universalShift i δ (b' (i + 2) (i + 2))) *
        hessianEntry i δ (i + 2) (i + 2))) = 0 := by
      linear_combination hSecondOneOne - hSecondOneZero - hSecondZeroOne
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hcompl : ∀ l : Fin 3, l ≠ i → l = i + 1 ∨ l = i + 2 := by fin_cases i <;> decide
  have hh : ∀ m j, eval (chartPoint2 i) (pderiv m (pderiv j (universalForm δ))) = hessianEntry i δ m j := fun _ _ => rfl
  intro l hl m hm
  rw [Finset.mem_compl, Finset.mem_singleton] at hl hm
  have hX := sub_singularProj_mem_singularIdeal i δ ((if l = m then a' else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)),
    (b' l j + b' j l) * eval (chartPoint2 i) (pderiv m (pderiv j (universalForm δ))))
  suffices hz : universalShift i δ ((if l = m then a' else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)),
      (b' l j + b' j l) * eval (chartPoint2 i) (pderiv m (pderiv j (universalForm δ)))) = 0 by
    rwa [hz, sub_zero] at hX
  rw [map_add, map_sum, apply_ite (universalShift i δ), map_zero, sum_compl_singleton_fin3]
  simp only [map_mul, map_add]
  rw [singularProj_hessian_entry hδ1 hm hj1, singularProj_hessian_entry hδ1 hm hj2, hh, hh]
  rcases hcompl l hl with rfl | rfl <;> rcases hcompl m hm with rfl | rfl
  · rw [ite_eq_left rfl]
    refine (mul_eq_zero.mp ?_).resolve_left hDetAux
    linear_combination hessianEntry i δ (i + 2) (i + 2) * hSecondOneZero - hessianEntry i δ (i + 1) (i + 2) * hM
  · rw [ite_eq_right h12, hsym]
    refine (mul_eq_zero.mp ?_).resolve_left hDetAux
    linear_combination hessianEntry i δ (i + 2) (i + 2) * hM - hessianEntry i δ (i + 1) (i + 2) * hSecondZeroOne
  · rw [ite_eq_right h12.symm]
    refine (mul_eq_zero.mp ?_).resolve_left hDetAux
    linear_combination hessianEntry i δ (i + 1) (i + 1) * hM - hessianEntry i δ (i + 1) (i + 2) * hSecondOneZero
  · rw [ite_eq_left rfl, hsym]
    refine (mul_eq_zero.mp ?_).resolve_left hDetAux
    linear_combination hessianEntry i δ (i + 1) (i + 1) * hSecondZeroOne - hessianEntry i δ (i + 1) (i + 2) * hM

end Construction23

end ArithmeticCore.MilnorWood2.PlaneCurveHeights
