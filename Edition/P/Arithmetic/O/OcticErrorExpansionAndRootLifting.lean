/- Reading edition
Expands the octic equation using two approximate quadratics, bounds selected coefficients,
and obtains eighth roots of −1 approximating the quadratic parameters.
-/

import P.Arithmetic.C.CoupledQuadraticPowerReductions
import P.Arithmetic.C.CharacteristicTwoCoefficientExtraction

noncomputable section
namespace ArithmeticCore.GaussNorm
open ArithmeticCore.ValuationComplexes

theorem octic_expansion_with_weighted_errors {B : Type} [CommRing B] {w p q k l r s a c t X Y D : B} (h2 : w ^ 8 = 2)
    (ha : a ^ 2 + k * t ^ 2 - w ^ 2 * p * c = w ^ 14 * r) (hc : c ^ 2 + l - w ^ 2 * q * (a * t) = w ^ 14 * s)
    (e : a ^ 8 + 1 = t ^ 8 + c ^ 8) (hX : X = p ^ 4 - l ^ 2) (hY : Y = q ^ 4 - k ^ 2) (hD : D = k * p ^ 2 - l * q ^ 2) :
    ∃ W₁ W₂ W₃ schemeFour, -(k ^ 4 + 1 + w ^ 8 * k ^ 2 * Y) * t ^ 8 + (l ^ 4 + 1 + w ^ 8 * l ^ 2 * X) +
      -(w ^ 12 * (3 * k * l + p ^ 2 * q ^ 2) * D) * t ^ 4 + -(q * (w ^ 14 * (p ^ 2 * Y - w ^ 8 * k * D))) * (a * t ^ 5) +
      w ^ 18 * k * p * Y * (c * t ^ 6) + -(w ^ 18 * l * q * X) * (a * t) +
      p * (w ^ 14 * (q ^ 2 * X + w ^ 8 * l * D)) * (c * t ^ 2) + -(p * q * (w ^ 24 * D)) * (a * c * t ^ 3) =
      -(w ^ 26 * (Y * W₁ + X * W₂) + w ^ 34 * D * W₃ + w ^ 36 * schemeFour) := by
  subst hX hY hD
  refine ⟨-c*p*r*t^4*w^6 + k*r*t^6*w^4 - p^2*s*t^4, a*q*s*t*w^6 - l*s*w^4 + q^2*r*t^2, k*s*t^4 + l*r*t^2,
    3*k^2*r^2*t^4 - 3*l^2*s^2 + p*(3*c*l*q^2*s*t^2 + p*(-3*a*k*q*r*t^3 + p*(-c*k*s*t^2 - c*l*r +
      p*s^2))) + q^3*(a*k*s*t^5 + a*l*r*t^3 - q*r^2*t^4) + w^2*(p*(a*c*p^2*q*r*t - a*c*q^3*s*t^3) +
      w^2*(p*(c*k^2*r*t^4 - 3*l*p*r^2) + q*(-a*l^2*s*t + 3*k*q*s^2*t^4) + w^2*(-k*l*q^2*s*t^4 +
      p*(-3*c*q^2*s^2*t^2 + p*(3*a*q*r^2*t + k*l*r*t^2)) + w^4*(3*a*l*q*s^2*t - 3*c*k*p*r^2*t^2 +
      w^2*(-3*k*p^2*r*s*t^2 + 3*l*q^2*r*s*t^2 + w^2*(-a*q^3*r*s*t^3 + c*p^3*r*s + w^4*(3*p^2*r^2*s -
      3*q^2*r*s^2*t^2 + w^2*(r^4 - s^4 + w^2*(-k*r^3*t^2 + l*s^3 + w^2*(-a*q*s^3*t + c*p*r^3)))))))))), ?_⟩
  have h1 := StructuralData.reduce_a_pow_eight (a := a) (c := c) (A := -k * t ^ 2 + w ^ 14 * r) (B := -l + w ^ 14 * s) (x := w ^ 2 * p)
    (y := w ^ 2 * q) (b := t) (d := 1) (by linear_combination ha) (by linear_combination hc)
  have h3 := StructuralData.reduce_c_pow_eight (a := a) (c := c) (A := -k * t ^ 2 + w ^ 14 * r) (B := -l + w ^ 14 * s) (x := w ^ 2 * p)
    (y := w ^ 2 * q) (b := t) (d := 1) (by linear_combination ha) (by linear_combination hc)
  linear_combination e - h1 + h3 - (-k^4*t^8 + l^4 + w^2*(-2*a*l^3*q*t + 2*c*k^3*p*t^6 + w^2*(3*k^2*l*p^2*t^4 - 3*k*l^2*q^2*t^4 +
      w^2*(2*a*k*l*q^3*t^5 + p*(3*c*l^2*q^2*t^2 + p*(-3*a*k^2*q*t^5 - 2*c*k*l*p*t^2)) + w^2*(p*(2*a*c*k*p^2*q*t^3 -
      2*a*c*l*q^3*t^3) + w^2*(-a*l^3*q*t + p*(a*l*p^3*q*t + c*k^3*t^6 - c*k*q^4*t^6) + w^4*(a*k*l*q^3*t^5 +
      2*k^3*r*t^6 - 2*l^3*s + p*(c*l^2*q^2*t^2 + p*(-a*k^2*q*t^5 - c*k*l*p*t^2)) + w^2*(6*a*l^2*q*s*t +
      p*(a*c*k*p^2*q*t^3 - a*c*l*q^3*t^3 - 6*c*k^2*r*t^4) + w^2*(p^2*(-3*k^2*s*t^4 - 6*k*l*r*t^2) +
      q^2*(6*k*l*s*t^4 + 3*l^2*r*t^2) + w^2*(p*(-6*c*l*q^2*s*t^2 + p*(6*a*k*q*r*t^3 + p*(2*c*k*s*t^2 +
      2*c*l*r))) + q^3*(-2*a*k*s*t^5 - 2*a*l*r*t^3) + w^2*(k^3*r*t^6 - k*q^4*r*t^6 - l^3*s + p*(2*a*c*q^3*s*t^3 +
      p^2*(-2*a*c*q*r*t + l*p*s)) + w^2*(3*a*l^2*q*s*t + p*(-a*p^3*q*s*t - 3*c*k^2*r*t^4 + c*q^4*r*t^4) +
      w^2*(p^2*(-k^2*s*t^4 - 3*k*l*r*t^2) + q^2*(3*k*l*s*t^4 + l^2*r*t^2) + w^2*(-3*k^2*r^2*t^4 +
      3*l^2*s^2 + p*(-3*c*l*q^2*s*t^2 + p*(3*a*k*q*r*t^3 + p*(c*k*s*t^2 + c*l*r))) + q^3*(-a*k*s*t^5 -
      a*l*r*t^3) + w^2*(-6*a*l*q*s^2*t + p*(-a*c*p^2*q*r*t + a*c*q^3*s*t^3 + 6*c*k*r^2*t^2) +
      w^2*(p*(-c*k^2*r*t^4 + p*r*(6*k*s*t^2 + 3*l*r)) + q*(a*l^2*s*t + q*(-3*k*s^2*t^4 - 6*l*r*s*t^2)) +
      w^2*(p*(3*c*q^2*s^2*t^2 + p*(-3*a*q*r^2*t - 2*c*p*r*s - k*l*r*t^2)) + q^2*(2*a*q*r*s*t^3 +
      k*l*s*t^4) + w^4*(-3*a*l*q*s^2*t + 3*c*k*p*r^2*t^2 + w^2*(3*k*p^2*r*s*t^2 - 3*l*q^2*r*s*t^2 +
      w^2*(a*q^3*r*s*t^3 - c*p^3*r*s + 2*k*r^3*t^2 - 2*l*s^3 + w^2*(2*a*q*s^3*t - 2*c*p*r^3 +
      w^2*(-3*p^2*r^2*s + 3*q^2*r*s^2*t^2 + w^4*(k*r^3*t^2 - l*s^3 + w^2*(a*q*s^3*t - c*p*r^3)))))))))))))))))))))))) * h2
theorem CharTwoValuedField.horner_growth_and_coeffs_eq_zero {κ : Type} [Field κ] {G : CharTwoValuedField κ} {t : κ} (ht : t ∉ G.C) (L : List κ) (h : ∀ x ∈ L, x ∈ G.C) :
    G.H t L.length (L.foldr (fun c x => c + t * x) 0) ∧ (L.foldr (fun c x => c + t * x) 0 = 0 → ∀ x ∈ L, x = 0) := by
  induction L with
  | nil => exact ⟨CharTwoValuedField.H.constant_mem (zero_mem _), fun _ _ h => nomatch h⟩
  | cons c L ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨h1, h3⟩ := ih h.2
    refine ⟨((CharTwoValuedField.H.constant_mem h.1).add (CharTwoValuedField.H.encoding_of_combined_input.mul h1)).mono (by simp [add_comm]), fun e => ?_⟩
    rw [List.foldr_cons] at e
    obtain ⟨b1, b2⟩ := CharTwoValuedField.zero' ht h.1 h1 (by c2 G.two, e)
    exact List.forall_mem_cons.2 ⟨b1, h3 b2⟩

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [HasAttainedConstantBound K t]
local notation "T" => encoding_of_combined_input K t
theorem IsConstant.val_le_of_mul_le {c f g : nuUnitBall K t} (h : IsConstant c) (h0 : c ≠ 0) (a : o153732 (c * f) ≤ o153732 (c * g)) : o153732 f ≤ o153732 g :=
  le_of_not_gt fun b => a.not_gt (h.up h0 b)
theorem IsConstant.val_mul_le_mul {c f g : nuUnitBall K t} (h : IsConstant c) (a : o153732 f ≤ o153732 g) : o153732 (c * f) ≤ o153732 (c * g) := by
  rw [h.size_mul3, h.size_mul3]; exact mul_le_mul_of_nonneg_left a (val_nonneg2 _)
theorem IsConstant.val_mul_of_val_eq_one {c : nuUnitBall K t} (h : IsConstant c) (h1 : o153732 c = 1) (g : nuUnitBall K t) : o153732 (c * g) = o153732 g := by rw [h.size_mul3, h1, one_mul]
theorem CurveData.coefficient_bounds (C : CurveData K t) {μ a b ρ hC8Le c0 slotLabels n_pos hSBound5 x1 topGram xz : nuUnitBall K t} (hMuAux : IsConstant μ) (hMuPos2 : μ ≠ 0) (hμ : o153732 μ < 1)
    (hz : C.z = 1 + μ * a) (hx : C.x = T + μ * b) (ha : o153732 (a - (1 + T)) < 1) (hb : o153732 (b - (1 + T)) < 1)
    (hMulLe33 : IsConstant hC8Le) (h0 : IsConstant c0) (h4 : IsConstant slotLabels) (h5 : IsConstant n_pos) (h6 : IsConstant hSBound5) (h1 : IsConstant x1) (h2 : IsConstant topGram) (h3 : IsConstant xz)
    (h : o153732 (hC8Le * T ^ 8 + c0 + slotLabels * T ^ 4 + n_pos * (C.x * T ^ 5) + hSBound5 * (C.z * T ^ 6) + x1 * (C.x * T) +
      topGram * (C.z * T ^ 2) + xz * (C.x * C.z * T ^ 3)) ≤ o153732 (μ * ρ)) :
    o153732 hC8Le ≤ o153732 ρ ∧ o153732 c0 ≤ o153732 ρ ∧ o153732 n_pos ≤ o153732 ρ ∧ o153732 topGram ≤ o153732 ρ ∧ o153732 xz ≤ o153732 ρ := by
  obtain ⟨R, -⟩ := C.red [] trivial
  have all : ∀ {P : Fin 8 → Prop}, P 0 → P 1 → P 2 → P 3 → P 4 → P 5 → P 6 → P 7 → ∀ i, P i :=
    fun a0 a1 a2 a3 hMulLeftLe hHeightMul hGrowth10 a7 i => by
      fin_cases i
      exacts [a0, a1, a2, a3, hMulLeftLe, hHeightMul, hGrowth10, a7]
  have key := fun i => (constant_size_le_sum_of_independent R ![T ^ 8, 1, T ^ 4, C.z * T ^ 6, C.z * T ^ 2, (b - a * T) * T ^ 5, (b - a * T) * T,
    (a * T + b + μ * a * b) * T ^ 3] R.root (fun y m e => by
      rw [Fin.sum_univ_eight] at e
      have e' : y 0 * R.ρ _ (T ^ 8) + y 1 * R.ρ _ 1 + y 2 * R.ρ _ (T ^ 4) + y 3 * R.ρ _ (C.z * T ^ 6) +
        y 4 * R.ρ _ (C.z * T ^ 2) + y 5 * R.ρ _ ((b - a * T) * T ^ 5) + y 6 * R.ρ _ ((b - a * T) * T) +
        y 7 * R.ρ _ ((a * T + b + μ * a * b) * T ^ 3) = 0 := e
      have a1 := R.z ha R.root
      have a2 := R.z hb R.root
      rw [hz] at e'
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at e' a1 a2
      rw [R.z hμ, sub_eq_zero.1 a1, sub_eq_zero.1 a2] at e'
      have b1 := (CharTwoValuedField.horner_growth_and_coeffs_eq_zero (R.reduced_theta_diff_mem_constants R.root) [y 1, y 6, y 4, y 6 + y 7, y 2, y 5 + y 7, y 3, y 5, y 0] (by
        simp only [List.forall_mem_cons]
        exact ⟨m 1, m 6, m 4, add_mem (m 6) (m 7), m 2, add_mem (m 5) (m 7), m 3, m 5, m 0, fun _ h => nomatch h⟩)).2 (by
        simp only [List.foldr]
        c2 (R.G R.root).two, e')
      simp only [List.forall_mem_cons] at b1
      obtain ⟨b1, hFirstBound, first_construction_cost_le_size, hSecondBound, b2, -, first_index_card_le_two_pow_T, first_size_le_two_pow_T, prodB, -⟩ := b1
      exact all prodB b1 b2 first_index_card_le_two_pow_T first_construction_cost_le_size first_size_le_two_pow_T hFirstBound (by rwa [hFirstBound, zero_add] at hSecondBound))
    ![hC8Le, c0, slotLabels + xz, hSBound5 + n_pos, topGram + x1, μ * n_pos, μ * x1, μ * xz]
    (all hMulLe33 h0 (h4.add h3) (h6.add h5) (h2.add h1) (hMuAux.mul h5) (hMuAux.mul h1) (hMuAux.mul h3)) i).trans
    ((congrArg o153732 (by
      rw [Fin.sum_univ_eight]
      show hC8Le * T ^ 8 + c0 * 1 + (slotLabels + xz) * T ^ 4 + (hSBound5 + n_pos) * (C.z * T ^ 6) + (topGram + x1) * (C.z * T ^ 2) +
        μ * n_pos * ((b - a * T) * T ^ 5) + μ * x1 * ((b - a * T) * T) + μ * xz * ((a * T + b + μ * a * b) * T ^ 3) = _
      rw [hx, hz]; ring)).trans_le h)
  have hFirstTerm : o153732 (topGram + x1) ≤ o153732 (μ * ρ) := key 4
  exact ⟨(key 0).trans (size_mul_le_right _ _), (key 1).trans (size_mul_le_right _ _), hMuAux.val_le_of_mul_le hMuPos2 (key 5),
    (congrArg o153732 (by ring)).trans_le (size_sub_le2 (hFirstTerm.trans (size_mul_le_right _ _)) (hMuAux.val_le_of_mul_le hMuPos2 (key 6))), hMuAux.val_le_of_mul_le hMuPos2 (key 7)⟩
theorem val_eq_one_of_pow_eq_one {c : nuUnitBall K t} {n : ℕ} (hn : n ≠ 0) (h : c ^ n = 1) : o153732 c = 1 :=
  (pow_eq_one_iff_of_nonneg (val_nonneg2 c) hn).1 (by rw [← size_pow, h, size_one4])
theorem CurveData.exists_sqrt_close (C : CurveData K t) {u c r : nuUnitBall K t} (hAdmissible4 : IsConstant u) (cc : IsConstant c) (h1 : o153732 c = 1)
    (h : o153732 (u ^ 2 - c ^ 2) ≤ o153732 (2 * r)) : ∃ d, IsConstant d ∧ d ^ 2 = c ^ 2 ∧ o153732 (u - d) ≤ o153732 r := by
  have key : ∀ d, IsConstant d → d ^ 2 = c ^ 2 → o153732 (2 : nuUnitBall K t) ≤ o153732 (u + d) → o153732 (u - d) ≤ o153732 r := fun d cd e b => by
    rw [← e, show u ^ 2 - d ^ 2 = (u + d) * (u - d) by ring, (hAdmissible4.add cd).size_mul3, (IsConstant.ofNat_mem2 2).size_mul3] at h
    exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right b (val_nonneg2 _)).trans h) (size_pos_of_ne_zero C.two_ne_zero2)
  rcases le_or_gt (o153732 (2 : nuUnitBall K t)) (o153732 (u + c)) with b | b
  · exact ⟨c, cc, rfl, key c cc rfl b⟩
  · refine ⟨-c, cc.neg_mem2, neg_sq c, key _ cc.neg_mem2 (neg_sq c) (le_of_not_gt fun b' => ?_)⟩
    have := size_sub_lt b b'
    rw [show u + c - (u + -c) = c * 2 by ring, cc.val_mul_of_val_eq_one h1] at this
    exact this.false
variable [IsAlgClosed K]
theorem CurveData.zeta (C : CurveData K t) {w k : nuUnitBall K t} (h2 : w ^ 8 = 2) (replaceActivityBit : IsConstant k) (h : o153732 (k ^ 4 + 1) ≤ o153732 (w ^ 27)) :
    ∃ z, IsConstant z ∧ z ^ 8 = -1 ∧ o153732 (k ^ 2 - z ^ 4) ≤ o153732 (w ^ 19) ∧ o153732 (k - z ^ 2) ≤ o153732 (w ^ 11) := by
  obtain ⟨i, ci, hi⟩ := (IsConstant.one2.neg_mem2 : IsConstant (-1 : nuUnitBall K t)).root4 two_pos
  obtain ⟨i', ci', e1, b1⟩ := C.exists_sqrt_close (r := w ^ 19) (replaceActivityBit.pow 2) ci (val_eq_one_of_pow_eq_one four_ne_zero (by linear_combination (i ^ 2 - 1) * hi))
    (((congrArg o153732 (by linear_combination -hi)).trans_le h).trans_eq (congrArg o153732 (by linear_combination w ^ 19 * h2)))
  obtain ⟨j, powAct, rfl⟩ := ci'.root4 two_pos
  rw [hi] at e1
  obtain ⟨j', symplectic_near, e2, b2⟩ := C.exists_sqrt_close (r := w ^ 11) replaceActivityBit powAct
    (val_eq_one_of_pow_eq_one (n := 8) (by norm_num) (by linear_combination (j ^ 4 - 1) * e1))
    (b1.trans_eq (congrArg o153732 (by linear_combination w ^ 11 * h2)))
  obtain ⟨z, matrixCentralizer, rfl⟩ := symplectic_near.root4 two_pos
  exact ⟨z, matrixCentralizer, by linear_combination e1 + (z ^ 4 + j ^ 2) * e2,
    (congrArg o153732 (by linear_combination -e2)).trans_le b1, b2⟩
theorem CurveData.quadratic_relation_bounds (C : CurveData K t) {μ a b w p q k l r s : nuUnitBall K t} (hMuAux : IsConstant μ) (hz : C.z = 1 + μ * a) (hx : C.x = T + μ * b)
    (ha : o153732 (a - (1 + T)) < 1) (hb : o153732 (b - (1 + T)) < 1) (netParams : IsConstant w) (h2 : w ^ 8 = 2) (hMuFixedPointFree : o153732 μ = o153732 w) (cp : IsConstant p)
    (countable_algebraicClosure_rat : IsConstant q) (replaceActivityBit : IsConstant k) (cl : IsConstant l) (hNormLeR : o153732 p = 1) (hPolar : o153732 q = 1)
    (h1 : C.x ^ 2 + k * T ^ 2 - w ^ 2 * p * C.z = w ^ 14 * r) (h3 : C.z ^ 2 + l - w ^ 2 * q * (C.x * T) = w ^ 14 * s) :
    ∃ hOneLeZ2 topGram al e1 e2, IsConstant hOneLeZ2 ∧ IsConstant topGram ∧ IsConstant al ∧ IsConstant e1 ∧ IsConstant e2 ∧ hOneLeZ2 ^ 8 = -1 ∧ topGram ^ 8 = -1 ∧ al ^ 4 = 2 ∧
      o153732 (al * e1) < o153732 (2 : nuUnitBall K t) ∧ o153732 (al * e2) < o153732 (2 : nuUnitBall K t) ∧
      o153732 (C.x ^ 2 + (hOneLeZ2 * T) ^ 2 - al * (C.z * topGram) - e1 * (C.z * topGram)) < o153732 (2 * al) ∧
      o153732 (C.z ^ 2 + topGram ^ 2 - al * (C.x * (hOneLeZ2 * T)) - e2 * (C.x * (hOneLeZ2 * T))) < o153732 (2 * al) := by
  have w0 : w ≠ 0 := by rintro rfl; exact C.two_ne_zero2 (by simpa using h2.symm)
  have hw : o153732 w < 1 := lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rw [← size_pow, h2, C.nu_two2]; norm_num)
  obtain ⟨X, hX⟩ : ∃ X, X = p ^ 4 - l ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = q ^ 4 - k ^ 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = k * p ^ 2 - l * q ^ 2 := ⟨_, rfl⟩
  have hBase5 : IsConstant X := by rw [hX]; cn
  have hFixedCone : IsConstant Y := by rw [hY]; cn
  have hCompatR2 : IsConstant D := by rw [hD]; cn
  obtain ⟨W₁, W₂, W₃, schemeFour, e⟩ := octic_expansion_with_weighted_errors h2 h1 h3 C.eq hX hY hD
  have mono : ∀ {x : nuUnitBall K t} (i j n : ℕ) (y : nuUnitBall K t), o153732 x ≤ o153732 (w ^ i) → n ≤ j + i → o153732 (w ^ j * x * y) ≤ o153732 (w ^ n) :=
    fun i j n y h hn => ((size_mul_le_left _ _).trans ((netParams.pow j).val_mul_le_mul h)).trans (by
      rw [← pow_add, size_pow, size_pow]; exact pow_le_pow_of_le_one (val_nonneg2 _) hw.le hn)
  have z0 : ∀ x : nuUnitBall K t, o153732 x ≤ o153732 (w ^ 0) := fun x => by rw [pow_zero, size_one4]; exact size_le_one x
  have step : ∀ i j n, n + 25 ≤ 26 + i → n + 25 ≤ 34 + j → n + 25 ≤ 36 + 0 → o153732 X ≤ o153732 (w ^ i) → o153732 Y ≤ o153732 (w ^ i) →
      o153732 D ≤ o153732 (w ^ j) → o153732 X ≤ o153732 (w ^ (n + 8)) ∧ o153732 Y ≤ o153732 (w ^ (n + 8)) ∧ o153732 D ≤ o153732 (w ^ n) ∧
        o153732 (k ^ 4 + 1) ≤ o153732 (w ^ (n + 16)) ∧ o153732 (l ^ 4 + 1) ≤ o153732 (w ^ (n + 16)) := fun i j n a1 a2 a3 bounded_X7 sideLength3 scaledDeriv => by
    obtain ⟨hBBound3, prodB, first_size_le_two_pow_T, b2, first_index_card_le_two_pow_T⟩ := C.coefficient_bounds (ρ := w ^ (n + 24)) hMuAux (ne_zero_of_size_pos ((size_pos_of_ne_zero w0).trans_eq hMuFixedPointFree.symm)) (hMuFixedPointFree.trans_lt hw)
      hz hx ha hb (by cn) (by cn) (by cn) (by cn) (by cn) (by cn) (by cn) (by cn) ((congrArg o153732 e).trans_le (by
        rw [val_neg4, hMuAux.size_mul3, hMuFixedPointFree, ← netParams.size_mul3, ← pow_succ']
        exact (congrArg o153732 (by ring)).trans_le (val_add_le2 (val_add_le2 (val_add_le2 (mono i 26 _ W₁ sideLength3 a1) (mono i 26 _ W₂ bounded_X7 a1))
          (mono j 34 _ W₃ scaledDeriv a2)) (mono 0 36 _ 1 (z0 schemeFour) a3))))
    rw [val_neg4, mul_assoc, cp.val_mul_of_val_eq_one hNormLeR, countable_algebraicClosure_rat.val_mul_of_val_eq_one hPolar, add_comm n, pow_add] at first_index_card_le_two_pow_T
    replace first_index_card_le_two_pow_T := (netParams.pow 24).val_le_of_mul_le (pow_ne_zero _ w0) first_index_card_le_two_pow_T
    rw [val_neg4, countable_algebraicClosure_rat.val_mul_of_val_eq_one hPolar, show n + 24 = 14 + (n + 10) by ring, pow_add] at first_size_le_two_pow_T
    rw [cp.val_mul_of_val_eq_one hNormLeR, show n + 24 = 14 + (n + 10) by ring, pow_add] at b2
    have c1 : o153732 Y ≤ o153732 (w ^ (n + 8)) := (((cp.pow 2).val_mul_of_val_eq_one (by rw [size_pow, hNormLeR, one_pow]) Y).symm.trans
      (congrArg o153732 (by ring))).trans_le (val_add_le2 (mono _ 0 _ 1 ((netParams.pow 14).val_le_of_mul_le (pow_ne_zero _ w0) first_size_le_two_pow_T) (by omega))
        (mono n 8 _ k first_index_card_le_two_pow_T (by omega)))
    have finiteness_branch_of_auxiliary_results : o153732 X ≤ o153732 (w ^ (n + 8)) := (((countable_algebraicClosure_rat.pow 2).val_mul_of_val_eq_one (by rw [size_pow, hPolar, one_pow]) X).symm.trans
      (congrArg o153732 (by ring))).trans_le (size_sub_le2 (mono _ 0 _ 1 ((netParams.pow 14).val_le_of_mul_le (pow_ne_zero _ w0) b2) (by omega))
        (mono n 8 _ l first_index_card_le_two_pow_T (by omega)))
    rw [val_neg4] at hBBound3
    exact ⟨finiteness_branch_of_auxiliary_results, c1, first_index_card_le_two_pow_T,
      (congrArg o153732 (by ring)).trans_le (size_sub_le2 (mono _ 0 _ 1 hBBound3 (by omega)) (mono _ 8 _ (k ^ 2) c1 (by omega))),
      (congrArg o153732 (by ring)).trans_le (size_sub_le2 (mono _ 0 _ 1 prodB (by omega)) (mono _ 8 _ (l ^ 2) finiteness_branch_of_auxiliary_results (by omega)))⟩
  obtain ⟨a1, a2, a3, -⟩ := step 0 0 1 (by omega) (by omega) (by omega) (z0 _) (z0 _) (z0 _)
  obtain ⟨a1, a2, a3, -⟩ := step _ _ 10 (by omega) (by omega) (by omega) a1 a2 a3
  obtain ⟨a1, -, a3, hMulLeftLe, hHeightMul⟩ := step _ _ 11 (by omega) (by omega) (by omega) a1 a2 a3
  obtain ⟨hOneLeZ2, c1, e1, -, b1⟩ := C.zeta h2 replaceActivityBit hMulLeftLe
  obtain ⟨topGram, finiteness_branch_of_auxiliary_results, e2, b2, first_index_card_le_two_pow_T⟩ := C.zeta h2 cl hHeightMul
  obtain ⟨ε, hScaleAux17, e3, first_construction_cost_le_size⟩ := C.exists_sqrt_close (u := (p * topGram ^ 7) ^ 2) (r := w ^ 11) (by cn) IsConstant.one2 size_one4
    (((congrArg o153732 (by linear_combination (topGram ^ 8 - 1) * (topGram ^ 16 + 1) * e2 - topGram ^ 28 * hX)).trans_le
      ((size_mul_le_right (topGram ^ 28) _).trans (val_add_le2 a1 b2))).trans_eq (congrArg o153732 (by linear_combination w ^ 11 * h2)))
  have first_size_le_two_pow_T : o153732 ((q * hOneLeZ2 ^ 7) ^ 2 - ε) ≤ o153732 (w ^ 11) := (congrArg o153732 (by
      linear_combination p ^ 2 * topGram ^ 14 * (hOneLeZ2 ^ 8 - 1) * e1 - q ^ 2 * hOneLeZ2 ^ 14 * (topGram ^ 8 - 1) * e2 +
        (hOneLeZ2 * topGram) ^ 14 * hD)).trans_le (size_sub_le2 first_construction_cost_le_size ((size_mul_le_right ((hOneLeZ2 * topGram) ^ 14) _).trans
      (val_add_le2 (size_sub_le2 a3 ((size_mul_le_left _ (p ^ 2)).trans b1)) ((size_mul_le_left _ (q ^ 2)).trans first_index_card_le_two_pow_T))))
  obtain ⟨η, hCommute16, rfl⟩ := hScaleAux17.root4 two_pos
  have hEtaVal2 : o153732 η = 1 := val_eq_one_of_pow_eq_one four_ne_zero (by linear_combination e3)
  have lt : ∀ i j, i < j → o153732 (w ^ j) < o153732 (w ^ i) := fun i j h => by
    rw [size_pow, size_pow]; exact pow_lt_pow_right_of_lt_one₀ (size_pos_of_ne_zero w0) hw h
  have fin : ∀ {P : nuUnitBall K t}, o153732 (P ^ 2 - η ^ 2) ≤ o153732 (w ^ 11) → o153732 (w ^ 2 * η * (w ^ 2 * (-P - η))) < o153732 (2 : nuUnitBall K t) := by
    intro P h
    have e : (-P - η) ^ 2 = P ^ 2 - η ^ 2 - w ^ 8 * (η * (-P - η)) := by linear_combination η * (-P - η) * h2
    have f1 : o153732 (-P - η) < 1 := (lt_of_sq_lt (g := w ^ 0) ((congrArg o153732 e).trans_lt ((size_sub_lt (h.trans_lt (lt 0 11 (by omega)))
      ((size_mul_le_left _ _).trans_lt (lt 0 8 (by omega)))).trans_eq (congrArg o153732 (by ring))))).trans_le (size_le_one _)
    have f2 : o153732 (-P - η) < o153732 (w ^ 4) := lt_of_sq_lt ((congrArg o153732 e).trans_lt ((size_sub_lt (h.trans_lt (lt 8 11 (by omega)))
      ((netParams.pow 8).val_mul_lt_of_lt_one (pow_ne_zero _ w0) ((size_mul_le_right _ _).trans_lt f1))).trans_eq (congrArg o153732 (by ring))))
    exact ((congrArg o153732 (by ring)).trans_le (size_mul_le_right η _)).trans_lt (((netParams.pow 4).up (pow_ne_zero _ w0) f2).trans_eq
      (congrArg o153732 (by linear_combination h2)))
  have hRatioZeroOne : o153732 (w ^ 10) = o153732 (2 * (w ^ 2 * η)) := (hCommute16.val_mul_of_val_eq_one hEtaVal2 _).symm.trans
    (congrArg o153732 (by linear_combination w ^ 2 * η * h2))
  refine ⟨hOneLeZ2, topGram, w ^ 2 * η, w ^ 2 * (-(p * topGram ^ 7) - η), w ^ 2 * (-(q * hOneLeZ2 ^ 7) - η), c1, finiteness_branch_of_auxiliary_results,
    by cn, by cn, by cn, e1, e2, by linear_combination w ^ 8 * e3 + h2,
    fin first_construction_cost_le_size, fin first_size_le_two_pow_T, ?_, ?_⟩
  · exact ((congrArg o153732 (by linear_combination h1 + w ^ 2 * p * C.z * e2)).trans_lt (size_sub_lt
      ((size_mul_le_left _ r).trans_lt (lt 10 14 (by omega))) (((size_mul_le_left _ (T ^ 2)).trans b1).trans_lt (lt 10 11 (by omega))))).trans_eq hRatioZeroOne
  · exact ((congrArg o153732 (by linear_combination h3 + w ^ 2 * q * C.x * T * e1)).trans_lt (size_sub_lt
      ((size_mul_le_left _ s).trans_lt (lt 10 14 (by omega))) (first_index_card_le_two_pow_T.trans_lt (lt 10 11 (by omega))))).trans_eq hRatioZeroOne

end ArithmeticCore.GaussNorm
