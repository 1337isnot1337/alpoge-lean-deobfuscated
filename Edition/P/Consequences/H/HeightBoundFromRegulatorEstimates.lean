/- Reading edition
Converts a logarithmic ratio inequality into a direct height bound and combines it with
quadratic form and generator lemmas to deduce a height estimate for the targeted family.
-/

module
public import P.Consequences.E.ExplicitArithmeticCorollaryStatements

@[expose] public section

namespace ArithmeticResults

open StatementData Real

section AuxLemmas26

variable {A : Type*} [AddCommGroup A] {q : A → ℝ}

private lemma quad_zero2 (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) :
    q 0 = 0 := by
  have h := hq 0 0
  simp only [add_zero, sub_zero] at h
  linarith

private lemma quad_add_self (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (x : A) : q (x + x) = 4 * q x := by
  have h := hq x x
  rw [sub_self, quad_zero2 hq] at h
  linarith

private lemma quad_add_add (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (x y z : A) :
    q (x + y + z) = q (x + y) + q (x + z) + q (y + z) - q x - q y - q z := by
  have h₁ := hq (x + z) y
  have h₂ := hq (y + z) x
  have h₃ := hq z (x - y)
  have h₄ := hq x y
  rw [show x + z + y = x + y + z by abel] at h₁
  rw [show y + z + x = x + y + z by abel] at h₂
  rw [show z + (x - y) = x + z - y by abel, show z - (x - y) = y + z - x by abel] at h₃
  linarith

private noncomputable def polarization2 (q : A → ℝ) (x y : A) : ℝ :=
  (q (x + y) - q x - q y) / 2

private lemma polarization_add_left
    (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) (x y z : A) :
    polarization2 q (x + y) z = polarization2 q x z + polarization2 q y z := by
  unfold polarization2
  linarith [quad_add_add hq x y z]

private lemma polarization_comm2 (x y : A) :
    polarization2 q x y = polarization2 q y x := by
  unfold polarization2
  rw [add_comm x y]
  ring

private noncomputable def polarizationAddHom
    (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) (z : A) : A →+ ℝ :=
  AddMonoidHom.mk' (fun x => polarization2 q x z)
    (fun x y => polarization_add_left hq x y z)

private lemma polarization_sum_smul_left {k : ℕ}
    (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) (v : Fin k → ℤ) (P : Fin k → A)
    (z : A) :
    polarization2 q (∑ i, v i • P i) z =
      ∑ i, (v i : ℝ) * polarization2 q (P i) z := by
  have h := map_sum (polarizationAddHom hq z) (fun i => v i • P i) Finset.univ
  simp only [map_zsmul, zsmul_eq_mul] at h
  exact h

private lemma quad_sum_smul_eq_gram {k : ℕ}
    (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) (v : Fin k → ℤ) (P : Fin k → A) :
    q (∑ i, v i • P i) =
      ∑ i, ∑ j, Matrix.of (fun i j => (q (P i + P j) - q (P i) - q (P j)) / 2) i j *
        (v i : ℝ) * (v j : ℝ) := by
  have hPolar : ∀ x, q x = polarization2 q x x := fun x => by
    unfold polarization2
    rw [quad_add_self hq]
    ring
  rw [hPolar, polarization_sum_smul_left hq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polarization_comm2, polarization_sum_smul_left hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [polarization_comm2, Matrix.of_apply]
  unfold polarization2
  ring

end AuxLemmas26

private lemma realPeriod_pos (hRealPeriod : RealPeriodLowerBound) (W : WeierstrassCurve ℝ) (hΔ : W.Δ ≠ 0) :
    0 < realPeriod W := by
  have hMaxPos : 0 < max (|W.c₄| ^ 3) (W.c₆ ^ 2) := by
    by_contra h
    push Not at h
    have h₄ : W.c₄ = 0 := by
      by_contra h'
      have := pow_pos (abs_pos.2 h') 3
      linarith [le_max_left (|W.c₄| ^ 3) (W.c₆ ^ 2)]
    have h₆ : W.c₆ = 0 := by
      by_contra h'
      have := pow_pos (abs_pos.2 h') 2
      rw [sq_abs] at this
      linarith [le_max_right (|W.c₄| ^ 3) (W.c₆ ^ 2)]
    have hrel := W.c_relation
    rw [h₄, h₆] at hrel
    apply hΔ
    linarith
  have := hRealPeriod W hΔ
  have hpos : 0 < (1 / 3 : ℝ) * max (|W.c₄| ^ 3) (W.c₆ ^ 2) ^ (-(1 / 12 : ℝ)) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos hMaxPos _)
  linarith

private lemma not_finite_order_of_linear_independent {A : Type*} [AddCommGroup A] {k : ℕ} {P : Fin k → A}
    (hP : LinearIndependent ℤ P) {v : Fin k → ℤ} (hWitness : v ≠ 0) :
    ¬ IsOfFinAddOrder (∑ i, v i • P i) := by
  intro h
  obtain ⟨n, hn, hNsmulZero⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h
  have hLinIndep := Fintype.linearIndependent_iff.1 hP (fun i => (n : ℤ) * v i) (by
    rw [← hNsmulZero, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul, natCast_zsmul])
  apply hWitness
  funext i
  have := hLinIndep i
  rcases mul_eq_zero.1 this with h' | h'
  · exact absurd h' (by exact_mod_cast hn.ne')
  · exact h'

private lemma gl_row_ne_zero {k : ℕ} (U : GL (Fin k) ℤ) (l : Fin k) :
    (fun i => (U : Matrix (Fin k) (Fin k) ℤ) l i) ≠ 0 := by
  intro h
  have hDetEq := congrArg Matrix.det U.mul_inv
  rw [Matrix.det_mul, Matrix.det_one,
    Matrix.det_eq_zero_of_row_eq_zero l (fun j => congrFun h j), zero_mul] at hDetEq
  exact zero_ne_one hDetEq

private lemma span_gl_rows_eq_span {A : Type*} [AddCommGroup A] {k : ℕ} (U : GL (Fin k) ℤ)
    (P : Fin k → A) :
    Submodule.span ℤ (Set.range fun l => ∑ i, (U : Matrix (Fin k) (Fin k) ℤ) l i • P i) =
      Submodule.span ℤ (Set.range P) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hU : U.inv * (U : Matrix (Fin k) (Fin k) ℤ) = 1 := U.inv_val
    have hP : ∑ l, U.inv i l • ∑ m, (U : Matrix (Fin k) (Fin k) ℤ) l m • P m = P i := by
      calc _ = ∑ m, (U.inv * (U : Matrix (Fin k) (Fin k) ℤ)) i m • P m := by
            simp_rw [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
            exact Finset.sum_comm
        _ = P i := by rw [hU]; simp [Matrix.one_apply]
    rw [← hP]
    exact Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

private lemma height_le_of_log_ratio_bound {h C X : ℝ} {d e k : ℕ} (hd : 0 < (d : ℝ)) (hh : 0 ≤ h)
    (hC : 0 ≤ C) (hX : 0 ≤ X)
    (hle : h * (log 2 / d) ^ (k - 1) ≤ (4 / 3 : ℝ) ^ e * (C * X)) :
    h ≤ 2 ^ e * C * (2 * d) ^ (k - 1) * X := by
  have hTwoLogTwo : (1 : ℝ) ≤ 2 * log 2 := by linarith [Real.log_two_gt_d9]
  have hPowGeOne : (1 : ℝ) ≤ (2 * log 2) ^ (k - 1) := one_le_pow₀ hTwoLogTwo
  have hsplit : (2 * log 2) ^ (k - 1) = (log 2 / d) ^ (k - 1) * (2 * d) ^ (k - 1) := by
    rw [← mul_pow]
    congr 1
    field_simp
  have hPowLeTwoPow : (4 / 3 : ℝ) ^ e ≤ 2 ^ e := pow_le_pow_left₀ (by norm_num) (by norm_num) e
  have hPowNonneg : 0 ≤ (2 * (d : ℝ)) ^ (k - 1) := by positivity
  calc h ≤ h * (2 * log 2) ^ (k - 1) := le_mul_of_one_le_right hh hPowGeOne
    _ = h * (log 2 / d) ^ (k - 1) * (2 * d) ^ (k - 1) := by rw [hsplit]; ring
    _ ≤ (4 / 3 : ℝ) ^ e * (C * X) * (2 * d) ^ (k - 1) := mul_le_mul_of_nonneg_right hle hPowNonneg
    _ ≤ 2 ^ e * (C * X) * (2 * d) ^ (k - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPowLeTwoPow (by positivity)) hPowNonneg
    _ = 2 ^ e * C * (2 * d) ^ (k - 1) * X := by ring

theorem height_bound_from_regulator : LevelBasisBoundFromDerivativeBound := by
  intro S d s hGenHeight hRealPeriod hMinimal hReductionInput hHeightLower hMatrixScale k n W L M f G θ hW hG hθ P hP hWeight
  obtain ⟨hc, hHeightLower⟩ := hHeightLower
  have hd : (0 : ℝ) < d := one_div_pos.mp hc
  set c : ℝ := 1 / (d : ℝ)
  have hμ : 0 < c * log 2 := mul_pos hc (Real.log_pos (by norm_num))
  have hcLogTwo : c * log 2 = log 2 / d := by simp only [c]; ring
  obtain ⟨hΔ, hMinModel, -, -, -⟩ := id hW
  set X := (M : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1))
  set C₀ : ℝ := (S k 0 n : ℝ)
  have hDeltaNeZero : (W.map (Int.castRingHom ℝ)).Δ ≠ 0 := by
    simpa [WeierstrassCurve.map_Δ] using hΔ
  have hCurveAux2 := realPeriod_pos hRealPeriod _ hDeltaNeZero
  set Ω := realPeriod (W.map (Int.castRingHom ℝ))
  have hR : heightPairingDet2 (W.baseChange ℚ) P ≤ C₀ * X := by
    have h0 := hGenHeight k 0 n W L M f G θ hW hG hθ ![] linearIndependent_empty_type
    have hHeightEmpty : heightPairingDet2 (W.baseChange ℚ) (![] : Fin 0 → (W.baseChange ℚ).toAffine.Point) = 1 :=
      Matrix.det_fin_zero
    rw [hHeightEmpty, mul_one] at h0
    have h1 : Ω * heightPairingDet2 (W.baseChange ℚ) P ≤ Ω * (C₀ * X) := by
      have := hWeight.trans h0
      linarith
    exact le_of_mul_le_mul_left h1 hCurveAux2
  obtain ⟨A, B, e, hdisc, hReductionBound, -, he⟩ := hMinimal W hΔ hMinModel
  set q := canonicalHeight5 (W.baseChange ℚ)
  have hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y := fun x y => by
    rw [he, he, he, he, map_add, map_sub]
    exact hReductionInput A B hdisc _ _
  have hHeightLower2 : ∀ x, ¬ IsOfFinAddOrder x → c * log 2 ≤ q x := fun x hx => by
    rw [he]
    have hfin : ¬ IsOfFinAddOrder (e x) := fun h' => hx (by
      obtain ⟨m, hm, hm0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h'
      refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, hm, ?_⟩
      rw [← map_nsmul] at hm0
      exact e.injective (hm0.trans (map_zero e).symm))
    have hsize : log 2 ≤ shortCurveHeight A B :=
      Real.log_le_log (by norm_num) (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_left hsize hc.le).trans (hHeightLower A B hdisc hReductionBound _ hfin)
  obtain ⟨U, hU⟩ := hMatrixScale k (Matrix.of fun i j => (q (P i + P j) - q (P i) - q (P j)) / 2)
    (c * log 2) (by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      rw [add_comm (P j) (P i)]
      ring) hμ (fun v hWitness => by
      rw [← quad_sum_smul_eq_gram hq]
      exact hHeightLower2 _ (not_finite_order_of_linear_independent hP hWitness))
  set Q : Fin k → (W.baseChange ℚ).toAffine.Point :=
    fun l => ∑ i, (U : Matrix (Fin k) (Fin k) ℤ) l i • P i
  have hQ : ∀ l, q (Q l) = ∑ i, ∑ j,
      Matrix.of (fun i j => (q (P i + P j) - q (P i) - q (P j)) / 2) i j *
        ((U : Matrix (Fin k) (Fin k) ℤ) l i : ℝ) * ((U : Matrix (Fin k) (Fin k) ℤ) l j : ℝ) :=
    fun l => quad_sum_smul_eq_gram hq _ P
  have hHeightLowerQ : ∀ l, c * log 2 ≤ q (Q l) := fun l =>
    hHeightLower2 _ (not_finite_order_of_linear_independent hP (gl_row_ne_zero U l))
  have hProdBound : ∏ l, q (Q l) ≤ (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * (C₀ * X) := by
    simp_rw [hQ]
    refine hU.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact hR
  refine ⟨Q, span_gl_rows_eq_span U P, fun l => ?_⟩
  have hProdLower : q (Q l) * (c * log 2) ^ (k - 1) ≤ ∏ m, q (Q m) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    refine mul_le_mul_of_nonneg_left ?_ (hμ.le.trans (hHeightLowerQ l))
    calc (c * log 2) ^ (k - 1) = ∏ _m ∈ Finset.univ.erase l, c * log 2 := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ l),
            Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ m ∈ Finset.univ.erase l, q (Q m) :=
          Finset.prod_le_prod₀ (fun _ _ => hμ.le) (fun m _ => hHeightLowerQ m)
  have hX : 0 ≤ X := by positivity
  have hC₀ : 0 ≤ C₀ := Nat.cast_nonneg _
  rw [hcLogTwo] at hProdLower
  have hMainBound := height_le_of_log_ratio_bound hd (hμ.le.trans (hHeightLowerQ l)) hC₀ hX (hProdLower.trans hProdBound)
  unfold levelBasisHeightConstant
  push_cast
  exact hMainBound

end ArithmeticResults
