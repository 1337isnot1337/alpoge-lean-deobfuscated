/- Reading edition
Derives valuation bounds for subtraction, quadratic expressions and fourth powers from
approximate derivation laws at 2, then combines them to establish the translation bound.
-/

import P.Arithmetic.O.OcticFourTermFinitenessAssembly

noncomputable section

namespace ArithmeticCore.ExistsOcticWithUniqueSingularRoot

open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth IntermediateField

namespace dyadic_octic_approximation_bounds

variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}

structure DyadicApproximateDerivation (w : Valuation F Γ) (δ : F → F) : Prop where
  add : ∀ g h, w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h)
  mul : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h)
  prime : w (δ 2 - 2) ≤ w 2 * w 2

theorem box_aux_of_path_approximation (h : IsApproximateDerivation2 2 w δ) : DyadicApproximateDerivation w δ where
  add g k := by simpa using h.add g k
  mul g k := by simpa using h.mul g k
  prime := by simpa using h.prime

theorem delta_zero6 (h : DyadicApproximateDerivation w δ) : δ 0 = 0 := by
  have h1 := h.add 0 0
  rw [add_zero, Valuation.map_zero, max_self, mul_zero,
    show δ 0 - δ 0 - δ 0 = -δ 0 by ring, Valuation.map_neg] at h1
  exact (Valuation.zero_iff w).1 (le_antisymm h1 zero_le)

theorem valuation_delta_one_le_two (h : DyadicApproximateDerivation w δ) : w (δ 1) ≤ w 2 := by
  have h1 := h.mul 1 1
  rw [mul_one, Valuation.map_one, mul_one, mul_one, one_mul,
    show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h1
  exact h1

theorem valuation_delta_neg_one_le_two2 (h : DyadicApproximateDerivation w δ) : w (δ (-1)) ≤ w 2 := by
  have h1 := h.add 1 (-1)
  rw [Valuation.map_neg, Valuation.map_one, max_self, mul_one, add_neg_cancel, delta_zero6 h] at h1
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact w.map_sub_le (by rw [Valuation.map_neg]; exact h1) (valuation_delta_one_le_two h)

theorem valuation_delta_sub_error_le (h : DyadicApproximateDerivation w δ) (g k : F) :
    w (δ (g - k) - δ g + δ k) ≤ w 2 * max (w g) (w k) := by
  have h1 := h.add g (-k)
  have h2 := h.mul (-1) k
  rw [Valuation.map_neg] at h1
  rw [Valuation.map_neg, Valuation.map_one, one_mul, neg_one_mul] at h2
  have e : δ (g - k) - δ g + δ k = (δ (g + -k) - δ g - δ (-k)) +
      (δ (-k) - -1 * δ k - k * δ (-1)) + k * δ (-1) := by
    rw [← sub_eq_add_neg]; ring
  rw [e]
  refine w.map_add_le (w.map_add_le h1 (h2.trans ?_)) ?_
  · exact mul_le_mul' le_rfl (le_max_right _ _)
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (valuation_delta_neg_one_le_two2 h) (le_max_right _ _)

theorem delta_mul_add_two_error_le (h : DyadicApproximateDerivation w δ) (X : F) :
    w (δ (X * (X + 2)) - 2 * (X + 1) * δ X - 2 * X) ≤ w 2 * (w X * max (w X) (w 2)) := by
  have e1 := h.add X 2
  have e0 := h.prime
  have e2 := h.mul X (X + 2)
  have e : δ (X * (X + 2)) - 2 * (X + 1) * δ X - 2 * X = (δ (X * (X + 2)) - X * δ (X + 2) -
      (X + 2) * δ X) + X * (δ (X + 2) - δ X - δ 2) + X * (δ 2 - 2) := by ring
  rw [e]
  refine w.map_add_le (w.map_add_le (e2.trans ?_) ?_) ?_
  · exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (w.map_add X 2))
  · rw [Valuation.map_mul]
    calc w X * w (δ (X + 2) - δ X - δ 2) ≤ w X * (w 2 * max (w X) (w 2)) :=
          mul_le_mul' le_rfl e1
      _ = w 2 * (w X * max (w X) (w 2)) := by rw [mul_left_comm]
  · rw [Valuation.map_mul]
    calc w X * w (δ 2 - 2) ≤ w X * (w 2 * max (w X) (w 2)) :=
          mul_le_mul' le_rfl (e0.trans (mul_le_mul' le_rfl (le_max_right _ _)))
      _ = w 2 * (w X * max (w X) (w 2)) := by rw [mul_left_comm]

theorem quadratic_relation_error_le (h : DyadicApproximateDerivation w δ) (hc : w 2 ≤ 1) (x0 x1 scaled_C_zero_add_beta_le_C_zero_aux cubic_constant_bound_le_n : F) (M : Γ)
    (h0 : w x0 ≤ M) (h1 : w x1 ≤ M) (h2 : w scaled_C_zero_add_beta_le_C_zero_aux ≤ M) (h3 : w cubic_constant_bound_le_n ≤ M)
    (hr : x0 ^ 2 + cubic_constant_bound_le_n ^ 2 = x1 ^ 2 + scaled_C_zero_add_beta_le_C_zero_aux ^ 2) :
    w (2 * (x0 * δ x0 + cubic_constant_bound_le_n * δ cubic_constant_bound_le_n - x1 * δ x1 - scaled_C_zero_add_beta_le_C_zero_aux * δ scaled_C_zero_add_beta_le_C_zero_aux) + (x0 + cubic_constant_bound_le_n - x1 - scaled_C_zero_add_beta_le_C_zero_aux) ^ 2) ≤
      w 2 * w 2 * (M * M) := by
  obtain ⟨P, hP⟩ : ∃ P, P = x0 + cubic_constant_bound_le_n := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = x1 + scaled_C_zero_add_beta_le_C_zero_aux := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = P - V := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = x0 * cubic_constant_bound_le_n := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = x1 * scaled_C_zero_add_beta_le_C_zero_aux := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = y - z := ⟨_, rfl⟩
  obtain ⟨hTransformEq, hV2⟩ : ∃ hTransformEq, hTransformEq = 2 * V := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = T + hTransformEq := ⟨_, rfl⟩
  have hTU : T * U = 2 * W := by subst_vars; linear_combination hr
  set c := w 2 with hcEq
  have e1 := h.mul T U
  rw [hTU] at e1
  have e2 := h.mul 2 W
  have e3 := h.prime
  have hEstimate12 := h.add T hTransformEq
  rw [← hU] at hEstimate12
  have hRelBound := h.mul 2 V
  rw [← hV2] at hRelBound
  have hSix2 := valuation_delta_sub_error_le h P V
  rw [← hT] at hSix2
  have hSeven := h.add x0 cubic_constant_bound_le_n
  rw [← hP] at hSeven
  have hProduct4 := h.add x1 scaled_C_zero_add_beta_le_C_zero_aux
  rw [← hV] at hProduct4
  have hScaleEstimate2 := valuation_delta_sub_error_le h y z
  rw [← hW] at hScaleEstimate2
  have hEntry2 := h.mul x0 cubic_constant_bound_le_n
  rw [← hy] at hEntry2
  have hPowEq := h.mul x1 scaled_C_zero_add_beta_le_C_zero_aux
  rw [← hz] at hPowEq
  have key : 2 * (x0 * δ x0 + cubic_constant_bound_le_n * δ cubic_constant_bound_le_n - x1 * δ x1 - scaled_C_zero_add_beta_le_C_zero_aux * δ scaled_C_zero_add_beta_le_C_zero_aux) + (x0 + cubic_constant_bound_le_n - x1 - scaled_C_zero_add_beta_le_C_zero_aux) ^ 2 =
      2 * T ^ 2 - T * V * (δ 2 - 2) - T * (δ U - δ T - δ hTransformEq) - T * (δ hTransformEq - 2 * δ V - V * δ 2)
      - (δ (2 * W) - T * δ U - U * δ T) + W * (δ 2 - 2) + (δ (2 * W) - 2 * δ W - W * δ 2)
      - 2 * P * ((δ T - δ P + δ V) + (δ P - δ x0 - δ cubic_constant_bound_le_n) - (δ V - δ x1 - δ scaled_C_zero_add_beta_le_C_zero_aux))
      - 2 * T * (δ V - δ x1 - δ scaled_C_zero_add_beta_le_C_zero_aux)
      + 2 * ((δ W - δ y + δ z) + (δ y - x0 * δ cubic_constant_bound_le_n - cubic_constant_bound_le_n * δ x0)
        - (δ z - x1 * δ scaled_C_zero_add_beta_le_C_zero_aux - scaled_C_zero_add_beta_le_C_zero_aux * δ x1)) := by
    subst_vars; linear_combination (-1 : F) * hr
  have hM : ∀ {a b : F}, w a ≤ M → w b ≤ M → w (a + b) ≤ M := fun ha hb => w.map_add_le ha hb
  have hPb : w P ≤ M := hP ▸ hM h0 h3
  have hVSpec : w V ≤ M := hV ▸ hM h1 h2
  have hBoundAux4 : w T ≤ M := hT ▸ w.map_sub_le hPb hVSpec
  have hyb : w y ≤ M * M := by rw [hy, Valuation.map_mul]; exact mul_le_mul' h0 h3
  have hzb : w z ≤ M * M := by rw [hz, Valuation.map_mul]; exact mul_le_mul' h1 h2
  have hFrame : w W ≤ M * M := hW ▸ w.map_sub_le hyb hzb
  have hValVTwo : w hTransformEq = c * w V := by rw [hV2, Valuation.map_mul]
  have hTU2 : w T * w U = c * w W := by rw [← Valuation.map_mul, hTU, Valuation.map_mul]
  have hcM : c * w V ≤ M := (mul_le_of_le_one_left' hc).trans hVSpec
  have hTMulMaxLe : w T * max (w T) (w hTransformEq) ≤ c * (M * M) := by
    by_cases hlt : w hTransformEq < w T
    · have hUT : w U = w T := by rw [hU]; exact w.map_add_eq_of_lt_left hlt
      rw [max_eq_left hlt.le]
      calc w T * w T = w T * w U := by rw [hUT]
        _ = c * w W := hTU2
        _ ≤ c * (M * M) := mul_le_mul' le_rfl hFrame
    · have hle : w T ≤ w hTransformEq := le_of_not_gt hlt
      rw [max_eq_right hle]
      calc w T * w hTransformEq ≤ w hTransformEq * w hTransformEq := mul_le_mul' hle le_rfl
        _ = (c * w V) * (c * w V) := by rw [hValVTwo]
        _ ≤ (c * M) * M := mul_le_mul' (mul_le_mul' le_rfl hVSpec) hcM
        _ = c * (M * M) := mul_assoc _ _ _
  have hTLeSq : w T * w T ≤ c * (M * M) := (mul_le_mul' le_rfl (le_max_left _ _)).trans hTMulMaxLe
  rw [key]
  generalize δ (2 * W) - T * δ U - U * δ T = hKPow at e1 ⊢
  generalize δ (2 * W) - 2 * δ W - W * δ 2 = E2 at e2 ⊢
  generalize δ 2 - 2 = GeometricPointStabilizers at e3 ⊢
  generalize δ U - δ T - δ hTransformEq = hEAux7 at hEstimate12 ⊢
  generalize δ hTransformEq - 2 * δ V - V * δ 2 = hFamilyEq at hRelBound ⊢
  generalize δ T - δ P + δ V = E6 at hSix2 ⊢
  generalize δ P - δ x0 - δ cubic_constant_bound_le_n = E7 at hSeven ⊢
  generalize δ V - δ x1 - δ scaled_C_zero_add_beta_le_C_zero_aux = E8 at hProduct4 ⊢
  generalize δ W - δ y + δ z = MobiusRelationOfAdapted at hScaleEstimate2 ⊢
  generalize δ y - x0 * δ cubic_constant_bound_le_n - cubic_constant_bound_le_n * δ x0 = hLowerLeft at hEntry2 ⊢
  generalize δ z - x1 * δ scaled_C_zero_add_beta_le_C_zero_aux - scaled_C_zero_add_beta_le_C_zero_aux * δ x1 = productTerm at hPowEq ⊢
  have hProdEq4 : c * max (w x0) (w cubic_constant_bound_le_n) ≤ c * M := mul_le_mul' le_rfl (max_le h0 h3)
  have cM' : c * max (w x1) (w scaled_C_zero_add_beta_le_C_zero_aux) ≤ c * M := mul_le_mul' le_rfl (max_le h1 h2)
  have hFirstBound : w E6 ≤ c * M := hSix2.trans (mul_le_mul' le_rfl (max_le hPb hVSpec))
  have hSecondBound : w E7 ≤ c * M := hSeven.trans hProdEq4
  have hBBound3 : w E8 ≤ c * M := hProduct4.trans cM'
  have hCw : w MobiusRelationOfAdapted ≤ c * (M * M) := hScaleEstimate2.trans (mul_le_mul' le_rfl (max_le hyb hzb))
  have hPowLeIterate : w hLowerLeft ≤ c * (M * M) := hEntry2.trans (mul_le_mul' le_rfl (mul_le_mul' h0 h3))
  have hPowLe34 : w productTerm ≤ c * (M * M) := hPowEq.trans (mul_le_mul' le_rfl (mul_le_mul' h1 h2))
  refine w.map_add_le (w.map_sub_le (w.map_sub_le (w.map_add_le (w.map_add_le (w.map_sub_le
    (w.map_sub_le (w.map_sub_le (w.map_sub_le ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rw [Valuation.map_mul, Valuation.map_pow, pow_two]
    calc c * (w T * w T) ≤ c * (c * (M * M)) := mul_le_mul' le_rfl hTLeSq
      _ = c * c * (M * M) := (mul_assoc _ _ _).symm
  · rw [Valuation.map_mul, Valuation.map_mul]
    calc w T * w V * w GeometricPointStabilizers ≤ M * M * (c * c) := mul_le_mul' (mul_le_mul' hBoundAux4 hVSpec) e3
      _ = c * c * (M * M) := mul_comm _ _
  · rw [Valuation.map_mul]
    calc w T * w hEAux7 ≤ w T * (c * max (w T) (w hTransformEq)) := mul_le_mul' le_rfl hEstimate12
      _ = c * (w T * max (w T) (w hTransformEq)) := mul_left_comm _ _ _
      _ ≤ c * (c * (M * M)) := mul_le_mul' le_rfl hTMulMaxLe
      _ = c * c * (M * M) := (mul_assoc _ _ _).symm
  · rw [Valuation.map_mul]
    calc w T * w hFamilyEq ≤ M * (c * (c * M)) := mul_le_mul' hBoundAux4 (hRelBound.trans (mul_le_mul' le_rfl
          (mul_le_mul' le_rfl hVSpec)))
      _ = c * c * (M * M) := by ac_rfl
  · calc w hKPow ≤ c * (w T * w U) := e1
      _ = c * (c * w W) := by rw [hTU2]
      _ ≤ c * (c * (M * M)) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hFrame)
      _ = c * c * (M * M) := (mul_assoc _ _ _).symm
  · rw [Valuation.map_mul]
    calc w W * w GeometricPointStabilizers ≤ M * M * (c * c) := mul_le_mul' hFrame e3
      _ = c * c * (M * M) := mul_comm _ _
  · calc w E2 ≤ c * (c * w W) := e2
      _ ≤ c * (c * (M * M)) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hFrame)
      _ = c * c * (M * M) := (mul_assoc _ _ _).symm
  · rw [Valuation.map_mul, Valuation.map_mul]
    calc c * w P * w (E6 + E7 - E8) ≤ c * M * (c * M) :=
          mul_le_mul' (mul_le_mul' le_rfl hPb) (w.map_sub_le (w.map_add_le hFirstBound hSecondBound) hBBound3)
      _ = c * c * (M * M) := by ac_rfl
  · rw [Valuation.map_mul, Valuation.map_mul]
    calc c * w T * w E8 ≤ c * M * (c * M) := mul_le_mul' (mul_le_mul' le_rfl hBoundAux4) hBBound3
      _ = c * c * (M * M) := by ac_rfl
  · rw [Valuation.map_mul]
    calc c * w (MobiusRelationOfAdapted + hLowerLeft - productTerm) ≤ c * (c * (M * M)) :=
          mul_le_mul' le_rfl (w.map_sub_le (w.map_add_le hCw hPowLeIterate) hPowLe34)
      _ = c * c * (M * M) := (mul_assoc _ _ _).symm

theorem fourth_pow_mul_delta_fourth_pow_error_le (h : DyadicApproximateDerivation w δ) (hc : w 2 ≤ 1) (a : F) :
    w (a ^ 4 * δ (a ^ 4) - 4 * a ^ 7 * δ a) ≤ w 2 * w a ^ 8 := by
  have f1 := h.mul (a ^ 2) (a ^ 2)
  rw [show a ^ 2 * a ^ 2 = a ^ 4 by ring] at f1
  have f2 := h.mul a a
  rw [show a * a = a ^ 2 by ring] at f2
  have e : a ^ 4 * δ (a ^ 4) - 4 * a ^ 7 * δ a = a ^ 4 * (δ (a ^ 4) - a ^ 2 * δ (a ^ 2) -
      a ^ 2 * δ (a ^ 2)) + 2 * a ^ 6 * (δ (a ^ 2) - a * δ a - a * δ a) := by ring
  rw [e]
  refine w.map_add_le ?_ ?_
  · rw [Valuation.map_mul, Valuation.map_pow]
    calc w a ^ 4 * w (δ (a ^ 4) - a ^ 2 * δ (a ^ 2) - a ^ 2 * δ (a ^ 2))
        ≤ w a ^ 4 * (w 2 * (w (a ^ 2) * w (a ^ 2))) := mul_le_mul' le_rfl f1
      _ = w 2 * w a ^ 8 := by
        rw [Valuation.map_pow, mul_left_comm, ← pow_add, ← pow_add]
  · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
    calc w 2 * w a ^ 6 * w (δ (a ^ 2) - a * δ a - a * δ a) ≤ w 2 * w a ^ 6 * (w a * w a) :=
          mul_le_mul' le_rfl (f2.trans (mul_le_of_le_one_left' hc))
      _ = w 2 * w a ^ 8 := by rw [mul_assoc, ← pow_two, ← pow_add]

end dyadic_octic_approximation_bounds

theorem dyadic_octic_approximation_bounds : DyadicOcticApproximationBounds := by
  intro K F _ _ _ _ _ w δ hw hap
  have h := dyadic_octic_approximation_bounds.box_aux_of_path_approximation hap
  have hc : w 2 ≤ 1 := hw.le
  have hLeftNeZero : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).2 two_ne_zero
  have hc0 : (0 : Γ) < w 2 := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hLeftNeZero)
  have h4 : w (4 : F) = w 2 * w 2 := by rw [← Valuation.map_mul]; norm_num
  refine ⟨fun a ha => ?_, fun B hB => ?_⟩
  · have hN : ∀ i, w (a i) ≤ n746359 w a := fun i =>
      Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
    have hx : ∀ i, w (a i ^ 4) ≤ n746359 w a ^ 4 := fun i => by
      rw [Valuation.map_pow]; exact pow_le_pow_left' (hN i) 4
    have hKey5 := dyadic_octic_approximation_bounds.quadratic_relation_error_le h hc (a 0 ^ 4) (a 1 ^ 4) (a 2 ^ 4) (a 3 ^ 4) (n746359 w a ^ 4)
      (hx 0) (hx 1) (hx 2) (hx 3) (by linear_combination ha)
    have hq : ∀ i, w (2 * (a i ^ 4 * δ (a i ^ 4) - 4 * a i ^ 7 * δ (a i))) ≤
        w 2 * w 2 * (n746359 w a ^ 4 * n746359 w a ^ 4) := fun i => by
      rw [Valuation.map_mul]
      calc _ ≤ w 2 * (w 2 * n746359 w a ^ 8) := mul_le_mul' le_rfl ((dyadic_octic_approximation_bounds.fourth_pow_mul_delta_fourth_pow_error_le h hc (a i)).trans
            (mul_le_mul' le_rfl (pow_le_pow_left' (hN i) 8)))
        _ = w 2 * w 2 * (n746359 w a ^ 4 * n746359 w a ^ 4) := by rw [← pow_add, mul_assoc]
    rw [← mul_le_mul_iff_right₀ hc0, ← Valuation.map_mul]
    have e : 2 * (4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) -
        a 2 ^ 7 * δ (a 2)) + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) =
        (2 * (a 0 ^ 4 * δ (a 0 ^ 4) + a 3 ^ 4 * δ (a 3 ^ 4) - a 1 ^ 4 * δ (a 1 ^ 4) -
          a 2 ^ 4 * δ (a 2 ^ 4)) + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2)
        - 2 * (a 0 ^ 4 * δ (a 0 ^ 4) - 4 * a 0 ^ 7 * δ (a 0))
        - 2 * (a 3 ^ 4 * δ (a 3 ^ 4) - 4 * a 3 ^ 7 * δ (a 3))
        + 2 * (a 1 ^ 4 * δ (a 1 ^ 4) - 4 * a 1 ^ 7 * δ (a 1))
        + 2 * (a 2 ^ 4 * δ (a 2 ^ 4) - 4 * a 2 ^ 7 * δ (a 2)) := by
      field_simp; ring
    rw [e]
    calc _ ≤ w 2 * w 2 * (n746359 w a ^ 4 * n746359 w a ^ 4) := w.map_add_le (w.map_add_le (w.map_sub_le
            (w.map_sub_le hKey5 (hq 0)) (hq 3)) (hq 1)) (hq 2)
      _ = w 2 * (w 2 * n746359 w a ^ 8) := by rw [mul_assoc, ← pow_add]
  · have hB1 : w B ≤ 1 := by
      rw [show B = (B - 1) + 1 by ring]
      exact w.map_add_le hB.le (by rw [Valuation.map_one])
    obtain ⟨s, hs⟩ : ∃ s, s = B - 1 := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = s * (s + 2) := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = q * (q + 2) := ⟨_, rfl⟩
    have hq' : q = B ^ 2 - 1 := by subst_vars; ring
    have hQ' : Q = B ^ 4 - 1 := by subst_vars; ring
    have hbe : B ^ 8 - 1 = Q * (Q + 2) := by subst_vars; ring
    have hs1 : w s ≤ 1 := hs ▸ hB.le
    have hUnitBound4 : ∀ X : F, w X ≤ 1 → w (X * (X + 2)) ≤ 1 := fun X hX => by
      rw [Valuation.map_mul]
      exact mul_le_one' hX (w.map_add_le hX hc)
    have hqLower : w q ≤ 1 := hq ▸ hUnitBound4 s hs1
    have hQLower : w Q ≤ 1 := hQ ▸ hUnitBound4 q hqLower
    have hOneLe11 := dyadic_octic_approximation_bounds.delta_mul_add_two_error_le h s
    rw [← hq] at hOneLe11
    have G2 := dyadic_octic_approximation_bounds.delta_mul_add_two_error_le h q
    rw [← hQ] at G2
    have ValuationFieldModels := dyadic_octic_approximation_bounds.delta_mul_add_two_error_le h Q
    have hCastNonneg2 := dyadic_octic_approximation_bounds.valuation_delta_sub_error_le h B 1
    rw [← hs, Valuation.map_one, max_eq_right hB1, mul_one] at hCastNonneg2
    have d1 := dyadic_octic_approximation_bounds.valuation_delta_one_le_two h
    rw [← mul_le_mul_iff_right₀ hc0, ← Valuation.map_mul, hbe, ← hq', ← hQ']
    have e : 2 * (δ (Q * (Q + 2)) / 2 - 4 * B ^ 7 * δ B - Q) =
        2 * (4 * B ^ 7 * (δ s - δ B + δ 1)) - 2 * (4 * B ^ 7 * δ 1) + 2 * (4 * B ^ 6 * s)
        + 2 * (2 * B ^ 6 * (δ q - 2 * (s + 1) * δ s - 2 * s)) + 2 * (2 * B ^ 4 * q)
        + 2 * (B ^ 4 * (δ Q - 2 * (q + 1) * δ q - 2 * q))
        + (δ (Q * (Q + 2)) - 2 * (Q + 1) * δ Q - 2 * Q) := by
      field_simp
      subst hQ hq hs
      ring
    rw [e]
    set c := w 2 with hcEq
    generalize δ s - δ B + δ 1 = explicitTotalBound at hCastNonneg2 ⊢
    generalize δ q - 2 * (s + 1) * δ s - 2 * s = A1 at hOneLe11 ⊢
    generalize δ Q - 2 * (q + 1) * δ q - 2 * q = A2 at G2 ⊢
    generalize δ (Q * (Q + 2)) - 2 * (Q + 1) * δ Q - 2 * Q = hHost at ValuationFieldModels ⊢
    have hFourth4 : w (4 * B ^ 7) ≤ c * c := by
      rw [Valuation.map_mul, h4, Valuation.map_pow]
      exact mul_le_of_le_one_right' (pow_le_one' hB1 7)
    have hFourBound7 : w (4 * B ^ 6) ≤ c * c := by
      rw [Valuation.map_mul, h4, Valuation.map_pow]
      exact mul_le_of_le_one_right' (pow_le_one' hB1 6)
    have hc1 : c * c ≤ c := mul_le_of_le_one_right' hc
    set Control := max (w (2 * q)) (max (w 4) (w (Q * (Q + 2)))) with hBAux
    have hSquareLeMax : c * c ≤ Control := h4 ▸ le_max_of_le_right (le_max_left _ _)
    have hTwoBound3 : c * w q ≤ Control := by rw [← Valuation.map_mul]; exact le_max_left _ _
    have slotDegree : ∀ Y : F, w Y ≤ Control → w (2 * Y) ≤ c * Control := fun Y hY => by
      rw [Valuation.map_mul]; exact mul_le_mul' le_rfl hY
    refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le (w.map_sub_le
      (slotDegree _ ?_) (slotDegree _ ?_)) (slotDegree _ ?_)) (slotDegree _ ?_)) (slotDegree _ ?_)) (slotDegree _ ?_)) ?_
    · rw [Valuation.map_mul]
      exact (mul_le_of_le_one_right' (hCastNonneg2.trans hc)).trans (hFourth4.trans hSquareLeMax)
    · rw [Valuation.map_mul]
      exact (mul_le_of_le_one_right' (d1.trans hc)).trans (hFourth4.trans hSquareLeMax)
    · rw [Valuation.map_mul]
      exact (mul_le_of_le_one_right' (hs1)).trans (hFourBound7.trans hSquareLeMax)
    · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
      refine le_trans ?_ hSquareLeMax
      calc c * w B ^ 6 * w A1 ≤ c * 1 * (c * 1) := mul_le_mul' (mul_le_mul' le_rfl
            (pow_le_one' hB1 6)) (hOneLe11.trans (mul_le_mul' le_rfl (mul_le_one' hs1 (max_le hs1 hc))))
        _ = c * c := by simp only [mul_one]
    · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
      calc c * w B ^ 4 * w q ≤ c * 1 * w q := mul_le_mul' (mul_le_mul' le_rfl
            (pow_le_one' hB1 4)) le_rfl
        _ ≤ Control := by rw [mul_one]; exact hTwoBound3
    · rw [Valuation.map_mul, Valuation.map_pow]
      calc w B ^ 4 * w A2 ≤ 1 * (c * (w q * 1)) := mul_le_mul' (pow_le_one' hB1 4)
            (G2.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl (max_le hqLower hc))))
        _ ≤ Control := by rw [one_mul, mul_one]; exact hTwoBound3
    · refine ValuationFieldModels.trans (mul_le_mul' le_rfl ?_)
      by_cases hlt : c < w Q
      · rw [max_eq_left hlt.le]
        have : w (Q + 2) = w Q := w.map_add_eq_of_lt_left hlt
        calc w Q * w Q = w Q * w (Q + 2) := by rw [this]
          _ = w (Q * (Q + 2)) := (Valuation.map_mul _ _ _).symm
          _ ≤ Control := le_max_of_le_right (le_max_right _ _)
      · rw [max_eq_right (le_of_not_gt hlt)]
        exact (mul_le_mul' (le_of_not_gt hlt) le_rfl).trans hSquareLeMax


end ArithmeticCore.ExistsOcticWithUniqueSingularRoot
