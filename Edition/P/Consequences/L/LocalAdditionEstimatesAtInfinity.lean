/- Reading edition
Uses chord and tangent identities to show that sums retain large x-valuation and that x/y
is approximately additive when both x-valuations exceed one.
-/

module
public import P.Consequences.W.WeierstrassCoordinateLawsAndDivisionLattices

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

variable {A K : Type*} [AddCommGroup A] [Field K] {N : AddSubgroup A} {g₂ g₃ : K} {X Y : A → K}

private theorem normalized_line_cubic_identities {xa xb2 xc2 lam nu α β : K}
    (hQ : 4 * xa ^ 3 - g₂ * xa - g₃ = (lam * xa + nu) ^ 2)
    (hq : 4 * (xa ^ 2 + xa * xb2 + xb2 ^ 2) - lam ^ 2 * (xa + xb2) - (g₂ + 2 * lam * nu) = 0)
    (hx3 : 4 * (xa + xb2 + xc2) = lam ^ 2) (hαβ : α + β * lam = 0) (hDLe11 : β * nu = 1) :
    4 - g₂ * α ^ 2 - g₃ * α ^ 3 =
        4 * (β * (lam * xa + nu)) * (β * (lam * xb2 + nu)) * (β * (lam * xc2 + nu)) ∧
      -2 * g₂ * α * β - 3 * g₃ * α ^ 2 * β =
        -4 * β * (xa * (β * (lam * xb2 + nu)) * (β * (lam * xc2 + nu)) +
          (β * (lam * xa + nu)) * xb2 * (β * (lam * xc2 + nu)) +
          (β * (lam * xa + nu)) * (β * (lam * xb2 + nu)) * xc2) := by
  have h2 : g₂ + 2 * lam * nu = -4 * (xa * xb2 + xa * xc2 + xb2 * xc2) := by
    linear_combination (-1) * hq + (xa + xb2) * hx3
  have h3 : g₃ + nu ^ 2 = 4 * xa * xb2 * xc2 := by linear_combination xa ^ 2 * hx3 - xa * h2 - hQ
  have hl : lam + nu * α = 0 := by linear_combination nu * hαβ - lam * hDLe11
  have hy : ∀ x, β * (lam * x + nu) = 1 - α * x := fun x => by linear_combination x * hαβ + hDLe11
  rw [hy, hy, hy]
  constructor
  · linear_combination α * hx3 - α ^ 2 * h2 - α ^ 3 * h3 + α * (lam + nu * α) * hl
  · linear_combination β * hx3 - 2 * α * β * h2 - 3 * α ^ 2 * β * h3 + β * (lam + 3 * nu * α) * hl

private theorem local_params_of_large_x (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {x y : K} (hc : y ^ 2 = 4 * x ^ 3 - g₂ * x - g₃)
    (hx : 1 < v x) : y ≠ 0 ∧ 0 < v (x / y) ∧ v (x / y) < 1 ∧ v (1 / y) = v (x / y) ^ 3 := by
  have h4 : v 4 = 1 := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have hx3 : v x < v x ^ 3 := lt_self_pow₀ hx (by norm_num)
  have hValLinearLtCubic : v (g₂ * x + g₃) < v (4 * x ^ 3) := by
    rw [map_mul, map_pow, h4, one_mul]
    refine lt_of_le_of_lt (v.map_add_le ?_ ?_) hx3
    · rw [map_mul]; exact mul_le_of_le_one_left (by positivity) hg₂
    · exact hg₃.trans hx.le
  have hy2 : v y ^ 2 = v x ^ 3 := by
    rw [← map_pow, hc, show 4 * x ^ 3 - g₂ * x - g₃ = 4 * x ^ 3 - (g₂ * x + g₃) by ring,
      v.map_sub_eq_of_lt_left hValLinearLtCubic, map_mul, map_pow, h4, one_mul]
  have hx0 : 0 < v x := zero_lt_one.trans hx
  have hw : 0 < v y := by
    rcases (show (0 : ℝ≥0) ≤ v y by positivity).lt_or_eq with h | h
    · exact h
    · rw [← h] at hy2; rw [zero_pow two_ne_zero] at hy2; exact absurd hy2.symm (pow_pos hx0 3).ne'
  have hy0 : y ≠ 0 := (v.ne_zero_iff).1 hw.ne'
  refine ⟨hy0, ?_, ?_, ?_⟩
  · rw [map_div₀]; exact div_pos hx0 hw
  · rw [map_div₀, div_lt_one hw]
    have : v x ^ 2 < v y ^ 2 := by rw [hy2]; exact pow_lt_pow_right₀ hx (by norm_num)
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
  · rw [map_div₀, map_div₀, map_one, div_pow, ← hy2]
    field_simp

private theorem local_line_coefficient_bounds (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {sa2 invYa sb ub : K} {m : ℝ≥0} (hm : m < 1)
    (hsa : v sa2 ≤ m) (hSbLe : v sb ≤ m) (hua : v invYa ≤ m ^ 3) (hUbLe : v ub ≤ m ^ 3) :
    v (1 + g₂ * sb * (invYa + ub) + g₃ * (invYa ^ 2 + invYa * ub + ub ^ 2)) = 1 ∧
      v (4 * (sa2 ^ 2 + sa2 * sb + sb ^ 2) - g₂ * invYa ^ 2) ≤ m ^ 2 := by
  have hm1 : m ≤ 1 := hm.le
  have hCubeLeSelf : m ^ 3 ≤ m := pow_le_of_le_one (by positivity) hm1 (by norm_num)
  have hLocalAux3 : v invYa ≤ m := hua.trans hCubeLeSelf
  have hUbEq : v ub ≤ m := hUbLe.trans hCubeLeSelf
  have h4 : v 4 = 1 := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have hmm : m * m ≤ m := mul_le_of_le_one_left (by positivity) hm1
  have prod : ∀ x y, v x ≤ m → v y ≤ m → v (x * y) ≤ m * m := fun x y hx hy => by
    rw [map_mul]; exact mul_le_mul' hx hy
  constructor
  · rw [add_assoc]
    apply v.map_one_add_of_lt
    refine lt_of_le_of_lt (v.map_add_le ?_ ?_) hm
    · rw [map_mul, map_mul]
      calc v g₂ * v sb * v (invYa + ub) ≤ 1 * m * m := by
            gcongr
            exact v.map_add_le hLocalAux3 hUbEq
        _ ≤ m := by rw [one_mul]; exact hmm
    · rw [map_mul]
      calc v g₃ * v (invYa ^ 2 + invYa * ub + ub ^ 2) ≤ 1 * m := by
            gcongr
            rw [sq, sq]
            exact v.map_add_le (v.map_add_le ((prod _ _ hLocalAux3 hLocalAux3).trans hmm)
              ((prod _ _ hLocalAux3 hUbEq).trans hmm)) ((prod _ _ hUbEq hUbEq).trans hmm)
        _ = m := one_mul m
  · refine v.map_sub_le ?_ ?_
    · rw [map_mul, h4, one_mul, sq sa2, sq sb, sq m]
      exact v.map_add_le (v.map_add_le (prod _ _ hsa hsa) (prod _ _ hsa hSbLe)) (prod _ _ hSbLe hSbLe)
    · rw [map_mul, map_pow]
      calc v g₂ * v invYa ^ 2 ≤ 1 * (m ^ 3) ^ 2 := by gcongr
        _ ≤ m ^ 2 := by
          rw [one_mul, ← pow_mul]
          exact pow_le_pow_of_le_one (by positivity)     hm1 (by norm_num)

private theorem local_add_estimate_of_line (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {xa ya xb2 yb xc2 yc lam nu α β : K} {m : ℝ≥0} (hm0 : 0 < m)
    (hm : m < 1) (hα : v α ≤ m ^ 2) (hβ : v β ≤ m ^ 3) (hya : ya ≠ 0) (hyb : yb ≠ 0)
    (hca : ya ^ 2 = 4 * xa ^ 3 - g₂ * xa - g₃) (hc3 : yc ^ 2 = 4 * xc2 ^ 3 - g₂ * xc2 - g₃)
    (hYaLine : ya = lam * xa + nu) (hYbLine : yb = lam * xb2 + nu) (hYcLine : yc = -(lam * xc2 + nu))
    (hq : 4 * (xa ^ 2 + xa * xb2 + xb2 ^ 2) - lam ^ 2 * (xa + xb2) - (g₂ + 2 * lam * nu) = 0)
    (hx3 : xc2 = lam ^ 2 / 4 - xa - xb2) (hαβ : α + β * lam = 0) (hDLe11 : β * nu = 1) :
    1 < v xc2 ∧ v (xc2 / yc - xa / ya - xb2 / yb) < m := by
  have h4 : v 4 = 1 := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have hFourNeZero : (4 : K) ≠ 0 := fun h => by rw [h, map_zero] at h4; exact zero_ne_one h4
  have hQ : 4 * xa ^ 3 - g₂ * xa - g₃ = (lam * xa + nu) ^ 2 := by rw [← hYaLine, hca]
  have hFourSumEqLamSq : 4 * (xa + xb2 + xc2) = lam ^ 2 := by rw [hx3]; field_simp; ring
  obtain ⟨hA, hB⟩ := normalized_line_cubic_identities hQ hq hFourSumEqLamSq hαβ hDLe11
  rw [← hYaLine, ← hYbLine] at hA hB
  have hm1 : m ≤ 1 := hm.le
  have hα1 : v α < 1 := hα.trans_lt (pow_lt_one₀ (by positivity) hm (by norm_num))
  have hValBetaLtOne : v β < 1 := hβ.trans_lt (pow_lt_one₀ (by positivity) hm (by norm_num))
  have hValDenomEqOne : v (4 - g₂ * α ^ 2 - g₃ * α ^ 3) = 1 := by
    rw [show 4 - g₂ * α ^ 2 - g₃ * α ^ 3 = 4 - (g₂ * α ^ 2 + g₃ * α ^ 3) by ring,
      v.map_sub_eq_of_lt_left, h4]
    rw [h4]
    refine v.map_add_lt ?_ ?_ <;> rw [map_mul, map_pow]
    · exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hg₂)
        (pow_lt_one₀ (by positivity) hα1 (by norm_num))
    · exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hg₃)
        (pow_lt_one₀ (by positivity) hα1 (by norm_num))
  have hDenomNeZero : 4 - g₂ * α ^ 2 - g₃ * α ^ 3 ≠ 0 := fun h => by
    rw [h, map_zero] at hValDenomEqOne; exact zero_ne_one hValDenomEqOne
  have hLineValueNeZero : lam * xc2 + nu ≠ 0 := fun h => by rw [h, mul_zero, mul_zero] at hA; exact hDenomNeZero hA
  have hBetaNeZero : β ≠ 0 := fun h => by rw [h, zero_mul] at hDLe11; exact zero_ne_one hDLe11
  have hBetaMulLine : β * (lam * xc2 + nu) = 1 - α * xc2 := by linear_combination xc2 * hαβ + hDLe11
  constructor
  · by_contra hle
    push Not at hle
    have hv1 : v (β * (lam * xc2 + nu)) = 1 := by
      rw [hBetaMulLine]
      apply v.map_one_sub_of_lt
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hle) hα1
    have hvy : v (lam * xc2 + nu) ≤ 1 := by
      rw [← sq_le_one_iff₀ (by positivity), ← map_pow, ← neg_sq, ← hYcLine, hc3]
      refine v.map_sub_le (v.map_sub_le ?_ ?_) hg₃
      · rw [map_mul, map_pow, h4, one_mul]; exact pow_le_one₀ (by positivity) hle
      · rw [map_mul]; exact mul_le_one' hg₂ hle
    rw [map_mul] at hv1
    have : v β * v (lam * xc2 + nu) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hvy) hValBetaLtOne
    exact this.ne hv1
  · have key : xc2 / yc - xa / ya - xb2 / yb = (-2 * g₂ * α * β - 3 * g₃ * α ^ 2 * β) /
        (4 - g₂ * α ^ 2 - g₃ * α ^ 3) := by
      rw [eq_div_iff hDenomNeZero, hA, hB, hYcLine]
      generalize lam * xc2 + nu = y at hLineValueNeZero ⊢
      field_simp
      ring
    rw [key, map_div₀, hValDenomEqOne, div_one]
    have h3 : v 3 ≤ 1 := by
      rw [show (3 : K) = 2 + 1 by norm_num]
      exact v.map_add_le h2.le (map_one v).le
    calc v (-2 * g₂ * α * β - 3 * g₃ * α ^ 2 * β) = v (β * α * (-(2 * g₂) - 3 * g₃ * α)) := by
          congr 1; ring
      _ ≤ m ^ 3 * m ^ 2 * 1 := by
          rw [map_mul, map_mul]
          gcongr
          refine v.map_sub_le ?_ ?_
          · rw [v.map_neg, map_mul, h2, one_mul]; exact hg₂
          · rw [map_mul, map_mul]
            exact mul_le_one' (mul_le_one' h3 hg₃) hα1.le
      _ = m ^ 5 := by ring
      _ < m := pow_lt_self_of_lt_one₀ hm0 hm (by norm_num)

private theorem exists_bounded_line_coefficients (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {xa ya xb2 yb : K} {m : ℝ≥0} (hm : m < 1) (hya : ya ≠ 0)
    (hyb : yb ≠ 0) (hca : ya ^ 2 = 4 * xa ^ 3 - g₂ * xa - g₃)
    (hcb : yb ^ 2 = 4 * xb2 ^ 3 - g₂ * xb2 - g₃)
    (hsa : v (xa / ya) ≤ m) (hSbLe : v (xb2 / yb) ≤ m) (hua : v (1 / ya) ≤ m ^ 3)
    (hUbLe : v (1 / yb) ≤ m ^ 3) :
    ∃ α β, v α ≤ m ^ 2 ∧ v β ≤ m ^ 3 ∧ α * xa + β * ya = 1 ∧ α * xb2 + β * yb = 1 ∧
      (xa = xb2 → ya = yb → α + β * ((12 * xa ^ 2 - g₂) / (2 * ya)) = 0) := by
  obtain ⟨sa2, hS1Def2⟩ : ∃ s, s = xa / ya := ⟨_, rfl⟩
  obtain ⟨sb, hS2Def2⟩ : ∃ s, s = xb2 / yb := ⟨_, rfl⟩
  obtain ⟨invYa, hUaDef⟩ : ∃ u, u = 1 / ya := ⟨_, rfl⟩
  obtain ⟨ub, hUbDef⟩ : ∃ u, u = 1 / yb := ⟨_, rfl⟩
  rw [← hS1Def2] at hsa
  rw [← hS2Def2] at hSbLe
  rw [← hUaDef] at hua
  rw [← hUbDef] at hUbLe
  obtain ⟨hD, hN⟩ := local_line_coefficient_bounds v h2 hg₂ hg₃ hm hsa hSbLe hua hUbLe
  obtain ⟨D, hDEq⟩ : ∃ D, D = 1 + g₂ * sb * (invYa + ub) + g₃ * (invYa ^ 2 + invYa * ub + ub ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨N, hNDef5⟩ : ∃ N, N = 4 * (sa2 ^ 2 + sa2 * sb + sb ^ 2) - g₂ * invYa ^ 2 := ⟨_, rfl⟩
  rw [← hDEq] at hD
  rw [← hNDef5] at hN
  have hTwoNe7 : (2 : K) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
  have hD0 : D ≠ 0 := fun h => by rw [h, map_zero] at hD; exact zero_ne_one hD
  have hDivMulD : N / D * D = N := div_mul_cancel₀ N hD0
  have hUaCubic : invYa = 4 * sa2 ^ 3 - g₂ * sa2 * invYa ^ 2 - g₃ * invYa ^ 3 := by
    subst hS1Def2 hUaDef
    field_simp
    linear_combination hca
  have hsub : ub = 4 * sb ^ 3 - g₂ * sb * ub ^ 2 - g₃ * ub ^ 3 := by
    subst hS2Def2 hUbDef
    field_simp
    linear_combination hcb
  have hDiffMulDEqZero : (N / D * (sa2 - sb) - (invYa - ub)) * D = 0 := by
    rw [hDEq, hNDef5] at hDivMulD ⊢
    linear_combination (sa2 - sb) * hDivMulD - hUaCubic + hsub
  have hla : N / D * xa + (invYa - N / D * sa2) * ya = 1 := by
    subst hS1Def2 hUaDef
    field_simp
    ring
  refine ⟨N / D, invYa - N / D * sa2, ?_, ?_, hla, ?_, ?_⟩
  · rw [map_div₀, hD, div_one]; exact hN
  · refine v.map_sub_le hua ?_
    rw [map_mul, map_div₀, hD, div_one]
    exact (mul_le_mul' hN hsa).trans_eq (by ring)
  · have hc := (mul_eq_zero.1 hDiffMulDEqZero).resolve_right hD0
    have hUbEq : ub = N / D * sb + (invYa - N / D * sa2) := by linear_combination hc
    rw [hS2Def2, hUbDef] at hUbEq
    calc N / D * xb2 + (invYa - N / D * sa2) * yb = (N / D * (xb2 / yb) + (invYa - N / D * sa2)) * yb := by
          field_simp
      _ = 1 := by rw [← hUbEq]; field_simp
  · intro hx hy
    subst hx hy
    have e1 : (N / D + (invYa - N / D * sa2) * ((12 * xa ^ 2 - g₂) / (2 * ya))) * D =
        N * (1 - sa2 * ((12 * xa ^ 2 - g₂) / (2 * ya))) +
          D * invYa * ((12 * xa ^ 2 - g₂) / (2 * ya)) := by
      linear_combination (1 - sa2 * ((12 * xa ^ 2 - g₂) / (2 * ya))) * hDivMulD
    have e2 : N * (1 - sa2 * ((12 * xa ^ 2 - g₂) / (2 * ya))) +
        D * invYa * ((12 * xa ^ 2 - g₂) / (2 * ya)) = 0 := by
      subst hNDef5 hDEq hS1Def2 hS2Def2 hUaDef hUbDef
      field_simp
      linear_combination (36 * xa ^ 2 - 3 * g₂) * hca
    rw [e2] at e1
    exact (mul_eq_zero.1 e1).resolve_right hD0

theorem WeierstrassCoordinateLaws.valuation_x_add_and_ratio_error_lt (h : WeierstrassCoordinateLaws N g₂ g₃ X Y) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {a b : A} (ha : a ∉ N) (hb : b ∉ N) (hab : a + b ∉ N)
    (hXaLarge : 1 < v (X a)) (hXbLarge : 1 < v (X b)) :
    1 < v (X (a + b)) ∧ v (X (a + b) / Y (a + b) - X a / Y a - X b / Y b) <
      max (v (X a / Y a)) (v (X b / Y b)) := by
  have hca := h.onCurve a ha
  have hcb := h.onCurve b hb
  obtain ⟨hya, hLocalEqA, hLocalBoundA, hua⟩ := local_params_of_large_x v h2 hg₂ hg₃ hca hXaLarge
  obtain ⟨hyb, hLocalEqB, hLocalBoundB, hUbLe⟩ := local_params_of_large_x v h2 hg₂ hg₃ hcb hXbLarge
  have hm0 : 0 < max (v (X a / Y a)) (v (X b / Y b)) := lt_max_of_lt_left hLocalEqA
  have hm1 : max (v (X a / Y a)) (v (X b / Y b)) < 1 := max_lt hLocalBoundA hLocalBoundB
  have hsa := le_max_left (v (X a / Y a)) (v (X b / Y b))
  have hSbLe := le_max_right (v (X a / Y a)) (v (X b / Y b))
  have hLocalAux3 : v (1 / Y a) ≤ (max (v (X a / Y a)) (v (X b / Y b))) ^ 3 := by
    rw [hua]; exact pow_le_pow_left₀ (by positivity) hsa 3
  have hUbEq : v (1 / Y b) ≤ (max (v (X a / Y a)) (v (X b / Y b))) ^ 3 := by
    rw [hUbLe]; exact pow_le_pow_left₀ (by positivity) hSbLe 3
  obtain ⟨α, β, hα, hβ, hla, hlb, htan⟩ :=
    exists_bounded_line_coefficients v h2 hg₂ hg₃ hm1 hya hyb hca hcb hsa hSbLe hLocalAux3 hUbEq
  have hTwoNe7 : (2 : K) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
  obtain ⟨lam, nu, hYaLine, hYbLine, hYcLine, hq, hx3, hαβ, hDLe11⟩ : ∃ lam nu, Y a = lam * X a + nu ∧
      Y b = lam * X b + nu ∧ Y (a + b) = -(lam * X (a + b) + nu) ∧
      4 * (X a ^ 2 + X a * X b + X b ^ 2) - lam ^ 2 * (X a + X b) - (g₂ + 2 * lam * nu) = 0 ∧
      X (a + b) = lam ^ 2 / 4 - X a - X b ∧ α + β * lam = 0 ∧ β * nu = 1 := by
    by_cases hx : X a = X b
    · have hN := (h.fibre a b ha hb hx).resolve_right hab
      have hy := (h.periodic a b hN).2
      have hDoubleNotMem : a + a ∉ N := fun h' => hab (by
        have := N.sub_mem h' hN
        rwa [show a + a - (a - b) = a + b by abel] at this)
      obtain ⟨hLogBound33, hAddSpec2⟩ := h.periodic (a + b) (a + a)
        (by rw [show a + b - (a + a) = -(a - b) by abel]; exact N.neg_mem hN)
      obtain ⟨hdx, hdy⟩ := h.double a ha hDoubleNotMem
      have hTangent4 := htan hx hy
      refine ⟨(12 * X a ^ 2 - g₂) / (2 * Y a), Y a - (12 * X a ^ 2 - g₂) / (2 * Y a) * X a, by ring,
        by rw [← hy, ← hx]; ring, by rw [hAddSpec2, hdy, hLogBound33]; ring, ?_,
        by rw [hLogBound33, hdx, ← hx]; ring, hTangent4, ?_⟩
      · rw [← hx]
        field_simp
        ring
      · linear_combination hla - X a * hTangent4
    · obtain ⟨hLogBound33, hAddSpec2⟩ := h.add a b ha hb hab hx
      have hxx : X a - X b ≠ 0 := sub_ne_zero.2 hx
      obtain ⟨lam, hLamEq⟩ : ∃ l, l = (Y a - Y b) / (X a - X b) := ⟨_, rfl⟩
      rw [← hLamEq] at hLogBound33 hAddSpec2
      have hLamMulDiff : lam * (X a - X b) = Y a - Y b := by rw [hLamEq]; field_simp
      have hYbLine : Y b = lam * X b + (Y a - lam * X a) := by linear_combination hLamMulDiff
      have hαβ : α + β * lam = 0 := by
        have : (α + β * lam) * (X a - X b) = 0 := by
          linear_combination hla - hlb + β * hYbLine
        exact (mul_eq_zero.1 this).resolve_right hxx
      refine ⟨lam, Y a - lam * X a, by ring, hYbLine, by rw [hAddSpec2]; ring, ?_, hLogBound33, hαβ,
        by linear_combination hla - X a * hαβ⟩
      have : (4 * (X a ^ 2 + X a * X b + X b ^ 2) - lam ^ 2 * (X a + X b) -
          (g₂ + 2 * lam * (Y a - lam * X a))) * (X a - X b) = 0 := by
        linear_combination (-1) * hca + hcb + ((lam * (X a - X b) - (Y a - Y b)) - 2 * Y b) * hLamMulDiff
      exact (mul_eq_zero.1 this).resolve_right hxx
  exact local_add_estimate_of_line v h2 hg₂ hg₃ hm0 hm1 hα hβ hya hyb hca (h.onCurve _ hab) hYaLine hYbLine hYcLine hq hx3
    hαβ hDLe11

end ArithmeticResults.DegreeTheory
