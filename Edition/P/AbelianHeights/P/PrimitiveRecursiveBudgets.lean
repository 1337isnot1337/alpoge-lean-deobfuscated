/- Reading edition
Proves that the explicit degree, height, and count functions are primitive recursive.
Combining them shows the cumulative tower budget with the explicit slope bound is
computable.
-/

module
public import P.AbelianHeights.T.ThetaRelationBudgets
public import P.AbelianHeights.F.FourierVanishingOrderLinearBounds
public import Mathlib.Computability.Partrec

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.BoundedDifferenceChartEquations

variable {α : Type} [Primcodable α] {g M r k H E C δ : α → ℕ}

private theorem primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem primrec_factorial8 : Primrec Nat.factorial := by
  have hf : Primrec₂ fun n a : ℕ => (n + 1) * a :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp .fst (.const 1)) .snd
  refine (Primrec.nat_rec₁ 1 hf).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

private theorem primrec_dimension_bound : Primrec reductionDenominatorBound := by
  have h1 : Primrec fun g : ℕ => 2 * (g + 1) ^ 2 * 4 ^ g :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2)
      (primrec_nat_pow.comp (Primrec.nat_add.comp .id (.const 1)) (.const 2))) (primrec_nat_pow.comp (.const 4) .id)
  have h2 : Primrec fun g : ℕ => 2 + 2 * g ^ 2 * 2 ^ g :=
    Primrec.nat_add.comp (.const 2) (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (.const 2) (primrec_nat_pow.comp .id (.const 2))) (primrec_nat_pow.comp (.const 2) .id))
  exact Primrec.nat_mul.comp h1 (Primrec.nat_add.comp (primrec_nat_pow.comp h2 .id) (.const 1))

private theorem primrec_sum_range2 {f : α → ℕ → ℕ} (hf : Primrec₂ f) :
    Primrec₂ fun a n => ∑ i ∈ Finset.range n, f a i := by
  have hg : Primrec₂ fun (a : α) (p : ℕ × ℕ) => p.2 + f a p.1 :=
    Primrec.nat_add.comp (Primrec.snd.comp .snd) (hf.comp .fst (Primrec.fst.comp .snd))
  refine (Primrec.nat_rec (.const 0) hg).of_eq fun a n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

private theorem primrec_dimension_gain (hg : Primrec g) : Primrec fun a => normalizedDimensionGain (g a) :=
  Primrec.nat_div.comp (Primrec.nat_mul.comp hg (Primrec.nat_add.comp hg (.const 1))) (.const 2)

private theorem primrec_eight_mul_sq (hM : Primrec M) : Primrec fun a => 8 * M a ^ 2 :=
  Primrec.nat_mul.comp (.const 8) (primrec_nat_pow.comp hM (.const 2))

private theorem primrec_action_signature_count (hg : Primrec g) (hM : Primrec M) :
    Primrec fun a => actionSignatureCount (g a) (M a) := by
  have hp : Primrec fun a => M a ^ (2 * g a) := primrec_nat_pow.comp hM (Primrec.nat_mul.comp (.const 2) hg)
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (primrec_factorial8.comp hp)
    (primrec_nat_pow.comp (primrec_eight_mul_sq hM) hp)) (primrec_nat_pow.comp (primrec_eight_mul_sq hM) (.const 2))

private theorem primrec_monomial_count_bound (hg : Primrec g) (hM : Primrec M) (hr : Primrec r) (hk : Primrec k)
    (hC : Primrec C) : Primrec fun a => monomialCountBound3 (g a) (M a) (r a) (k a) (C a) :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2) (primrec_action_signature_count hg hM))
    (primrec_eight_mul_sq hM)) (primrec_nat_pow.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (.const 3) hC) hk) hr) (primrec_dimension_gain hg))

private theorem primrec_relation_degree_bound (hg : Primrec g) (hM : Primrec M) (hr : Primrec r) (hk : Primrec k)
    (hC : Primrec C) : Primrec fun a => relationDegreeBound3 (g a) (M a) (r a) (k a) (C a) :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp hr hk)
    (Primrec.nat_sub.comp (primrec_monomial_count_bound hg hM hr hk hC) (.const 1))

private theorem primrec_coefficient_height_bound (hg : Primrec g) (hM : Primrec M) (hr : Primrec r) (hk : Primrec k)
    (hH : Primrec H) (hE : Primrec E) (hC : Primrec C) :
    Primrec fun a => coefficientHeightBound (g a) (M a) (r a) (k a) (H a) (E a) (C a) := by
  have hD := primrec_dimension_gain hg
  have hW := primrec_relation_degree_bound hg hM hr hk hC
  have h1 : Primrec fun a => 2 ^ (normalizedDimensionGain (g a) * r a) :=
    primrec_nat_pow.comp (.const 2) (Primrec.nat_mul.comp hD hr)
  have h2 : Primrec fun a => (2 ^ normalizedDimensionGain (g a) * H a) ^ relationDegreeBound3 (g a) (M a) (r a) (k a) (C a) :=
    primrec_nat_pow.comp (Primrec.nat_mul.comp (primrec_nat_pow.comp (.const 2) hD) hH) hW
  have h3 : Primrec fun a => (C a * (relationDegreeBound3 (g a) (M a) (r a) (k a) (C a) + 1) + 1) ^
      ((E a + normalizedDimensionGain (g a)) * relationDegreeBound3 (g a) (M a) (r a) (k a) (C a) + normalizedDimensionGain (g a) * r a) :=
    primrec_nat_pow.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hC (Primrec.nat_add.comp hW (.const 1)))
      (.const 1)) (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp hE hD) hW)
        (Primrec.nat_mul.comp hD hr))
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp h1 h2) h3

private theorem primrec_relation_size_bound (hg : Primrec g) (hM : Primrec M) (hr : Primrec r) (hk : Primrec k)
    (hH : Primrec H) (hE : Primrec E) (hC : Primrec C) :
    Primrec fun a => relationSizeBound2 (g a) (M a) (r a) (k a) (H a) (E a) (C a) := by
  have hS : Primrec fun a => monomialCountBound3 (g a) (M a) (r a) (k a) (C a) ^ (r a - 1) :=
    primrec_nat_pow.comp (primrec_monomial_count_bound hg hM hr hk hC) (Primrec.nat_sub.comp hr (.const 1))
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp hS hS)
    (Primrec.nat_add.comp (primrec_coefficient_height_bound hg hM hr hk hH hE hC) (.const 1))

private theorem primrec_radical_instance_size (hg : Primrec g) (hM : Primrec M) (hk : Primrec k) (hH : Primrec H)
    (hE : Primrec E) (hC : Primrec C) (hδ : Primrec δ) :
    Primrec fun a => radicalInstanceSize (g a) (M a) (k a) (H a) (E a) (C a) (δ a) := by
  have hr : Primrec fun a => normalizedDimensionGain (g a) + 2 := Primrec.nat_add.comp (primrec_dimension_gain hg) (.const 2)
  have hW := primrec_relation_degree_bound hg hM hr hk hC
  exact Primrec.nat_add.comp hW
    (Primrec.nat_mul.comp (primrec_relation_size_bound hg hM hr hk hH hE hC) (primrec_nat_pow.comp hδ hW))

private theorem primrec_determinant_weight : Primrec determinantWeight :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (primrec_dimension_gain .id) (.const 1))
    (Primrec.nat_mul.comp (.const 2) (Primrec.nat_add.comp .id (.const 1)))

private theorem primrec_determinant_exponent : Primrec determinantExponent :=
  Primrec.nat_mul.comp (Primrec.nat_add.comp (primrec_dimension_gain .id) (.const 1))
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) primrec_determinant_weight)
      (Primrec.nat_mul.comp (.const 2) (primrec_dimension_gain .id))) (.const 4))

private theorem primrec_determinant_height_const : Primrec determinantHeightConst :=
  Primrec.nat_mul.comp (primrec_factorial8.comp (Primrec.nat_add.comp (primrec_dimension_gain .id) (.const 1)))
    (primrec_nat_pow.comp (.const 2) (Primrec.nat_mul.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp (primrec_dimension_gain .id) .id) (.const 1))
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) primrec_determinant_weight)
        (Primrec.nat_mul.comp (.const 2) (primrec_dimension_gain .id))) (.const 4))))

private theorem primrec_jacobian_exponent : Primrec jacobianExponent :=
  Primrec.nat_mul.comp (Primrec.nat_add.comp (primrec_dimension_gain .id) (.const 1))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .id) (.const 4))

private theorem primrec_jacobian_height_const : Primrec jacobianHeightConst :=
  Primrec.nat_mul.comp primrec_factorial8 (primrec_nat_pow.comp (.const 2) (Primrec.nat_mul.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp (primrec_dimension_gain .id) .id) (.const 1))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .id) (.const 4))))

private theorem primrec_slope_bound : Primrec₂ vanishingOrderSlopeBound := by
  have hD : Primrec fun p : ℕ × ℕ => reductionDenominatorBound p.1 ^ 2 :=
    primrec_nat_pow.comp (primrec_dimension_bound.comp .fst) (.const 2)
  have h1 : Primrec fun p : ℕ × ℕ => 1 + 2 * p.2 ^ (2 * p.1) * (2 + 2 * reductionDenominatorBound p.1 ^ 2) ^ p.1 :=
    Primrec.nat_add.comp (.const 1) (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2)
      (primrec_nat_pow.comp .snd (Primrec.nat_mul.comp (.const 2) .fst)))
      (primrec_nat_pow.comp (Primrec.nat_add.comp (.const 2) (Primrec.nat_mul.comp (.const 2) hD)) .fst))
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp h1
    (primrec_nat_pow.comp .snd (.const 2))) hD) (.const 1)

private theorem primrec_tower_budget : Primrec₂ (cumulativeBound2 vanishingOrderSlopeBound) := by
  have hg : Primrec fun p : ℕ × ℕ => p.1 := .fst
  have hM : Primrec fun p : ℕ × ℕ => p.2 := .snd
  have hC : Primrec fun p : ℕ × ℕ => max 1 (vanishingOrderSlopeBound p.1 p.2) :=
    Primrec.nat_max.comp (.const 1) primrec_slope_bound
  have hg' : Primrec fun p : ℕ × ℕ => p.1 + 1 := Primrec.nat_add.comp hg (.const 1)
  have hC' : Primrec fun p : ℕ × ℕ => max 1 (vanishingOrderSlopeBound (p.1 + 1) p.2) :=
    Primrec.nat_max.comp (.const 1) (primrec_slope_bound.comp hg' hM)
  have hD := primrec_dimension_gain hg
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (primrec_radical_instance_size hg hM (.const 1) (primrec_nat_pow.comp (.const 2) hg) (.const 0) hC (.const 1))
    (primrec_radical_instance_size hg hM (primrec_determinant_weight.comp hg) (primrec_determinant_height_const.comp hg) (primrec_determinant_exponent.comp hg) hC
      (primrec_nat_pow.comp hM (Primrec.nat_mul.comp (.const 2) hD))))
    (primrec_radical_instance_size hg hM (Primrec.nat_add.comp hg (.const 2)) (primrec_jacobian_height_const.comp hg) (primrec_jacobian_exponent.comp hg)
      hC (primrec_nat_pow.comp hM hg)))
    (primrec_radical_instance_size hg' hM (.const 1) (primrec_nat_pow.comp (.const 2) hg') (.const 0) hC' (.const 1))

theorem computable_cumulative_budget : Computable (cumulativeTowerBudget vanishingOrderSlopeBound) := by
  have h : Primrec₂ fun t g : ℕ => ∑ M ∈ Finset.range (t + 1), cumulativeBound2 vanishingOrderSlopeBound g M :=
    (primrec_sum_range2 primrec_tower_budget).comp .snd (Primrec.nat_add.comp .fst (.const 1))
  exact ((primrec_sum_range2 h).comp .id (Primrec.nat_add.comp .id (.const 2))).to_comp

end ArithmeticCore.AbelianHeights2.BoundedDifferenceChartEquations
