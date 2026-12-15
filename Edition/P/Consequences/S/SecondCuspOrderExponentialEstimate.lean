/- Reading edition
Combines coefficient bounds, divisibility restrictions and exponential double sum
estimates to bound the second cusp order by 1980 p N0 for primes p ≥ 37.
-/

module
public import P.Consequences.S.SecondCuspOrderIndependence

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

private theorem two_mul_le_exp_sub_exp_neg {z : ℝ} (hz : 0 ≤ z) : 2 * z ≤ exp z - exp (-z) := by
  have h := Real.self_le_sinh_iff.mpr hz
  rw [Real.sinh_eq] at h
  linarith

private theorem mul_sum_exp_neg_mul_le {v : ℝ} (hWitness : 0 < v) (M : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    (a : ℝ) * ∑ d ∈ Finset.Icc 1 M, exp (-(v * (a * d))) ≤ exp (-(v * a / 2)) / v := by
  set s := exp (-(v * a / 2)) with hs
  have haPos : (0 : ℝ) < a := by exact_mod_cast ha
  have hva : 0 < v * a := mul_pos hWitness haPos
  have hs0 : 0 < s := exp_pos _
  have hs1 : s < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsSqLt : s ^ 2 < 1 := by nlinarith
  have hExpSumEq : ∀ d : ℕ, exp (-(v * (a * d))) = (s ^ 2) ^ d := by
    intro d
    rw [hs, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hExpSumEq]
  have hGeomSum : ∑ d ∈ Finset.Icc 1 M, (s ^ 2) ^ d ≤ (s ^ 2) ^ 1 / (1 - s ^ 2) := by
    rw [← Finset.Ico_add_one_right_eq_Icc]
    exact geom_sum_Ico_le_of_lt_one (by positivity) hsSqLt
  have hE : exp (v * a / 2) * s = 1 := by rw [hs, ← Real.exp_add]; simp
  have hExpBound := two_mul_le_exp_sub_exp_neg (z := v * a / 2) (by linarith)
  rw [← hs] at hExpBound
  have hASV : (a : ℝ) * s ^ 2 * v ≤ s * (1 - s ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_right hExpBound (sq_nonneg s)
    have h2 : (exp (v * a / 2) - s) * s ^ 2 = s * (1 - s ^ 2) := by
      linear_combination s * hE
    nlinarith
  calc (a : ℝ) * ∑ d ∈ Finset.Icc 1 M, (s ^ 2) ^ d ≤ a * ((s ^ 2) ^ 1 / (1 - s ^ 2)) :=
        mul_le_mul_of_nonneg_left hGeomSum haPos.le
    _ ≤ s / v := by
        rw [pow_one, ← mul_div_assoc, div_le_div_iff₀ (by linarith) hWitness]
        exact hASV

private theorem double_sum_mul_exp_neg_le {v : ℝ} (hWitness : 0 < v) (M : ℕ) :
    ∑ a ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc 1 M, (a : ℝ) * exp (-(v * (a * d))) ≤ 2 / v ^ 2 := by
  set r := exp (-(v / 2)) with hr
  have hr0 : 0 < r := exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hExpSumEq : ∀ a : ℕ, exp (-(v * a / 2)) / v = r ^ a / v := by
    intro a
    rw [hr, ← Real.exp_nat_mul]
    congr 2
    ring
  have hE : exp (v / 2) * r = 1 := by rw [hr, ← Real.exp_add]; simp
  have hExpLe := Real.add_one_le_exp (v / 2)
  have hrv : r * v ≤ 2 * (1 - r) := by nlinarith
  calc ∑ a ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc 1 M, (a : ℝ) * exp (-(v * (a * d)))
        = ∑ a ∈ Finset.Icc 1 M, (a : ℝ) * ∑ d ∈ Finset.Icc 1 M, exp (-(v * (a * d))) := by
          simp_rw [Finset.mul_sum]
    _ ≤ ∑ a ∈ Finset.Icc 1 M, exp (-(v * a / 2)) / v :=
          Finset.sum_le_sum fun a ha => mul_sum_exp_neg_mul_le hWitness M (Finset.mem_Icc.mp ha).1
    _ = (∑ a ∈ Finset.Icc 1 M, r ^ a) / v := by
          simp_rw [hExpSumEq, Finset.sum_div]
    _ ≤ (r ^ 1 / (1 - r)) / v := by
          gcongr
          rw [← Finset.Ico_add_one_right_eq_Icc]
          exact geom_sum_Ico_le_of_lt_one hr0.le hr1
    _ ≤ 2 / v ^ 2 := by
          rw [pow_one, div_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
          nlinarith
private theorem sum_dvd_le_sum_multiples {n : ℕ} (hn : 0 < n) (M : ℕ) {g : ℕ → ℝ} (hg : ∀ a, 0 ≤ g a) :
    ∑ a ∈ Finset.Icc 1 M, (if n ∣ a then g a else 0) ≤ ∑ a ∈ Finset.Icc 1 M, g (n * a) := by
  rw [← Finset.sum_filter]
  calc ∑ a ∈ (Finset.Icc 1 M).filter (n ∣ ·), g a
        ≤ ∑ a ∈ (Finset.Icc 1 M).image (n * ·), g a := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun a _ _ => hg a
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_Icc] at hx
          obtain ⟨⟨hx1, hxUpper⟩, y, rfl⟩ := hx
          refine Finset.mem_image.mpr ⟨y, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
          · rcases Nat.eq_zero_or_pos y with h | h
            · simp [h] at hx1
            · exact h
          · exact le_trans (Nat.le_mul_of_pos_left y hn) hxUpper
    _ = ∑ a ∈ Finset.Icc 1 M, g (n * a) :=
          Finset.sum_image fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hn h

private theorem double_sum_dvd_le_sum_multiples {n : ℕ} (hn : 0 < n) (M : ℕ) {f : ℕ → ℕ → ℝ}
    (hf : ∀ a d, 0 ≤ f a d) :
    ∑ a ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc 1 M, (if n ∣ a ∧ n ∣ d then f a d else 0) ≤
      ∑ a ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc 1 M, f (n * a) (n * d) := by
  calc ∑ a ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc 1 M, (if n ∣ a ∧ n ∣ d then f a d else 0)
        = ∑ a ∈ Finset.Icc 1 M,
            (if n ∣ a then ∑ d ∈ Finset.Icc 1 M, (if n ∣ d then f a d else 0) else 0) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          split_ifs with ha <;> simp [ha]
    _ ≤ ∑ a ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc 1 M, (if n ∣ d then f (n * a) d else 0) :=
          sum_dvd_le_sum_multiples hn M fun a => Finset.sum_nonneg fun d _ => by
            split_ifs <;> simp [hf]
    _ ≤ ∑ a ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc 1 M, f (n * a) (n * d) :=
          Finset.sum_le_sum fun a _ => sum_dvd_le_sum_multiples hn M fun d => hf _ _

private theorem lower_weight_nonneg {p : ℕ} [Fact p.Prime] (ψ X : ModMatrix p) (m : ℕ) :
    0 ≤ periodExponentialWeights ψ X m := by
  unfold periodExponentialWeights
  split_ifs <;> positivity

private theorem negative_coeff_nonneg_and_le {p : ℕ} [Fact p.Prime] {N₀ m₀ : ℕ} {c : CoeffFamily p} {ψ : ModMatrix p}
    (hNegativeCoeffVanish : ∀ m X, m < -(m₀ : ℤ) → c ψ m X = 0)
    (hcong : ∀ (m : ℤ) X, (m : ZMod p) ≠ -X.det → c ψ m X = 0)
    (hOrderBound17 : ∀ (m : ℕ) X, 0 < m → m ≤ m₀ → (m : ZMod p) = X.det →
      N₀ * periodExponentialWeights ψ X m / 2000 ≤ c ψ (-(m : ℤ)) X ∧
        (c ψ (-(m : ℤ)) X : ℝ) ≤ 40 * N₀ * slowExponentialWeights ψ X m)
    {m : ℕ} (hm : 0 < m) (X : ModMatrix p) :
    0 ≤ c ψ (-(m : ℤ)) X ∧ (c ψ (-(m : ℤ)) X : ℝ) ≤ 40 * N₀ * slowExponentialWeights ψ X m := by
  have hw := lower_weight_nonneg ψ X m
  have hs : 0 ≤ slowExponentialWeights ψ X m := by unfold slowExponentialWeights; positivity
  by_cases h1 : m ≤ m₀
  · by_cases h2 : (m : ZMod p) = X.det
    · obtain ⟨lo, hi⟩ := hOrderBound17 m X hm h1 h2
      refine ⟨?_, hi⟩
      have : (0 : ℝ) ≤ c ψ (-(m : ℤ)) X := le_trans (by positivity) lo
      exact_mod_cast this
    · have h0 : c ψ (-(m : ℤ)) X = 0 := hcong _ X (by push_cast; exact fun h => h2 (neg_inj.mp h))
      rw [h0]
      exact ⟨le_rfl, by push_cast; positivity⟩
  · have h0 : c ψ (-(m : ℤ)) X = 0 := hNegativeCoeffVanish _ X (by omega)
    rw [h0]
    exact ⟨le_rfl, by push_cast; positivity⟩

theorem upper_triangular_weight_le {p : ℕ} [Fact p.Prime] (firstOrder hMinpolyEval : ℕ → ℝ) (t : ZMod p) (a d m : ℕ)
    (hL : 0 ≤ hMinpolyEval m) (b : ZMod p) :
    orthogonalAndScalarWeight firstOrder hMinpolyEval !![0, -t; 1, 0] (upperTriangular (a : ℤ) b (d : ℤ)) m ≤
      if b = 0 then firstOrder m + (if p ∣ a ∧ p ∣ d then hMinpolyEval m else 0) else 0 := by
  have hPairing : traceAdjugatePairing (upperTriangular (a : ℤ) b (d : ℤ)) !![0, -t; 1, 0] = -b := by
    simp [traceAdjugatePairing, upperTriangular, Matrix.adjugate_fin_two_of]
  have hNotMultiple : (∃ k : ZMod p, upperTriangular (a : ℤ) b (d : ℤ) = k • !![0, -t; 1, 0]) →
      b = 0 ∧ p ∣ a ∧ p ∣ d := by
    rintro ⟨k, hk⟩
    have hkBL := congrFun (congrFun hk 1) 0
    simp only [upperTriangular, Int.cast_natCast, Fin.isValue, of_apply, cons_val', cons_val_zero,
      cons_val_fin_one, cons_val_one, Matrix.smul_apply, smul_eq_mul, mul_one] at hkBL
    subst hkBL
    have hkTL := congrFun (congrFun hk 0) 0
    have hkTR := congrFun (congrFun hk 0) 1
    have hkBR := congrFun (congrFun hk 1) 1
    simp only [upperTriangular, Int.cast_natCast, Fin.isValue, of_apply, cons_val', cons_val_zero,
      cons_val_fin_one, Matrix.smul_apply, smul_eq_mul, mul_zero, cons_val_one, mul_neg, zero_mul,
      neg_zero] at hkTL hkTR hkBR
    exact ⟨hkTR, (ZMod.natCast_eq_zero_iff a p).mp hkTL, (ZMod.natCast_eq_zero_iff d p).mp hkBR⟩
  unfold orthogonalAndScalarWeight
  rw [hPairing]
  by_cases hb : b = 0
  · subst hb
    simp only [neg_zero, ite_true]
    gcongr
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (hNotMultiple h1).2 h2
    · exact hL
    · exact le_rfl
  · have hnl : ¬ ∃ k : ZMod p, upperTriangular (a : ℤ) b (d : ℤ) = k • !![0, -t; 1, 0] :=
      fun h => hb (hNotMultiple h).1
    split_ifs with h1 <;>
      first
      | exact absurd h1 (neg_ne_zero.mpr hb)
      | simp

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : CoeffFamily p}
  {F : ModMatrix p → ModMatrix p → ℍ → ℂ} {ψ : ModMatrix p}

theorem IsAdmissibleData.second_cusp_order_le (hF : MatrixFourierIdentities) (H : IsAdmissibleData t N₀ m₀ c F) (hp : 37 ≤ p)
    (ht : t ≠ 0) (hψ : ψ.det = t) (k : Fin 2) : secondCuspOrder k c ψ m₀ N₀ ≤ 1980 * p * N₀ := by
  have hDetT : (!![0, -t; 1, 0] : ModMatrix p).det = t := by simp [Matrix.det_fin_two_of]
  rw [H.secondCuspOrder_eq_of_det_eq hF hp ht hψ hDetT k 0]
  obtain ⟨-, -, H'⟩ := H
  obtain ⟨-, -, -, hNegativeCoeffVanish, hcong, -, hOrderBound17, -⟩ := H' _ hDetT
  have hcb : ∀ {m : ℕ}, 0 < m → ∀ X, _ := fun hm X => negative_coeff_nonneg_and_le (N₀ := N₀) hNegativeCoeffVanish hcong hOrderBound17 hm X
  have hNormOne : levelFactor (!![0, -t; 1, 0] : ModMatrix p) = 1 := by simp [levelFactor]
  have he : 0 ≤ jExponent c !![0, -t; 1, 0] m₀ := by
    unfold jExponent
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k hk => ?_)
    have hkPos := (Finset.mem_Icc.mp hk).1
    have hpos : 0 < (p * k) ^ 2 := pow_pos (Nat.mul_pos (by omega) hkPos) 2
    have h0 := (hcb hpos 0).1
    push_cast at h0 ⊢
    exact h0
  have hα : (24 * exponentSum2 0 c !![0, -t; 1, 0] m₀ : ℝ) ≤ 1920 * p * N₀ + 1920 * N₀ := by
    have hp' : (37 : ℝ) ≤ p := by exact_mod_cast hp
    have hp0 : (0 : ℝ) < p := by linarith
    have hsq : 0 < √(p : ℝ) := Real.sqrt_pos.mpr hp0
    have hss : √(p : ℝ) ^ 2 = p := Real.sq_sqrt hp0.le
    have hNNonneg : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
    have hExpSumEq : ∀ a ∈ Finset.Icc 1 m₀, ∀ d ∈ Finset.Icc 1 m₀,
        ∑ b : ZMod p, (a : ℝ) * (c !![0, -t; 1, 0] (-((a : ℤ) * d)) (upperTriangular a b d) : ℝ) ≤
          40 * N₀ * ((a : ℝ) * exp (-((a * d : ℕ) : ℝ) / √p) +
            if p ∣ a ∧ p ∣ d then (a : ℝ) * exp (-((a * d : ℕ) : ℝ) / (p * √p)) else 0) := by
      intro a ha d hd
      have hm : 0 < a * d := Nat.mul_pos (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hd).1
      calc ∑ b : ZMod p, (a : ℝ) * (c !![0, -t; 1, 0] (-((a : ℤ) * d)) (upperTriangular a b d) : ℝ)
          ≤ ∑ b : ZMod p, (a : ℝ) * (40 * N₀ * (if b = 0 then exp (-((a * d : ℕ) : ℝ) / √p) +
              (if p ∣ a ∧ p ∣ d then exp (-((a * d : ℕ) : ℝ) / (p * √p)) else 0) else 0)) := by
            gcongr with b
            have h := (hcb hm (upperTriangular a b d)).2
            push_cast at h
            exact h.trans (mul_le_mul_of_nonneg_left (upper_triangular_weight_le
              (fun m => exp (-(m : ℝ) / √p)) (fun m => exp (-(m : ℝ) / (p * √p))) t a d (a * d)
              (exp_pos _).le b)
              (by positivity))
        _ = _ := by
            rw [Finset.sum_eq_single (0 : ZMod p) (fun b _ hb => by simp [hb]) (by simp)]
            simp only [ite_true]
            split_ifs <;> ring
    set S₁ : ℝ := ∑ a ∈ Finset.Icc 1 m₀, ∑ d ∈ Finset.Icc 1 m₀,
      (a : ℝ) * exp (-((a * d : ℕ) : ℝ) / √p) with hS₁
    set S₂ : ℝ := ∑ a ∈ Finset.Icc 1 m₀, ∑ d ∈ Finset.Icc 1 m₀,
      (if p ∣ a ∧ p ∣ d then (a : ℝ) * exp (-((a * d : ℕ) : ℝ) / (p * √p)) else 0) with hS₂
    have hsum : (exponentSum2 0 c !![0, -t; 1, 0] m₀ : ℝ) ≤ 40 * N₀ * (S₁ + S₂) := by
      have h : (exponentSum2 0 c !![0, -t; 1, 0] m₀ : ℝ) = ∑ a ∈ Finset.Icc 1 m₀,
          ∑ d ∈ Finset.Icc 1 m₀, ∑ b : ZMod p,
            (a : ℝ) * (c !![0, -t; 1, 0] (-((a : ℤ) * d)) (upperTriangular a b d) : ℝ) := by
        simp [exponentSum2, triangularCoeff]
      rw [h]
      calc _ ≤ ∑ a ∈ Finset.Icc 1 m₀, ∑ d ∈ Finset.Icc 1 m₀,
            40 * N₀ * ((a : ℝ) * exp (-((a * d : ℕ) : ℝ) / √p) +
              if p ∣ a ∧ p ∣ d then (a : ℝ) * exp (-((a * d : ℕ) : ℝ) / (p * √p)) else 0) :=
            Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun d hd => hExpSumEq a ha d hd
        _ = 40 * N₀ * (S₁ + S₂) := by
            simp only [hS₁, hS₂, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    have hS1Le : S₁ ≤ 2 * p := by
      have h := double_sum_mul_exp_neg_le (v := 1 / √p) (by positivity) m₀
      have heq : 2 / (1 / √p) ^ 2 = 2 * (p : ℝ) := by
        rw [div_pow, hss]
        field_simp
      rw [heq] at h
      refine le_trans (le_of_eq ?_) h
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
      congr 2
      push_cast
      ring
    have hS2Le : S₂ ≤ 2 := by
      have h1 := double_sum_dvd_le_sum_multiples (n := p) (by omega) m₀
        (f := fun a d => (a : ℝ) * exp (-((a * d : ℕ) : ℝ) / (p * √p)))
        (fun a d => by positivity)
      have h2 := double_sum_mul_exp_neg_le (v := p / √p) (by positivity) m₀
      have heq : (p : ℝ) * (2 / (p / √p) ^ 2) = 2 := by
        rw [div_pow, hss]
        field_simp
      calc S₂ ≤ _ := h1
        _ = (p : ℝ) * ∑ a ∈ Finset.Icc 1 m₀, ∑ d ∈ Finset.Icc 1 m₀,
            (a : ℝ) * exp (-(p / √p * (a * d))) := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
          have hx : -((p * a * (p * d) : ℕ) : ℝ) / (p * √p) =
              -(p / √p * (a * d)) := by
            push_cast
            field_simp
          simp only [hx]
          push_cast
          ring
        _ ≤ p * (2 / (p / √p) ^ 2) := mul_le_mul_of_nonneg_left h2 hp0.le
        _ = 2 := heq
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hS1Le hS2Le) hNNonneg]
  have hα' : 24 * exponentSum2 0 c !![0, -t; 1, 0] m₀ ≤ 1920 * p * N₀ + 1920 * N₀ := by
    exact_mod_cast hα
  have hpe : 0 ≤ (p : ℤ) * jExponent c !![0, -t; 1, 0] m₀ := mul_nonneg (by positivity) he
  simp only [secondCuspOrder, hNormOne]
  push_cast
  have hMulLe : (37 : ℤ) * N₀ ≤ p * N₀ := by exact_mod_cast Nat.mul_le_mul_right N₀ hp
  linarith

end ArithmeticResults
