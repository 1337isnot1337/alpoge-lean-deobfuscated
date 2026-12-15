/- Reading edition
Proves elementary scale facts such as T ≥ 2 and a floor bound, then constructs
intermediate moduli satisfying the size and logarithm constraints needed for the descent.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.ModulusSelection5

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem two_le_T2 {sc : InfiniteDepthScaling} (hT : isAdmissible2 sc) : 2 ≤ sc.T := by
  have h : (10 : ℝ) ≤ 10 ^ 5000 := by
    calc (10 : ℝ) = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h1 : (10 : ℝ) ^ 5000 ≤ sc.T := by unfold isAdmissible2 at hT; exact hT.1
  exact le_trans (by norm_num : (2 : ℝ) ≤ 10) (h.trans h1)

theorem le_floor_of_mul_le {a b c : ℝ} (ha : 1 ≤ a) (hc : 2 ≤ c) (h : a * c ≤ b) : a ≤ ⌊b⌋₊ := by
  have h1 := Nat.sub_one_lt_floor b
  have h2 := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ a)
  linarith

theorem exists_nat_pow_le_and_log_le {sc : InfiniteDepthScaling} (hT : isAdmissible2 sc) :
    ∃ K : ℕ, 0 < K ∧ sc.T ^ 10 ≤ (K : ℝ) ∧ Real.log K ≤ 11 * Real.log sc.T := by
  have hTLower11 := two_le_T2 hT
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hOneLeTPowTen : 1 ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT5
  have hpos : 0 < ⌈sc.T ^ 10⌉₊ := Nat.ceil_pos.2 (by linarith)
  refine ⟨⌈sc.T ^ 10⌉₊, hpos, Nat.le_ceil _, ?_⟩
  have hK : (⌈sc.T ^ 10⌉₊ : ℝ) ≤ sc.T ^ 11 := by
    have h1 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ sc.T ^ 10)
    have h2 : sc.T ^ 11 = sc.T ^ 10 * sc.T := by ring
    have h3 := mul_le_mul_of_nonneg_left hTLower11 (by linarith : (0 : ℝ) ≤ sc.T ^ 10)
    linarith
  have hK0 : (0 : ℝ) < ⌈sc.T ^ 10⌉₊ := by exact_mod_cast hpos
  calc Real.log ⌈sc.T ^ 10⌉₊ ≤ Real.log (sc.T ^ 11) := Real.log_le_log hK0 hK
    _ = 11 * Real.log sc.T := by rw [Real.log_pow]; push_cast; ring

theorem exists_intermediate_moduli {sc : InfiniteDepthScaling} (hT : isAdmissible2 sc) {σ : Type} {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {lo U : ℝ} (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α)
    (hLogQUpper4 : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) (extendedModuli : σ ⊕ σ → ℕ) [∀ s, NeZero (extendedModuli s)]
    (hScaledModuliLe : ∀ s, ((Sum.elim q q' s : ℕ) : ℝ) * sc.T ^ 10 ≤ extendedModuli s)
    (hLogRange2 : ∀ s, lo ≤ Real.log (extendedModuli s) ∧ Real.log (extendedModuli s) ≤ U - 10 * Real.log sc.T) :
    ∃ Q₀ Q' : σ → ℕ, (∀ α, 0 < Q₀ α) ∧ (∀ α, 0 < Q' α) ∧ ∀ α,
      (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α ∧ lo ≤ Real.log (Q₀ α) ∧ Real.log (Q₀ α) ≤ U ∧
      (q α : ℝ) * sc.T ^ 10 ≤ Q' α ∧ lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U ∧
      (Q' α : ℝ) * sc.T ^ 4 ≤ Q₀ α ∧ (extendedModuli (Sum.inl α) : ℝ) * sc.T ^ 4 ≤ Q₀ α ∧
      (extendedModuli (Sum.inr α) : ℝ) * sc.T ^ 4 ≤ Q' α := by
  have hTLower11 := two_le_T2 hT
  have hTPos : 0 < sc.T := by linarith
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hTwoLeTPow : ∀ k : ℕ, 1 ≤ k → 2 ≤ sc.T ^ k := fun k hk =>
    hTLower11.trans ((pow_one sc.T).symm.le.trans (pow_le_pow_right₀ hOneLeT5 hk))
  have hExpUPos : 0 < Real.exp U := Real.exp_pos U
  have hTPowFivePos : 0 < sc.T ^ 5 := pow_pos hTPos 5
  have hY : Real.exp U / sc.T ^ 5 * sc.T ^ 5 = Real.exp U := div_mul_cancel₀ _ hTPowFivePos.ne'
  have hExpDivNonneg : 0 ≤ Real.exp U / sc.T ^ 5 := div_nonneg hExpUPos.le hTPowFivePos.le
  have hOneLeCount : ∀ s, (1 : ℝ) ≤ extendedModuli s := fun s => by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hOneLeQ : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hCountT10 : ∀ s, (extendedModuli s : ℝ) * sc.T ^ 10 ≤ Real.exp U := fun s => by
    have h0 : (0 : ℝ) < extendedModuli s := by linarith [hOneLeCount s]
    rw [← Real.log_le_iff_le_exp (mul_pos h0 (pow_pos hTPos 10)), Real.log_mul h0.ne' (pow_pos hTPos 10).ne',
      Real.log_pow]
    push_cast
    linarith [(hLogRange2 s).2]
  have hqX : ∀ α, (q α : ℝ) * sc.T ^ 30 ≤ Real.exp U := fun α => by
    have h0 : (0 : ℝ) < q α := by linarith [hOneLeQ α]
    rw [← Real.log_le_iff_le_exp (mul_pos h0 (pow_pos hTPos 30)), Real.log_mul h0.ne' (pow_pos hTPos 30).ne',
      Real.log_pow]
    push_cast
    linarith [hLogQUpper4 α]
  have hCountT5 : ∀ s, (extendedModuli s : ℝ) * sc.T ^ 5 ≤ Real.exp U / sc.T ^ 5 := fun s => by
    refine le_of_mul_le_mul_right ?_ hTPowFivePos
    rw [hY]
    calc (extendedModuli s : ℝ) * sc.T ^ 5 * sc.T ^ 5 = extendedModuli s * sc.T ^ 10 := by ring
      _ ≤ _ := hCountT10 s
  have hQMulTPowLe : ∀ α, (q α : ℝ) * sc.T ^ 25 ≤ Real.exp U / sc.T ^ 5 := fun α => by
    refine le_of_mul_le_mul_right ?_ hTPowFivePos
    rw [hY]
    calc (q α : ℝ) * sc.T ^ 25 * sc.T ^ 5 = q α * sc.T ^ 30 := by ring
      _ ≤ _ := hqX α
  have hOneLeQMulTPow : ∀ α, (1 : ℝ) ≤ q α * sc.T ^ 10 := fun α => one_le_mul_of_one_le_of_one_le (hOneLeQ α) (one_le_pow₀ hOneLeT5)
  have hOneLeCountT4 : ∀ s, (1 : ℝ) ≤ extendedModuli s * sc.T ^ 4 := fun s => one_le_mul_of_one_le_of_one_le (hOneLeCount s) (one_le_pow₀ hOneLeT5)
  have hA : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ ⌊Real.exp U⌋₊ := fun α =>
    le_floor_of_mul_le (hOneLeQMulTPow α) (hTwoLeTPow 20 (by norm_num))
      (by calc (q α : ℝ) * sc.T ^ 10 * sc.T ^ 20 = q α * sc.T ^ 30 := by ring
            _ ≤ _ := hqX α)
  have hD : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ ⌊Real.exp U / sc.T ^ 5⌋₊ := fun α =>
    le_floor_of_mul_le (hOneLeQMulTPow α) (hTwoLeTPow 15 (by norm_num))
      (by calc (q α : ℝ) * sc.T ^ 10 * sc.T ^ 15 = q α * sc.T ^ 25 := by ring
            _ ≤ _ := hQMulTPowLe α)
  have hLeFloorExpU : ∀ s, (extendedModuli s : ℝ) ≤ ⌊Real.exp U⌋₊ := fun s =>
    le_floor_of_mul_le (hOneLeCount s) (hTwoLeTPow 10 (by norm_num)) (hCountT10 s)
  have hLeFloorExpDiv : ∀ s, (extendedModuli s : ℝ) ≤ ⌊Real.exp U / sc.T ^ 5⌋₊ := fun s =>
    le_floor_of_mul_le (hOneLeCount s) (hTwoLeTPow 5 (by norm_num)) (hCountT5 s)
  refine ⟨fun _ => ⌊Real.exp U⌋₊, fun _ => ⌊Real.exp U / sc.T ^ 5⌋₊, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · exact_mod_cast (show (0 : ℝ) < ⌊Real.exp U⌋₊ by linarith [hA α, hOneLeQMulTPow α])
  · exact_mod_cast (show (0 : ℝ) < ⌊Real.exp U / sc.T ^ 5⌋₊ by linarith [hD α, hOneLeQMulTPow α])
  have hX1 : (0 : ℝ) < ⌊Real.exp U⌋₊ := by linarith [hA α, hOneLeQMulTPow α]
  have hOneLeFloorExpDiv : (1 : ℝ) ≤ ⌊Real.exp U / sc.T ^ 5⌋₊ := by linarith [hD α, hOneLeQMulTPow α]
  have hExpDivLeExp : Real.exp U / sc.T ^ 5 ≤ Real.exp U := by
    have := mul_le_mul_of_nonneg_left (one_le_pow₀ hOneLeT5 : (1 : ℝ) ≤ sc.T ^ 5) hExpDivNonneg
    linarith
  have hLogFloorLeU : Real.log ⌊Real.exp U⌋₊ ≤ U :=
    (Real.log_le_log hX1 (Nat.floor_le hExpUPos.le)).trans_eq (Real.log_exp U)
  have hLogFloorDivLeU : Real.log ⌊Real.exp U / sc.T ^ 5⌋₊ ≤ U :=
    (Real.log_le_log (by linarith) ((Nat.floor_le hExpDivNonneg).trans hExpDivLeExp)).trans_eq (Real.log_exp U)
  refine ⟨hA α, (hLogRange2 _).1.trans (Real.log_le_log (by linarith [hOneLeCount (Sum.inl α)]) (hLeFloorExpU _)), hLogFloorLeU, hD α,
    (hLogRange2 _).1.trans (Real.log_le_log (by linarith [hOneLeCount (Sum.inl α)]) (hLeFloorExpDiv _)), hLogFloorDivLeU, ?_, ?_, ?_⟩
  · refine le_floor_of_mul_le (one_le_mul_of_one_le_of_one_le hOneLeFloorExpDiv (one_le_pow₀ hOneLeT5)) hTLower11 ?_
    calc (⌊Real.exp U / sc.T ^ 5⌋₊ : ℝ) * sc.T ^ 4 * sc.T = ⌊Real.exp U / sc.T ^ 5⌋₊ * sc.T ^ 5 := by ring
      _ ≤ Real.exp U / sc.T ^ 5 * sc.T ^ 5 := mul_le_mul_of_nonneg_right (Nat.floor_le hExpDivNonneg) hTPowFivePos.le
      _ = Real.exp U := hY
  · refine le_floor_of_mul_le (hOneLeCountT4 _) (hTwoLeTPow 6 (by norm_num)) ?_
    calc (extendedModuli (Sum.inl α) : ℝ) * sc.T ^ 4 * sc.T ^ 6 = extendedModuli (Sum.inl α) * sc.T ^ 10 := by ring
      _ ≤ _ := hCountT10 _
  · refine le_floor_of_mul_le (hOneLeCountT4 _) hTLower11 ?_
    calc (extendedModuli (Sum.inr α) : ℝ) * sc.T ^ 4 * sc.T = extendedModuli (Sum.inr α) * sc.T ^ 5 := by ring
      _ ≤ _ := hCountT5 _

end ZetaTheory.PrimePowerApproximation.ModulusSelection5
