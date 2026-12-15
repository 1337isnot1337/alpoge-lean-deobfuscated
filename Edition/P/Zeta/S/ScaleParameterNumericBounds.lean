/- Reading edition
Proves explicit numeric lower and upper bounds relating the scale constants, the
dimension-times-logarithm budget, the exponent parameter, and transfer of size hypotheses
between two admissible moduli.
-/

module
public import P.Zeta.L.LayeredModuliAndLifts

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace Moduli

private theorem seven_le_base (E : ZeroDensityData2 L) : (7 : ℝ) ≤ E.sc.Y := by
  have hSNonempty : E.sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := E.sc.ω.weightSum3
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP⟩ := hSNonempty
  obtain ⟨-, h2⟩ := E.sc.bounded2 P hP
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast E.sc.ω.primeGe P hP
  exact h7.trans h2

private theorem card_mul_log_top_le_scale (E : ZeroDensityData2 L) (hE : E.withinBounds 7) :
    (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) ≤ E.sc.T := by
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.hundred_le
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.one_lt.le
  have hP0 : (0 : ℝ) < (E.P : ℝ) := lt_of_lt_of_le one_pos hP1
  have htop : ((E.top : ℕ) : ℝ) = (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by simp [ZeroDensityData2.top]
  rw [htop, Real.log_pow]
  have hCardMulLogPLeLogZ : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos hP0 _) E.pow_le
  have hLogZLeZ : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos hZPos).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hZLePow : E.Z ≤ E.Z ^ 6 := by
    calc E.Z = E.Z ^ 1 := (pow_one _).symm
      _ ≤ E.Z ^ 6 := pow_le_pow_right₀ hOneLeZ (by norm_num)
  calc (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ))
        = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := by
        apply mul_le_mul hceil (hCardMulLogPLeLogZ.trans hLogZLeZ) _ (by positivity)
        exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hP1)
    _ ≤ E.Z ^ 7 := by
        nlinarith [mul_nonneg (sub_nonneg.2 hZLePow) (by linarith : (0 : ℝ) ≤ E.Z - 1),
          mul_nonneg hZPos.le (by linarith [E.hundred_le] : (0 : ℝ) ≤ E.Z - 2)]
    _ ≤ E.sc.T := hE.2.1

private theorem exponent_le_one_add_sqrt (E : ZeroDensityData2 L) : (E.υ : ℝ) ≤ 1 + 2 * Real.sqrt E.Z := by
  have hP1 : (1 : ℝ) < (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.one_lt
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have hOneLeLogP3 : 1 ≤ Real.log (E.P : ℝ) := by
    rw [Real.le_log_iff_exp_le hP0]
    have h5 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.primeBound
    have := Real.exp_one_lt_d9
    linarith
  have hpos : (0 : ℝ) < (E.P : ℝ) ^ E.υ := pow_pos hP0 _
  have hle : (E.P : ℝ) ^ E.υ ≤ (E.P : ℝ) * E.sc.lo ^ 2 := E.hLoUpper
  have hLoSqNe : E.sc.lo ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hle
    linarith
  have hLogLe := Real.log_le_log hpos hle
  rw [Real.log_pow, Real.log_mul hP0.ne' hLoSqNe, Real.log_pow] at hLogLe
  have hs : 0 ≤ Real.sqrt E.Z := Real.sqrt_nonneg _
  have h1 : (E.υ : ℝ) * Real.log (E.P : ℝ) ≤ (1 + 2 * Real.sqrt E.Z) * Real.log (E.P : ℝ) := by
    have := E.hLoPrimeBound
    push_cast at hLogLe
    nlinarith
  exact le_of_mul_le_mul_right h1 (by linarith)


theorem level_moduli_bounds : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ m r : ℕ, (m : ℝ) ≤ E.Z → (r : ℝ) ≤ E.Z ^ 3 →
    E.AdmissibleModulus m r (levelModulus E 2) ∧ E.AdmissibleModulus m r (levelModulus E 3) ∧ E.AdmissibleModulus m r E.top ∧
      E.P ^ r ∣ levelModulus E 2 ∧ E.P ^ r ∣ levelModulus E 3 ∧ E.P ^ r ∣ E.top ∧
      levelModulus E 3 * E.Υ ≤ levelModulus E 2 ∧ levelModulus E 2 * E.Υ ≤ E.top ∧ levelModulus E 2 ≤ E.top ∧
      levelModulus E 3 ≤ E.top ∧ r ≤ ⌈E.Z ^ 5⌉₊ := by
  refine ⟨7, fun E hE m r hm hr => ?_⟩
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hP1 : (1 : ℝ) < (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.one_lt
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have hOneLeP : 1 ≤ E.P := E.p.1.P.prop.one_lt.le
  have hOneLeLogP3 : 1 ≤ Real.log (E.P : ℝ) := by
    rw [Real.le_log_iff_exp_le hP0]
    have h5 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.primeBound
    have := Real.exp_one_lt_d9
    linarith
  set N := ⌈E.Z ^ 5⌉₊ with hN
  have hZPowLeN : E.Z ^ 5 ≤ (N : ℝ) := Nat.le_ceil _
  have hs0 : 0 ≤ Real.sqrt E.Z := Real.sqrt_nonneg _
  have hss : Real.sqrt E.Z * Real.sqrt E.Z = E.Z := Real.mul_self_sqrt (by linarith)
  have hs1 : 1 ≤ Real.sqrt E.Z := by nlinarith
  have hSqrtLeZ : Real.sqrt E.Z ≤ E.Z := by nlinarith
  have hZAux := exponent_le_one_add_sqrt E
  have hZ2 : (15 : ℝ) ≤ E.Z ^ 2 := by nlinarith
  have hZCube : E.Z ^ 3 = E.Z * E.Z ^ 2 := by ring
  have hZFifth : E.Z ^ 5 = E.Z ^ 3 * E.Z ^ 2 := by ring
  have hFifteenZ : 15 * E.Z ≤ E.Z ^ 3 := by nlinarith
  have hSqLeCube : E.Z ^ 2 ≤ E.Z ^ 3 := by nlinarith
  have hZCubeMul : E.Z ^ 3 * 15 ≤ E.Z ^ 5 := by rw [hZFifth]; exact mul_le_mul_of_nonneg_left hZ2 (by positivity)
  have hPolyLe : E.Z ^ 2 + 10 * E.Z + 5 ≤ E.Z ^ 5 := by nlinarith
  have hTwoZCube : 2 * E.Z ^ 3 ≤ E.Z ^ 5 := by nlinarith
  have hSumLeReal : (r : ℝ) + 5 * (E.υ : ℝ) + 5 ≤ (N : ℝ) := by nlinarith
  have hSumLeN2 : r + 5 * E.υ + 5 ≤ N := by exact_mod_cast hSumLeReal
  have hUpsilonEq : ((E.Υ : ℕ) : ℝ) = (E.P : ℝ) ^ E.υ := by simp [ZeroDensityData2.Υ]
  have hLevelEq : ∀ j, ((Moduli.levelModulus E j : ℕ) : ℝ) = (E.P : ℝ) ^ (N - j * E.υ) := fun j => by
    simp [Moduli.levelModulus, hN]
  have htop : E.top = E.P ^ N := rfl
  have hBounds14 := seven_le_base E
  have hLogYLeSqrt : Real.log E.sc.Y ≤ Real.sqrt E.Z := E.degreeBound11
  have hYPowLe : E.sc.Y ^ m * ((E.Υ : ℕ) : ℝ) ^ 2 ≤ (E.P : ℝ) ^ (N - 3 * E.υ) := by
    rw [hUpsilonEq, ← Real.log_le_log_iff (mul_pos (pow_pos (by linarith) _) (pow_pos (pow_pos hP0 _) _)) (pow_pos hP0 _),
      Real.log_mul (pow_pos (by linarith) _).ne' (pow_pos (pow_pos hP0 _) _).ne']
    simp only [Real.log_pow]
    rw [Nat.cast_sub (by omega)]
    push_cast
    have hLogYNonneg : 0 ≤ Real.log E.sc.Y := Real.log_nonneg (by linarith)
    have hMLogYLe : (m : ℝ) * Real.log E.sc.Y ≤ E.Z * Real.sqrt E.Z :=
      mul_le_mul hm hLogYLeSqrt hLogYNonneg (by linarith)
    have hUpsLog : (E.υ : ℝ) * Real.log (E.P : ℝ) ≤ (1 + 2 * Real.sqrt E.Z) * Real.log (E.P : ℝ) :=
      mul_le_mul_of_nonneg_right hZAux (by linarith)
    have hSumLeN : E.Z * Real.sqrt E.Z + 5 + 10 * Real.sqrt E.Z ≤ (N : ℝ) := by nlinarith
    have hMulLogLe : (E.Z * Real.sqrt E.Z + 5 + 10 * Real.sqrt E.Z) * Real.log (E.P : ℝ) ≤ N * Real.log (E.P : ℝ) :=
      mul_le_mul_of_nonneg_right hSumLeN (by linarith)
    have hLeMulLog : E.Z * Real.sqrt E.Z ≤ E.Z * Real.sqrt E.Z * Real.log (E.P : ℝ) :=
      le_mul_of_one_le_right (by positivity) hOneLeLogP3
    nlinarith
  have hJRange : ∀ j, 2 ≤ j → j ≤ 3 → E.AdmissibleModulus m r (Moduli.levelModulus E j) := fun j hj2 hJLeThree => by
    have hJUpsLe : j * E.υ ≤ 3 * E.υ := Nat.mul_le_mul_right _ hJLeThree
    have hTwoUpsLe : 2 * E.υ ≤ j * E.υ := Nat.mul_le_mul_right _ hj2
    refine ⟨?_, ?_, Or.inl ?_⟩
    · rw [hLevelEq j]
      refine hYPowLe.trans (pow_le_pow_right₀ hP1.le (by omega))
    · change E.P ^ r * (E.P ^ E.υ) ^ 2 ≤ E.P ^ (N - j * E.υ)
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right hOneLeP (by omega)
    · change E.P ^ (N - j * E.υ) * E.P ^ E.υ ≤ E.P ^ N
      rw [← pow_add]
      exact Nat.pow_le_pow_right hOneLeP (by omega)
  have hThreeLeTop : Moduli.levelModulus E 3 ≤ E.top := Nat.pow_le_pow_right hOneLeP (by omega)
  have hTwoLeTop : Moduli.levelModulus E 2 ≤ E.top := Nat.pow_le_pow_right hOneLeP (by omega)
  have hLevelThree : E.AdmissibleModulus m r (Moduli.levelModulus E 3) := hJRange 3 (by norm_num) le_rfl
  have hS2 : E.AdmissibleModulus m r (Moduli.levelModulus E 2) := hJRange 2 le_rfl (by norm_num)
  have hST : E.AdmissibleModulus m r E.top := by
    refine ⟨?_, ?_, Or.inr rfl⟩
    · exact hLevelThree.1.trans (by exact_mod_cast hThreeLeTop)
    · exact hLevelThree.2.1.trans hThreeLeTop
  refine ⟨hS2, hLevelThree, hST, pow_dvd_pow _ (by omega), pow_dvd_pow _ (by omega), pow_dvd_pow _ (by omega), ?_, ?_, hTwoLeTop,
    hThreeLeTop, by omega⟩
  · change E.P ^ (N - 3 * E.υ) * E.P ^ E.υ ≤ E.P ^ (N - 2 * E.υ)
    rw [← pow_add]
    exact Nat.pow_le_pow_right hOneLeP (by omega)
  · change E.P ^ (N - 2 * E.υ) * E.P ^ E.υ ≤ E.P ^ N
    rw [← pow_add]
    exact Nat.pow_le_pow_right hOneLeP (by omega)

theorem sizeParams_of_admissible_le_top : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ (m r q q' : ℕ) (a : GaloisWeightFamily L), E.SizeParams m a q →
    E.AdmissibleModulus m r q' → q' ≤ E.top → E.SizeParams m a q' := by
  refine ⟨7, fun E hE m r q q' a hAProps hSecondHyp hle => ?_⟩
  obtain ⟨h1, h2, h3, h4, -, -⟩ := hAProps
  have hBounds14 := seven_le_base E
  have hUpsilonEq3 : ((E.Υ : ℕ) : ℝ) = (E.P : ℝ) ^ E.υ := by simp [ZeroDensityData2.Υ]
  have hOneLeUpsilon : (1 : ℝ) ≤ ((E.Υ : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hlo : E.sc.lo ≤ ((E.Υ : ℕ) : ℝ) ^ 2 := by
    rcases le_total E.sc.lo 1 with hl | hl
    · nlinarith
    · have hsq : E.sc.lo ^ 2 ≤ (E.P : ℝ) ^ E.υ := E.hLoLower
      rw [← hUpsilonEq3] at hsq
      nlinarith
  have hOneLeYPow : (1 : ℝ) ≤ E.sc.Y ^ m := one_le_pow₀ (by linarith)
  have hq' : (0 : ℝ) < q' := by
    have := hSecondHyp.1
    nlinarith
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hlo (by linarith)).trans hSecondHyp.1
  · refine (mul_le_mul_of_nonneg_left (Real.log_le_log hq' (show (q' : ℝ) ≤ ((E.top : ℕ) : ℝ) by exact_mod_cast hle)) (Nat.cast_nonneg _)).trans ?_
    exact card_mul_log_top_le_scale E hE

end Moduli

end ZetaTheory.ZeroDensityData2

end
