/- Reading edition
Expresses truncated tower profiles as sums of interval layers and derives approximation
with size bound m times the width and error m⁻³⁸.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightRegimeAndThresholdSums
public import P.AuxiliaryBounds.U.UniformBoxSingleLayerStatement
public import P.AuxiliaryBounds.M.MultiIntervalGlueBound
public import P.AuxiliaryBounds.T.TowerConstantStepDecomposition
public import P.AuxiliaryBounds.S.ShavedTentBoundArithmetic

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open ZeroEstimates.RectangleRepresentation

namespace TowerProfileApproximation

theorem exists_monotone_partition {g : ExtendedGridPoint} {L : ℕ} (t : TowerConstants2 g L) {n' : ℕ} (hn : t.n ≤ n') :
    ∃ p : ℕ → ℝ, Monotone p ∧ (∀ d, g.β ≤ p d) ∧ (∀ d, p d ≤ g.scaledLevel2 L) ∧
      t.truncatedDifferenceProfile L = ∑ d ∈ Finset.range n', glue2 (d + 1) (Set.Ioc (p d) (p (d + 1))) := by
  by_cases hL : L ≤ g.K
  · obtain ⟨p, hmono, hβ, hi, -, hsum⟩ := t.exists_monotone_breakpoints hn hL
    refine ⟨p, hmono, hβ, fun d => ?_, hsum⟩
    obtain ⟨i, hIndexBound2, hpi⟩ := hi d
    rw [hpi, ExtendedGridPoint.scaledLevel2, ExtendedGridPoint.levelScale2]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hIndexBound2) g.eta_pos.le)) g.beta_pos.le
  · push_neg at hL
    have h0 : t.hConstants2 0 = 0 := by rw [← t.flat g.K hL]; exact t.zero g.K le_rfl
    have hAllZero : ∀ i, t.hConstants2 i = 0 := fun i => Nat.le_zero.mp (h0 ▸ t.anti (Nat.zero_le i))
    let t0 : TowerConstants2 g 0 :=
      ⟨fun _ => 0, fun _ _ _ => le_rfl, fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ => rfl⟩
    obtain ⟨p, hmono, hβ, hi, -, hsum⟩ :=
      t0.exists_monotone_breakpoints (n' := n') (Nat.zero_le _) (Nat.zero_le _)
    refine ⟨p, hmono, hβ, fun d => ?_, ?_⟩
    · obtain ⟨i, hIndexBound, hpi⟩ := hi d
      have hIEqZero : i = 0 := by omega
      subst hIEqZero
      rw [hpi, ExtendedGridPoint.scaledLevel2, ExtendedGridPoint.levelScale2]
      simp only [CharP.cast_eq_zero, zero_mul, Real.exp_zero, mul_one]
      exact le_mul_of_one_le_right g.beta_pos.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg L) g.eta_pos.le))
    · rw [← hsum]
      funext m μ
      simp [TowerConstants2.truncatedDifferenceProfile, TowerConstants2.tensorPowBinomTerm, hAllZero]

end TowerProfileApproximation

open TowerProfileApproximation in
theorem tower_profile_approx_of_interval (hW : IntervalProfileApproximation) : ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : Setup2) (ω : PrimeWeights2) (g : ExtendedGridPoint) (L m h k Y q : ℕ) [NeZero q] (ℓ S G wd : ℝ) (t : TowerConstants2 g L),
      RegimeParams κ ω g L m h k Y ℓ S G wd → t.n ≤ 2 * m → IsAdmissibleModulus κ ω m ℓ S wd (2 * m) q →
      w.Has2 ω S (2 * m) (fun (_ : Nat.Primes) (_ : Unit) => t.truncatedDifferenceProfile L) (fun _ => q) (m * wd)
        ((m : ℝ) ^ 38)⁻¹ := by
  obtain ⟨c, hc⟩ := exists_exponent_glue_sum_bound hW
  refine ⟨c + 31, by omega, ?_⟩
  intro w ω g L m h k Y q inst ℓ S G wd t hR ht hB
  obtain ⟨p, hmono, hDisjoint, hpj, hsum⟩ := exists_monotone_partition t ht
  have hcLeAdd : c ≤ c + 31 := by omega
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hmN : 1 ≤ m := by exact_mod_cast hm1
  have hS1 : (1 : ℝ) ≤ S := le_trans (by norm_num) hR.growth_scale.1
  have hmPowLeS : (m : ℝ) ^ (40 * (c + 31)) ≤ S := hR.hMPowLe3
  have hEllNonneg : (0 : ℝ) ≤ ℓ := le_trans (by norm_num) hR.hBaseBound9
  have hEllLeM : ℓ ≤ m := by
    have hOneLeTwoHundredEll : (1 : ℝ) ≤ 200 * ℓ := by linarith [hR.hBaseBound9]
    calc ℓ ≤ 200 * ℓ := by linarith
      _ ≤ (200 * ℓ) ^ (c + 31) := le_self_pow₀ hOneLeTwoHundredEll (by omega)
      _ ≤ m := hR.hEllSqBound
  have hpr : 1 ≤ g.levelScale2 L := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg L) g.eta_pos.le)
  have hX1 : 1 ≤ S * g.levelScale2 L := one_le_mul_of_one_le_of_one_le hS1 hpr
  have hSPowLeBeta : S ^ (c + 31) ≤ g.β :=
    le_trans (pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) hpr) _) hR.hSPowLeBeta2
  have hOneLeBeta : 1 ≤ g.β := le_trans (one_le_pow₀ hS1) hSPowLeBeta
  have hBetaLeScale : g.β ≤ g.scaledLevel2 L := le_mul_of_one_le_right (by linarith) hpr
  have hScaleMulPowLeWd : ∀ e ≤ 40 * (c + 31) + 2, g.scaledLevel2 L * (m : ℝ) ^ e ≤ wd := fun e he =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1 he) (by linarith)) hR.hLowerLe
  have hScaleLeWd : g.scaledLevel2 L ≤ wd := by simpa using hScaleMulPowLeWd 0 (Nat.zero_le _)
  have hOneLeWd : 1 ≤ wd := by linarith
  have hMSqGe : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have hWdLeScaledWd : wd ≤ 4 * ((m : ℝ) ^ 2 * wd) := by nlinarith
  have hA1 : 1 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by nlinarith
  have hPMulSLe : ∀ d, p d * S ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := fun d =>
    mul_le_mul_of_nonneg_right ((hpj d).trans (hScaleLeWd.trans hWdLeScaledWd)) (by linarith)
  have hp0 : ∀ d, 0 ≤ p d := fun d => by linarith [hDisjoint d]
  have hPMulSPowLe : ∀ d, (p d * S) ^ c ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 31) := fun d =>
    (pow_le_pow_left₀ (mul_nonneg (hp0 d) (by linarith)) (hPMulSLe d) c).trans (pow_le_pow_right₀ hA1 hcLeAdd)
  obtain ⟨P0, hP0⟩ : ω.S.Nonempty := by
    by_contra hNonzero
    rw [Finset.not_nonempty_iff_eq_empty] at hNonzero
    have h1 := ω.weightSum3
    rw [hNonzero, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have hPrimeRealPos : (0 : ℝ) < (P0 : ℕ) := by exact_mod_cast P0.2.pos
  have hYLePZero : (Y : ℝ) ≤ (P0 : ℕ) := by exact_mod_cast (hR.thin P0 hP0).1.le
  have hOneLeY : (1 : ℝ) ≤ Y := le_trans (one_le_pow₀ hA1) hR.hXLo
  have hQPos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hMCubeLeForty : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 40 := pow_le_pow_right₀ hm1 (by norm_num)
  have hLogQLeMCube : Real.log q ≤ (m : ℝ) ^ 3 := by
    have hEllSqLeMSq : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ hEllNonneg hEllLeM 2
    calc Real.log q ≤ m * ℓ ^ 2 := hB.2
      _ ≤ m * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hEllSqLeMSq (by linarith)
      _ = (m : ℝ) ^ 3 := by ring
  have hMCubeLeS : (m : ℝ) ^ 3 ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) hmPowLeS
  have hFourSPowLe : 4 * S ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 31) := by
    have hSTwentyNonneg : (0 : ℝ) ≤ S ^ 20 := by positivity
    have h4 : 4 * S ^ 20 ≤ (4 * S) ^ 20 := by rw [mul_pow]; nlinarith
    have hmw : 1 ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le hMSqGe hOneLeWd
    have hFourSLeScaled : 4 * S ≤ 4 * ((m : ℝ) ^ 2 * wd) * S :=
      calc 4 * S = 4 * 1 * S := by ring
        _ ≤ 4 * ((m : ℝ) ^ 2 * wd) * S :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmw (by norm_num)) (by linarith)
    exact h4.trans ((pow_le_pow_left₀ (by linarith) hFourSLeScaled 20).trans (pow_le_pow_right₀ hA1 (by omega)))
  have hWeightedPrimeSumLe : ∑ d ∈ Finset.range (2 * m), p (d + 1) * ((m : ℝ) ^ 40) ^ c ≤
      g.scaledLevel2 L * (m : ℝ) ^ (40 * c + 2) := by
    have hTwoMLeMSq : (2 : ℝ) * m ≤ (m : ℝ) ^ 2 := by nlinarith
    calc ∑ d ∈ Finset.range (2 * m), p (d + 1) * ((m : ℝ) ^ 40) ^ c
        ≤ ∑ _d ∈ Finset.range (2 * m), g.scaledLevel2 L * (m : ℝ) ^ (40 * c) := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_right (hpj _) (by positivity)
      _ = g.scaledLevel2 L * ((2 * (m : ℝ)) * (m : ℝ) ^ (40 * c)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ g.scaledLevel2 L * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * c)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTwoMLeMSq (by positivity)) (by linarith)
      _ = g.scaledLevel2 L * (m : ℝ) ^ (40 * c + 2) := by ring
  rw [hsum]
  refine Setup2.Has2.mono48 (hc w ω S G ((m : ℝ) ^ 40) Y (2 * m) q p hR.growth_scale ?_ ?_ ?_ ?_ (by omega) ?_
    ?_ (fun d _ => hmono (Nat.le_succ d)) ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_
  ·
    exact le_trans (by norm_num) (le_trans hm (le_self_pow₀ hm1 (by norm_num)))
  ·
    rw [← pow_mul]
    exact le_trans (pow_le_pow_right₀ hm1 (by omega)) hmPowLeS
  ·
    intro P hP
    obtain ⟨h1, h2⟩ := hR.thin P hP
    refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Nat.cast_nonneg Y))⟩
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 hcLeAdd)
  ·
    have hLogTwoYLeTwoM : Real.log (2 * Y) ≤ 2 * m := by
      have hl : Real.log (2 * Y) ≤ Real.log (2 * (P0 : ℕ)) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) hPrimeRealPos.ne'] at hl
      have := Real.log_two_lt_d9
      linarith [hR.hLogPrimeLe2 P0 hP0]
    push_cast
    calc 2 * (m : ℝ) * Real.log (2 * Y) ≤ 2 * m * (2 * m) :=
          mul_le_mul_of_nonneg_left hLogTwoYLeTwoM (by linarith)
      _ ≤ (m : ℝ) ^ 3 := by nlinarith
      _ ≤ (m : ℝ) ^ 40 := hMCubeLeForty
  ·
    push_cast
    have : (m : ℝ) ^ 2 ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) hmPowLeS
    nlinarith
  ·
    exact hOneLeBeta.trans (hDisjoint 0)
  ·
    intro d _
    have hpd : 0 < p d := by linarith [hDisjoint d]
    have hPrimeRatioBound : S * p (d + 1) / p d ≤ S * g.levelScale2 L := by
      rw [div_le_iff₀ hpd]
      have h1 : p (d + 1) ≤ g.levelScale2 L * p d :=
        calc p (d + 1) ≤ g.scaledLevel2 L := hpj _
          _ = g.β * g.levelScale2 L := rfl
          _ ≤ p d * g.levelScale2 L := mul_le_mul_of_nonneg_right (hDisjoint d) (by linarith)
          _ = g.levelScale2 L * p d := mul_comm _ _
      calc S * p (d + 1) ≤ S * (g.levelScale2 L * p d) := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = S * g.levelScale2 L * p d := by ring
    calc (S * p (d + 1) / p d) ^ c ≤ (S * g.levelScale2 L) ^ c :=
          pow_le_pow_left₀ (div_nonneg (mul_nonneg (by linarith) (hp0 _)) hpd.le) hPrimeRatioBound c
      _ ≤ (S * g.levelScale2 L) ^ (c + 31) := pow_le_pow_right₀ hX1 hcLeAdd
      _ ≤ g.β := hR.hSPowLeBeta2
      _ ≤ p d := hDisjoint d
  ·
    exact (hPMulSPowLe _).trans hR.hXLo
  ·
    exact (hPMulSPowLe _).trans hR.hXLeLambda
  ·
    calc (Y : ℝ) ^ (2 * m) * (p (2 * m) * S) ^ c
        ≤ ((P0 : ℕ) : ℝ) ^ (2 * m) * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 31) :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) hYLePZero _) (hPMulSPowLe _)
            (pow_nonneg (mul_nonneg (hp0 _) (by linarith)) _) (by positivity)
      _ ≤ q := hB.1 P0 hP0
  ·
    calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log hQPos).symm
      _ ≤ Real.exp ((m : ℝ) ^ 40) := Real.exp_le_exp.mpr (hLogQLeMCube.trans hMCubeLeForty)
  ·
    intro _
    refine ⟨hLogQLeMCube.trans hMCubeLeS, fun P hP => ?_⟩
    calc 4 * ((P : ℕ) : ℝ) ^ (2 * m) * S ^ 20 = ((P : ℕ) : ℝ) ^ (2 * m) * (4 * S ^ 20) := by ring
      _ ≤ ((P : ℕ) : ℝ) ^ (2 * m) * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 31) :=
          mul_le_mul_of_nonneg_left hFourSPowLe (by positivity)
      _ ≤ q := hB.1 P hP
  ·
    calc ∑ d ∈ Finset.range (2 * m), p (d + 1) * ((m : ℝ) ^ 40) ^ c
        ≤ g.scaledLevel2 L * (m : ℝ) ^ (40 * c + 2) := hWeightedPrimeSumLe
      _ ≤ wd := hScaleMulPowLeWd _ (by omega)
      _ ≤ 4 * ((m : ℝ) ^ 2 * wd) := hWdLeScaledWd
      _ ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
      _ ≤ G := hR.hPowFourLe
  ·
    have hSPowLeScale : S ^ 30 ≤ g.scaledLevel2 L :=
      ((pow_le_pow_right₀ hS1 (by omega)).trans hSPowLeBeta).trans hBetaLeScale
    have hj1 : g.scaledLevel2 L ≤ g.scaledLevel2 L * (m : ℝ) ^ (40 * c + 2) :=
      le_mul_of_one_le_right (by linarith) (one_le_pow₀ hm1)
    calc ∑ d ∈ Finset.range (2 * m), p (d + 1) * ((m : ℝ) ^ 40) ^ c + S ^ 30
        ≤ 2 * (g.scaledLevel2 L * (m : ℝ) ^ (40 * c + 2)) := by linarith
      _ ≤ m * (g.scaledLevel2 L * (m : ℝ) ^ (40 * c + 2)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = g.scaledLevel2 L * (m : ℝ) ^ (40 * c + 3) := by ring
      _ ≤ wd := hScaleMulPowLeWd _ (by omega)
      _ ≤ m * wd := le_mul_of_one_le_left (by linarith) hm1
  ·
    push_cast
    have hMThirtyEightPos : (0 : ℝ) < (m : ℝ) ^ 38 := by positivity
    have h1 : 2 * (m : ℝ) / (m : ℝ) ^ 40 ≤ ((m : ℝ) ^ 38)⁻¹ / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num),
        show (m : ℝ) ^ 40 = (m : ℝ) ^ 38 * (m : ℝ) ^ 2 by ring, ← mul_assoc, inv_mul_cancel₀ hMThirtyEightPos.ne',
        one_mul]
      nlinarith
    have h2 : 1 / S ≤ ((m : ℝ) ^ 38)⁻¹ / 2 := by
      have hMThirtyNineLeS : (m : ℝ) ^ 39 ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) hmPowLeS
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      calc (1 : ℝ) * 2 ≤ m := by linarith
        _ = ((m : ℝ) ^ 38)⁻¹ * ((m : ℝ) ^ 38 * m) := by
          rw [← mul_assoc, inv_mul_cancel₀ hMThirtyEightPos.ne', one_mul]
        _ = ((m : ℝ) ^ 38)⁻¹ * (m : ℝ) ^ 39 := by ring
        _ ≤ ((m : ℝ) ^ 38)⁻¹ * S := mul_le_mul_of_nonneg_left hMThirtyNineLeS (by positivity)
    linarith

end ZeroEstimates
