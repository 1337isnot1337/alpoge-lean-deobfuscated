/- Reading edition
States integrated score inequalities for expansion data at the origin and at algebraic
integer shifts of bounded house, deriving the shifted version from the origin version
with an enlarged height parameter. Warning: `modularAction` proves the origin bound.
No modular action appears in its statement.
-/

module
public import P.Zeta.B.BranchSpaceMultiplication
public import P.Zeta.T.TorusConjugateMatrixBounds
public import P.Zeta.T.TriangularPresentationMatrix
public import P.Zeta.G.GapStabilityUnderProfileChange
public import P.Zeta.G.GapDoublingForIntegerSteps
public import P.Zeta.G.GapDoublingLowerBound
public import P.Zeta.G.GapBaseCaseBound
public import P.Zeta.D.DyadicTailBounds
public import P.Zeta.H.HeightViaRoundedScore
public import P.Zeta.S.SignedDigitScoreIdentity
public import P.Auxiliary.F.FiltrationConeAndOppositePairs

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ZetaTheory.GridApproximation.Scatter

open AuxiliaryTheory ZeroEstimates ZeroEstimates.Field MetricCone
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

def heightBoundAtOrigin (k H : ℕ) (C : ℝ) : Prop :=
  ∀ (E : h.ExpansionData k) (R : ℕ), E.H ≤ H → E.IsAdapted (0, 1) → 1 ≤ R → (∀ v, LocalModels.IsIntegerStep (E.z v) R) →
    h.integratedScore (E.eval2 (0, 1)) ≤ ∑ v, h.integratedScore (E.z v) + C * ∑ v, norm2 (E.z v) ^ 2 + C * R * Real.log (2 * R)

def heightBoundAtShift (k H houseBound : ℕ) (C : ℝ) : Prop :=
  ∀ (E : h.ExpansionData k) (s : 𝓞 L) (R : ℕ), E.H ≤ H → NumberField.house ((s : 𝓞 L) : L) ≤ houseBound →
    E.IsAdapted (((s : 𝓞 L) : L), 1) → 1 ≤ R → (∀ v, LocalModels.IsIntegerStep (E.z v) R) →
      h.integratedScore (E.eval2 (((s : 𝓞 L) : L), 1)) ≤
        ∑ v, h.integratedScore (E.z v) + C * ∑ v, norm2 (E.z v) ^ 2 + C * R * Real.log (2 * R)

theorem modularAction (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ heightBoundAtOrigin h k H C := by
  obtain ⟨topConst, hTopConstPos, htop⟩ := exists_height_le_neg_score h k H
  obtain ⟨sumConst, hCs, hsum⟩ := gap_doubling_lower_bound h k H
  obtain ⟨Cb, hBaseConstPos, hbase⟩ := exists_gap_lower_bound_at_one h k H
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4 * sumConst + 4 * topConst + 6 * sumConst + Cb / Real.log 2, by positivity, fun E R hH h₀ hR hz => ?_⟩
  have hfin : ∀ v, h.isFiniteBasic (E.z v) := E.fin
  set ν := Nat.clog 2 R with hν
  have hRLeTwoPow : R ≤ 2 ^ ν := Nat.le_pow_clog (by norm_num) R
  have hTwoPowLeTwiceR : 2 ^ ν ≤ 2 * R := by
    by_cases hR1 : R = 1
    · subst hR1
      simp [hν]
    · have h1 : 2 ^ ν.pred < R := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
      have hpos : ν ≠ 0 := by
        intro h0
        rw [h0, pow_zero] at hRLeTwoPow
        omega
      have e : ν = ν.pred + 1 := (Nat.succ_pred_eq_of_ne_zero hpos).symm
      rw [e, pow_succ]
      omega
  have hZAtTwoPow : ∀ v, LocalModels.IsIntegerStep (E.z v) (2 ^ ν) := fun v => (hz v).mono hRLeTwoPow
  have hzI : ∀ v, ∃ R' : ℕ, LocalModels.IsIntegerStep (E.z v) R' := fun v => ⟨R, hz v⟩
  set T : ℕ → Fin k → ℝ := fun i v => ∑ a ∈ Finset.Ioc (2 ^ i : ℕ) (2 ^ (i + 1)),
    (FiniteRankModel.size2 ((E.z v).step (a : ℝ)) + 1 - FiniteRankModel.size2 ((E.z v).step (1 - (a : ℝ)))) with hT
  set f : ℕ → ℝ := fun i => normalizedDegreeScoreDiff h E (truncateAll h E.z (2 ^ i)) (2 ^ i) with hf
  have hStepLowerBound : ∀ i, f i - sumConst * (2 : ℝ) ^ i * ∑ v, T i v - sumConst * (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i) ≤
      f (i + 1) := by
    intro i
    have key := hsum E hH h₀ E.z hfin hzI (2 ^ i) Nat.one_le_two_pow
    rw [show 2 * 2 ^ i = 2 ^ (i + 1) by ring] at key
    have e : ((2 ^ i : ℕ) : ℝ) = (2 : ℝ) ^ i := by push_cast; ring
    rw [e] at key
    exact key
  have hchain : ∀ n, f 0 - ∑ i ∈ Finset.range n,
      (sumConst * (2 : ℝ) ^ i * ∑ v, T i v + sumConst * (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i)) ≤ f n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [hStepLowerBound n]
  have hNegCbLeFZero : -Cb ≤ f 0 := by
    have := hbase E hH h₀ E.z hfin
    simpa [hf] using this
  have hAtTwoPowEq : stepTensor2 h (truncateAll h E.z (2 ^ ν)) (2 ^ ν) = stepTensor2 h E.z (2 ^ ν) := by
    unfold stepTensor2 truncateAll
    congr 1
    funext p
    rw [Filtration2.step_truncate]
    have hp : (p.2 : ℕ) < 2 * 2 ^ ν := p.2.isLt
    have hp' : ((p.2 : ℕ) : ℝ) < 2 * (2 : ℝ) ^ ν := by exact_mod_cast hp
    have c1 : ¬ (((2 ^ ν : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ) ≤ -(((2 ^ ν : ℕ) : ℝ≥0) : ℝ)) := by
      push_cast
      linarith
    have c2 : ((2 ^ ν : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ) ≤ (((2 ^ ν : ℕ) : ℝ≥0) : ℝ) := by
      push_cast
      linarith [(Nat.cast_nonneg (p.2 : ℕ) : (0 : ℝ) ≤ _)]
    rw [if_neg c1, if_pos c2]
  have hfν : f ν = h.normalizedDegreeScore (expansionComap h E E.z (2 ^ ν)) - h.normalizedDegreeScore (stepTensor2 h E.z (2 ^ ν)) := by
    simp only [hf, normalizedDegreeScoreDiff, expansionComap, indicatorWeight]
    rw [hAtTwoPowEq]
  have hTopAtTwoPow := htop E hH h₀ (2 ^ ν) Nat.one_le_two_pow hZAtTwoPow
  have hvb := score_signedDigit_eq_neg_height h E.z hfin (2 ^ ν) hZAtTwoPow
  set N : ℝ := ∑ v, norm2 (E.z v) ^ 2 with hN
  have hNNonneg : 0 ≤ N := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hnorm : ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * ∑ v, T i v ≤ 4 * N := by
    calc ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * ∑ v, T i v
        = ∑ i ∈ Finset.range ν, ∑ v, (2 : ℝ) ^ i * T i v :=
          Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ v, ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * T i v := Finset.sum_comm
      _ ≤ ∑ v, 4 * norm2 (E.z v) ^ 2 :=
          Finset.sum_le_sum fun v _ => dyadic_dim_sum_le_four_norm_sq h (E.z v) (hfin v) ν
      _ = 4 * N := by rw [hN, Finset.mul_sum]
  have hOneLeR : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hTwoPowNuRealLe : ((2 : ℝ) ^ ν) ≤ 2 * R := by exact_mod_cast hTwoPowLeTwiceR
  have hOneLeTwoPow : (1 : ℝ) ≤ (2 : ℝ) ^ ν := one_le_pow₀ (by norm_num)
  have hLogTwoLeLogTwiceR : Real.log 2 ≤ Real.log (2 * R) := Real.log_le_log (by norm_num) (by linarith)
  have hRLogTwiceRNonneg : 0 ≤ (R : ℝ) * Real.log (2 * R) := mul_nonneg (by linarith) (by linarith)
  have hSumTwoPowLe : ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i ≤ (2 : ℝ) ^ ν := by
    rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    norm_num
  have hLogFourTwoPowLe : Real.log (4 * (2 : ℝ) ^ ν) ≤ 3 * Real.log (2 * R) := by
    calc Real.log (4 * (2 : ℝ) ^ ν) ≤ Real.log (4 * (2 * R)) :=
          Real.log_le_log (by positivity) (by linarith)
      _ = 2 * Real.log 2 + Real.log (2 * R) := by
          rw [Real.log_mul (by norm_num) (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          push_cast
          ring
      _ ≤ 3 * Real.log (2 * R) := by linarith
  have hSumTwoPowLogLe : ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i) ≤
      6 * ((R : ℝ) * Real.log (2 * R)) := by
    have hLogNonneg51 : 0 ≤ Real.log (4 * (2 : ℝ) ^ ν) := Real.log_nonneg (by nlinarith)
    calc ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i)
        ≤ ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ ν) := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Real.log_le_log (by positivity) ?_
          have : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ ν :=
            pow_le_pow_right₀ (by norm_num) (Finset.mem_range.1 hi).le
          linarith
      _ = (∑ i ∈ Finset.range ν, (2 : ℝ) ^ i) * Real.log (4 * (2 : ℝ) ^ ν) := by rw [Finset.sum_mul]
      _ ≤ (2 : ℝ) ^ ν * Real.log (4 * (2 : ℝ) ^ ν) := mul_le_mul_of_nonneg_right hSumTwoPowLe hLogNonneg51
      _ ≤ (2 * R) * (3 * Real.log (2 * R)) := mul_le_mul hTwoPowNuRealLe hLogFourTwoPowLe hLogNonneg51 (by linarith)
      _ = 6 * ((R : ℝ) * Real.log (2 * R)) := by ring
  have hcast : (((2 ^ ν : ℕ) : ℝ)) = (2 : ℝ) ^ ν := by push_cast; ring
  have hTopTermLe : topConst * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * ((2 ^ ν : ℕ) : ℝ)) ≤ 4 * topConst * ((R : ℝ) * Real.log (2 * R)) := by
    rw [hcast]
    have hl : Real.log (2 * (2 : ℝ) ^ ν) ≤ 2 * Real.log (2 * R) := by
      calc Real.log (2 * (2 : ℝ) ^ ν) ≤ Real.log (2 * (2 * R)) :=
            Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 2 + Real.log (2 * R) := Real.log_mul (by norm_num) (by positivity)
        _ ≤ 2 * Real.log (2 * R) := by linarith
    have hLogNonneg51 : 0 ≤ Real.log (2 * (2 : ℝ) ^ ν) := Real.log_nonneg (by linarith)
    calc topConst * (2 : ℝ) ^ ν * Real.log (2 * (2 : ℝ) ^ ν) = topConst * ((2 : ℝ) ^ ν * Real.log (2 * (2 : ℝ) ^ ν)) := by ring
      _ ≤ topConst * ((2 * R) * (2 * Real.log (2 * R))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hTwoPowNuRealLe hl hLogNonneg51 (by linarith)) hTopConstPos
      _ = 4 * topConst * ((R : ℝ) * Real.log (2 * R)) := by ring
  have hCbLeScaledLog : Cb ≤ Cb / Real.log 2 * ((R : ℝ) * Real.log (2 * R)) := by
    have h1 : Real.log 2 ≤ (R : ℝ) * Real.log (2 * R) := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hLogTwoPos]
    exact mul_le_mul_of_nonneg_left h1 hBaseConstPos
  have hc := hchain ν
  have hsplit : ∑ i ∈ Finset.range ν,
      (sumConst * (2 : ℝ) ^ i * ∑ v, T i v + sumConst * (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i)) =
      sumConst * ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * ∑ v, T i v +
        sumConst * ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit] at hc
  have t1 := mul_le_mul_of_nonneg_left hnorm hCs
  have t2 := mul_le_mul_of_nonneg_left hSumTwoPowLogLe hCs
  have hCoeffMulNNonneg : 0 ≤ (4 * topConst + 6 * sumConst + Cb / Real.log 2) * N := by positivity
  have hSumConstTermNonneg : 0 ≤ 4 * sumConst * ((R : ℝ) * Real.log (2 * R)) := by positivity
  rw [hfν] at hc
  rw [hvb] at hc
  nlinarith [hTopAtTwoPow, hTopTermLe, hCbLeScaledLog, hNegCbLeFZero, hc, t1, t2, hCoeffMulNNonneg, hSumConstTermNonneg]

theorem exists_nonneg_expansion_bound (k H houseBound : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ heightBoundAtShift h k H houseBound C := by
  obtain ⟨C, hC, hOriginBound⟩ := modularAction h k (2 * H * (1 + houseBound))
  refine ⟨C, hC, fun E s R hH hs hoff hR hz => ?_⟩
  set γ : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![1, s; 0, 1] with hGammaDef2
  have hγ : γ.det = 1 := by simp [γ, Matrix.det_fin_two_of]
  set hs' := NumberField.house (s : L)
  have hs0 : 0 ≤ hs' := NumberField.house_nonneg _
  have e1 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_intCast (K := L) 1
  have e0 : NumberField.house (0 : L) = 0 := by simpa using NumberField.house_intCast (K := L) 0
  have hGammaHouseLe : ∀ i j, NumberField.house ((γ i j : 𝓞 L) : L) ≤ 1 + hs' := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [γ, hs', e1, e0] <;> linarith
  have hHeightLeH : (E.H : ℝ) ≤ H := by exact_mod_cast hH
  have hsr : hs' ≤ houseBound := hs
  have hOneLeEH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hProductHouseLe : ∀ v i j, NumberField.house (((E.mappedLift v * γ) i j : 𝓞 L) : L) ≤ ((2 * H * (1 + houseBound) : ℕ) : ℝ) := by
    intro v i j
    have e : (((E.mappedLift v * γ) i j : 𝓞 L) : L) = ((E.mappedLift v i 0 : 𝓞 L) : L) * ((γ 0 j : 𝓞 L) : L) +
        ((E.mappedLift v i 1 : 𝓞 L) : L) * ((γ 1 j : 𝓞 L) : L) := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]; push_cast; ring
    rw [e]
    refine (NumberField.house_add_le _ _).trans ?_
    refine (add_le_add (NumberField.house_mul_le _ _) (NumberField.house_mul_le _ _)).trans ?_
    have h1 := E.bound v i 0
    have h2 := E.bound v i 1
    have g1 := hGammaHouseLe 0 j
    have g2 := hGammaHouseLe 1 j
    have n1 := NumberField.house_nonneg ((γ 0 j : 𝓞 L) : L)
    have hGammaHouseNonneg := NumberField.house_nonneg ((γ 1 j : 𝓞 L) : L)
    have m1 := NumberField.house_nonneg ((E.mappedLift v i 0 : 𝓞 L) : L)
    have hLiftHouseNonneg := NumberField.house_nonneg ((E.mappedLift v i 1 : 𝓞 L) : L)
    push_cast
    have hHNonneg : (0 : ℝ) ≤ H := by linarith
    nlinarith [mul_le_mul h1 g1 n1 (by linarith), mul_le_mul h2 g2 hGammaHouseNonneg (by linarith),
      mul_le_mul hHeightLeH (by linarith : 1 + hs' ≤ 1 + (houseBound : ℝ)) (by linarith) hHNonneg]
  have hOneLeHeightBound : 1 ≤ 2 * H * (1 + houseBound) := by
    have := E.one_le
    have : 1 ≤ H := le_trans this hH
    nlinarith
  have hcol : (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) = ((s : L), 1) := by simp [γ]
  have hSecondColAdapted : E.IsAdapted (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) := by rw [hcol]; exact hoff
  have key := hOriginBound (HeightBounds18.move h E γ hγ _ hOneLeHeightBound hProductHouseLe) R (HeightBounds18.move_height_eq E γ hγ _ hOneLeHeightBound hProductHouseLe).le
    (HeightBounds18.isAdapted_move_zero_one E γ hγ _ hOneLeHeightBound hProductHouseLe hSecondColAdapted) hR hz
  rw [HeightBounds18.move_genericFiber_eq E γ hγ _ hOneLeHeightBound hProductHouseLe hSecondColAdapted, hcol, HeightBounds18.move_z] at key
  exact key

end ZetaTheory.GridApproximation.Scatter
