/- Reading edition
Defines spread budgets together with uniform spread-gain and log-stage bound properties,
showing spread gain follows from auxiliary hypotheses and that it implies a uniform global
flagged box bound.
-/

module
public import P.Auxiliary.T.ThreeStepFlaggedBoxReduction
public import P.Auxiliary.E.ExactReductionBoundsForTaggedArrays
import P.Auxiliary.T.ThreeStepBoxReductionInduction
import P.Auxiliary.F.FlaggedBoxParameterChoice

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def spreadBudget (C K L v u : ℕ) : BoxBudget :=
  ⟨3 * L, C * K * L * v * size2 u, C * K * L * v * size2 u, 0, C * L * v⟩

def HasIteratedBoxBound (x C C' : ℕ) : Prop := ∀ (V : Val) (Frame2 : Frame) (T h i₀ i₁ v₀ K n : ℕ), FrameSetup V Frame2 x C T h i₀ i₁ v₀ K n →
  ∀ (i W N k τ w L v : ℕ), i₀ ≤ i → i + 3 * L ≤ i₁ → L = Nat.log 2 k + 1 → N ≤ 2 ^ k → C' * (τ + k + T) ^ 5 ≤ w →
    n ∣ w → W * 2 ^ k * (x ^ L * w) ≤ v → 2 ^ (T / 2 + C') * 2 ^ k * (x ^ L * w) ≤ v → C' * v₀ ≤ v →
    C' * v ≤ 2 ^ T → FlaggedBoxBound Frame2 T h i (spreadBudget C' K L v (x ^ L * w)) W N τ (x ^ L * w)

theorem exists_bound_of_parameter_estimates {x c c₂ C : ℕ} (h1 : 2 ≤ c) (h2 : c ^ 8 ≤ x) (h3 : c₂ ^ 2 ≤ 2 ^ C) (h4 : x ≤ C) (h5 : 2 ≤ c₂)
    (H : HasThreeStepBoxReduction x c c₂ C) :
    ∃ C', HasIteratedBoxBound x C C' := by
  have hc0 : 0 < c := by omega
  have hx : 64 * c ≤ x := by
    have hSixtyFourLeCPowSeven : 64 ≤ c ^ 7 := le_trans (by norm_num) (Nat.pow_le_pow_left h1 7)
    calc 64 * c ≤ c ^ 7 * c := Nat.mul_le_mul_right _ hSixtyFourLeCPowSeven
      _ = c ^ 8 := by ring
      _ ≤ x := h2
  have hC : c₂ ≤ 2 ^ C := le_trans (Nat.le_self_pow (by norm_num) _) h3
  obtain ⟨A, hA⟩ : ∃ A, A = C + 5 * 10 ^ 15 + 2004 * (2 * C + 7) ^ 2 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (8 * C + 28) ^ 5 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = C * (2 * C + 12) := ⟨_, rfl⟩
  refine ⟨P + Q + 2 * A + 3 * C + 48, ?_⟩
  generalize hC' : P + Q + 2 * A + 3 * C + 48 = C'
  intro V Frame2 T h i₀ i₁ v₀ K n E i W N k τ w L v hi hi' hL hN hw hn hW hWitness hv₀ hT
  have hTLarge9 : 10 ^ 8 ≤ T := E.2.2.1
  have hK : 0 < K := E.2.2.2.2.2.1
  have hOneLeL4 : 1 ≤ L := by omega
  obtain ⟨S, hS⟩ : ∃ S, S = τ + k + T := ⟨_, rfl⟩
  have hS1 : 1 ≤ S := by omega
  have hw' : C' * S ^ 5 ≤ w := by rw [hS]; exact hw
  have hCPrimeMulSLeW : C' * S ≤ w := le_trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) S)) hw'
  have hxC : x ≤ C' := by omega
  have hCVZeroBound : x * v₀ ≤ v := le_trans (Nat.mul_le_mul_right _ hxC) hv₀
  have hT' : C * v ≤ 2 ^ T := le_trans (Nat.mul_le_mul_right _ (by omega)) hT
  have hTauSumPowFiveLeW : (τ + 2 * (k + 2 * C + 5) + 2 * (k + 2 * C + 5) + 4) ^ 5 ≤ w := by
    have e1 : τ + 2 * (k + 2 * C + 5) + 2 * (k + 2 * C + 5) + 4 ≤ (8 * C + 28) * S := by
      have a1 : 8 * C ≤ 8 * C * S := Nat.le_mul_of_pos_right _ hS1
      have a2 : (8 * C + 28) * S = 8 * C * S + 28 * S := by ring
      omega
    calc _ ≤ ((8 * C + 28) * S) ^ 5 := Nat.pow_le_pow_left e1 5
      _ = P * S ^ 5 := by rw [hP, mul_pow]
      _ ≤ C' * S ^ 5 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ w := hw'
  have hCMulShiftedKLeW : C * (k + 2 * C + 5 + 6) ≤ w := by
    have e1 : k + 2 * C + 11 ≤ (2 * C + 12) * S := by
      have a1 : 2 * C ≤ 2 * C * S := Nat.le_mul_of_pos_right _ hS1
      have a2 : (2 * C + 12) * S = 2 * C * S + 12 * S := by ring
      omega
    calc C * (k + 2 * C + 5 + 6) ≤ C * ((2 * C + 12) * S) := Nat.mul_le_mul_left _ (by omega)
      _ = Q * S := by rw [hQ, mul_assoc]
      _ ≤ C' * S := Nat.mul_le_mul_right _ (by omega)
      _ ≤ w := hCPrimeMulSLeW
  have hFortyEightTLeW : 48 * T ≤ w :=
    le_trans (Nat.mul_le_mul (by omega : 48 ≤ C') (by omega : T ≤ S)) hCPrimeMulSLeW
  have hPowTwoProductLeV : 2 ^ (T / 2 + C) * 2 ^ (k + 2 * C + 5) * (x ^ L * w) ≤ v := by
    calc 2 ^ (T / 2 + C) * 2 ^ (k + 2 * C + 5) * (x ^ L * w) = 2 ^ (T / 2 + (3 * C + 5)) * 2 ^ k * (x ^ L * w) := by
          rw [← pow_add, ← pow_add]; congr 2; omega
      _ ≤ 2 ^ (T / 2 + C') * 2 ^ k * (x ^ L * w) := by gcongr; omega
      _ ≤ v := hWitness
  have hy : v ≤ K * v * size2 (x ^ L * w) := by
    rw [mul_comm K, mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hK (ScaleBounds5.dim_pos2 _))
  have hM : (C + 5 * 10 ^ 15) * (K * v * size2 (x ^ L * w)) ≤ A * (K * v * size2 (x ^ L * w)) :=
    Nat.mul_le_mul_right _ (by omega)
  have hM' : 2004 * (2 * C + 7) ^ 2 * v ≤ A * (K * v * size2 (x ^ L * w)) :=
    Nat.mul_le_mul (by omega) hy
  have hk : k < 2 ^ L := hL ▸ Nat.lt_pow_succ_log_self (by norm_num) k
  have hMulBound6 := ScaleBounds5.basic_companion H E hx hc0 (by omega) hC hCVZeroBound hT' (B := k + 2 * C + 5) (R := τ + 2 * (k + 2 * C + 5))
    (by omega) (by omega) hTauSumPowFiveLeW hCMulShiftedKLeW hn hFortyEightTLeW hPowTwoProductLeV hM hM' L i W N k τ hi hi' hN (by omega) (by omega) (by omega) le_rfl hW
  have hDimProductLe : (L + 1) * (A * (K * v * size2 (x ^ L * w))) ≤ C' * K * L * v * size2 (x ^ L * w) := by
    calc (L + 1) * (A * (K * v * size2 (x ^ L * w))) ≤ (2 * L) * (A * (K * v * size2 (x ^ L * w))) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (L * (2 * A)) * (K * v * size2 (x ^ L * w)) := by ring
      _ ≤ (L * C') * (K * v * size2 (x ^ L * w)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = C' * K * L * v * size2 (x ^ L * w) := by ring
  refine ScaleBounds5.flagged_box_budget_mono hMulBound6 ⟨le_rfl, hDimProductLe, hDimProductLe, le_rfl, ?_⟩ (E.1.sub2 hi (by omega) hi')
  show 12 * L * v ≤ C' * L * v
  gcongr; omega

def HasUniformLogStageBound (x C C' : ℕ) : Prop := ∀ (V : Val) (Frame2 : Frame) (T h i₀ i₁ v₀ K n : ℕ), FrameSetup V Frame2 x C T h i₀ i₁ v₀ K n →
  ∀ (i N τ u v L : ℕ), i₀ ≤ i → i + 3 * L ≤ i₁ → L = Nat.log 2 T + 1 → (τ + T) ^ C' ≤ u → N * u ≤ v →
    2 ^ (3 * T / 4 + C') * u ≤ v → C' * v₀ ≤ v → C' * v ≤ 2 ^ T →
    GlobalFlaggedBoxBound Frame2 T h i (spreadBudget C' K L v u + ⟨0, 0, 0, v / u * (τ + T) ^ 11, 0⟩) N τ u

theorem log_stage_bound_of_uniform_spread {x C C' : ℕ} (h1 : 2 ≤ x) (H : HasIteratedBoxBound x C C') : ∃ C'', HasUniformLogStageBound x C C'' := by
  refine ⟨10 ^ 6 * C' + 10 ^ 19 + 2 * x, ?_⟩
  generalize hD : 10 ^ 6 * C' + 10 ^ 19 + 2 * x = D
  intro V Frame2 T h i₀ i₁ v₀ K n E i N τ u v L hi hi' hL hu hUMulBound hWitness hv₀ hT
  have hTLarge9 : 10 ^ 8 ≤ T := E.2.2.1
  have n0 : 0 < n := E.2.2.2.1
  have hNLeT : n ≤ T := E.2.2.2.2.1
  have hK : 0 < K := E.2.2.2.2.2.1
  have hOneLeL4 : 1 ≤ L := by omega
  have hOneLeTauAddT : 1 ≤ τ + T := by omega
  have pu : ∀ e, e ≤ D → (τ + T) ^ e ≤ u := fun e he => le_trans (Nat.pow_le_pow_right hOneLeTauAddT he) hu
  have hMulVLeTwoPowT : ∀ a, a ≤ D → a * v ≤ 2 ^ T := fun a ha => le_trans (Nat.mul_le_mul_right _ ha) hT
  have p2 : ∀ e, e ≤ 3 * T / 4 + D → 2 ^ e * u ≤ v := fun e he =>
    le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) he)) hWitness
  have hu0 : 0 < u := lt_of_lt_of_le (pow_pos (by omega : 0 < τ + T) 0) (pu 0 (Nat.zero_le _))
  have hDivMulLeV : v / u * u ≤ v := Nat.div_mul_le_self v u
  have hNN' : N ≤ v / u := (Nat.le_div_iff_mul_le hu0).2 hUMulBound
  have hPowTwoLeQuotient : 2 ^ (T / 2 + 1) ≤ v / u := (Nat.le_div_iff_mul_le hu0).2 (p2 _ (by omega))
  have hSixteenDivLeTwoPowT : 16 * (v / u) ≤ 2 ^ T := le_trans (Nat.mul_le_mul_left _ (Nat.div_le_self _ _)) (hMulVLeTwoPowT 16 (by omega))
  have hVLeTwoPowT : v ≤ 2 ^ T := by simpa using hMulVLeTwoPowT 1 (by omega)
  obtain ⟨W, k, hk, hWMulTwoPowKLe, hX⟩ := ScaleBounds5.exists_dyadic_global_box_reduction hTLarge9 hNN' hPowTwoLeQuotient hSixteenDivLeTwoPowT (pu 12 (by omega)) hDivMulLeV hVLeTwoPowT
  have hKLeT : k ≤ T := by omega
  obtain ⟨l, hl⟩ : ∃ l, l = Nat.log 2 k + 1 := ⟨_, rfl⟩
  have hSmallLLeL : l ≤ L := by rw [hl, hL]; exact Nat.succ_le_succ (Nat.log_mono_right hKLeT)
  have hOneLeSmallL : 1 ≤ l := by omega
  have hTPowLeU : T ^ (2 * x + C' + 10) ≤ u :=
    le_trans (Nat.pow_le_pow_left (by omega) _) (pu _ (by omega))
  obtain ⟨w, hn, huw, hwu, hw⟩ := ScaleBounds5.exists_dvd_scaled_width (T := T) (by omega) (by omega) n0 hNLeT (hl ▸ hL ▸ hSmallLLeL) hTPowLeU
  rw [← hl] at huw hwu
  have hCPrimeMulSumPowFiveLeW : C' * (k + k + T) ^ 5 ≤ w :=
    le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 5)) hw
  have hWProductLeScaledV : W * 2 ^ k * (x ^ l * w) ≤ 49152 * v :=
    calc W * 2 ^ k * (x ^ l * w) ≤ 24576 * (v / u) * (2 * u) := Nat.mul_le_mul hWMulTwoPowKLe hwu
      _ = 49152 * (v / u * u) := by ring
      _ ≤ 49152 * v := Nat.mul_le_mul_left _ hDivMulLeV
  have hTwoPowProductLeScaledV : 2 ^ (T / 2 + C') * 2 ^ k * (x ^ l * w) ≤ 49152 * v :=
    calc 2 ^ (T / 2 + C') * 2 ^ k * (x ^ l * w) ≤ 2 ^ (T / 2 + C') * 2 ^ (T / 4 + 4) * (2 * u) := by
          gcongr
      _ = 2 ^ (T / 2 + C' + (T / 4 + 4) + 1) * u := by simp only [pow_succ, pow_add]; ring
      _ ≤ v := p2 _ (by omega)
      _ ≤ 49152 * v := Nat.le_mul_of_pos_left _ (by norm_num)
  have hCVZeroBound : C' * v₀ ≤ 49152 * v :=
    le_trans (le_trans (Nat.mul_le_mul_right _ (by omega : C' ≤ D)) hv₀) (Nat.le_mul_of_pos_left _ (by norm_num))
  have hCPrimeScaledVLeTwoPowT : C' * (49152 * v) ≤ 2 ^ T := by rw [← mul_assoc]; exact hMulVLeTwoPowT _ (by omega)
  have hMulBound6 := H V Frame2 T h i₀ i₁ v₀ K n E i W (2 ^ k) k k w l (49152 * v) hi (by omega) hl le_rfl hCPrimeMulSumPowFiveLeW hn hWProductLeScaledV hTwoPowProductLeScaledV hCVZeroBound hCPrimeScaledVLeTwoPowT
  have hXApplied := hX _ (E.1.sub2 hi (by omega) (by omega : i + 3 * l ≤ i₁)) (ScaleBounds5.flagged_box_params_antitone hMulBound6 le_rfl le_rfl le_rfl huw)
  refine ScaleBounds5.global_flagged_box_budget_mono hXApplied ⟨?_, ?_, ?_, ?_, ?_⟩ (E.1.sub2 hi (by omega) (by omega : i + 3 * L ≤ i₁))
  · show 3 * l + 0 ≤ 3 * L + 0
    omega
  rotate_left 2
  · show 0 + v / u * (τ + T) ^ 11 ≤ 0 + v / u * (τ + T) ^ 11
    exact le_rfl
  · show C' * l * (49152 * v) + 0 ≤ D * L * v + 0
    calc C' * l * (49152 * v) + 0 = (49152 * C' * v) * l := by ring
      _ ≤ (49152 * C' * v) * L := Nat.mul_le_mul_left _ hSmallLLeL
      _ = (49152 * C') * L * v := by ring
      _ ≤ D * L * v + 0 := by rw [add_zero]; gcongr; omega
  all_goals
    show C' * K * l * (49152 * v) * size2 (x ^ l * w) + 10 ^ 19 * v ≤ D * K * L * v * size2 u + 0
    have hg : size2 (x ^ l * w) ≤ 8 * size2 u :=
      le_trans (ScaleBounds5.dim_mono hwu) (ScaleBounds5.dim_double_le u)
    have hpos : 0 < K * L * size2 u := Nat.mul_pos (Nat.mul_pos hK hOneLeL4) (ScaleBounds5.dim_pos2 u)
    calc C' * K * l * (49152 * v) * size2 (x ^ l * w) + 10 ^ 19 * v
        ≤ C' * K * L * (49152 * v) * (8 * size2 u) + 10 ^ 19 * v * (K * L * size2 u) :=
          add_le_add (by gcongr) (Nat.le_mul_of_pos_right _ hpos)
      _ = (393216 * C' + 10 ^ 19) * K * L * v * size2 u := by ring
      _ ≤ D * K * L * v * size2 u + 0 := by rw [add_zero]; gcongr; omega

end
end AuxiliaryTheory.SignedSumProduct
