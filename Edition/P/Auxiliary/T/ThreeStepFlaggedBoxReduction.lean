/- Reading edition
Defines the cost of reducing flagged box bounds across three levels and proves that
suitable reduction constants exist for every natural exponent.
-/

module
public import P.Auxiliary.T.TwoStageTransferFromNextLevel
public import P.Auxiliary.W.WeightClassCompressionReduction
public import P.Auxiliary.F.FamilySizeWithAdviceClosure
import P.Auxiliary.F.ForwardStepArithmeticLemmas
import P.Auxiliary.G.GrowthPredicateBoxExistence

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

def threeStepCost (x C K v w : ℕ) : BoxBudget := ⟨3, C * K * v * size2 w, C * K * v * size2 w, 0, x * v⟩

def HasThreeStepBoxReduction (x c c₂ C : ℕ) : Prop := ∀ (V : Val) (Frame2 : Frame) (T h i₀ i₁ v₀ K n : ℕ), FrameSetup V Frame2 x C T h i₀ i₁ v₀ K n →
  ∀ (i W W' N k τ w : ℕ) (p : BoxBudget), i₀ ≤ i → i + 3 ≤ i₁ → N ≤ 2 ^ k → 2 * k ≤ τ → C * (τ + 1) ≤ w → n ∣ w →
    48 * n ≤ w → 2 ^ (T / 2 + C) ≤ W → C * (W * N) ≤ 2 ^ T → T ≤ N * w → v₀ ≤ W * N * w → c * W ≤ c₂ * W' →
    FlaggedBoxBound Frame2 T h (i + 3) p W' (c₂ * N) (τ + C) w → FlaggedBoxBound Frame2 T h i (threeStepCost x C K (W * N * w) w + p) W N τ (x * w)

private lemma add_rotate_last_two (a b c : ℕ) : a + (b + c) = a + c + b := by
  omega

theorem exists_expansion_constants (e : ℕ) : ∃ x c c₂ C : ℕ, 2 ≤ c ∧ c ^ e ≤ x ∧ 2 ≤ c₂ ∧ c₂ ^ 2 ≤ 2 ^ C ∧ x ≤ C ∧ HasThreeStepBoxReduction x c c₂ C := by
  obtain ⟨l, hl, TwistedCentralizerDenominatorBound⟩ := ForwardStep.exists_sparse_pair_box_transfer
  obtain ⟨x, j, hxj, hx⟩ := ForwardStep.exists_scale_and_exponent e l
  obtain ⟨C₁, hTransfer⟩ := @transfer Val.empty2 (x + 1) (2 * (x + 2)) (by omega)
  obtain ⟨C₂, HI⟩ := @two_stage_transfer_of_next_level Val.empty2 x C₁
  obtain ⟨C, hSquareLeC, hSumLeC, hCLe⟩ : ∃ C, (l * (j + 1) * 2 ^ j * 64) ^ 2 ≤ C ∧ 8 * (x + 2) + j + (C₂ + 1) ≤ C ∧
      400000 * (C₂ + 1 + 2) + (C₂ + 1) * (2 * (1000 * (x + 3) ^ 2) + 6) + 5 * (l * 8 ^ j * 64) ≤ C :=
    ⟨_, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hOneLeSqPow : 1 ≤ l ^ 2 * (j + 1) ^ 5 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hOneLeProd : 1 ≤ l * (j + 1) * 2 ^ j := Nat.one_le_iff_ne_zero.2 (by positivity)
  refine ⟨x, 64 * l ^ 2 * (j + 1) ^ 5, l * (j + 1) * 2 ^ j * 64, C,
    (by norm_num : 2 ≤ 64 * 1).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 64 hOneLeSqPow), hx,
    (by norm_num : 2 ≤ 1 * 64).trans (Nat.mul_le_mul_right 64 hOneLeProd),
    hSquareLeC.trans Nat.lt_two_pow_self.le, by omega, ?_⟩
  intro V Frame2 T h i₀ i₁ v₀ K n Environment i W W' N k τ w p hi₀ hi₁ hNLeK hIndexAux hCApply hNormEq hLarge hW hWSpec2 hTAux hv₀ hCoeff HP
  obtain ⟨hFAux, hΔ, hTNegEight, hNNonneg, hNScale, hK0, C₀, C₀', β, φ, hLogQ, hHasPt, h1, h2, h3, hD⟩ := Environment
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (by rintro rfl; simp at hTAux; omega)
  have hWLeTwoPowT : W ≤ 2 ^ T := le_trans (calc W = 1 * (W * 1) := by ring
    _ ≤ C * (W * N) := by gcongr; omega) hWSpec2
  have hHalfTAddCLeT : T / 2 + C ≤ T := (Nat.pow_le_pow_iff_right (by norm_num)).1 (hW.trans hWLeTwoPowT)
  have hCLeW : C ≤ W := Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hW)
  have hw1 : 1 ≤ w := by omega
  have hlg : 1 ≤ size2 w := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hws : w ≤ K * w * size2 w := calc w = 1 * w * 1 := by ring
    _ ≤ K * w * size2 w := by gcongr; omega
  have hQ : ∀ i', i₀ ≤ i' → i' < i₁ → ∀ x' ≤ x + 1, HasFourVertexRepresentation Frame2.D i' (fourVertexBudget K (x + 1) C₀ C₀' β w) x' w (K * w * size2 w) :=
    fun i' a b x' hx' => hLogQ.2 V Frame2.D i' w x' (hHasPt i' a b) hD hNormEq hLarge hx'
  have hI := HI V Frame2.D i _ w _
    (ForwardStep.local_factor_size_mono (local_factor_bound (hQ i hi₀ (by omega) x (by omega)) hws) (by gcongr; omega))
    fun x' hx' => hTransfer V Frame2.D (i + 1) _ x' w _ hx' (local_factor_bound_of_le (hQ (i + 1) (by omega) (by omega) x' hx') hx' hws)
  have hSuccCMulSuccTauLeW : (C₂ + 1) * (τ + 1) ≤ w := (Nat.mul_le_mul_right _ (by omega)).trans hCApply
  have hEightMulSuccTauLeW : 8 * (τ + 1) ≤ w := (Nat.mul_le_mul_right _ (by omega)).trans hCApply
  have hTauAddSuccCLeW : τ + C₂ + 1 ≤ w := by
    have := Nat.le_mul_of_pos_left τ (show 0 < C by omega)
    rw [Nat.mul_succ] at hCApply; omega
  have hCLePowMulWN : C ≤ 2 ^ T * W * N := hCLeW.trans (calc W = 1 * W * 1 := by ring
    _ ≤ 2 ^ T * W * N := by gcongr; exact Nat.one_le_two_pow)
  have hForwardStepAux := ForwardStep.admissible_scale_of_constant_bounds (K := K) (β := β) (by omega) hw1 hCLePowMulWN
    (h1.trans (le_of_le_of_eq (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C₀ hv₀)) (by ring))) h2 h3
  have hForwardStepBound := ForwardStep.forward_step_size_bounds (U := C * K * (W * N * w) * size2 w) hCLe hw1 hws
    (ForwardStep.square_le_bound (by omega) hW (by omega) hTAux) (by ring)
  intro Q J codeBit Kv _ _ _ _ hDenPos hWitness hScaledK hLogBound
  have H := ForwardStep.pair_consistency_forward_step (E := C₂ + 1) (σ := 2 ^ T * W * N / (8 * (x + 2))) hI
    (hFAux.sub2 hi₀ (by omega) hi₁) Q J codeBit hDenPos hWitness hNLeK hScaledK hIndexAux (by omega) (by omega) hSuccCMulSuccTauLeW
    (le_of_eq_of_le (by ring) ((Nat.mul_le_mul_right _ (show C₂ + 1 ≤ C by omega)).trans hWSpec2))
    (ForwardStep.admissible_scale_of_u_le hForwardStepAux (le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ (show C₂ + 1 ≤ C by omega))))
    (Nat.mul_div_le _ _) (hΔ.trans (le_of_le_of_eq (Nat.mul_le_mul_right _ hv₀) (by ring))) le_rfl
    fun J' _ hJ' => TwistedCentralizerDenominatorBound (i := i + 3) (τ := τ + C₂) (p := p) Q J' hDenPos
      (hJ'.trans (Nat.mul_le_mul_right N hxj)) hNLeK ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hW) hWLeTwoPowT
      (by omega) hTAux hTauAddSuccCLeW (by omega) (by omega) hCoeff HP
  refine ForwardStep.pair_box_of_value_card_le (by simpa using hLogBound) (ForwardStep.box_mono_of_depth_eq H (add_rotate_last_two 3 p.f670928 0) ?_ ?_
    (show 0 + (p.α + 0) ≤ 0 + p.α by omega) ?_)
  · exact (add_rotate_last_two _ _ _).trans_le (Nat.add_le_add_right hForwardStepBound.1 _)
  · exact (add_rotate_last_two _ _ _).trans_le (Nat.add_le_add_right hForwardStepBound.2 _)
  · exact le_of_eq (show W * (N * (x * w)) + (p.S + 0) = x * (W * N * w) + p.S by ring)

end
end AuxiliaryTheory.SignedSumProduct
