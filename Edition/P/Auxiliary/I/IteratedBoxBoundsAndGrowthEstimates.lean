/- Reading edition
Derives deduction box bounds over repeated intervals of a flat frame and proves growth
estimates controlling iteration costs and logarithmic dimensions.
-/

module

public import P.Auxiliary.R.RecursiveStepParameterArithmetic

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace StageRecursion

variable {V : Val} {Frame2 : Frame} {T h i₀ i₁ K : ℕ}

lemma basic_companion {b μ e A E D k₀ W₀ v₁ : ℕ} (H : recursiveStep V Frame2 T h i₀ i₁ K b μ e A E D k₀ W₀ v₁)
    (hF : Frame2.Flat i₀ i₁ h) (K1 : 1 ≤ K) (hMuPos2 : 0 < μ) (hELe13 : e ≤ E) (A2 : 2 ≤ A)
    (hD : 4000 * (b + 1) ≤ D) (j : ℕ) : ∀ i W k, i₀ ≤ i →
    i + j * E ≤ i₁ → k < μ ^ j → k ≤ T → W₀ ≤ W → v₁ ≤ stageWidth W k → A ^ j * D * stageWidth W k ≤ 2 ^ T →
    DeductionBoxBound Frame2 T h i ⟨j * E, K * (A ^ j * D * stageWidth W k), K * (A ^ j * D * stageWidth W k) * (k₀ + 1) ^ 2, 0,
      A ^ j * D * stageWidth W k⟩ W (2 ^ (2 * k)) (b * k) := by
  induction j <;> intro i W k hi hj hk hT hW hV hY <;> rcases le_or_gt k k₀ with hKCase | hKCase
  any_goals
    guard_hyp hKCase : k ≤ k₀
    refine DeductionBoxBound.mono (DeductionBoxBound.basis2 (W := W) (N := 2 ^ (2 * k)) (b := b * k) (k := 2 * k) le_rfl)
      ⟨Nat.zero_le _, Nat.zero_le _, ?_, le_rfl, Nat.zero_le _⟩ (flat_subinterval hF hi hj)
      le_rfl le_rfl le_rfl
    dsimp only
    calc _ ≤ W * (1000 * 2 ^ (2 * k) * ((b + 1) * (k + 1)) * (2 * (k₀ + 1)) ^ 2) := by
          gcongr <;> [nlinarith; omega]
      _ = 1 * (1 * (4000 * (b + 1)) * stageWidth W k) * (k₀ + 1) ^ 2 := by unfold stageWidth; ring
      _ ≤ _ := by gcongr <;> first | assumption | exact Nat.one_le_pow _ _ (by omega)
  · simp at hk; omega
  rename_i j ih
  rw [add_one_mul] at hj
  obtain ⟨Y, hY'⟩ : ∃ Y, Y = A ^ (j + 1) * D * stageWidth W k := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = D * stageWidth W k := ⟨_, rfl⟩
  have hTwoZLeY : 2 * z ≤ Y := by
    rw [hz, hY', pow_succ, mul_assoc]
    exact Nat.mul_le_mul_right _ (le_mul_of_one_le_of_le (Nat.one_le_pow _ _ (by omega)) A2)
  obtain ⟨W', hW', hv', hA', hs⟩ := H i W k hi hKCase hT hW hV (by omega)
  obtain ⟨y, hy⟩ : ∃ y, y = A ^ j * D * stageWidth W' (k / μ) := ⟨_, rfl⟩
  have hTwoYLeUpper : 2 * y ≤ Y := by
    rw [hy, hY', pow_succ]; linarith [Nat.mul_le_mul_left (A ^ j * D) hA']
  have B := ih (i + e) W' (k / μ) (by omega) (by omega)
    ((Nat.div_lt_iff_lt_mul hMuPos2).2 (by rwa [← pow_succ])) ((Nat.div_le_self _ _).trans hT)
    (hW.trans hW') (hV.trans hv') (by omega)
  rw [← hy] at B
  have hyz : y + z ≤ Y := by omega
  rw [← hY']
  refine DeductionBoxBound.mono (hs _ (by show i + (j * E + E) ≤ i₁; omega) B) ⟨?_, ?_, ?_, le_rfl, ?_⟩
    (flat_subinterval hF hi (by rw [add_one_mul]; omega)) le_rfl le_rfl le_rfl <;>
    simp only [add_span, add_cm, add_s, add_aux_size, scaledBoxBudget, add_one_mul, ← hz] <;>
    linarith [Nat.mul_le_mul_left K hyz,
      Nat.mul_le_mul_right ((k₀ + 1) ^ 2) (Nat.mul_le_mul_left K hyz),
      Nat.le_mul_of_pos_right (K * z) (by positivity : 0 < (k₀ + 1) ^ 2)]

lemma exists_power_scale_parameters {e x c : ℕ} (a d : ℕ) (a0 : 0 < a) (d0 : 0 < d) (scaled_C_zero_add_beta_le_C_zero_aux : 2 ≤ x) (h : c ^ e ≤ x) :
    ∃ r μ, 0 < r ∧ 2 ≤ μ ∧ d * μ ≤ x ^ r ∧ (a * c ^ r) ^ e ≤ μ ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = a ^ e * d := ⟨_, rfl⟩
  have hDLeM : d ≤ m := hm ▸ Nat.le_mul_of_pos_left d (pow_pos a0 e)
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = x ^ (2 * m) / d := ⟨_, rfl⟩
  have hTwoMLeMu : 2 * m ≤ μ := by
    rw [hμ, Nat.le_div_iff_mul_le d0]
    have h2 : 2 * m ≤ 2 ^ m := by
      have := Nat.lt_pow_self (n := m - 1) (by norm_num : 1 < 2)
      have e2 : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
      omega
    calc 2 * m * d ≤ 2 * m * (2 * m) := by gcongr; omega
      _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul h2 h2
      _ = 2 ^ (2 * m) := by ring
      _ ≤ x ^ (2 * m) := Nat.pow_le_pow_left scaled_C_zero_add_beta_le_C_zero_aux _
  refine ⟨2 * m, μ, by omega, by omega, hμ ▸ Nat.mul_div_le _ _, ?_⟩
  calc (a * c ^ (2 * m)) ^ e = a ^ e * (c ^ e) ^ (2 * m) := by
        rw [mul_pow, pow_right_comm]
    _ ≤ a ^ e * x ^ (2 * m) := by gcongr
    _ ≤ a ^ e * (d * (μ + 1)) := by gcongr; rw [hμ]; exact (Nat.lt_mul_div_succ _ d0).le
    _ ≤ a ^ e * (d * (2 * μ)) := by gcongr; omega
    _ = 2 * m * μ := by rw [hm]; ring
    _ ≤ μ ^ 2 := by rw [sq]; gcongr

lemma pow_log_succ_le_sq {e A μ k z : ℕ} (e1 : 1 ≤ e) (hA : A ^ e ≤ μ ^ 2) (hk : k ^ 2 ≤ z ^ e) (hOneLeZ2 : 1 ≤ z)
    (hz : A ≤ z) : A ^ (Nat.log μ k + 1) ≤ z ^ 2 := by
  have hL : A ^ Nat.log μ k ≤ z := by
    rcases Nat.eq_zero_or_pos k with rfl | hK6
    · simpa using hOneLeZ2
    rw [← Nat.pow_le_pow_iff_left (by omega : e ≠ 0)]
    calc (A ^ Nat.log μ k) ^ e = (A ^ e) ^ Nat.log μ k := pow_right_comm _ _ _
      _ ≤ (μ ^ 2) ^ Nat.log μ k := Nat.pow_le_pow_left hA _
      _ = (μ ^ Nat.log μ k) ^ 2 := pow_right_comm _ _ _
      _ ≤ k ^ 2 := Nat.pow_le_pow_left (Nat.pow_log_le_self μ (by omega)) _
      _ ≤ z ^ e := hk
  rw [pow_succ, sq]; exact Nat.mul_le_mul hL hz

lemma le_two_pow_mul {l : ℕ} (l1 : 1 ≤ l) (a : ℕ) : a ≤ 2 ^ (a * l) :=
  (Nat.lt_pow_self (by norm_num : 1 < 2)).le.trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right a l1))

lemma polynomial_product_le_two_pow {x a n T l : ℕ} (routing_index_count_le_two_pow_T : 3 ≤ l) (hT : T ≤ 2 ^ l) (hn : n ≤ T) :
    x ^ (l + 1) * (n * (a * (7 * T) ^ 5)) ≤ 2 ^ ((2 * x + a + 11) * l) := by
  have hx : x ^ (l + 1) ≤ (2 ^ x) ^ (2 * l) :=
    (Nat.pow_le_pow_left (Nat.lt_pow_self (by norm_num : 1 < 2)).le _).trans
      (Nat.pow_le_pow_right (by positivity) (by omega))
  have h7 : 7 ≤ 2 ^ l :=
    (by norm_num : 7 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by norm_num) routing_index_count_le_two_pow_T)
  calc x ^ (l + 1) * (n * (a * (7 * T) ^ 5))
      ≤ (2 ^ x) ^ (2 * l) * (2 ^ l * (2 ^ (a * l) * (2 ^ l * 2 ^ l) ^ 5)) := by
        gcongr
        · omega
        · exact le_two_pow_mul (by omega) a
    _ = 2 ^ ((2 * x + a + 11) * l) := by ring

lemma dim_le_cube_mul_cube {y g l : ℕ} (l1 : 1 ≤ l) (h : y ≤ 2 ^ (g * l)) : size2 y ≤ (g + 1) ^ 3 * l ^ 3 := by
  have h1 : Nat.log 2 y ≤ g * l := (Nat.log_mono_right h).trans (Nat.log_pow (by norm_num) _).le
  unfold size2
  calc (Nat.log 2 y + 1) ^ 3 ≤ ((g + 1) * l) ^ 3 :=
        Nat.pow_le_pow_left (by rw [add_one_mul]; omega) 3
    _ = (g + 1) ^ 3 * l ^ 3 := mul_pow _ _ _

end StageRecursion
end
end AuxiliaryTheory.SignedSumProduct
