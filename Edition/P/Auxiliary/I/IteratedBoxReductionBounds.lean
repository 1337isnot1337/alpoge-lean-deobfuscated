/- Reading edition
Iterates a three-step box reduction r times under a frame setup to transfer flagged box
bounds across levels, chooses a suitable width factor, and assembles a logarithmic-depth
flagged box bound.
-/

module

public import P.Auxiliary.B.BoxBudgetConversionsAndCompositionPart2
import P.Auxiliary.F.FlaggedBoxBoundMonotonicity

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

variable {V : Val} {Frame2 : Frame} {x c c₂ C C' T h i₀ i₁ v₀ K n : ℕ}

lemma ultrafilterProd (H : HasThreeStepBoxReduction x c c₂ C) (E : FrameSetup V Frame2 x C T h i₀ i₁ v₀ K n) (c1 : 1 ≤ c) (hcLe2 : c ≤ x)
    (hBranch5 : 1 ≤ c₂) {k w Λ R : ℕ} {p : BoxBudget} (hn : n ∣ w) (hn' : 48 * n ≤ w) (r : ℕ) :
    ∀ i U N τ, i₀ ≤ i → i + (3 * r + p.f670928) ≤ i₁ →
    c₂ ^ r * N ≤ 2 ^ k → 2 * k ≤ τ → C * (τ + r * C + 1) ≤ w → 2 ^ (T / 2 + C) ≤ U →
    C * (c ^ r * (c₂ ^ r * U * N)) ≤ 2 ^ T → T ≤ N → v₀ ≤ c₂ ^ r * U * N * w →
    c₂ ^ r * U * N * (x ^ r * w) ≤ R →
    size2 (x ^ r * w) ≤ Λ → FlaggedBoxBound Frame2 T h (i + 3 * r) p (c ^ r * U) (c₂ ^ r * N) (τ + r * C) w →
    FlaggedBoxBound Frame2 T h i (⟨3 * r, r * (C * K * R * Λ), r * (C * K * R * Λ), 0, r * (x * R)⟩ + p)
      (c₂ ^ r * U) N τ (x ^ r * w) := by
  have n0 : 0 < n := E.2.2.2.1
  have x1 : 1 ≤ x := c1.trans hcLe2
  induction r with
  | zero =>
    intro i U N τ hi hi' _ _ _ _ _ _ _ _ _ B
    have hFlaggedBoxBound : FlaggedBoxBound Frame2 T h i p U N τ w := by simpa using B
    refine FlaggedBoxBound.mono hFlaggedBoxBound ?_ (flat_subinterval E.1 hi (by simp only [add_span]; omega)) (by simp) le_rfl le_rfl
      (by simp)
    simp only [BoxBudget.Le, add_span, add_cm, add_s, add_alpha, add_aux_size]; omega
  | succ r ih =>
    intro i U N τ hi hi' hN hk hw hU hV hT hWitness hR hΛ B
    have hWLeXPowMulW := Nat.le_mul_of_pos_left w (Nat.one_le_pow r x x1)
    have hXPowMulWMono := Nat.mul_le_mul_right w (Nat.pow_le_pow_right x1 (Nat.le_succ r))
    have hlg := (dim_mono hXPowMulWMono).trans hΛ
    have hCTwoPowPos : 0 < c₂ ^ (r + 1) := Nat.one_le_pow _ _ hBranch5
    have hScaledProductLeR : x * (c₂ ^ (r + 1) * U * N * (x ^ r * w)) ≤ R := Eq.trans_le (by ring) hR
    have hProductLeR := (Nat.le_mul_of_pos_left _ x1).trans hScaledProductLeR
    have I := ih (i + 3) (c * U) (c₂ * N) (τ + C) (by omega) (by omega) (Eq.trans_le (by ring) hN)
      (by omega) (Eq.trans_le (by ring) hw) (hU.trans (Nat.le_mul_of_pos_left U c1))
      (Eq.trans_le (by ring) hV) (hT.trans (Nat.le_mul_of_pos_left N hBranch5))
      (hWitness.trans ((Nat.le_mul_of_pos_left _ c1).trans_eq (by ring)))
      (Eq.trans_le (by ring) ((Nat.mul_le_mul_right _ hcLe2).trans hScaledProductLeR)) hlg
      (by convert B using 1 <;> ring)
    have J := H V Frame2 T h i₀ i₁ v₀ K n E i (c₂ ^ (r + 1) * U) _ N k τ (x ^ r * w) _ hi (by omega)
      ((Nat.le_mul_of_pos_left N hCTwoPowPos).trans hN) hk
      ((Nat.mul_le_mul_left C (Nat.add_le_add_right (Nat.le_add_right _ _) 1)).trans (hw.trans hWLeXPowMulW))
      (hn.mul_left _) (hn'.trans hWLeXPowMulW) (hU.trans (Nat.le_mul_of_pos_left U hCTwoPowPos))
      ((Nat.mul_le_mul_left C (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ c1))).trans hV)
      (hT.trans (Nat.le_mul_of_pos_right N (by omega))) (hWitness.trans (Nat.mul_le_mul_left _ hWLeXPowMulW))
      (le_of_eq (by ring)) I
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (C * K) hProductLeR) hlg
    have := Nat.mul_le_mul_left x hProductLeR
    refine FlaggedBoxBound.mono J ?_ (flat_subinterval E.1 hi (by simp only [add_span]; omega)) le_rfl le_rfl le_rfl
      (le_of_eq (by ring))
    simp only [BoxBudget.Le, add_span, add_cm, add_s, add_alpha, add_aux_size, threeStepCost, add_one_mul]; omega

def widthFactor (C : ℕ) : ℕ := 5 * C + 60

lemma exists_admissible_width {k r : ℕ} (n0 : 0 < n) (hn : n ≤ k) (hr : r * C + 1 ≤ k) :
    ∃ w, n ∣ w ∧ 48 * n ≤ w ∧ C * (4 * k + r * C + 1) ≤ w ∧ k ≤ w ∧
      4 * k + r * C + w + 2 * (2 * k) + 3 ≤ widthFactor C * k := by
  refine ⟨n * ((5 * C + 48) * k / n + 1), dvd_mul_right _ _, ?_⟩
  have h1 := Nat.lt_mul_div_succ ((5 * C + 48) * k) n0
  have h2 := Nat.mul_div_le ((5 * C + 48) * k) n
  have h3 : C * (4 * k + r * C + 1) ≤ C * (5 * k) := Nat.mul_le_mul_left _ (by omega)
  unfold widthFactor
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [(C * k).zero_le]

lemma iterate_from_plain_boxes (H : HasThreeStepBoxReduction x c c₂ C) (E : FrameSetup V Frame2 x C T h i₀ i₁ v₀ K n) (c1 : 1 ≤ c) (hcLe2 : c ≤ x)
    (xC : x ≤ C)
    (hBranch5 : 1 ≤ c₂) {i U N k r w Λ R : ℕ} {p : BoxBudget} (hn : n ∣ w) (hn' : 48 * n ≤ w)
    (hw : C * (4 * k + r * C + 1) ≤ w) (hw' : 4 * k + r * C + w + 2 * (2 * k) + 3 ≤ widthFactor C * k)
    (hi : i₀ ≤ i) (hi' : i + (3 * r + p.f670928) ≤ i₁) (hN : c₂ ^ r * N ≤ 2 ^ (2 * k))
    (hU : 2 ^ (T / 2 + C) ≤ U) (hTLeN3 : T ≤ N)
    (hWitness : v₀ ≤ c₂ ^ r * U * N * w) (hR : c₂ ^ r * U * N * (x ^ r * w) ≤ R)
    (hR' : c ^ r * U * 2 ^ (2 * k) * (widthFactor C * k) ≤ R) (hT : C * R ≤ 2 ^ T) (hΛ : size2 (x ^ r * w) ≤ Λ)
    (B : DeductionBoxBound Frame2 T h (i + 3 * r) p (c ^ r * U) (2 ^ (2 * k)) (widthFactor C * k)) :
    FlaggedBoxBound Frame2 T h i (p + scaledBoxBudget K (3 * r) ((r * C + 2) * Λ * R)) (c₂ ^ r * U) N (4 * k) (x ^ r * w) := by
  have hWPos : 0 < w := by have := E.2.2.2.1; omega
  have hLambdaPos3 : 0 < Λ := (one_le_dim _).trans hΛ
  have hShiftedBoxBound := FlaggedBoxBound.mono (q := p + ⟨0, R, R + R, 0, 0⟩) (DeductionBoxBound.to_flagged_boxes (k := 2 * k) B le_rfl hw')
    (by simp only [BoxBudget.Le, add_span, add_cm, add_s, add_alpha, add_aux_size]; omega)
    (flat_subinterval E.1 (by omega) (by simp only [add_span]; omega)) le_rfl hN le_rfl le_rfl
  have hV := (Nat.mul_le_mul_right (c₂ ^ r * U * N) (Nat.pow_le_pow_left hcLe2 r)).trans
    ((Nat.le_mul_of_pos_right _ hWPos).trans (Eq.trans_le (by ring) hR))
  have I := ultrafilterProd H E c1 hcLe2 hBranch5 (k := 2 * k) hn hn' r i U N (4 * k) hi (by simp only [add_span]; omega)
    hN (by omega) hw hU ((Nat.mul_le_mul_left C hV).trans hT) hTLeN3 hWitness hR hΛ hShiftedBoxBound
  have := Nat.le_mul_of_pos_left R (Nat.mul_pos E.2.2.2.2.2.1 hLambdaPos3)
  have := Nat.le_mul_of_pos_left R hLambdaPos3
  have := Nat.mul_le_mul_left r (Nat.mul_le_mul_right R (xC.trans (Nat.le_mul_of_pos_right C hLambdaPos3)))
  have : K * ((r * C + 2) * Λ * R) = r * (C * K * R * Λ) + 2 * (K * Λ * R) := by ring
  have : (r * C + 2) * Λ * R = r * (C * Λ * R) + 2 * (Λ * R) := by ring
  refine FlaggedBoxBound.mono I ?_ (flat_subinterval E.1 hi (by simp only [add_span, scaledBoxBudget]; omega)) le_rfl le_rfl le_rfl
    le_rfl
  simp only [BoxBudget.Le, add_span, add_cm, add_s, add_alpha, add_aux_size, scaledBoxBudget]; omega

lemma flagged_boxes_of_uniform_spread_gain (H : HasIteratedBoxBound x C C') (E : FrameSetup V Frame2 x C T h i₀ i₁ v₀ K n) {i W N τ w l Λ R : ℕ}
    (hi : i₀ ≤ i) (hi' : i + 3 * l ≤ i₁) (hl : Nat.log 2 T + 3 ≤ l) (hPos13 : 0 < N)
    (hN : N ≤ 2 ^ (3 * T)) (hτ : τ ≤ 3 * T)
    (x1 : 1 ≤ x) (hn : n ∣ w) (hw : C' * (7 * T) ^ 5 ≤ w) (hW : 2 ^ (T / 2 + C') ≤ W)
    (hWitness : C' * v₀ ≤ W * N * (x ^ l * w)) (hR : W * N * (x ^ l * w) ≤ R) (hT : C' * (2 * R) ≤ 2 ^ T)
    (hΛ : size2 (x ^ l * w) ≤ Λ) :
    FlaggedBoxBound Frame2 T h i (scaledBoxBudget K (3 * l) (2 * C' * l * Λ * R)) W N τ (x ^ l * w) := by
  have hTenPowEightLeT : 10 ^ 8 ≤ T := E.2.2.1
  have hNLeTwoPowClog := Nat.le_pow_clog one_lt_two N
  have hTwoPowClogLeDouble := ScaleBounds5.pow_two_clog_le_double hPos13
  have hClogLe := (Nat.clog_le_iff_le_pow one_lt_two).2 hN
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log 2 (Nat.clog 2 N) + 1 := ⟨_, rfl⟩
  have := Nat.log_mul_base (n := T * 2) one_lt_two (by omega)
  have := Nat.log_mul_base (n := T) one_lt_two (by omega)
  have := Nat.log_mono_right (b := 2) (by omega : Nat.clog 2 N ≤ T * 2 * 2)
  obtain ⟨d, rfl⟩ : ∃ d, l = L + d := ⟨l - L, by omega⟩
  have hX : x ^ (L + d) * w = x ^ L * (x ^ d * w) := by ring
  have hScaledClogPowLe := (Nat.mul_le_mul_right (x ^ (L + d) * w) (Nat.mul_le_mul_left W hTwoPowClogLeDouble)).trans
    (Eq.trans_le (by ring) (Nat.mul_le_mul_left 2 hR))
  have J := H V Frame2 T h i₀ i₁ v₀ K n E i W N _ τ (x ^ d * w) L
    (W * 2 ^ Nat.clog 2 N * (x ^ (L + d) * w)) hi (by omega) hL hNLeTwoPowClog
    ((Nat.mul_le_mul_left C' (Nat.pow_le_pow_left (by omega) 5)).trans
      (hw.trans (Nat.le_mul_of_pos_left w (Nat.one_le_pow d x x1))))
    (hn.mul_left _) (le_of_eq (by rw [hX])) (by rw [hX]; gcongr) (hWitness.trans (by gcongr))
    ((Nat.mul_le_mul_left C' hScaledClogPowLe).trans hT)
  rw [← hX] at J
  have hLambdaPos3 : 0 < Λ := (one_le_dim _).trans hΛ
  have :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (C' * K) (Nat.le_add_right L d)) hScaledClogPowLe) hΛ
  have := (Nat.mul_le_mul (Nat.mul_le_mul_left C' (Nat.le_add_right L d)) hScaledClogPowLe).trans
    (Nat.le_mul_of_pos_right _ hLambdaPos3)
  have : C' * K * (L + d) * (2 * R) * Λ = K * (2 * C' * (L + d) * Λ * R) := by ring
  have : C' * (L + d) * (2 * R) * Λ = 2 * C' * (L + d) * Λ * R := by ring
  refine FlaggedBoxBound.mono J ?_ (flat_subinterval E.1 hi (by simp only [scaledBoxBudget]; omega)) le_rfl le_rfl le_rfl le_rfl
  simp only [BoxBudget.Le, spreadBudget, scaledBoxBudget]; omega

end StageRecursion
end
end AuxiliaryTheory.SignedSumProduct
