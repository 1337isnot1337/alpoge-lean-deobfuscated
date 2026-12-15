/- Reading edition
Bounds the depth and growth factors in an iterative reduction and shows that a single
exceptional bound covers all stages up to a².
-/

import P.Vojta.L.LogJacobianPlaceSumBoundStatements

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open NumberField Module Height ArithmeticCore.V.Vojta
open Fintype (card)

namespace IteratedExceptionalBound

theorem size_mono6 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem le_size3 (L : ℕ) : L ≤ size L :=
  Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le

theorem endpoint_cut_weight_pos (a k : ℕ) : 0 < endpointCutWeight a k := by unfold endpointCutWeight; positivity

theorem endpoint_cut_weight_mono_right (a : ℕ) {k k' : ℕ} (h : k ≤ k') : endpointCutWeight a k ≤ endpointCutWeight a k' :=
  Nat.pow_le_pow_right (by omega) h

theorem exceptional_mono {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : Exceptional2 e t) : Exceptional2 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  refine ⟨H, hH, ?_, hz⟩
  unfold Bounded2 at hb ⊢
  exact ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem sq_le_initial_growth_bound (a β : ℕ) : a ^ 2 ≤ baseBudget a β := by
  unfold baseBudget
  calc a ^ 2 ≤ (a + 11) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + 11) ^ 163 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ (a + 11) ^ 163 * (β + 1) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ 2 ^ ((a + 11) ^ 163 * (β + 1)) := Nat.lt_two_pow_self.le

theorem initial_growth_bound_pos (a β : ℕ) : 0 < baseBudget a β := by
  unfold baseBudget
  positivity

theorem initial_le_fourth_power_bound (hM : RankDescentGrowthBounds) (a β : ℕ) : baseBudget a β ≤ towerBudget a β := by
  unfold towerBudget
  exact (hM.1 0 0 _ _ le_rfl le_rfl).2.2.1.trans (Nat.le_self_pow (by norm_num) _)

theorem depth_pos (hM : RankDescentGrowthBounds) (a β : ℕ) : 0 < depth a β := by
  unfold depth
  exact Nat.mul_pos (endpoint_cut_weight_pos _ _) (hM.1 _ _ _ _ le_rfl le_rfl).2.2.2.2.1

theorem third_weight_le_depth (hM : RankDescentGrowthBounds) (a β : ℕ) : endpointCutWeight (towerBudget a β) 3 ≤ depth a β := by
  unfold depth
  exact (endpoint_cut_weight_mono_right _ (by norm_num)).trans
    (Nat.le_mul_of_pos_right _ (hM.1 _ _ _ _ le_rfl le_rfl).2.2.2.2.1)

theorem depth_pow_mul_le_exceptional_bound (hM : RankDescentGrowthBounds) {a β n : ℕ} (hn : n ≤ a ^ 2) :
    depth a β ^ (2 * n + 2) * towerBudget a β ≤ heightThreshold6 a β := by
  unfold heightThreshold6
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (depth_pos hM a β) (by omega))

theorem sq_le_exceptional_bound (hM : RankDescentGrowthBounds) (a β : ℕ) : a ^ 2 ≤ heightThreshold6 a β :=
  ((sq_le_initial_growth_bound a β).trans (initial_le_fourth_power_bound hM a β)).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (depth_pos hM a β)))

end IteratedExceptionalBound

open IteratedExceptionalBound in
theorem assemble_iterated_exceptional_bound : IteratedExceptionalBound := by
  unfold IteratedExceptionalBound
  intro hMin _ hFiber hM hAdjoin hReduction
  unfold LargeHeightDichotomy
  intro F σ _ _ _ _ a β r R x V hP hHeightBound
  generalize hJDef2 : ∑ i, logHeight₁ (x (.inl i)) = J at hHeightBound ⊢
  have hdim : card σ + finrank ℚ F ≤ a := by
    unfold isAdmissibleTangentData at hP
    exact hP.1
  have hτ : card (σ × Fin (finrank ℚ F)) ≤ a ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hSqLeBudget : a ^ 2 ≤ towerBudget a β := (sq_le_initial_growth_bound a β).trans (initial_le_fourth_power_bound hM a β)
  have hpos : 0 < towerBudget a β := (initial_growth_bound_pos a β).trans_le (initial_le_fourth_power_bound hM a β)
  have hE := depth_pow_mul_le_exceptional_bound (β := β) hM hτ
  obtain ⟨baseSet, hs0, hBaseProduct⟩ := hFiber.2
  have h0 := hBaseProduct (towerBudget a β) (towerBudget a β)
    (depth a β ^ (2 * card (σ × Fin (finrank ℚ F)) + 2) * towerBudget a β) J le_rfl hpos
    (le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (size_mono6 hE)) hHeightBound)
  obtain ⟨𝒢', ε, c, X', L', -, -, hL', -, hc, hT, hCoverSpec⟩ :=
    hAdjoin baseSet (towerBudget a β) 2 (towerBudget a β) (depth a β) J (σ × Fin (finrank ℚ F)) (minpolyCoeffCoord x)
      (by rw [hs0, zero_add]; exact hτ.trans hSqLeBudget) (third_weight_le_depth hM a β) h0
  have hTInRange : ∀ k, 𝒢'.T k ∈ Set.range c := by
    intro k
    apply hT
    rintro ⟨i, -⟩
    have := i.isLt
    omega
  have hh : ∀ k, logHeight₁ (minpolyCoeffCoord x k) ≤ 2 * J := by
    rintro ⟨i, m⟩
    have hMinApplied := hMin F (x (.inl i)) m
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    simp only [StatementData.ht, finrank_self, Nat.cast_one, div_one] at hMinApplied
    rw [mul_add, mul_div_cancel₀ _ hd.ne', mul_one] at hMinApplied
    have hi : logHeight₁ (x (.inl i)) ≤ J :=
      hJDef2 ▸ Finset.single_le_sum (fun j _ => zero_le_logHeight₁ (x (.inl j))) (Finset.mem_univ i)
    have ha : (finrank ℚ F : ℝ) ≤ J := by
      refine le_trans ?_ hHeightBound
      exact_mod_cast (show finrank ℚ F ≤ 2 ^ size (heightThreshold6 a β) by
        calc finrank ℚ F ≤ a ^ 2 := (by omega : finrank ℚ F ≤ a).trans (Nat.le_self_pow (by norm_num) a)
          _ ≤ heightThreshold6 a β := sq_le_exceptional_bound hM a β
          _ ≤ size (heightThreshold6 a β) := le_size3 _
          _ ≤ 2 ^ size (heightThreshold6 a β) := Nat.lt_two_pow_self.le)
    change logHeight₁ ((minpoly ℚ (x (.inl i))).coeff m) ≤ 2 * J
    linarith
  rcases hReduction F σ a β X' L' r J R x V 𝒢' c hP hCoverSpec hTInRange (fun k => ⟨(hc k).1, (hc k).2, hh k⟩) with hx | hx
  · left
    refine exceptional_mono (Nat.pow_le_pow_right (by norm_num) (size_mono6 ?_)) hx
    calc depth a β * L' ≤ depth a β * (depth a β ^ (2 * card (σ × Fin (finrank ℚ F)) + 1) * towerBudget a β) :=
          Nat.mul_le_mul_left _ hL'
      _ = depth a β ^ (2 * card (σ × Fin (finrank ℚ F)) + 2) * towerBudget a β := by ring
      _ ≤ heightThreshold6 a β := hE
  · exact Or.inr hx

end ArithmeticCore.V.AtlasAssembly
