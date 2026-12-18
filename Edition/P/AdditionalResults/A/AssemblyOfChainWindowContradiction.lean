/- Reading edition
Proves monotonicity of column and stability predicates, a tower versus slot-degree
comparison, a window selection lemma for controlled degree sequences, and assembles the
main reduction from the intermediate statements.
-/

import P.AdditionalResults.C.ChainDegreeAndTowerIndexLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConsequences.C
open MvPolynomial Module Matrix SupplementaryConditions.TraceForms
open ArithmeticBackground (Qbar ArithmeticCompatibleForms CoordDual)
open BoundContext (algebraicTupleLogHeight)
noncomputable section
attribute [local irreducible] SupplementaryConsequences.slotDegree

theorem IsCoordinateColumn.mono {f : ProjectiveSelfMap 2} {J β β' : ℕ} {H H' : ℝ} (h : IsCoordinateColumn f J β H) (a : β ≤ β') (b : H ≤ H') : IsCoordinateColumn f J β' H' :=
  let ⟨E, V, ⟨e1, e2⟩, v⟩ := h
  ⟨E, V, ⟨fun i => ⟨(e1 i).1, (e1 i).2.1, (e1 i).2.2.trans a⟩, e2⟩, fun i =>
    ⟨⟨(v i).1.1, (v i).1.2.trans a⟩, (v i).2.1.trans b, (v i).2.2⟩⟩
theorem IsNonrecurrentPrime.mono {f : ProjectiveSelfMap 2} {E : AlgebraicForms 2} {L L' : ℕ} (h : IsNonrecurrentPrime f E L) (a : L' ≤ L) : IsNonrecurrentPrime f E L' :=
  ⟨h.1, h.2.1, fun s t x y => h.2.2 s t x (y.trans a)⟩
theorem tower_le_slotDegree {k x y : ℕ} (h : k + x + 4 ≤ y) : T k x ≤ slotDegree y 1 := (T_le_tower_one k x).trans (slotDegree_mono2 h 1)

theorem no_chain_window_of_inputs (one : PullbackDegreeLowerBound) (hFiniteSum2 : StableDivisorBound) (a7 : InvariantPencilExistence) (hArithmeticInput2 : InvariantCurveColumnsExist) (hNoStable : NoStableFactorDichotomy) (hTangentLift4 : InvariantPairWitness) (hFinalInput5 : ChainDegenerateFromPullbackDependence) : NoLongGateInput := by
  intro f n J c j hn hj w
  have d2 := c.scaleChain.1
  obtain ⟨L, hL⟩ : ∃ L, L = T (220 * f.d) f.d := ⟨_, rfl⟩
  rw [← hL] at w
  have hDegLe69 : f.d ≤ L := hL ▸ self_le_T _ _
  have bL : 65536 ≤ L := hL ▸ large_T _ _
  have hTBound : ∀ k ≤ 150, T k L ≤ n := fun k a => (le_T_of_le_T (T_comp_le hL.le)).trans hn
  have hTLeM : ∀ k ≤ 150, T k L ≤ c.m j := fun k a => (tower_le_slotDegree ((show k + L + 4 ≤ L + 65536 by omega).trans
    (exponent_le_slotDegree 25 _))).trans w.2.2.1
  have L1 : L + f.d ≤ T 1 L := boostedConfig 1 0 ((Le.pairSub (self_le_T 0 L)).add (Le.pairSub (le_tower3 0 hDegLe69)))
  have hUNonneg : 0 ≤ c.U := zero_le_one.trans c.scaleChain.2.1
  have hTLeJ : 15 * T 34 L ≤ J := c.index_le_of_tower_bound (boostedConfig 1 34 (Le.mul Le.discriminant_estimates_le_bound (Le.pairSub le_rfl)) le_rfl) (le_tower3 _ hDegLe69) (hTBound _ (by omega))
  have hTLarge : 65536 ≤ T 34 L := large_T _ _
  have src : ∀ β k : ℕ, β ≤ T 34 L → k ≤ T 34 L → ¬ IsCoordinateColumn f J β (k * c.U) := fun β k a b h => hTangentLift4 f n J c _ j (le_tower3 _ hDegLe69)
    ((T_comp_le le_rfl).trans (hTBound _ (by omega))) (by omega) (h.mono a (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) hUNonneg))
    ((T_comp_le le_rfl).trans (hTLeM _ (by omega)))
  by_cases size2 : ∃ E, E ∣ f.base_scale_input ∧ IsNonrecurrentPrime f E L
  · obtain ⟨E, e1, e2⟩ := size2
    by_cases unmatched_card_bound_of_mixing : ∀ i ≤ 4, (T 20 f.d : ℕ) * (pulledZeroSet (c.ι (j + i)) E).encard ≤ c.m (j + i)
    · obtain ⟨e, he, P, p1, p2, hSpec⟩ := a7 f _ c.toPullbackChain j E d2 (by omega) (e2.mono (by omega)) e1
        ((T_mono le_rfl hDegLe69).trans (hTLeM 30 (by omega))) unmatched_card_bound_of_mixing
      have hDegLe : f.d + 1 + e ≤ T 12 L := by
        have := le_T_of_le_T he le_rfl hDegLe69
        exact boostedConfig 2 10 (((Le.pairSub (le_tower3 _ hDegLe69)).add Le.discriminant_estimates_le_bound).add (Le.pairSub this))
      have := (hFinalInput5 f n J c 1 e P one_pos ((T_comp_le hDegLe).trans (hTBound _ (by omega))) p1 p2 (by rwa [f.pow_one2]) j (by omega)).le (c.pr j) p1 p2
      have := hTLeM 12 (by omega)
      omega
    push Not at unmatched_card_bound_of_mixing
    obtain ⟨i, hiLe, hi⟩ := unmatched_card_bound_of_mixing
    obtain ⟨B, b1, hBound⟩ := hFiniteSum2 f _ c.toPullbackChain _ L j (j + i) E d2 (le_trans (LiftConsistency _ (boostedConfig 1 20
      ((Le.pairSub (self_le_T _ _)).add (Le.pairSub le_rfl)) le_rfl)) hL.ge) w (by omega) (by omega) e2 e1 hi
    have := (self_le_T _ _).trans b1
    exact src _ _ (le_tower3 _) (le_T_of_le_T (tower_add_le_of_le (j := 10) b1)) (hArithmeticInput2 f _ B E J c.scaleChain (e2.mono b1) hBound)
  rcases hNoStable f _ L J c.scaleChain (by omega) (fun E a b => size2 ⟨E, a, b⟩) with h | ⟨G, g1, ⟨G', g2⟩, hComp10⟩
  · exact src _ _ (LiftConsistency 34 L1) (LiftConsistency 34 L1) h
  obtain ⟨config, a, a0, hSpec3⟩ := composeLeft f _ c.toPullbackChain j J (by omega)
  have hOne := one _ _ _ _ _ _ a (c.pr j) a0 hSpec3 ((c.one j (by omega) 1 _ G {y | eval y G = 0} one_pos g1 ((boostedConfig 3 3
    ((Le.pairSub (T_mono le_rfl hDegLe69)).mul ((Le.pairSub (le_tower3 _ hDegLe69)).pow Le.discriminant_estimates_le_bound)) le_rfl).trans (hTBound 6 (by omega))) (fun _ => id)
    (fun y h x => (SupplementaryConditions.eval_smul_of_isHomogeneous2 g1.1.2 x y).trans (mul_eq_zero_of_right _ h)) (by rw [f.pow_one2]; exact hComp10)).anti fun t h => by
      obtain ⟨s, h⟩ := exists_iterate_root_of_pow_root f h
      replace h : eval (f.map_mem2^[s] (point2 (c.ι j) t.rep)) G = 0 := by rw [g2, map_mul, h, zero_mul]
      induction s with
      | zero => exact h
      | succ s ih => exact ih ((hComp10 _).2 (by rwa [Function.iterate_succ_apply'] at h)))
  have hLe := c.le (j + J) (by omega)
  have hDLe : 2 * c.D ≤ f.d ^ J := (Nat.mul_le_mul (by have := hTBound 34 (by omega); omega)
    (Nat.le_self_pow (show ex f.d ≠ 0 by rw [ex]; omega) _)).trans c.hundred_le_lam
  exact ((Nat.mul_le_mul_right _ hDLe).trans (config.ge.trans (Nat.mul_le_mul_left _ hLe))).not_gt
    ((Nat.mul_lt_mul_of_pos_right hOne c.D_pos).trans_eq (mul_right_comm _ _ _))

theorem jump2 {m : ℕ → ℕ} {δ D M R : ℕ} (h2 : 2 ≤ δ) (h : ∀ j ≤ R, m j ≤ D) (r j : ℕ) (a : D < δ ^ r * m j) (b : j + r * M ≤ R) :
    ∃ j', j ≤ j' ∧ j' + M ≤ R ∧ m j ≤ m j' ∧ ∀ i ≤ M, m (j' + i) ≤ δ * m j' := by
  induction r generalizing j with
  | zero => rw [pow_zero, one_mul] at a; exact absurd (h j (by omega)) (by omega)
  | succ r ih =>
    rw [Nat.succ_mul] at b
    by_cases e : ∀ i ≤ M, m (j + i) ≤ δ * m j
    · exact ⟨j, le_rfl, by omega, le_rfl, e⟩
    push Not at e
    obtain ⟨i, e1, e2⟩ := e
    obtain ⟨j', c, c1, c2, c'⟩ := ih (j + i) (a.trans_le (by rw [pow_succ, mul_assoc]; exact Nat.mul_le_mul_left _ e2.le)) (by omega)
    exact ⟨j', by omega, c1, ((Nat.le_mul_of_pos_left _ (by omega)).trans e2.le).trans c2, c'⟩

theorem main_reduction_proof : MainReductionImplication := fun hJump no_obstruction_beyond_threshold hCounting δ h2 => by
  obtain ⟨L, hL⟩ : ∃ L, L = T (220 * δ) δ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = slotDegree (T 25 L) 1 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = T 120 b := ⟨_, rfl⟩
  have hDegLe69 : δ ≤ T 0 L := le_tower3 0 (hL ▸ self_le_T _ _)
  have b1 : T (300 * δ) δ ≤ b := hb ▸ tower_le_slotDegree (boostedConfig 3 0 (((Le.mul Le.discriminant_estimates_le_bound (Le.pairSub hDegLe69)).add (Le.pairSub hDegLe69)).add Le.discriminant_estimates_le_bound))
  have hLLeB : L ≤ b := hL ▸ (T_mono (by omega) le_rfl).trans b1
  have hDeltaLeB : δ ≤ b := (self_le_T _ _).trans b1
  have hBLeN : b ≤ n := hn ▸ self_le_T _ _
  refine ⟨n * n, ?_, ⟨fun d => ?_⟩⟩
  · have l : Le (120 + (0 + 1)) b n := hn ▸ (Le.pairSub le_rfl).T 120
    refine ((l.mul l) ((large_T _ _).mono b1)).trans ?_
    rw [hb, slotDegree_comp]
    exact slotDegree_mono2 (boostedConfig 1 (220 * δ + 26) (Le.add Le.discriminant_estimates_le_bound (Le.pairSub (LiftConsistency _ hL.le)))) 1
  obtain ⟨F, rfl, ⟨c⟩⟩ := hJump δ n h2 (((T_mono (by omega) le_rfl).trans b1).trans hBLeN) d
  generalize d.J = J at c
  have w : F.d ^ (L + T 60 b + L) ≤ n := le_trans (boostedConfig 4 60 ((Le.pairSub (le_tower3 _ hDeltaLeB)).pow
    (((Le.pairSub (le_tower3 _ hLLeB)).add (Le.pairSub le_rfl)).add (Le.pairSub (le_tower3 _ hLLeB))))) hn.ge
  have w' := c.level2 w
  obtain ⟨i, hiLe2, hSpec2⟩ := hCounting F n J c b L hDeltaLeB hn.ge (by omega)
  have a : L + T 60 b + L + Nat.log F.d c.D * L ≤ J := (Nat.pow_le_pow_iff_right h2).1 (le_trans (by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul w ((Nat.pow_le_pow_left (Nat.pow_log_le_self _ c.D_pos.ne') L).trans
      (Nat.pow_le_pow_right c.D_pos hL.le))) c.hundred_le_lam)
  obtain ⟨j, hjLe, hSum, hCubic, hEstimate⟩ := jump2 (R := J) (M := L) h2 (fun j e => c.le j (by omega)) (Nat.log F.d c.D + 1) (L + i)
    ((Nat.lt_pow_succ_log_self h2 _).trans_le (Nat.le_mul_of_pos_right _ (c.pr _).scaled_adjoint_product_nonneg)) (by rw [Nat.succ_mul]; omega)
  exact no_obstruction_beyond_threshold F n J c j (b1.trans hBLeN) (by omega) (hL ▸ ⟨by omega, by omega, by omega, hEstimate⟩)

end
end SupplementaryConsequences.C
