/- Reading edition
Proves ExistsBoundedCongestionRouting on BinaryVector k (k ≤ a²) via 2*4^a shifts
with 9/16 Walsh averaging contraction and m-step routing decaying as (45/64)^m.
-/

module
public import Q.AdditionalResults.B.BoundedCongestionWiringSpecification
public import Q.AdditionalResults.B.BinaryFourierExpansionAndCharacterBounds

@[expose] public section

namespace Wiring2
variable [Val]
open Finset TensorRestrictions
section
variable {k : ℕ}
lemma exists_contracting_translations (a : ℕ) (h : k ≤ a * a) : ∃ g : Fin (2 * 4 ^ a) → BinaryVector k, ∀ f : BinaryVector k → ℝ,
    ∑ v, ((∑ p, f (v + g p)) / (2 * 4 ^ a) - (∑ u, f u) / 2 ^ k) ^ 2 ≤ 9 / 16 * ∑ v, f v ^ 2 := by
  obtain ⟨g, hg⟩ := exists_walsh_sum_le_half a h
  let q : Fin (2 * 4 ^ a) ≃ Fin (4 ^ a) ⊕ Fin (4 ^ a) := Fintype.equivOfCardEq (by simp [two_mul])
  refine ⟨fun p => (q p).elim g 0, fun f => ?_⟩
  have hFourPowPos : (0:ℝ) < 4 ^ a := by positivity
  have par : ∀ c : BinaryVector k → ℝ, ∑ u, (∑ ξ, c ξ * walshMatrix ℝ k ξ u) ^ 2 = 2 ^ k * ∑ ξ, c ξ ^ 2 := fun c => by
    simpa [walshMatrix_comm _ (0 : BinaryVector k), walshMatrix_zero_left, ← sq] using conv c 0
  obtain ⟨c, c0, hc⟩ := exists_walsh_expansion f
  rw [← c0, mul_div_cancel_right₀ _ (by positivity), sum_congr rfl (g := fun v => (∑ ξ, c ξ *
    ((∑ p, walshMatrix ℝ k ξ (g p) + 4 ^ a) / (2 * 4 ^ a) - indicator2 (ξ = 0)) * walshMatrix ℝ k ξ v) ^ 2) fun v _ => ?_, par]
  · simp only [hc, par]
    rw [mul_left_comm, mul_sum _ _ (9 / 16 : ℝ)]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun ξ _ => ?_) (by positivity)
    rw [mul_pow, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    by_cases e : ξ = 0
    · simp [e, walshMatrix_zero_left, ← two_mul]; norm_num
    have := hg ξ e
    have l := card_nsmul_le_sum univ (fun p => walshMatrix ℝ k ξ (g p)) (-1) fun p _ => by nlinarith [walshMatrix_mul_self (K := ℝ) ξ (g p)]
    simp at l
    simp only [e, boolIndicator_false, sub_zero]
    rw [div_pow, div_le_iff₀ (by positivity)]; nlinarith
  · congr 1
    rw [q.sum_comp fun p => f (v + p.elim g 0)]
    simp only [mul_sub, sub_mul, sum_sub_distrib, mul_comm (c _) (indicator2 _), mul_assoc (indicator2 _), sum_indicator_eq_mul_right, walshMatrix_zero_left,
      mul_one, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, hc, walshMatrix_add_right, walshMatrix_comm _ (0 : BinaryVector k)]
    rw [sum_comm, sum_comm (s := (univ : Finset (Fin _))), ← sum_add_distrib, sum_div]
    congr 1
    refine sum_congr rfl fun ξ _ => ?_
    simp only [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
end
open FiniteConstructions Classical
open Fintype (card)

lemma routing_of_averaging_contraction {H : Type} [Fintype H] [AddCommGroup H] {D : ℕ} (hD : 0 < D) (g : Fin D → H) (hg : ∀ f : H → ℝ,
    ∑ v, ((∑ p, f (v - g p)) / D - (∑ u, f u) / card H) ^ 2 ≤ 9 / 16 * ∑ v, f v ^ 2) (m : ℕ) :
    ∃ C : ℝ, ∀ (J : Type) [Fintype J] (loc : J → H) (S : J → Prop), ∃ (pos : ℕ → J → H) (mv : ℕ → J → Option (Fin D)),
      pos 0 = loc ∧ (∀ i j, pos (i + 1) j = pos i j + (mv i j).elim 0 g) ∧ (∀ j, ¬ S j → pos m j = loc j) ∧
      D * ∑ u, ∑ p, (∑ i : Fin m, (#{j | pos i j = u ∧ mv i j = some p} : ℝ)) ^ 2 ≤
        40 * ∑ u, (#{j | S j ∧ loc j = u} : ℝ) ^ 2 + C ∧
      ∀ v, card H * (#{j | S j ∧ pos m j = v} : ℝ) ^ 2 ≤
        (40 + card H * (45 / 64) ^ m) * ∑ u, (#{j | S j ∧ loc j = u} : ℝ) ^ 2 + C := by
  have H0 : (0:ℝ) < card H := by exact_mod_cast Fintype.card_pos
  have hDPos : (0:ℝ) < D := by exact_mod_cast hD
  induction m with
  | zero =>
    refine ⟨0, fun J _ loc S => ⟨fun _ => loc, fun _ _ => none, rfl, by simp, by simp, by simp; positivity,
      fun v => ?_⟩⟩
    rw [add_zero]
    exact mul_le_mul (by simp) (single_le_sum (f := fun u => (#{j | S j ∧ loc j = u} : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ v)) (sq_nonneg _) (by positivity)
  | succ m ih =>
    obtain ⟨C, ih⟩ := ih
    refine ⟨5 / 4 * C + 10 * card H * (D + 1) ^ 2, fun J _ loc S => ?_⟩
    obtain ⟨γ, hγ⟩ : ∃ γ : H → ℕ, ∀ u, #{j | S j ∧ loc j = u} = γ u := ⟨_, fun _ => rfl⟩
    let shiftIndex : J → Option (Fin D) := fun j =>
      if S j then some ⟨subsetRank (fun i => S i ∧ loc i = loc j) j % D, Nat.mod_lt _ hD⟩ else none
    let shiftedLoc := fun j => loc j + (shiftIndex j).elim 0 g
    obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = (∑ u, (γ u : ℝ)) / card H := ⟨_, rfl⟩
    have hMuNonneg : 0 ≤ μ := by rw [hμ]; positivity
    obtain ⟨pos, mv, a1, a2, a3, hCongestionLe, hFinalLoadLe⟩ := ih J shiftedLoc fun j =>
      S j ∧ ⌈μ⌉₊ + D ≤ subsetRank (fun i => S i ∧ shiftedLoc i = shiftedLoc j) j
    have hShiftIndexCountLe : ∀ u p, (#{j | loc j = u ∧ shiftIndex j = some p} : ℝ) ≤ γ u / D + 1 := fun u p => by
      have k : ∀ j, loc j = u ∧ shiftIndex j = some p → (S j ∧ loc j = u) ∧ subsetRank (fun i => S i ∧ loc i = u) j % D = p := by
        rintro j ⟨rfl, h⟩; simpa [shiftIndex, Fin.ext_iff] using h
      have := card_le_card_of_injOn (s := {j | loc j = u ∧ shiftIndex j = some p}) (t := range (γ u / D + 1))
        (fun j => subsetRank (fun i => S i ∧ loc i = u) j / D) (fun j hj => by
          have := subsetRank_lt_card (S := fun i => S i ∧ loc i = u) (k j (by simpa using hj)).1
          simpa [Nat.lt_succ_iff] using Nat.div_le_div_right (this.le.trans_eq (by convert hγ u)))
        fun i hi j hj e => by
          have a := k i (by simpa using hi); have b := k j (by simpa using hj)
          exact eq_of_subsetRank_eq (S := fun i => S i ∧ loc i = u) a.1 b.1 (Nat.ext_div_mod e (a.2.trans b.2.symm))
      refine (Nat.cast_le.2 this).trans ?_
      simpa using Nat.cast_div_le
    have hShiftedCountLe : ∀ v, (#{j | S j ∧ shiftedLoc j = v} : ℝ) ≤ (∑ p, (γ (v - g p) : ℝ)) / D + D := fun v => by
      refine le_trans ?_ ((sum_le_sum fun p (_ : p ∈ univ) => hShiftIndexCountLe (v - g p) p).trans_eq (by
        simp [sum_add_distrib, sum_div]))
      rw [← Nat.cast_sum, Nat.cast_le]
      refine le_trans (card_le_card fun j hj => ?_) card_biUnion_le
      obtain ⟨h, rfl⟩ : S j ∧ shiftedLoc j = v := by simpa using hj
      simp [shiftedLoc, shiftIndex, h]
    have hExcessCountSqSumLe : ∑ v, (#{j | (S j ∧ ⌈μ⌉₊ + D ≤ subsetRank (fun i => S i ∧ shiftedLoc i = shiftedLoc j) j) ∧ shiftedLoc j = v} : ℝ) ^ 2 ≤
        9 / 16 * ∑ v, (γ v : ℝ) ^ 2 := by
      refine (sum_le_sum fun v _ => ?_).trans (hg _)
      have := card_le_card_of_injOn (s := {j | (S j ∧ ⌈μ⌉₊ + D ≤ subsetRank (fun i => S i ∧ shiftedLoc i = shiftedLoc j) j) ∧
        shiftedLoc j = v}) (t := Ico (⌈μ⌉₊ + D) #{j | S j ∧ shiftedLoc j = v}) (subsetRank fun i => S i ∧ shiftedLoc i = v) (fun j hj => by
          obtain ⟨⟨a, b⟩, rfl⟩ := (mem_filter.1 hj).2
          exact mem_Ico.2 ⟨b, (subsetRank_lt_card (S := fun i => S i ∧ shiftedLoc i = shiftedLoc j) ⟨a, rfl⟩).trans_eq (by congr)⟩)
        fun i hi j hj => eq_of_subsetRank_eq ⟨(mem_filter.1 hi).2.1.1, (mem_filter.1 hi).2.2⟩
          ⟨(mem_filter.1 hj).2.1.1, (mem_filter.1 hj).2.2⟩
      rw [Nat.card_Ico] at this
      generalize #{j | (S j ∧ ⌈μ⌉₊ + D ≤ subsetRank (fun i => S i ∧ shiftedLoc i = shiftedLoc j) j) ∧ shiftedLoc j = v} = t at this
      rcases t.eq_zero_or_pos with rfl | h
      · simpa using sq_nonneg _
      have : ((t + (⌈μ⌉₊ + D) : ℕ) : ℝ) ≤ _ := (Nat.cast_le.2 (by omega)).trans (hShiftedCountLe v)
      have := Nat.le_ceil μ
      rw [← hμ]; push_cast at *
      exact pow_le_pow_left₀ t.cast_nonneg (by linarith) 2
    have hCardMulMuSqLe : card H * μ ^ 2 ≤ ∑ v, (γ v : ℝ) ^ 2 := by
      rw [hμ, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq H0.le).trans_eq (by rw [card_univ]; ring)
    have hSqLeWeightedSum : ∀ x y z w : ℝ, 0 ≤ x → x ≤ y + z + w → x ^ 2 ≤ 10 * y ^ 2 + 10 * z ^ 2 + 5 / 4 * w ^ 2 :=
      fun x y z w h h' => (pow_le_pow_left₀ h h' 2).trans (by
        nlinarith [sq_nonneg (y - z), sq_nonneg (4 * (y + z) - w)])
    have hSumSqNonneg : 0 ≤ ∑ v, (γ v : ℝ) ^ 2 := by positivity
    simp only [hγ]
    refine ⟨fun i => i.casesOn loc pos, fun i => i.casesOn shiftIndex mv, rfl, ?_, fun j hj =>
      (a3 j fun h => hj h.1).trans (by simp [shiftedLoc, shiftIndex, hj]), ?_, fun v => ?_⟩
    · rintro (_ | i) j
      exacts [congrFun a1 j, a2 i j]
    · simp only [Fin.sum_univ_succ]
      refine (mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => sum_le_sum fun p _ => hSqLeWeightedSum _ (γ u / D) 1
        (∑ i : Fin m, (#{j | pos i j = u ∧ mv i j = some p} : ℝ)) (add_nonneg (Nat.cast_nonneg _)
        (sum_nonneg fun _ _ => Nat.cast_nonneg _)) (add_le_add (hShiftIndexCountLe u p) le_rfl)) hDPos.le).trans ?_
      simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
        ← sum_div]
      rw [mul_add, mul_add, show (D:ℝ) * (10 * (D * ((∑ v, (γ v : ℝ) ^ 2) / D ^ 2))) = 10 * ∑ v, (γ v : ℝ) ^ 2 by
        field_simp]
      have := hCongestionLe.trans (add_le_add_left (mul_le_mul_of_nonneg_left ((le_of_eq (by congr!)).trans hExcessCountSqSumLe) (by norm_num)) _)
      nlinarith [mul_pos H0 hDPos]
    · have := card_le_card_of_injOn (s := {j | S j ∧ shiftedLoc j = v ∧ subsetRank (fun i => S i ∧ shiftedLoc i = v) j < ⌈μ⌉₊ + D})
        (t := range (⌈μ⌉₊ + D)) (subsetRank fun i => S i ∧ shiftedLoc i = v) (fun j hj => mem_range.2 (mem_filter.1 hj).2.2.2)
        fun i hi j hj => eq_of_subsetRank_eq ⟨(mem_filter.1 hi).2.1, (mem_filter.1 hi).2.2.1⟩
          ⟨(mem_filter.1 hj).2.1, (mem_filter.1 hj).2.2.1⟩
      have k : #{j | S j ∧ pos m j = v} ≤ ⌈μ⌉₊ + D + #{j | (S j ∧ ⌈μ⌉₊ + D ≤ subsetRank (fun i => S i ∧ shiftedLoc i = shiftedLoc j) j)
          ∧ pos m j = v} := by
        refine le_trans ((card_le_card fun j hj => ?_).trans (card_union_le ..))
          (Nat.add_le_add_right (this.trans_eq (card_range _)) _)
        have := a3 j
        simp only [mem_filter, mem_univ, true_and, mem_union] at hj ⊢
        by_cases e : ⌈μ⌉₊ + D ≤ subsetRank (fun i => S i ∧ shiftedLoc i = shiftedLoc j) j
        · exact .inr ⟨⟨hj.1, e⟩, hj.2⟩
        · obtain rfl : shiftedLoc j = v := (this fun h => e h.2).symm.trans hj.2
          exact .inl ⟨hj.1, rfl, not_le.1 e⟩
      have hScaledSqBound := mul_le_mul_of_nonneg_left (hSqLeWeightedSum _ μ (D + 1) _ (Nat.cast_nonneg _) (((Nat.cast_le (α := ℝ)).2 k).trans (by
        rw [Nat.cast_add, Nat.cast_add]; exact add_le_add_left (by linarith [Nat.ceil_lt_add_one hMuNonneg]) _))) H0.le
      have hPointwiseBound := (hFinalLoadLe v).trans (add_le_add_left (mul_le_mul_of_nonneg_left ((le_of_eq (by congr!)).trans hExcessCountSqSumLe)
        (by positivity)) _)
      replace hPointwiseBound := (le_of_eq (by congr!) : card H * (#{j | (S j ∧ ⌈μ⌉₊ + D ≤
        subsetRank (fun i => S i ∧ shiftedLoc i = shiftedLoc j) j) ∧ pos m j = v} : ℝ) ^ 2 ≤ _).trans hPointwiseBound
      refine hScaledSqBound.trans ?_
      rw [pow_succ _ m]
      nlinarith

theorem wiring_construction : ExistsBoundedCongestionRouting := by
  intro a k h
  obtain ⟨g, hg⟩ := exists_contracting_translations a h
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by positivity : (0:ℝ) < 1 / 2 ^ k) (by norm_num : (45 / 64 : ℝ) < 1)
  obtain ⟨C, hC⟩ := routing_of_averaging_contraction (by positivity) g (fun f => by
    have e : ∀ v w : BinaryVector k, v - w = v + w := fun v w => funext fun i => CharTwo.sub_eq_add ..
    simp only [e]; convert hg f <;> simp) m
  refine ⟨g, m, ⌈C⌉₊, fun J _ loc => ?_⟩
  obtain ⟨pos, mv, a1, a2, -, hCongestionLe, hFinalLoadLe⟩ := hC J loc fun _ => True
  have := Nat.le_ceil C
  rw [lt_div_iff₀' (by positivity)] at hm
  have hSumSqNonneg : 0 ≤ ∑ u, (#{j | loc j = u} : ℝ) ^ 2 := by positivity
  refine ⟨pos, mv, a1, a2, (Nat.cast_le (α := ℝ)).1 ?_, fun v => (Nat.cast_le (α := ℝ)).1 ?_⟩
  · have b : (2 * 4 ^ a : ℕ) * ∑ u, ∑ p, (∑ i : Fin m, (#{j | pos i j = u ∧ mv i j = some p} : ℝ)) ^ 2 ≤
      40 * ∑ u, (#{j | loc j = u} : ℝ) ^ 2 + C := by convert hCongestionLe; simp
    have : 0 ≤ 4 ^ a * ∑ u, ∑ p, (∑ i : Fin m, (#{j | pos i j = u ∧ mv i j = some p} : ℝ)) ^ 2 := by positivity
    push_cast at b ⊢; linarith
  · have b : 2 ^ k * (#{j | pos m j = v} : ℝ) ^ 2 ≤
      (40 + 2 ^ k * (45 / 64) ^ m) * ∑ u, (#{j | loc j = u} : ℝ) ^ 2 + C := by convert hFinalLoadLe v <;> simp
    push_cast; nlinarith
end Wiring2
