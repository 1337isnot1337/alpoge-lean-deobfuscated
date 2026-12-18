/- Reading edition
Under a bound on the exponential value of Y in terms of Y.reindexRows J, insert a
lifted point for a factor of spreadPenalty R G squared. Iterating n + 1 times gives
the comparison for nonempty K, 0 < h ≤ s, ‖H.d l‖ ≤ R and s + πR ≤ G with R ≥ 0.
-/

module

public import P.Auxiliary.C.CollapsedTensorSpreadPenalty
public import P.Auxiliary.B.BlockReplicationExponents

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.BlockCalculus.Condition
variable {H : LabelSpace} {K : Type} [Fintype K] {F : Flat} {h s G R c : ℝ}

omit [Fintype K] in
theorem add_left_comm_restricts (A B C : Condition H K) : (A ⊞ B ⊞ C).RatRestricts (B ⊞ A ⊞ C) :=
  .of_maps (Sum.elim (.inr ∘ .inl) (Sum.map id .inr)) (Sum.elim (.inr ∘ .inl) (Sum.map id .inr))
    (by rintro (_ | _ | _) (_ | _ | _) <;> rfl) (by rintro (_ | _ | _) <;> exact le_rfl)

theorem Le.iterate {A B C : Condition H K} (h₁ : Le F h s G c (A ⊞ C) (B ⊞ C)) (hc : 0 ≤ c) (hG : 0 < G) (n : ℕ) :
    Le F h s G (c ^ n) (replicate2 (Fin n) A ⊞ C) (replicate2 (Fin n) B ⊞ C) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (RatRestricts.add_right2 (A := replicate2 (Fin 0) A) (B := replicate2 (Fin 0) B) (.of_maps (fun a => a.1.elim0)
      (fun b => b.1.elim0) (fun a => a.1.elim0)
      fun a => a.1.elim0) C).le hG
  | succ n ih =>
    have hn := pow_nonneg hc n
    have hn' := mul_nonneg hn hc
    have step : Le F h s G (c ^ n * c) (A ⊞ replicate2 (Fin n) A ⊞ C) (B ⊞ replicate2 (Fin n) B ⊞ C) :=
      (((ih.add_left2 A hn hG).trans_restricts (add_left_comm_restricts _ _ _) hn hG).trans (h₁.add_left2 _ hc hG) hn).trans_restricts
        (add_left_comm_restricts _ _ _) hn' hG
    rw [pow_succ]
    refine ((replicate_restricts_of_injective A _ (finSuccEquiv n).injective).add_right2 C).trans_le2 ?_ hG
    refine ((replicate_option_restricts_add A).add_right2 C).trans_le2 ((add_assoc_restricts _ _ _).trans_le2 ?_ hG) hG
    refine Le.trans_restricts ?_ ((replicate_restricts_of_injective B _ (finSuccEquiv n).symm.injective).add_right2 C) hn' hG
    exact (step.trans_restricts (add_assoc_symm_restricts _ _ _) hn' hG).trans_restricts ((add_restricts_replicate_option B).add_right2 C) hn' hG

variable [Nonempty K] {Y : Condition H K} {ι : Type} [Fintype ι] {J : ι → Y.O} {g : ℝ}

theorem le_pointInsertion (k₀ : K) (hY : (leftBlankBlock H K).RatRestricts Y) (hg : Y.ex F h h h ≤ (Y.reindexRows J).ex F h h h + Real.exp (g / h))
    (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    Le F h s G (spreadPenalty R G ^ 2) (leftBlankBlock H K ⊞ (Y.reindexRows J).liftIndex K) ((Y.reindexRows J ⊞ (point2 H k₀ g).liftIndex K) ⊞ (Y.reindexRows J).liftIndex K) := by
  have hc : 0 ≤ spreadPenalty R G ^ 2 := sq_nonneg _
  have h0 : (Y.toTensor3 h h).T ≠ 0 := fun e =>
    (Real.exp_pos _).not_ge (((exp_le_ex_leftBlankBlock F hh hh.le).trans (hY.ex_le F hh)).trans_eq (ite_eq_left e))
  have hExLe : Y.ex F h h h ≤ (Y.reindexRows J ⊞ point2 H k₀ g).ex F h h h :=
    hg.trans (ex_point2_eq F k₀ g hh ▸ add_ex_le_ex_add F (Y.reindexRows J) (point2 H k₀ g) hh le_rfl)
  have h1 : Le F h s G (spreadPenalty R G ^ 2) (Y.liftIndex K) ((point2 H k₀ g).liftIndex K ⊞ (Y.reindexRows J).liftIndex K) :=
    ((le_liftIndex_of_ex_le F h0 hExLe hG hh hR hd).trans_restricts (liftIndex_add_restricts _ _) hc hG).trans_restricts (add_comm_restricts _ _) hc hG
  have h2 := (sum_lift_sub_le_lift_sum_sub Y J hG).trans (h1.add_right2 (Y.reindexRows J) hc hG) zero_le_one
  rw [one_mul] at h2
  exact (hY.add_right2 _).trans_le2 ((h2.trans_restricts (add_comm_restricts _ _) hc hG).trans_restricts (add_assoc_symm_restricts _ _ _) hc hG) hG

theorem iterated_pointInsertion_bound (hY : (leftBlankBlock H K).RatRestricts Y) (hg : Y.ex F h h h ≤ (Y.reindexRows J).ex F h h h + Real.exp (g / h))
    (hh : 0 < h) (hs : h ≤ s) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) (hG : s + Real.pi * R ≤ G) (n : ℕ) :
    Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card K) / G) ≤ (spreadPenalty R G ^ 2) ^ (n + 1) *
      (Real.exp (h * Real.log (n + 1) / G) *
        ((Y.reindexRows J).ex F h s G + Real.exp (g / G) * Real.exp ((s - h) * Real.log (Fintype.card K) / G)) +
        2 * ((Y.reindexRows J).ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G))) := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have hGPos : 0 < G := by nlinarith [Real.pi_pos]
  have hV := (H.spread_sidePos_le hh.le hs hR hd).trans hG
  have key := (le_pointInsertion (s := s) k₀ hY hg hGPos hh hR hd).iterate (sq_nonneg _) hGPos (n + 1) ((Y.reindexRows J).liftIndex K)
  have hcard : (Fintype.card (Fin (n + 1)) : ℝ) = n + 1 := by simp
  have low : Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card K) / G) ≤
      (replicate2 (Fin (n + 1)) (leftBlankBlock H K)).ex F h s G := by
    rw [ex_replicate_eq F _ hGPos hh.le, hcard]
    exact mul_le_mul_of_nonneg_left (exp_le_ex_leftBlankBlock F hGPos (hh.le.trans hs)) (Real.exp_pos _).le
  have hD := ex_lift_le (K := K) F (Y.reindexRows J) hGPos hs
  have hp := ex_lift_le (K := K) F (point2 H k₀ g) hGPos hs
  rw [ex_point2_eq F k₀ g hGPos] at hp
  have hX := (ex_add_le F (Y.reindexRows J) ((point2 H k₀ g).liftIndex K) hGPos hV).trans (add_le_add le_rfl hp)
  have hC := mul_le_mul_of_nonneg_left hX (Real.exp_pos (h * Real.log (n + 1) / G)).le
  rw [← hcard, ← ex_replicate_eq F _ hGPos hh.le, hcard] at hC
  refine low.trans ((((restricts_add_left _ _).ex_le F hGPos).trans ((restricts_add_left _ _).ex_le F hGPos)).trans (key.trans ?_))
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sq_nonneg _) _)
  refine (ex_add_le F _ _ hGPos hV).trans ((add_le_add (ex_add_le F _ _ hGPos hV) le_rfl).trans ?_)
  linarith

end AuxiliaryTheory.PlanarValuation.BlockCalculus.Condition
