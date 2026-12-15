/- Reading edition
Defines lifting a block to an extra index type, shows lifting distributes over direct
sums, and compares a merged block with lifts of a block and its reindexed subfamily.
-/

module

public import P.Auxiliary.B.BlockSumExponentComparisonsPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.BlockCalculus.Condition
variable {H : LabelSpace} {K K' : Type} [Fintype K] [Fintype K']

open Classical in
@[reducible] def liftIndex (K : Type) [Fintype K] (P : Condition H K') : Condition H K where
  O := P.O
  Z := (P.Z × K') × K
  T a b k x := if b.2 = k then P.T a b.1.1 b.1.2 x else 0
  w := P.w

@[reducible] def sub2 (Y : Condition H K) {ι : Type} [Fintype ι] (J : ι → Y.O) : Condition H K where
  O := ι
  Z := Y.Z
  T i := Y.T (J i)
  w i := Y.w (J i)

theorem liftIndex_add_restricts (P P' : Condition H K') : ((P ⊞ P').liftIndex K).RatRestricts (P.liftIndex K ⊞ P'.liftIndex K) := by
  refine .of_maps id (fun b => b.1.1.map (fun c => ((c, b.1.2), b.2)) fun c => ((c, b.1.2), b.2)) ?_ fun _ => le_rfl
  rintro (a | a) ⟨⟨b | b, k'⟩, k''⟩ <;> funext k x <;> simp

variable (Y : Condition H K) {ι : Type} [Fintype ι] (J : ι → Y.O)

@[reducible] def degree_blockSum_ge : Condition H K where
  O := Y.O ⊕ ι
  Z := Y.Z ⊕ (Y.Z × K) × K
  T | .inl a, .inl b => Y.T a b
    | .inl a, .inr b => (Y.liftIndex K).T a b
    | .inr _, .inl _ => 0
    | .inr i, .inr b => ((Y.sub2 J).liftIndex K).T i b
  w := Sum.elim Y.w (Y.sub2 J).w

theorem merged_restricts : (degree_blockSum_ge Y J).RatRestricts (Y.liftIndex K ⊞ Y.sub2 J) := by
  classical
  refine ⟨Sum.elim (fun a => Sum.elim (fun a' => if a' = a then 1 else 0) 0)
      fun i => Sum.elim (fun a' => if a' = J i then 1 else 0) fun i' => if i' = i then -1 else 0,
    Sum.elim (fun b => Sum.elim (fun c => if c.1.1 = b then if c.1.2 = c.2 then 1 else 0 else 0)
      fun b' => if b' = b then 1 else 0) fun c => Sum.elim (fun c' => if c' = c then 1 else 0) 0, ?_, ?_⟩
  · intro a b k x
    simp only [Fintype.sum_sum_type]
    rcases a with a | a <;> rcases b with b | b
    · simp [Fintype.sum_prod_type]
    · simp [-mul_ite]
    · simp [Fintype.sum_prod_type]
    · simp [-mul_ite]
  · rintro (a | i) (a' | i') h
    · exact (congrArg Y.w (ite_ne_right_iff.1 h).1).ge
    · exact absurd rfl h
    · exact (congrArg Y.w (ite_ne_right_iff.1 h).1).ge
    · exact (congrArg (Y.sub2 J).w (ite_ne_right_iff.1 h).1).ge

variable {F : Flat} {h s G : ℝ}

theorem le_merged (hG : 0 < G) : Le F h s G 1 (Y ⊞ (Y.sub2 J).liftIndex K) (degree_blockSum_ge Y J) := by
  intro Z
  let α : (degree_blockSum_ge Y J ⊞ Z).O → ℕ := Sum.elim (Sum.elim 1 0) 1
  let β : (degree_blockSum_ge Y J ⊞ Z).Z → ℕ := Sum.elim (Sum.elim 0 1) 0
  rw [one_mul]
  refine le_trans (RatRestricts.ex_le F ?_ hG) (ex_cutOut_le F (degree_blockSum_ge Y J ⊞ Z) α β 1 ?_ hG)
  · refine .of_maps id id ?_ fun _ => le_rfl
    rintro ((a | a) | a) ((b | b) | b) <;> funext k x <;> simp [α, β]
  · rintro ((a | a) | a) ((b | b) | b) k x hx <;> first | exact absurd rfl hx | simp [α, β]

theorem sum_lift_sub_le_lift_sum_sub (hG : 0 < G) : Le F h s G 1 (Y ⊞ (Y.sub2 J).liftIndex K) (Y.liftIndex K ⊞ Y.sub2 J) :=
  (le_merged Y J hG).trans_restricts (merged_restricts Y J) zero_le_one hG

end AuxiliaryTheory.PlanarValuation.BlockCalculus.Condition
