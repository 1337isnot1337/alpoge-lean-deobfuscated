/- Reading edition
Defines index lifting and sub-selection of weighted blocks, builds a merged block, and
combines restriction maps with a comparison lemma to relate the lifted sum against the
merged configuration.
-/

module

public import P.Auxiliary.B.BlockSumExponentComparisons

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
  refine .of_maps id (fun ((b, k), k') => b.map (fun z => ((z, k), k')) fun z => ((z, k), k'))
    (fun a b => ?_) fun _ => le_rfl
  rcases a with a | a <;> rcases b with ⟨⟨b | b, _⟩, _⟩ <;> funext k x <;> simp [Condition.add]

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
  refine ⟨Sum.elim (fun a a' => if a' = .inl a then 1 else 0)
      fun i a' => (if a' = .inl (J i) then 1 else 0) - if a' = .inr i then 1 else 0,
    Sum.elim (fun b => Sum.elim (fun c => if c.1.1 = b ∧ c.1.2 = c.2 then 1 else 0)
      fun b' => if b' = b then 1 else 0) fun c => Sum.elim (fun c' => if c' = c then 1 else 0) 0,
    fun a b k x => ?_, fun a a' h => ?_⟩
  · simp only [Fintype.sum_sum_type, mul_assoc, ← mul_sum]
    rcases a with a | i <;> rcases b with b | c <;> simp [degree_blockSum_ge, Condition.add] <;>
      first
      | rw [sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)]; simp
      | rw [sum_eq_single ((b, k), k) (fun ⟨⟨_, _⟩, _⟩ _ _ => by grind) (by simp)]; simp
  · rcases a with a | i <;> rcases a' with a' | a' <;> simp_all [degree_blockSum_ge, Condition.add]

variable {F : Flat} {h s G : ℝ}

theorem le_merged (hG : 0 < G) : Le F h s G 1 (Y ⊞ (Y.sub2 J).liftIndex K) (degree_blockSum_ge Y J) := fun Z => by
  rw [one_mul]
  refine (ex_cutOut_le F (degree_blockSum_ge Y J ⊞ Z) (Sum.elim (Sum.elim 1 0) 1) (Sum.elim (Sum.elim 0 1) 0) 1
      (fun a b k x hx => ?_) hG).trans'
    (RatRestricts.ex_le F (.of_maps id id (fun a b => ?_) fun _ => le_rfl) hG) <;>
    rcases a with (a | a) | a <;> rcases b with (b | b) | b <;> (try funext k x) <;>
    simp_all [degree_blockSum_ge, Condition.add]

theorem sum_lift_sub_le_lift_sum_sub (hG : 0 < G) : Le F h s G 1 (Y ⊞ (Y.sub2 J).liftIndex K) (Y.liftIndex K ⊞ Y.sub2 J) :=
  (le_merged Y J hG).trans_restricts (merged_restricts Y J) zero_le_one hG

end AuxiliaryTheory.PlanarValuation.BlockCalculus.Condition
