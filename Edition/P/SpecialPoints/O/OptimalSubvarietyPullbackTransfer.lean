/- Reading edition
Defines irreducible closed sets, chain dimension and defect-optimal subsets, and shows
optimal subsets pull back along a map compatible with closed and special families.
-/

import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.B.OptimalityTransfer
open Set

theorem finite_and_card_bound_of_rank_lt {α : Type} {hGrowthLe2 : ℕ → α → Prop} {C : ℕ → ℕ} {O T : α → Set α} {P : α → Prop} {r : α → ℕ} {a : ℕ} (le : ∀ x, x ≤ C x)
    (normExponent : ∀ {b b' Y}, b ≤ b' → hGrowthLe2 b Y → hGrowthLe2 b' Y) (unmatched_card_bound_of_mixing : ∀ b Z, hGrowthLe2 b Z → (O Z).Finite ∧ (O Z).ncard ≤ C b ∧ ∀ W ∈ O Z, hGrowthLe2 (C b) W)
    (st : ∀ b Y, a ≤ b → P Y → hGrowthLe2 b Y → T Y ⊆ O Y ∨ ∃ Z, hGrowthLe2 b Z ∧ (∀ W ∈ O Z, P W ∧ r W < r Y) ∧ T Y ⊆ ⋃ W ∈ O Z, T W) (d : ℕ) :
    ∀ b Y, a ≤ b → P Y → hGrowthLe2 b Y → r Y < d → (T Y).Finite ∧ (T Y).ncard ≤ C^[d] b ^ d ∧ ∀ W ∈ T Y, hGrowthLe2 (C^[d] b) W := by
  induction d with
  | zero => exact fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ d ih =>
    intro b Y l p c h
    have k : C b ≤ C^[d + 1] b := Function.id_le_iterate_of_id_le le d (C b)
    rcases st b Y l p c with s | ⟨Z, z, u, s⟩
    · obtain ⟨f1, f2, hCombined3⟩ := unmatched_card_bound_of_mixing b Y c
      exact ⟨f1.subset s, (ncard_le_ncard s f1).trans (f2.trans (k.trans (Nat.le_self_pow d.succ_ne_zero _))), fun W m => normExponent k (hCombined3 W (s m))⟩
    obtain ⟨f1, f2, hCombined3⟩ := unmatched_card_bound_of_mixing b Z z
    have i := fun W m => ih _ W (l.trans (le b)) (u W m).1 (hCombined3 W m) ((u W m).2.trans_le (Nat.le_of_lt_succ h))
    have f := f1.biUnion fun W m => (i W m).1
    refine ⟨f.subset s, (ncard_le_ncard s f).trans ?_, fun W m => let ⟨V, v, n⟩ := mem_iUnion₂.1 (s m); (i V v).2.2 W n⟩
    lift O Z to Finset α using f1 with t
    rw [ncard_coe_finset] at f2
    rw [pow_succ']
    exact (Finset.set_ncard_biUnion_le t T).trans ((Finset.sum_le_card_nsmul _ _ _ fun W m => (i W m).2.1).trans
      (Nat.mul_le_mul_right _ (f2.trans k)))

section
variable {A : Type} (approxClosure SubFamily : Set A → Prop)
def IsIrreducibleClosed (W : Set A) : Prop := approxClosure W ∧ W.Nonempty ∧ ∀ Y Z, approxClosure Y → approxClosure Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def chainDim (W : Set A) : ℕ := sSup {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, IsIrreducibleClosed approxClosure (c i) ∧ c i ⊆ W}
def dimensionDefect (W : Set A) : ℤ := (sInf {n | ∃ S, SubFamily S ∧ W ⊆ S ∧ chainDim approxClosure S = n} : ℕ) - (chainDim approxClosure W : ℤ)
def IsOptimal (V W : Set A) : Prop := IsIrreducibleClosed approxClosure W ∧ W ⊆ V ∧ ∀ W', IsIrreducibleClosed approxClosure W' → W ⊂ W' → W' ⊆ V → dimensionDefect approxClosure SubFamily W < dimensionDefect approxClosure SubFamily W'
end
def restrictedPreimage {A B : Type} (X : Set A) (τ : A → B) (Z : Set B) : Set A := {x ∈ X | τ x ∈ Z}

theorem first_joint_of_inputs {A B : Type} {X : Set A} {τ : A → B} {approxClosure SubFamily : Set A → Prop} {closedFamily specialSet : Set B → Prop} {S : Set B}
    (down2 : ∀ Z, closedFamily Z → approxClosure (restrictedPreimage X τ Z)) (up : ∀ Y, approxClosure Y → ∃ Z, closedFamily Z ∧ Z ⊆ S ∧ restrictedPreimage X τ Z = Y)
    (h : ∀ Z Z', closedFamily Z → closedFamily Z' → Z ⊆ S → restrictedPreimage X τ Z ⊆ restrictedPreimage X τ Z' → Z ⊆ Z') (e0 : closedFamily ∅) (un : ∀ Y Z, closedFamily Y → closedFamily Z → closedFamily (Y ∪ Z))
    (sp : ∀ Y, SubFamily Y ↔ ∃ T, specialSet T ∧ T ⊆ S ∧ Y = restrictedPreimage X τ T) (hS : specialSet S) (c0 : ∀ T, specialSet T → closedFamily T)
    (s0 : ∀ W, IsIrreducibleClosed closedFamily W → ∃ T, IsLeast {T | specialSet T ∧ W ⊆ T} T) (scaled_second_constant_le_aux : ∀ W W', W ⊆ W' → chainDim closedFamily W ≤ chainDim closedFamily W')
    {V : Set B} (v1 : closedFamily V) (v2 : V ⊆ S) : {Y | IsOptimal approxClosure SubFamily (restrictedPreimage X τ V) Y} ⊆ restrictedPreimage X τ '' {W | IsOptimal closedFamily specialSet V W} := by
  have normExponent : ∀ {Z Z'}, Z ⊆ Z' → restrictedPreimage X τ Z ⊆ restrictedPreimage X τ Z' := fun u x m => ⟨m.1, u m.2⟩
  have lt : ∀ {Z Z'}, closedFamily Z → closedFamily Z' → Z ⊆ S → Z' ⊆ S → (restrictedPreimage X τ Z ⊂ restrictedPreimage X τ Z' ↔ Z ⊂ Z') := fun a b c d =>
    and_congr ⟨h _ _ a b c, normExponent⟩ (not_congr ⟨h _ _ b a d, normExponent⟩)
  have s1 : ∀ W, IsIrreducibleClosed closedFamily W → W ⊆ S → IsIrreducibleClosed approxClosure (restrictedPreimage X τ W) := fun W w c =>
    ⟨down2 W w.1, by_contra fun u => w.2.1.elim fun x hx => h W ∅ w.1 e0 c (fun y m => (u ⟨y, m⟩).elim) hx, fun Y Z y z u => by
      obtain ⟨Y, one_le_y, -, rfl⟩ := up Y y
      obtain ⟨Z, hOneLeZ2, -, rfl⟩ := up Z z
      exact (w.2.2 Y Z one_le_y hOneLeZ2 (h W _ w.1 (un _ _ one_le_y hOneLeZ2) c fun x m => ⟨m.1, (u m).imp (·.2) (·.2)⟩)).imp normExponent normExponent⟩
  have s2 : ∀ Y, IsIrreducibleClosed approxClosure Y → ∃ W, IsIrreducibleClosed closedFamily W ∧ W ⊆ S ∧ restrictedPreimage X τ W = Y := fun Y y => by
    obtain ⟨W, w, c, rfl⟩ := up Y y.1
    exact ⟨W, ⟨w, y.2.1.elim fun x m => ⟨_, m.2⟩, fun Y Z a b u => (y.2.2 _ _ (down2 Y a) (down2 Z b) fun x m =>
      (u m.2).imp (⟨m.1, ·⟩) (⟨m.1, ·⟩)).imp (h _ _ w a c) (h _ _ w b c)⟩, c, rfl⟩
  have complexDimension2 : ∀ Z, closedFamily Z → Z ⊆ S → chainDim approxClosure (restrictedPreimage X τ Z) = chainDim closedFamily Z := fun Z z c => congrArg sSup (Set.ext fun n =>
    ⟨fun ⟨k, k1_2, k2⟩ => by
      choose W hWidthBound two_mul_dist_le_of_geodesics hMul7 using fun i => s2 _ (k2 i).1
      exact ⟨W, fun i i' u => (lt (hWidthBound i).1 (hWidthBound i').1 (two_mul_dist_le_of_geodesics i) (two_mul_dist_le_of_geodesics i')).1 (by rw [hMul7, hMul7]; exact k1_2 u),
        fun i => ⟨hWidthBound i, h _ _ (hWidthBound i).1 z (two_mul_dist_le_of_geodesics i) (by rw [hMul7]; exact (k2 i).2)⟩⟩,
    fun ⟨k, k1_2, k2⟩ => ⟨fun i => restrictedPreimage X τ (k i), fun i i' u => (lt (k2 i).1.1 (k2 i').1.1 ((k2 i).2.trans c)
      ((k2 i').2.trans c)).2 (k1_2 u), fun i => ⟨s1 _ (k2 i).1 ((k2 i).2.trans c), normExponent (k2 i).2⟩⟩⟩)
  have logDetDefect : ∀ W, IsIrreducibleClosed closedFamily W → W ⊆ S → dimensionDefect approxClosure SubFamily (restrictedPreimage X τ W) = dimensionDefect closedFamily specialSet W := fun W w c => by
    obtain ⟨T, ⟨t1, t2⟩, hEstimate13⟩ := s0 W w
    have powActRingHom : T ⊆ S := hEstimate13 ⟨hS, c⟩
    have a : IsLeast {n | ∃ Y, SubFamily Y ∧ restrictedPreimage X τ W ⊆ Y ∧ chainDim approxClosure Y = n} (chainDim closedFamily T) :=
      ⟨⟨_, (sp _).2 ⟨T, t1, powActRingHom, rfl⟩, normExponent t2, complexDimension2 T (c0 T t1) powActRingHom⟩, by
        rintro _ ⟨Y, y, hLeU, rfl⟩
        obtain ⟨T', u1, hLeMul3, rfl⟩ := (sp Y).1 y
        rw [complexDimension2 T' (c0 T' u1) hLeMul3]
        exact scaled_second_constant_le_aux _ _ (hEstimate13 ⟨u1, h _ _ w.1 (c0 T' u1) c hLeU⟩)⟩
    have b : IsLeast {n | ∃ T, specialSet T ∧ W ⊆ T ∧ chainDim closedFamily T = n} (chainDim closedFamily T) :=
      ⟨⟨T, t1, t2, rfl⟩, by rintro _ ⟨T', u1, hLeMul3, rfl⟩; exact scaled_second_constant_le_aux _ _ (hEstimate13 ⟨u1, hLeMul3⟩)⟩
    rw [dimensionDefect, dimensionDefect, a.csInf_eq, b.csInf_eq, complexDimension2 W w.1 c]
  intro Y y
  obtain ⟨W, w, c, rfl⟩ := s2 Y y.1
  refine ⟨W, ⟨w, h _ _ w.1 v1 c y.2.1, fun W' w' u u' => ?_⟩, rfl⟩
  rw [← logDetDefect W w c, ← logDetDefect W' w' (u'.trans v2)]
  exact y.2.2 _ (s1 W' w' (u'.trans v2)) ((lt w.1 w'.1 c (u'.trans v2)).2 u) (normExponent u')

end PureShimuraBounds2.B.OptimalityTransfer
