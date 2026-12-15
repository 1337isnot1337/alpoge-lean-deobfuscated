/- Reading edition
Generates a relation closed under zero, scaling and box sums from controlled pairs, then
shows related elements stay in a flat subcone and have equal Gram pairings.
-/

module

public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

inductive Span (S : M.F → M.F → Prop) : M.F → M.F → Prop
  | gen {x y} : S x y → Span S x y
  | zero : Span S 0 0
  | smul (c : ℝ≥0) {x y} : Span S x y → Span S (c • x) (c • y)
  | box {x y x' y'} : Span S x y → Span S x' y' → Span S (x ⊞₂ x') (y ⊞₂ y')

structure ControlledSpanData (Ξ targetElement : M.F) (ℬ : Set M.F) (S : M.F → M.F → Prop) : Prop where
  of_equiv2 : Filtration2.IsOpposite Ξ targetElement
  flat : FlatSubcone ℬ
  eval_pairing_cancels : ∀ y ∈ ℬ, Filtration2.CancelsOnSteps Ξ targetElement y
  mem : ∀ x y, S x y → y ∈ ℬ
  controlled_approx_of_same_point : ∀ x y, S x y → ControlledApprox Ξ x y
  ge : ∀ x y x' y', S x y → S x' y' → pairing2 y y' ≤ pairing2 x x'

variable {Ξ targetElement : M.F} {ℬ : Set M.F} {S : M.F → M.F → Prop} {x y x' y' : M.F}

theorem Span.coneSum {σ : Type} {s : Finset σ} {u v : σ → M.F} (h : ∀ i ∈ s, Span S (u i) (v i)) :
    Span S (coneSum s u) (coneSum s v) := by
  replace h : ∀ i ∈ s.toList, Span S (u i) (v i) := fun i hi => h i (Finset.mem_toList.1 hi)
  unfold PrimeCoordinates.coneSum
  revert h
  induction s.toList with
  | nil => exact fun _ => .zero
  | cons a l ih => exact fun h => .box (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
theorem Span.left_mem {𝒦 : Set M.F} (hCone5 : IsBoxCone 𝒦) (hS : ∀ x y, S x y → x ∈ 𝒦) (h : Span S x y) :
    x ∈ 𝒦 := by
  induction h with
  | gen hs => exact hS _ _ hs
  | zero => exact hCone5.zero
  | smul c _ ih => exact hCone5.smul c _ ih
  | box _ _ ih ih' => exact hCone5.box _ ih _ ih'
namespace ControlledSpanData
variable (G : ControlledSpanData Ξ targetElement ℬ S)
include G

theorem combine_mem (h : Span S x y) : y ∈ ℬ := by
  induction h with
  | gen hs => exact G.mem _ _ hs
  | zero => exact G.flat.zero
  | smul c _ ih => exact G.flat.smul c _ ih
  | box _ _ ih ih' => exact G.flat.box _ ih _ ih'
private theorem gram_le_of_generators {u v : M.F} (hWitness : v ∈ ℬ) (huv : ∀ x y, S x y → pairing2 v y ≤ pairing2 u x)
    (h : Span S x y) : pairing2 v y ≤ pairing2 u x := by
  induction h with
  | gen hs => exact huv _ _ hs
  | zero => simp
  | smul c _ ih =>
    rw [inner_smul_right2, inner_smul_right2]
    gcongr
  | box ha hb ih ih' =>
    rw [G.flat.add _ (G.combine_mem ha) _ (G.combine_mem hb) _ hWitness]
    exact (add_le_add ih ih').trans (inner_box_left_of_compatible _ _ _)
theorem gram_le (h : Span S x y) (h' : Span S x' y') : pairing2 y y' ≤ pairing2 x x' := by
  refine G.gram_le_of_generators (G.combine_mem h) (fun a b hab => ?_) h'
  rw [inner_comm y, inner_comm x]
  exact G.gram_le_of_generators (G.mem _ _ hab) (fun c d hcd => G.ge a b c d hab hcd) h
theorem controlledApprox (h : Span S x y) : ControlledApprox Ξ x y := by
  induction h with
  | gen hs => exact G.controlled_approx_of_same_point _ _ hs
  | zero => exact ControlledApprox.refl2 _ _
  | smul c _ ih => exact ih.smul c
  | box ha hb ih ih' =>
    exact (gram_le_and_approx_box_of_approx G.of_equiv2 (G.eval_pairing_cancels _ (G.combine_mem ha)) (G.eval_pairing_cancels _ (G.combine_mem hb)) ih ih').2
      (G.gram_le ha hb)
theorem gram_eq (h : Span S x y) (h' : Span S x' y') : pairing2 x x' = pairing2 y y' :=
  le_antisymm (gram_le_and_approx_box_of_approx G.of_equiv2 (G.eval_pairing_cancels _ (G.combine_mem h)) (G.eval_pairing_cancels _ (G.combine_mem h'))
    (G.controlledApprox h) (G.controlledApprox h')).1 (G.gram_le h h')
theorem left_unique (h : Span S x y) (h' : Span S x' y) : x = x' := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self, G.gram_eq h h, G.gram_eq h' h', G.gram_eq h h']
  ring
theorem flatSubcone_domain : FlatSubcone {x | ∃ y, Span S x y} where
  zero := ⟨0, .zero⟩
  smul c _ := fun ⟨_, h⟩ => ⟨_, h.smul c⟩
  box _ := fun ⟨_, h⟩ _ ⟨_, h'⟩ => ⟨_, h.box h'⟩
  add _ := fun ⟨_, h⟩ _ ⟨_, h'⟩ _ ⟨_, hz⟩ => by
    rw [G.gram_eq hz (h.box h'), G.gram_eq hz h, G.gram_eq hz h',
      G.flat.add _ (G.combine_mem h) _ (G.combine_mem h') _ (G.combine_mem hz)]
end ControlledSpanData

end AuxiliaryTheory.PrimeCoordinates
