/- Reading edition
Defines pointwise weight operations (boundedStepFamily, excessWeights, cappedWeights,
scaleWeights2), defines o₁ as PrimePowerApproximation.lowDigitSum sc 5, and defines box
maps that restore coordinates at zero-weight indices, merge a split box, and unstack
replicated coordinates. It proves those three maps are balanced and uses them to change
zero-weight moduli, project to the left summand, and replicate a family.
Warning: embed_copy_balanced proves balancedness of unstackBox, not of an embedding or
copy map. Warning: WideProfileBounds contains balanced-map preservation lemmas and the
one-coordinate restore map; it proves no profile bound.
-/

module

public import P.Zeta.P.PairedResidueBoxTransformations
import P.ZeroEstimates.B.BalancedMapsAndIndependence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

open Classical

def o₁ (sc : InfiniteDepthScaling) : ℝ := PrimePowerApproximation.lowDigitSum sc 5

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def boundedStepFamily (h η : ℝ) (P : σ → WeightSystem) : σ → ℕ → ℝ → ℝ≥0 := fun α => (P α).toBoundedStep h η

def excessWeights (θ : ℝ≥0) (P : σ → WeightSystem) : σ → WeightSystem := fun α j k => P α j k - θ

def cappedWeights (θ : ℝ≥0) (P : σ → WeightSystem) : σ → WeightSystem := fun α j k => min (P α j k) θ

def scaleWeights2 (c : ℝ≥0) (P : σ → WeightSystem) : σ → WeightSystem := fun α j k => c * P α j k

def IsZeroWeightAt (P : σ → WeightSystem) (α : σ) : Prop := ∀ j k, P α j k = 0

def replaceZeroModuli (P : σ → WeightSystem) (q q₂ : σ → ℕ) : σ → ℕ := fun α => if IsZeroWeightAt P α then q₂ α else q α

def restoreZeroCoordinates (P : σ → WeightSystem) {q q₂ : σ → ℕ} (V : Box (replaceZeroModuli P q q₂) × Box q) : Box q := fun α =>
  if IsZeroWeightAt P α then V.2 α else ((V.1 α).val : ZMod (q α))

namespace WideProfileBounds

theorem balanced_precomp_equiv {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (e : A ≃ B) {f : B → C}
    (hf : isBalancedMap f) : isBalancedMap fun a => f (e a) := by
  intro c
  rw [Nat.card_congr (e.subtypeEquiv (p := fun a => f (e a) = c) (q := fun b => f b = c) fun _ => Iff.rfl),
    Fintype.card_congr e]
  exact hf c

theorem balanced_postcomp_bijective {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {f : A → B} {h : B → C}
    (hh : Function.Bijective h) (hf : isBalancedMap f) : isBalancedMap fun a => h (f a) := by
  intro c
  obtain ⟨b, rfl⟩ := hh.2 c
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun a => hh.1.eq_iff), ← Fintype.card_of_bijective hh]
  exact hf b

def restoreZeroCoordinate (P : σ → WeightSystem) (q q₂ : σ → ℕ) (α : σ) : ZMod (replaceZeroModuli P q q₂ α) × ZMod (q α) → ZMod (q α) :=
  fun selectedCoordinates => if IsZeroWeightAt P α then selectedCoordinates.2 else ((selectedCoordinates.1.val : ℕ) : ZMod (q α))

theorem restore_zero_coordinate_balanced (P : σ → WeightSystem) (q q₂ : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q₂ α)]
    [∀ α, NeZero (replaceZeroModuli P q q₂ α)] (α : σ) : isBalancedMap (restoreZeroCoordinate P q q₂ α) := by
  by_cases h : IsZeroWeightAt P α
  · have e : restoreZeroCoordinate P q q₂ α = Prod.snd := by
      funext selectedCoordinates
      simp only [restoreZeroCoordinate, if_pos h]
    rw [e]
    exact TransferCertificate.snd_isBalanced
  · have hq : replaceZeroModuli P q q₂ α = q α := if_neg h
    have e : restoreZeroCoordinate P q q₂ α = fun selectedCoordinates => ((selectedCoordinates.1.val : ℕ) : ZMod (q α)) := by
      funext selectedCoordinates
      simp only [restoreZeroCoordinate, if_neg h]
    have hb : Function.Bijective fun a : ZMod (replaceZeroModuli P q q₂ α) => ((a.val : ℕ) : ZMod (q α)) := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun a b hab => ?_, by simp only [ZMod.card, hq]⟩
      apply ZMod.val_injective
      have := congrArg ZMod.val hab
      simp only at this
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ((ZMod.val_lt a).trans_eq hq),
        Nat.mod_eq_of_lt ((ZMod.val_lt b).trans_eq hq)] at this
    rw [e]
    exact balanced_postcomp_bijective (f := Prod.fst) hb TransferCertificate.fst_isBalanced

end WideProfileBounds

theorem restore_zero_coordinates_balanced (P : σ → WeightSystem) {q q₂ : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q₂ α)]
    [∀ α, NeZero (replaceZeroModuli P q q₂ α)] : isBalancedMap (restoreZeroCoordinates (q := q) (q₂ := q₂) P) :=
  WideProfileBounds.balanced_precomp_equiv
    (Equiv.arrowProdEquivProdArrow σ (fun α => ZMod (replaceZeroModuli P q q₂ α)) fun α => ZMod (q α)).symm
    (isBalanced_pi_map (f := fun α => WideProfileBounds.restoreZeroCoordinate P q q₂ α) fun α => WideProfileBounds.restore_zero_coordinate_balanced P q q₂ α)

def changeZeroModuli {w : ZeroEstimates.Setup2} (P : σ → WeightSystem) {q : σ → ℕ} (q₂ : σ → ℕ) [∀ α, NeZero (q α)]
    [∀ α, NeZero (q₂ α)] [∀ α, NeZero (replaceZeroModuli P q q₂ α)] (y : StructuralData w (Box q)) :
    StructuralData w (Box (replaceZeroModuli P q q₂)) :=
  push (comap2 (restoreZeroCoordinates P) (restore_zero_coordinates_balanced P) y)

def mergeSplitBox {σ' σ'' : Type} (d : σ' ⊕ σ'' ≃ σ) {q : σ → ℕ}
    (V : Box (fun a : σ' => q (d (Sum.inl a))) × Box (fun b : σ'' => q (d (Sum.inr b)))) : Box q :=
  fun α =>
    match d.symm α with
    | Sum.inl a => ((V.1 a).val : ZMod (q α))
    | Sum.inr b => ((V.2 b).val : ZMod (q α))

theorem merge_split_box_balanced {σ' σ'' : Type} [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ'']
    (d : σ' ⊕ σ'' ≃ σ) {q : σ → ℕ} [∀ α, NeZero (q α)] : isBalancedMap (mergeSplitBox d (q := q)) := by
  have hi : Function.Injective (mergeSplitBox d (q := q)) := by
    intro V V' h
    refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
    · have := congrFun h (d (Sum.inl a))
      simp only [mergeSplitBox, Equiv.symm_apply_apply, ZMod.natCast_zmod_val] at this
      exact this
    · have := congrFun h (d (Sum.inr b))
      simp only [mergeSplitBox, Equiv.symm_apply_apply, ZMod.natCast_zmod_val] at this
      exact this
  have hs : Function.Surjective (mergeSplitBox d (q := q)) := by
    intro Z
    refine ⟨(fun a => Z (d (Sum.inl a)), fun b => Z (d (Sum.inr b))), funext fun α => ?_⟩
    obtain ⟨s, rfl⟩ := d.surjective α
    cases s with
    | inl a => simp only [mergeSplitBox, Equiv.symm_apply_apply, ZMod.natCast_zmod_val]
    | inr b => simp only [mergeSplitBox, Equiv.symm_apply_apply, ZMod.natCast_zmod_val]
  exact TransferCertificate.uniform_fibers_equiv (Equiv.ofBijective _ ⟨hi, hs⟩)

def projectLeftFamily {w : ZeroEstimates.Setup2} {σ' σ'' : Type} [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ'']
    (d : σ' ⊕ σ'' ≃ σ) {q : σ → ℕ} [∀ α, NeZero (q α)] (y : StructuralData w (Box q)) :
    StructuralData w (Box fun a : σ' => q (d (Sum.inl a))) :=
  push (comap2 (mergeSplitBox d) (merge_split_box_balanced d) y)

def unstackBox (N : ℕ) {q : σ → ℕ} (X : Box fun p : Fin N × σ => q p.2) : Fin N → Box q :=
  fun i α => X (i, α)

theorem embed_copy_balanced (N : ℕ) {q : σ → ℕ} [∀ α, NeZero (q α)] : isBalancedMap (unstackBox N (q := q)) := by
  have hi : Function.Injective (unstackBox N (q := q)) := fun X X' h => funext fun p => congrFun (congrFun h p.1) p.2
  have hs : Function.Surjective (unstackBox N (q := q)) := fun Y => ⟨fun p => Y p.1 p.2, rfl⟩
  exact TransferCertificate.uniform_fibers_equiv (Equiv.ofBijective _ ⟨hi, hs⟩)

def replicateFamily {w : ZeroEstimates.Setup2} (N : ℕ) {q : σ → ℕ} [∀ α, NeZero (q α)] (y : StructuralData w (Box q)) :
    StructuralData w (Box fun p : Fin N × σ => q p.2) :=
  comap2 (unstackBox N) (embed_copy_balanced N) (StructuralData.stack fun _ : Fin N => y)

end ZetaTheory.WeightedStepFiberCompatibility
