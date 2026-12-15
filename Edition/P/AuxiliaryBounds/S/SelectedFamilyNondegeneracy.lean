/- Reading edition
Builds an equivalence splitting a family chosen by membership in a finite set into its two
parts. Nondegeneracy of the selected family follows from nondegeneracy of the split pair.
-/

module
public import P.AuxiliaryBounds.M.ModulusSwitchingAndTransvection
public import P.ZeroEstimates.R.RandomizedBaseSplitCoupling

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.Restrict2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound ZeroEstimates.Field.Quantitative2.LowerBound.ModulusSelection2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem cast_apply_eq {D : Type} [Fintype D] {a b : ℕ} (hab : a = b) (h : (SampleDomain → ResidueVector D a) = (SampleDomain → ResidueVector D b))
    (f : SampleDomain → ResidueVector D a) (o : SampleDomain) : cast h f o = cast (congrArg (ResidueVector D) hab) (f o) := by
  subst hab; rfl

def selectFamilyEquiv {D : Type} {κ : Type} [DecidableEq κ] (S : Finset κ) (N N' : κ → ℕ) :
    (∀ α, ResidueVector D (selectModulus S N N' α)) ≃ ((a : {α // α ∈ S}) → ResidueVector D (N' a)) × ((a : {α // α ∉ S}) → ResidueVector D (N a)) where
  toFun f := (fun a => cast (by simp [selectModulus, a.2]) (f a), fun a => cast (by simp [selectModulus, a.2]) (f a))
  invFun p α := if h : α ∈ S then cast (by simp [selectModulus, h]) (p.1 ⟨α, h⟩) else cast (by simp [selectModulus, h]) (p.2 ⟨α, h⟩)
  left_inv f := by
    funext α
    by_cases h : α ∈ S <;> simp [h, cast_cast]
  right_inv p := by
    rcases p with ⟨p₁, p₂⟩
    refine Prod.ext ?_ ?_
    · funext a; simp [a.2, cast_cast]
    · funext a; simp [a.2, cast_cast]

theorem selectFamily_eq_symm (w : Setup2 L) {κ : Type} [DecidableEq κ] (S : Finset κ) {N N' : κ → ℕ}
    (Y : ∀ α, SampleDomain → ResidueVector w.D (N α)) (Y' : ∀ α, SampleDomain → ResidueVector w.D (N' α)) :
    (fun o α => selectFamily w S Y Y' α o) =
      fun o => (selectFamilyEquiv S N N').symm ((fun (a : {α // α ∈ S}) => Y' a o), fun (a : {α // α ∉ S}) => Y a o) := by
  funext o α
  by_cases h : α ∈ S
  · simp only [selectFamily, h, dif_pos, selectFamilyEquiv, Equiv.coe_fn_symm_mk]
    exact cast_apply_eq (by simp [selectModulus, h]) _ _ _
  · simp only [selectFamily, h, dif_neg, not_false_eq_true, selectFamilyEquiv, Equiv.coe_fn_symm_mk]
    exact cast_apply_eq (by simp [selectModulus, h]) _ _ _

theorem nondegenerate_selectFamily_pair (w : Setup2 L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : Finset κ) {N N' : κ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (N' α)] (Y : ∀ α, SampleDomain → ResidueVector w.D (N α)) (Y' : ∀ α, SampleDomain → ResidueVector w.D (N' α))
    {Θ : Type} [Fintype Θ] (V : SampleDomain → Θ)
    (h : Uniform2 (pair2 (pair2 (fun o (a : {α // α ∈ S}) => Y' a o) (fun o (a : {α // α ∉ S}) => Y a o)) V)) :
    Uniform2 (pair2 (fun o α => selectFamily w S Y Y' α o) V) := by
  have h' := Locality.nondegenerate_comp_equiv h ((selectFamilyEquiv S N N').symm.prodCongr (Equiv.refl Θ))
  rw [selectFamily_eq_symm w S Y Y']
  exact h'

theorem nondegenerate_selectFamily (w : Setup2 L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : Finset κ) {N N' : κ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (N' α)] (Y : ∀ α, SampleDomain → ResidueVector w.D (N α)) (Y' : ∀ α, SampleDomain → ResidueVector w.D (N' α))
    (h : Uniform2 (pair2 (fun o (a : {α // α ∈ S}) => Y' a o) (fun o (a : {α // α ∉ S}) => Y a o))) :
    Uniform2 (fun o α => selectFamily w S Y Y' α o) := by
  have h' := Locality.nondegenerate_comp_equiv h (selectFamilyEquiv S N N').symm
  rw [selectFamily_eq_symm w S Y Y']
  exact h'

end ZeroEstimates.Field.Quantitative2.LowerBound.Restrict2
