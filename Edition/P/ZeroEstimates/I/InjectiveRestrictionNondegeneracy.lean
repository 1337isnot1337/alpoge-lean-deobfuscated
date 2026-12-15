/- Reading edition
Proves that restricting a nondegenerate family of modular coordinate functions along an
injective index map preserves nondegeneracy.
-/

module
public import P.ZeroEstimates.M.ModulusSelectionAndTransvection
public import P.ZeroEstimates.R.RandomizedBaseSplitCoupling

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.Reindexing3
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound ZeroEstimates.Field.Quantitative2.LowerBound.JointExpansion

theorem nondegenerate_comp_injective {D : Type} [Fintype D] [DecidableEq D] {ν κ : Type} [Fintype ν] [DecidableEq ν] [Fintype κ]
    [DecidableEq κ] (AlgNumbers : ν → ℕ) [∀ γ, NeZero (AlgNumbers γ)] (pos : κ → ν) (hpos : Function.Injective pos)
    (X : ∀ γ, SampleDomain → ResidueVector D (AlgNumbers γ)) (h : Uniform2 (fun o γ => X γ o)) : Uniform2 (fun o α => X (pos α) o) := by
  let f : (∀ γ, ResidueVector D (AlgNumbers γ)) →+ (∀ α, ResidueVector D (AlgNumbers (pos α))) :=
    { toFun := fun x α => x (pos α)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro y
    refine ⟨fun γ => if hγ : ∃ a, pos a = γ then
      cast (congrArg (fun γ => ResidueVector D (AlgNumbers γ)) hγ.choose_spec) (y hγ.choose) else 0, ?_⟩
    funext α
    have key : ∀ (a : κ) (e : pos a = pos α),
        cast (congrArg (fun γ => ResidueVector D (AlgNumbers γ)) e) (y a) = y α := by
      intro a e
      obtain rfl := hpos e
      rfl
    show (if hγ : ∃ a, pos a = pos α then
      cast (congrArg (fun γ => ResidueVector D (AlgNumbers γ)) hγ.choose_spec) (y hγ.choose) else 0) = y α
    have hα : ∃ a, pos a = pos α := ⟨α, rfl⟩
    rw [dif_pos hα]
    exact key _ hα.choose_spec
  exact Uniform2.comp h (uniform_fibers_surjective_add_hom f hf)

end ZeroEstimates.Field.Quantitative2.LowerBound.Reindexing3
