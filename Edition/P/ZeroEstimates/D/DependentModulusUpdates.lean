/- Reading edition
Defines coordinate replacement with a changing modulus and establishes compatibility with
integer lifts, nonzero moduli, and nondegeneracy of the updated family.
-/

module
public import P.ZeroEstimates.C.CoordinateReductionMod

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroEstimates.Field.Quantitative2.LowerBound.ModulusSelection3
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

variable {κ : Type} [Fintype κ] [DecidableEq κ] {D : Type} [Fintype D] [DecidableEq D]

namespace ModulusUpdate

theorem heq_apply_of_modulus_eq {m n : ℕ} (hmn : m = n) {F : SampleDomain → ResidueVector D m} {G : SampleDomain → ResidueVector D n} (h : HEq F G) (o : SampleDomain) :
    HEq (F o) (G o) := by
  subst hmn
  cases eq_of_heq h
  rfl

theorem integerLift_eq_of_heq {O : Type} [CommRing O] (b : Module.Basis D ℤ O) {m n : ℕ} (hmn : m = n) {x : ResidueVector D m}
    {y : ResidueVector D n} (h : HEq x y) : lift2 b x = lift2 b y := by
  subst hmn
  cases eq_of_heq h
  rfl

end ModulusUpdate

def updateModulusFamily {N : κ → ℕ} (coordFamily2 : ∀ α, SampleDomain → ResidueVector D (N α)) (α₀ : κ) {M : ℕ} (X : SampleDomain → ResidueVector D M) :
    ∀ α, SampleDomain → ResidueVector D (Function.update N α₀ M α) := fun α =>
  if h : α = α₀ then cast (by subst h; rw [Function.update_self]) X
  else cast (by rw [Function.update_of_ne h]) (coordFamily2 α)

def outsideOutputs {N : κ → ℕ} (coordFamily2 : ∀ α, SampleDomain → ResidueVector D (N α)) (α₀ : κ) : SampleDomain → ∀ α : {α // α ≠ α₀}, ResidueVector D (N α) :=
  fun o α => coordFamily2 α o

theorem neZero_update_modulus (N : κ → ℕ) [∀ α, NeZero (N α)] (α₀ : κ) (M : ℕ) [NeZero M] (α : κ) :
    NeZero (Function.update N α₀ M α) := by
  rcases eq_or_ne α α₀ with rfl | h
  · rw [Function.update_self]
    infer_instance
  · rw [Function.update_of_ne h]
    infer_instance

theorem updateModulusFamily_heq_of_ne {N : κ → ℕ} (coordFamily2 : ∀ α, SampleDomain → ResidueVector D (N α)) (α₀ : κ) {M : ℕ} (X : SampleDomain → ResidueVector D M) {α : κ}
    (h : α ≠ α₀) : HEq (updateModulusFamily coordFamily2 α₀ X α) (coordFamily2 α) := by
  simp only [updateModulusFamily, dif_neg h]
  exact cast_heq _ _

theorem updateModulusFamily_heq_self {N : κ → ℕ} (coordFamily2 : ∀ α, SampleDomain → ResidueVector D (N α)) (α₀ : κ) {M : ℕ} (X : SampleDomain → ResidueVector D M) :
    HEq (updateModulusFamily coordFamily2 α₀ X α₀) X := by
  simp only [updateModulusFamily, dif_pos (rfl : α₀ = α₀)]
  exact cast_heq _ _

theorem integerLift_updateModulusFamily_self {O : Type} [CommRing O] (b : Module.Basis D ℤ O) {N : κ → ℕ} (coordFamily2 : ∀ α, SampleDomain → ResidueVector D (N α))
    (α₀ : κ) {M : ℕ} (X : SampleDomain → ResidueVector D M) :
    (fun o => lift2 b (updateModulusFamily coordFamily2 α₀ X α₀ o)) = fun o => lift2 b (X o) := by
  funext o
  exact ModulusUpdate.integerLift_eq_of_heq b (Function.update_self α₀ M N)
    (ModulusUpdate.heq_apply_of_modulus_eq (Function.update_self α₀ M N) (updateModulusFamily_heq_self coordFamily2 α₀ X) o)

theorem nondegenerate_split_family {N : κ → ℕ} [∀ α, NeZero (N α)] {coordFamily2 : ∀ α, SampleDomain → ResidueVector D (N α)} (α₀ : κ)
    (h : Uniform2 fun o α => coordFamily2 α o) : Uniform2 (pair2 (coordFamily2 α₀) (outsideOutputs coordFamily2 α₀)) :=
  Locality.nondegenerate_comp_equiv h (Equiv.piSplitAt α₀ fun α => ResidueVector D (N α))

theorem nondegenerate_modulus_update_pair {N : κ → ℕ} [∀ α, NeZero (N α)] (coordFamily2 : ∀ α, SampleDomain → ResidueVector D (N α)) (α₀ : κ) {M : ℕ} [NeZero M]
    {X : SampleDomain → ResidueVector D M} {Γ : Type} [Fintype Γ] {Z : SampleDomain → Γ} (h : Uniform2 (pair2 (pair2 X Z) (outsideOutputs coordFamily2 α₀))) :
    haveI := neZero_update_modulus N α₀ M
    Uniform2 fun o => ((fun α => updateModulusFamily coordFamily2 α₀ X α o), Z o) := by
  haveI := neZero_update_modulus N α₀ M
  have hM : ResidueVector D M = ResidueVector D (Function.update N α₀ M α₀) := by rw [Function.update_self]
  have hO : ∀ α : {α // α ≠ α₀}, ResidueVector D (N α) = ResidueVector D (Function.update N α₀ M α) := fun α => by
    rw [Function.update_of_ne α.2]
  let E : (ResidueVector D M × Γ) × (∀ α : {α // α ≠ α₀}, ResidueVector D (N α)) ≃
      (∀ α, ResidueVector D (Function.update N α₀ M α)) × Γ :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr
        ((Equiv.prodCongr (Equiv.cast hM) (Equiv.piCongrRight fun α => Equiv.cast (hO α))).trans
          (Equiv.piSplitAt α₀ fun α => ResidueVector D (Function.update N α₀ M α)).symm) (Equiv.refl _))))
  have h' := Locality.nondegenerate_comp_equiv h E
  convert h' using 1
  funext o
  refine Prod.ext ?_ rfl
  funext α
  apply eq_of_heq
  by_cases hα : α = α₀
  · subst hα
    refine (ModulusUpdate.heq_apply_of_modulus_eq (Function.update_self α M N) (updateModulusFamily_heq_self coordFamily2 α X) o).trans ?_
    simp only [E, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
      Equiv.prodComm_apply, Equiv.prodAssoc_symm_apply, Prod.map, id, Prod.swap, Equiv.piSplitAt,
      Equiv.coe_fn_symm_mk, Equiv.cast_apply, dif_pos (rfl : α = α)]
    exact (cast_heq _ _).symm
  · refine (ModulusUpdate.heq_apply_of_modulus_eq (Function.update_of_ne hα M N) (updateModulusFamily_heq_of_ne coordFamily2 α₀ X hα) o).trans ?_
    simp only [E, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
      Equiv.prodComm_apply, Equiv.prodAssoc_symm_apply, Prod.map, id, Prod.swap, Equiv.piSplitAt,
      Equiv.coe_fn_symm_mk, Equiv.cast_apply, dif_neg hα, Equiv.piCongrRight_apply]
    exact (cast_heq _ _).symm

theorem nondegenerate_modulus_update {N : κ → ℕ} [∀ α, NeZero (N α)] (coordFamily2 : ∀ α, SampleDomain → ResidueVector D (N α)) (α₀ : κ) {M : ℕ} [NeZero M]
    {X : SampleDomain → ResidueVector D M} (h : Uniform2 (pair2 X (outsideOutputs coordFamily2 α₀))) :
    haveI := neZero_update_modulus N α₀ M
    Uniform2 fun o α => updateModulusFamily coordFamily2 α₀ X α o := by
  haveI := neZero_update_modulus N α₀ M
  have hNestedPairNondeg : Uniform2 (pair2 (pair2 X fun _ => ()) (outsideOutputs coordFamily2 α₀)) := by
    have := Locality.nondegenerate_comp_equiv h
      ((Equiv.prodCongr (Equiv.prodPUnit (ResidueVector D M)).symm (Equiv.refl _)))
    exact this
  have := Locality.nondegenerate_comp_equiv (nondegenerate_modulus_update_pair coordFamily2 α₀ (Z := fun _ => ()) hNestedPairNondeg)
    (Equiv.prodPUnit (∀ α, ResidueVector D (Function.update N α₀ M α)))
  exact this

theorem nondegenerate_update_of_injective {N : κ → ℕ} [∀ α, NeZero (N α)] (coordFamily2 : ∀ α, SampleDomain → ResidueVector D (N α)) (α₀ : κ)
    {X : SampleDomain → ResidueVector D (N α₀)} (h : Uniform2 (pair2 X (outsideOutputs coordFamily2 α₀))) :
    Uniform2 fun o α => Function.update coordFamily2 α₀ X α o := by
  have h' := Locality.nondegenerate_comp_equiv h (Equiv.piSplitAt α₀ fun α => ResidueVector D (N α)).symm
  convert h' using 1
  funext o α
  by_cases hα : α = α₀
  · subst hα
    simp [Equiv.piSplitAt]
  · simp [Equiv.piSplitAt, hα, outsideOutputs, Function.update_of_ne hα]

end ZeroEstimates.Field.Quantitative2.LowerBound.ModulusSelection3
