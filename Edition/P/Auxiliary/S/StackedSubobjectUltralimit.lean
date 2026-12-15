/- Reading edition
Defines stacked subobjects of a family of systems, their membership criterion, a bounded
lattice homomorphism given by weight level sets preserving finite infima and suprema, and
an ultralimit class structure.
-/

module

public import P.Auxiliary.M.MeasuredSystemUltraproducts
public import P.AdditionalResults.P.PairedImportBundleE

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace SubmoduleModel
variable {R : Type} [CommRing R] {I : Type} {M : I → SubmoduleModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

def augmentedSubobject (S : ∀ i, (M i).Sub ι) : Submodule R (ι → ∀ i, (M i).W) :=
  ⨅ i, (S i).1.comap (LinearMap.compLeft (LinearMap.proj i) ι)
omit [Fintype ι] in
theorem mem_blockSum_iff {S : ∀ i, (M i).Sub ι} {x} : x ∈ augmentedSubobject S ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  Submodule.mem_iInf _
def stackSub (S : ∀ i, (M i).Sub ι) : (SubmoduleModel.stack M).Sub ι := ⟨augmentedSubobject S, S, fun _ => mem_blockSum_iff⟩
omit [Fintype ι] in
theorem mem_stackSub {S : ∀ i, (M i).Sub ι} {x} : x ∈ (stackSub S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 := mem_blockSum_iff
end SubmoduleModel

namespace FiniteRankModel.UltraLimit
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M : I → FiniteRankModel.{u} R} {N : FiniteRankModel.{u} R}
  (U : UltraLimit 𝒰 M N) {ι κ : Type} [Fintype ι] [Fintype κ]

def levelSetHom (ι : Type) [Fintype ι] : BoundedLatticeHom (∀ i, (M i).Sub ι) (N.Sub ι) where
  toFun := U.weightLevelSet
  map_sup' := U.class_sup
  map_inf' := U.class_inf
  map_top' := U.class_top
  map_bot' := U.class_bot
theorem levelSet_iInf {J : Type} [Fintype J] (S : J → ∀ i, (M i).Sub ι) :
    U.weightLevelSet (fun i => ⨅ j, S j i) = ⨅ j, U.weightLevelSet (S j) := by
  have e : (fun i => ⨅ j, S j i) = Finset.univ.inf S := by
    rw [Finset.inf_univ_eq_iInf]
    exact funext fun i => (iInf_apply).symm
  rw [e, ← Finset.inf_univ_eq_iInf]
  exact map_finset_inf (U.levelSetHom ι) _ S
theorem levelSet_iSup {J : Type} [Fintype J] (S : J → ∀ i, (M i).Sub ι) :
    U.weightLevelSet (fun i => ⨆ j, S j i) = ⨆ j, U.weightLevelSet (S j) := by
  have e : (fun i => ⨆ j, S j i) = Finset.univ.sup S := by
    rw [Finset.sup_univ_eq_iSup]
    exact funext fun i => (iSup_apply).symm
  rw [e, ← Finset.sup_univ_eq_iSup]
  exact map_finset_sup (U.levelSetHom ι) _ S
def ultraLimitClass {C : ℝ} (hC : ∀ i, (M i).mass2 ≤ C) : CompleteValuedLattice.UltraLimit 𝒰 (fun i => (M i).Sub Unit) (N.Sub Unit) where
  cls := (U.levelSetHom Unit).toLatticeHom
  surj := U.mkQ_compLeft_surjective
  valEqUltralimit := U.measure_class_eq_ultralimit
  bdd := ⟨C, .of_forall hC⟩
end FiniteRankModel.UltraLimit

end AuxiliaryTheory
