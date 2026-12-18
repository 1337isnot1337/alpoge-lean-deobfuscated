/- Reading edition
Two families are independent if relativeDimension is multiplicative on submoduleProduct
for their generated submodules. Over an infinite field, support filtrations of
independent data with equal g add at each nonzero point under the pointwise cone sum.
-/

module

public import P.Auxiliary.S.SupportFiltrationTransformations
public import P.Auxiliary.G.GaussianFiltrationModelAxioms
import P.Auxiliary.S.SupportProductsAndEvaluation

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ}

def Indep (𝒰 𝒰' : Set (M.Sub Unit)) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), SubmoduleModel.Generated 𝒰 ι S → SubmoduleModel.Generated 𝒰' κ T →
    FiniteRankModel.relativeDimension (M := M) (S.submoduleProduct T) = FiniteRankModel.relativeDimension S * FiniteRankModel.relativeDimension T
theorem add [Infinite K] {𝒰 𝒰' : Set (M.Sub Unit)} (h : Indep 𝒰 𝒰') (E E' E'' : Data2 M k)
    (hE : ∀ v a, SubmoduleModel.Generated 𝒰 Unit ((E.z v).step a)) (hEPrime : ∀ v a, SubmoduleModel.Generated 𝒰' Unit ((E'.z v).step a))
    (hg : E'.g = E.g ∧ E''.g = E.g) (hz : ∀ v, E''.z v = E.z v ⊞₂ E'.z v) (p : K × K) (hp : p ≠ 0) :
    E''.supportFiltration.eval2 p = E.supportFiltration.eval2 p ⊞₂ E'.supportFiltration.eval2 p := by
  let D : Data2 M k :=
    { E'' with R := fun v => E.R v + E'.R v, int := fun v => hz v ▸ (E.int v).box (E'.int v) }
  have ranges : E''.supportFiltration.eval2 p = D.supportFiltration.eval2 p := by
    simpa [Filtration2.translate_zero] using support_genericFiber_reindex_translate D E'' (.refl _) 0 (fun v => ⟨1, (one_smul K _).symm⟩)
      (fun v => by simp [D, Filtration2.translate_zero]) (by simp) p 1 one_ne_zero
  exact ranges.trans (SupportProducts.ProductCompatibility.add (D := E) (D' := E') (D'' := D) ⟨@h, hE, hEPrime, hg.1, hg.2, hz, fun _ => rfl⟩ hp)
end LocalModels
end AuxiliaryTheory
