/- Reading edition
Defines independence of generated subspace families by multiplicativity of dimension on
row products, and proves that generic fibers of support filtrations are additive for sums
of independent configurations.
-/

module
public import P.Auxiliary.S.SupportFiltrationTransformationsPart2
public import P.Auxiliary.G.GaussianFiltrationModelAxiomsPart2
import P.Auxiliary.G.GradedProductCompatibility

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
    FiniteRankModel.size2 (M := M) (S.vectorTimesRow T) = FiniteRankModel.size2 S * FiniteRankModel.size2 T
theorem add [Infinite K] {𝒰 𝒰' : Set (M.Sub Unit)} (h : Indep 𝒰 𝒰') (E E' E'' : Data2 M k)
    (hE : ∀ v a, SubmoduleModel.Generated 𝒰 Unit ((E.z v).step a)) (hRenamed : ∀ v a, SubmoduleModel.Generated 𝒰' Unit ((E'.z v).step a))
    (hg : E'.g = E.g ∧ E''.g = E.g) (hz : ∀ v, E''.z v = E.z v ⊞₂ E'.z v) (p : K × K) (hp : p ≠ 0) :
    E''.supportFiltration.eval2 p = E.supportFiltration.eval2 p ⊞₂ E'.supportFiltration.eval2 p := by
  let D : Data2 M k := ⟨E''.g, E''.det, E''.pairwise_first_rows_independent, E''.z, fun v => E.R v + E'.R v,
    fun v => by rw [hz v]; exact (E.int v).box (E'.int v)⟩
  have hs : FiltrationTheory2.ProductCompatibility 𝒰 𝒰' E E' D :=
    { prod := fun _ _ _ _ S T hS hT => h S T hS hT, word := hE, stepGenerated := hRenamed, g' := hg.1, g'' := hg.2,
      z := hz, R := fun _ => rfl }
  simpa [hs.add hp] using support_genericFiber_reindex_translate D E'' (.refl _) 0 (fun _ => ⟨1, by simp [D]⟩) (fun _ => by simp [D])
    (fun w hw => absurd ⟨w, rfl⟩ hw) p 1 one_ne_zero
end LocalModels
end AuxiliaryTheory
