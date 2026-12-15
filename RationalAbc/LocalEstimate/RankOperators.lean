import RationalAbc.LocalEstimate.PowerFiltrations
import RationalAbc.LocalEstimate.SpectralRank
import RationalAbc.LocalEstimate.TraceModel

/-!
# Operator rank and the subspaces cut out by projectors

Archive P.M09775. The rank of an endomorphism is the length of its
image on the unit coordinate. Mutually annihilating idempotents have
disjoint images, so the rank of their sum is the sum of their ranks.
On a finite power, changing the operator from f to g changes the
image of any subspace by at most twice the number of coordinates
times the rank of f − g in the lattice metric.

SpectralRank gives the elementary rank bounds and summation theorem.
TraceModel supplies the measurable family of cell projectors. The
mean-zero assumption in the splitting criterion below is retained
from the archive, although the general criterion already suffices.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open RationalAbcReading.Lifts
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

namespace ValuedSpace
variable {R : Type} [CommRing R] {M : ValuedSpace.{u} R} {ι : Type} [Fintype ι]
open MetricCone
theorem exists_projector_for_opposite_steps {x x' : M.UnitFiltration} (h : LatticeFiltration.IsOpposite x x') (a : ℝ) (ha : x.distribution {a} = 0) :
    ∃ e : M.toSubmoduleModel.endomorphismAlgebra, e * e = e ∧ SubmoduleModel.Sub.mapEnd e ⊤ = x.step a ∧ SubmoduleModel.Sub.mapEnd (1 - e) ⊤ = x'.step (-a) :=
  SubmoduleModel.exists_projector_of_isCompl (h.isCompl_of_no_atom ha)

theorem cancelsOnIndicator_iff_split_of_mean_zero {x x' : M.UnitFiltration} (h : LatticeFiltration.IsOpposite x x') (_hm : x.firstMoment = 0) (S : M.Sub Unit) : LatticeFiltration.CancelsOnIndicator x x' S ↔
    ∀ a, x.distribution {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := h.cancelsOnIndicator_iff_split S

/-- The image of the sum is the join and the two images have infimum bottom. -/
theorem operatorRank_add_orthogonal {e e' : M.toSubmoduleModel.endomorphismAlgebra} (he : e * e = e) (he' : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) : operatorRank (e + e') = operatorRank e + operatorRank e' := by
  obtain ⟨sup, inf⟩ := Endomorphisms.disjoint_idempotent_images (ι := Unit) he he' h h'
  rw [operatorRank, operatorRank, operatorRank, ← length_modular, ← sup, inf, dim_bot, add_zero]

theorem latticeDistance_mapEnd_le (f g : M.toSubmoduleModel.endomorphismAlgebra) (S : M.Sub ι) :
    ValuedLattice.latticeDistance (S.mapEnd f : M.Sub ι) (S.mapEnd g) ≤ 2 * Fintype.card ι * operatorRank (f - g) := by
  have h₁ : _ ≤ _ * operatorRank (f - g) := Endomorphisms.relative_image_bound f g S
  have h₂ : _ ≤ _ * operatorRank (g - f) := Endomorphisms.relative_image_bound g f S
  rw [← neg_sub, operatorRank_neg] at h₂
  rw [ValuedLattice.distance_eq_sum]
  linarith

theorem exists_operator_limit (f : ℕ → M.toSubmoduleModel.endomorphismAlgebra)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, subspaceLength (SubmoduleModel.Sub.mapEnd (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.toSubmoduleModel.endomorphismAlgebra, Tendsto (fun n => subspaceLength (SubmoduleModel.Sub.mapEnd (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) :=
  Endomorphisms.exists_limit_in_rank f h

theorem exists_length_hom_of_unit (f : M.toSubmoduleModel.endomorphismAlgebraˣ) :
    ∃ φ : M.toSubmoduleModel.Hom M.toSubmoduleModel, PreservesLength φ ∧ ∀ ι [Fintype ι] A, φ.app ι A = A.mapEnd f.1 := by
  obtain ⟨φ, hφ⟩ := SubmoduleModel.exists_hom_of_unit f
  have inj : Function.Injective f.1.1 :=
    Function.LeftInverse.injective fun w => LinearMap.congr_fun (congrArg Subtype.val f.inv_mul) w
  exact ⟨φ, fun ι _ A => by rw [hφ, Endomorphisms.length_mapEnd_of_injective inj], hφ⟩

theorem cancelsOnIndicator_generated {x x' : M.UnitFiltration} (h : LatticeFiltration.IsOpposite x x') {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, LatticeFiltration.CancelsOnIndicator x x' U)
    {S : M.Sub ι} (hS : SubmoduleModel.Generated 𝒰 ι S) : LatticeFiltration.CancelsOnIndicator (powerFiltration ι x) (powerFiltration ι x') S := Endomorphisms.cancelsOnIndicator_generated h h𝒰 hS

theorem powerFiltration_unit (x : M.UnitFiltration) : powerFiltration Unit x = x := Endomorphisms.powerFiltration_unit x
end ValuedSpace

end LinearSystems
end RationalAbcReading.LocalGeometry
end
