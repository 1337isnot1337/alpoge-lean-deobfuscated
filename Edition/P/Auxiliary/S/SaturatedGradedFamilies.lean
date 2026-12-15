/- Reading edition
Defines saturated families of graded subobjects, which are stable under shift-matrix
pullback, proves closure under meets, constants, coordinate changes and pullbacks, and
defines generic fibers, growth rates and degrees.
-/

module
public import P.Auxiliary.G.GradedSubspaceFamiliesSaturationPart2
import P.Auxiliary.R.ResidueClassPullbackOfGradedFamilies
import P.Auxiliary.G.GradedFamilySaturationByLinearProducts

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem StructuralData.IsShiftStable.saturation_isSaturated {a : StructuralData M} (h : a.IsShiftStable) : a.saturation2.IsSaturated2 := LinearProducts.saturation_isSaturated h
theorem StructuralData.IsSaturated2.mul {a : StructuralData M} (h : a.IsSaturated2) : a.IsShiftStable := fun α β e => by
  by_cases hNonzero : (α, β) = 0
  · simp [(Prod.mk_eq_zero.1 hNonzero).1, (Prod.mk_eq_zero.1 hNonzero).2,
      show shiftMatrix (0 : K) 0 e = 0 by ext; simp [shiftMatrix]]
  · exact SubmoduleModel.Sub.map_le_iff_le_comap2.2 (h α β e hNonzero).ge
theorem StructuralData.IsShiftStable.sup2 {a a' : StructuralData M} (h : a.IsShiftStable) (h' : a'.IsShiftStable) : StructuralData.IsShiftStable fun e => a e ⊔ a' e :=
  fun α β e => (SubmoduleModel.Sub.map_sup2 _ _ _).trans_le (sup_le_sup (h α β e) (h' α β e))
theorem StructuralData.IsSaturated2.inf2 {a a' : StructuralData M} (h : a.IsSaturated2) (h' : a'.IsSaturated2) : StructuralData.IsSaturated2 fun e => a e ⊓ a' e :=
  fun α β e hNonzero => by
    rw [SubmoduleModel.Sub.comap_inf2, h α β e hNonzero, h' α β e hNonzero]
theorem StructuralData.isSaturated_const (S : M.Sub Unit) : StructuralData.IsSaturated2 fun e => productSub fun _ : Fin e => S :=
  LinearProducts.isSaturated_const S
theorem StructuralData.IsShiftStable.pushforward2 {N : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M N) {a : StructuralData M} (h : a.IsShiftStable) :
    StructuralData.IsShiftStable fun e => d.inducedMap (Fin e) (a e) :=
  fun α β e => (d.map_le _ _).trans ((d.inducedMap _).mono (h α β e))
theorem StructuralData.IsSaturated2.hom {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel) {a : StructuralData M} (h : a.IsSaturated2) :
    StructuralData.IsSaturated2 (M := N) fun e => φ.app (Fin e) (a e) := fun α β e hNonzero =>
  (φ.comapComm _ _).symm.trans (congrArg _ (h α β e hNonzero))
theorem StructuralData.IsSaturated2.changeCoordinates (γ : GL (Fin 2) K) {a : StructuralData M} (h : a.IsSaturated2) :
    StructuralData.IsSaturated2 fun e => (a e).map (symPowMatrix (γ : Matrix (Fin 2) (Fin 2) K) e) :=
  LinearProducts.is_saturated_map_symPow γ h
theorem StructuralData.IsSaturated2.pull (Λ : FrobeniusData K) {a : StructuralData M} (h : a.IsSaturated2) : (a.pull Λ.q).IsSaturated2 :=
  Truncation.is_saturated_pull Λ h

@[ext] structure SaturatedFamily (M : FiniteRankModel.{0} K) where
  b : StructuralData M
  sat : b.IsSaturated2

namespace SaturatedFamily
instance : PartialOrder (SaturatedFamily M) := PartialOrder.lift SaturatedFamily.b fun _ _ => SaturatedFamily.ext
theorem le_iff_pointwise {𝔟 otherFamily4 : SaturatedFamily M} : 𝔟 ≤ otherFamily4 ↔ ∀ e, 𝔟.b e ≤ otherFamily4.b e := Iff.rfl
def const (S : M.Sub Unit) : SaturatedFamily M := ⟨_, StructuralData.isSaturated_const S⟩
def inf2 (𝔟 otherFamily4 : SaturatedFamily M) : SaturatedFamily M := ⟨_, 𝔟.sat.inf2 otherFamily4.sat⟩
def gen (a : StructuralData M) (h : a.IsShiftStable) : SaturatedFamily M := ⟨_, h.saturation_isSaturated⟩
def join2 (𝔟 otherFamily4 : SaturatedFamily M) : SaturatedFamily M := gen _ (𝔟.sat.mul.sup2 otherFamily4.sat.mul)
def pull (Λ : FrobeniusData K) (𝔟 : SaturatedFamily M) : SaturatedFamily M := ⟨_, 𝔟.sat.pull Λ⟩
def hom {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel) (𝔟 : SaturatedFamily M) : SaturatedFamily N := ⟨_, 𝔟.sat.hom φ⟩
def changeCoordinates (γ : GL (Fin 2) K) (𝔟 : SaturatedFamily M) : SaturatedFamily M := ⟨_, 𝔟.sat.changeCoordinates γ⟩
def pushforward2 {N : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M N) (𝔟 : SaturatedFamily M) : SaturatedFamily N := gen _ (𝔟.sat.mul.pushforward2 d)

variable (𝔟 otherFamily4 : SaturatedFamily M)
def eval2 (p : K × K) : M.Sub Unit := ⨆ e, (𝔟.b e).map (evalRow p e)
def growthRate : ℝ := ⨆ e, (FiniteRankModel.size2 (𝔟.b (e + 1)) - FiniteRankModel.size2 (𝔟.b e))
def HasFiniteDegree : Prop := BddAbove (Set.range fun e : ℕ => e * 𝔟.growthRate - FiniteRankModel.size2 (𝔟.b e))
def degree4 : ℝ := ⨆ e : ℕ, (e * 𝔟.growthRate - FiniteRankModel.size2 (𝔟.b e))
def jets (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : M.Sub (Fin q) :=
  ⨆ e, ((𝔟.b e).comap2 (symPowMatrix g e)).map (trunc K q e)

end SaturatedFamily
end LocalModels
end AuxiliaryTheory
