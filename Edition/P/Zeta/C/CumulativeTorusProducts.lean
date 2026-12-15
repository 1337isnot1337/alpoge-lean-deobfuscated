/- Reading edition
Defines a cumulative product of torus actions across graded pieces and the partially
scaled shear matrix, and shows cumulative products commute with dimension preserving maps.
-/

module
public import P.Zeta.G.GradingEventualProperties
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.W.WittOrbitLineSpecifications

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.TranslationTorus
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone Matrix ZetaTheory.WittFrameConstruction ZetaTheory.ProjectiveLineShells

def cumulativeTorusProduct {K : Type} [Field K] {M : FiniteRankModel.{0} K} (N : ℕ → GradingRep M) (p D : ℕ) (t : Kˣ) : ℕ → (Compatibility M)ˣ
  | 0 => 1
  | j + 1 => (N j).tor p D t ^ j * cumulativeTorusProduct N p D t j

def scaledShearMatrix {p : ℕ} [Fact p.Prime] (r : ℕ) (t : WittRing2 p) (j : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p) :=
  Matrix.of fun i l => if (l : ℕ) < j then t ^ (l : ℕ) * pascalShiftMatrix r (1 : WittRing2 p) i l else pascalShiftMatrix r (1 : WittRing2 p) i l

theorem cumulative_torus_product_map {K : Type} [Field K] {M M' : FiniteRankModel.{0} K} {Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel} (h : FiniteRankModel.PreservesDim Φ)
    (N : ℕ → GradingRep M) (p D : ℕ) (t : Kˣ) (j : ℕ) :
    Units.map (liftEndo Φ).toMonoidHom (cumulativeTorusProduct N p D t j) = cumulativeTorusProduct (fun l => (N l).map h) p D t j := by
  induction j with
  | zero => simp [cumulativeTorusProduct]
  | succ j ih =>
    simp only [cumulativeTorusProduct, map_mul, map_pow, ih]
    rw [GradingRep.map_tor (N j) h p D t]

end ZetaTheory.ProjectiveLineShells.TranslationTorus
