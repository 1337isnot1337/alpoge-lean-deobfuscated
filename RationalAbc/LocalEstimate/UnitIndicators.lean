import RationalAbc.LocalEstimate.RankDefects
import RationalAbc.FixedVectors

/-!
# Why the squared distance of unit filtrations is a rank gap

Use the indicator of X, with value ⊤ up to level 0, X on (0,1] and ⊥
afterwards. Reduction commutes with every step. Its preservation of ⊤
follows from exhaustivity, and preservation of ⊥ follows from rank.
Thus the reduction of this indicator is the indicator of the reduction.
The squared distance between local indicators measures their rank distance.

This supplies the unit-filtration interface of the fixed-vector argument
at P.M86149:20–27,139–145 and P.M15248:123–149. The global indicator
and the action on subspaces with its equivariance remain inputs.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open LinearSystems LinearSystems.LatticeFiltration Preliminary
namespace PrimeGeometry.Estimates.PrimeArithmetic.UnitSpaces

local instance (P : Nat.Primes) : Fact (P : ℕ).Prime := ⟨P.property⟩

variable {A : PrimeArithmetic} (U : A.UnitSpaces)

/-- One global filtration suffices to test that reduction preserves ⊤. -/
theorem red_top (P : Nat.Primes) (y : A.Global) : U.red P ⊤ = ⊤ := by
  apply top_unique
  have h : (⨆ u, (A.reduce P y).step u) ≤ U.red P ⊤ := by
    apply iSup_le
    intro u
    rw [← U.step_eq]
    exact (U.red P).monotone le_top
  rwa [(A.reduce P y).top] at h

structure IndicatorAction where
  unit : U.space → A.Global
  step_unit : ∀ X u, U.step (unit X) u = (indicatorFiltration X).step u
  symmetry : Type
  reindex : symmetry → A.arithmetic.Ω → A.arithmetic.Ω
  move : ∀ P, symmetry → ((A.W P).M.Sub Unit ≃o (A.W P).M.Sub Unit)
  preserves : ∀ P g X, val (move P g X) = val X
  equivariant : ∀ P (g : symmetry) {n : ℕ} (ζ : PrimeFamily A.W P n)
    (κ : ℝ), A.arithmetic.exactFamily P (n := n) ζ κ →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → A.arithmetic.Ω → ZMod ((P : ℕ) ^ n)) a,
      A.arithmetic.uniform (fun ω α => E α ω) → ∀ t,
        move P g ((ζ E a).step t) = (ζ (fun α => E α ∘ reindex g) a).step t

namespace IndicatorAction
variable {U} (D : U.IndicatorAction)

theorem reduce_unit (P : Nat.Primes) (X : U.space) :
    A.reduce P (D.unit X) = indicatorFiltration (U.red P X) := by
  rw [← map_indicator (U.red P) (U.rank_eq P) (U.red_top P (D.unit X))]
  apply LatticeFiltration.ext
  funext u
  rw [step_map, ← D.step_unit, U.step_eq]

def moveStep (P : Nat.Primes) (g : D.symmetry) :
    (A.W P).M.Sub Unit →o (A.W P).M.Sub Unit :=
  ⟨D.move P g, (D.move P g).monotone⟩

def unitFiltrations : Selection.IntegerFrame.UnitFiltrations U.reduction where
  globalUnit := D.unit
  fibreUnit P := indicatorFiltration (L := (A.W P).M.Sub Unit)
  distance_sq P X Y :=
    (congrArg (fun v => dist v (indicatorFiltration (L := (A.W P).M.Sub Unit) Y) ^ 2)
      (D.reduce_unit P X)).trans (dist_indicator_sq (L := (A.W P).M.Sub Unit) (U.red P X) Y)
  Symmetry := D.symmetry
  reindex := D.reindex
  act P g := mapPreserving (D.moveStep P g) (D.preserves P g) (map_top (D.move P g))
  onSpace P g := D.move P g
  sup P g X Y := (D.move P g).map_sup X Y
  inf P g X Y := (D.move P g).map_inf X Y
  unit_eq P g X := map_indicator (D.moveStep P g) (D.preserves P g) (map_top (D.move P g)) X
  step_eq _ _ _ _ := rfl
  equivariant := by
    intro P g n ζ κ hζ σ _ _ E a hE
    apply LatticeFiltration.ext
    exact funext (D.equivariant P g ζ κ hζ E a hE)

end IndicatorAction
end PrimeGeometry.Estimates.PrimeArithmetic.UnitSpaces
end RationalAbcReading.LocalGeometry
