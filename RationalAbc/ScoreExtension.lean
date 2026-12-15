import RationalAbc.ProjectiveScore
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Scores after a field extension

An embedding preserves root multiplicity at every finite point and
the degree defect at infinity. Thus the mapped pair gets the same
local score, including the case of a zero target equation. This proves
invariance for a fixed pair. Optimality among all pairs over the
larger field requires the basis argument in ScoreCharts.

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M57807.
-/

open Polynomial
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveScore.Homogeneous

variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k')

-- Project 11 · P.M57807 · lines 13–23
theorem pairDegree_map (f g : k[X]) : pairDegree (f.map φ) (g.map φ) = pairDegree f g := by
  simp [pairDegree]

theorem targetEquation_map (l : OnePoint k) (f g : k[X]) : targetEquation (l.map φ) (f.map φ) (g.map φ) = (targetEquation l f g).map φ := by
  cases l <;> simp [targetEquation]

theorem pointOrder_map (b : OnePoint k) (D : ℕ) (q : k[X]) : pointOrder (b.map φ) D (q.map φ) = pointOrder b D q := by
  cases b
  · simp [pointOrder]
  · exact (eq_rootMultiplicity_map φ.injective _).symm

-- Project 11 · P.M57807 · lines 24–33
theorem localScore_map (a : ℕ) (b l : OnePoint k) (f g : k[X]) :
    localScore a (b.map φ) (l.map φ) (f.map φ) (g.map φ) = localScore a b l f g := by
  by_cases h₀ : targetEquation l f g = 0 <;> simp [localScore, pairDegree_map, targetEquation_map, pointOrder_map, h₀]

theorem ratio_map (x y : k) : ratio (φ x) (φ y) = (ratio x y).map φ := by
  by_cases hx : x = 0 <;> simp [ratio, hx]

theorem projectiveMap_map (f g : k[X]) (s : OnePoint k) :
    projectiveMap (f.map φ) (g.map φ) (s.map φ) = (projectiveMap f g s).map φ := by
  cases s <;> simp [projectiveMap, pairDegree_map, ratio_map]

end RationalAbcReading.Preliminary.Exchange.ProjectiveScore.Homogeneous
