/- Reading edition
For cone input data, defines filtrations with all steps basic, and shows this is preserved
by translation, discretization and truncation and admits finite‑range approximations
within any ε.
-/

module

public import P.AuxiliaryBounds.F.FrobeniusLiftIntersectionDimension
public import P.Auxiliary.F.FiltrationSupportAndDensity
public import P.Auxiliary.B.BoxSumAndMonotoneReparametrization

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.CenteredFiltrations
open AuxiliaryTheory Filter Topology

def TakesBasicValues (A : ArithmeticModel) (y : A.M.F) : Prop := ∀ c, y.step c ∈ A.basicSubs

theorem basic_valued_of_adapted2 {A : ArithmeticModel} {x : PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted) : TakesBasicValues A (A.F x) :=
  fun c => ⟨x, c, hx, rfl⟩

theorem TakesBasicValues.translate2 {A : ArithmeticModel} {y : A.M.F} (h : TakesBasicValues A y) (c : ℝ) :
    TakesBasicValues A (y.translate2 c) :=
  fun a => h (a - c)

theorem TakesBasicValues.discretize {A : ArithmeticModel} {y : A.M.F} (h : TakesBasicValues A y) (δ θ : ℝ) (hδ : 0 < δ) :
    TakesBasicValues A (y.discretize δ θ hδ) :=
  fun a => h _

theorem TakesBasicValues.truncate2 {A : ArithmeticModel} {y : A.M.F} (h : TakesBasicValues A y) (R : ℝ≥0) : TakesBasicValues A (y.truncate2 R) := by
  intro a
  show (if a ≤ -(R : ℝ) then ⊤ else if a ≤ (R : ℝ) then y.step a else ⊥) ∈ A.basicSubs
  split_ifs
  · exact A.top_mem_basicSubs
  · exact h a
  · exact A.bot_mem_basicSubs

theorem exists_finite_step_approx2 {A : ArithmeticModel} (hm : mass2 (A.M.Sub Unit) = 1) {y : A.M.F} (h : TakesBasicValues A y) {ε : ℝ}
    (hε : 0 < ε) : ∃ y' : A.M.F, (Set.range y'.step).Finite ∧ TakesBasicValues A y' ∧ dist y y' < ε := by
  have hδ : 0 < ε / 2 := by positivity
  obtain ⟨n, hn⟩ := ((tendsto_order.1 (Filtration2.tendsto_dist_truncate (y.discretize (ε / 2) 0 hδ))).2 (ε / 2) hδ).exists
  refine ⟨(y.discretize (ε / 2) 0 hδ).truncate2 n, Filtration2.discretize_truncate_finite_range y 0 hδ n, (h.discretize _ _ _).truncate2 _, ?_⟩
  have h1 : dist y (y.discretize (ε / 2) 0 hδ) ≤ ε / 2 := by
    simpa [hm] using Filtration2.dist_discretize_le (θ := 0) hδ y
  calc dist y ((y.discretize (ε / 2) 0 hδ).truncate2 n)
      ≤ dist y (y.discretize (ε / 2) 0 hδ) + dist (y.discretize (ε / 2) 0 hδ) ((y.discretize (ε / 2) 0 hδ).truncate2 n) :=
        dist_triangle _ _ _
    _ < ε := by linarith

end ZeroEstimates.CenteredFiltrations
