/- Reading edition
Constructs a rational tangent system with no equations or parameters, verifies size zero
and height one, and proves regularity at every point.
-/

import P.Arithmetic.R.RecursiveTangentDescentHeightBounds

namespace ArithmeticCore.FixedDegree2
open ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.UniformExplicitBoundsForm

namespace TrivialSystemExists

private noncomputable def trivialTangentSystem (d : ℕ) : RationalPolynomialData (Fin d) 0 :=
  RationalPolynomialData.mk Empty Empty.elim d (Function.Embedding.refl _) (fun _ => 0) Fin.elim0

private theorem mem_map_trivialSystem (d : ℕ) (i : Fin d) :
    i ∈ Finset.map (trivialTangentSystem d).e Finset.univ := by
  simp only [trivialTangentSystem, Finset.mem_map]
  exact ⟨i, Finset.mem_univ i, rfl⟩

private theorem trivialSystem_size_zero (d : ℕ) : (trivialTangentSystem d).Size2 0 := by
  refine ⟨(Fintype.card_eq_zero : Fintype.card Empty = 0).le, fun _ => ?_, fun i => Fin.elim0 i⟩
  simp [trivialTangentSystem, Bounded2]

private theorem height_empty_eq_one (k : Type) [Field k] [NumberField k] (c : Empty → k) :
    height2 c = 1 := by
  simp [height2]

private theorem trivialSystem_solves (k : Type) [Field k] (d : ℕ) (c : (trivialTangentSystem d).γ → k)
    (a : Fin d → k) : isRegularAtPoint (trivialTangentSystem d) c a := by
  refine ⟨fun i hi => absurd (mem_map_trivialSystem d i) hi, fun v hWitness _ => funext fun l => hWitness l (mem_map_trivialSystem d l)⟩

end TrivialSystemExists

open TrivialSystemExists in
theorem trivial_system_exists : TrivialSystemExists := fun k _ _ d =>
  ⟨trivialTangentSystem d, Empty.elim, rfl, trivialSystem_size_zero d, height_empty_eq_one k _, trivialSystem_solves k d _⟩

end ArithmeticCore.FixedDegree2
