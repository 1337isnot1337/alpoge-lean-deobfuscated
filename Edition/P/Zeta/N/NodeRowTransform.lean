/- Reading edition
Defines the node transform on row-indexed modular vectors, either reversing each row or
applying a binomial shear, together with the row weight r − index + ρ0.
-/

module

public import P.Zeta.S.StackedFamilyDefinitions

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.Pair

open ZetaTheory.ProjectiveLineShells

variable {Φ : Type} {r : ℕ}

def nodeTransform {m : ℕ} (v : IntegralProjectivePoint) (e : Φ × Fin (r + 1) → ZMod m) : Φ × Fin (r + 1) → ZMod m :=
  match v with
  | none => fun p => e (p.1, Fin.rev p.2)
  | some u => fun p => binomialMatrix (u : ZMod m) (fun l => e (p.1, l)) p.2

def wt (ρ₀ : ℝ≥0) (α : Φ × Fin (r + 1)) : ℝ≥0 := ((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀

end ZetaTheory.Pair
