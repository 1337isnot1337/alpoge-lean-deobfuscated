/- Reading edition
Defines a shear adding an integer multiple of each lower coordinate to its upper partner
and proves that negating the multiplier gives a balanced inverse.
-/

module

public import P.Zeta.A.ActionCloseness

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility

open AuxiliaryTheory.PrimeCoordinates

abbrev Box {σ : Type} (q : σ → ℕ) : Type := ∀ α, ZMod (q α)

abbrev PairDecomposition (Pl Rest σ : Type) : Type := (Pl × Fin 2) ⊕ Rest ≃ σ

namespace PairDecomposition

variable {Pl Rest σ : Type} (e : PairDecomposition Pl Rest σ)

def up (π : Pl) : σ := e (Sum.inl (π, 0))

def lo (π : Pl) : σ := e (Sum.inl (π, 1))

def isLower (α : σ) : Prop := ∃ π, e.lo π = α

def IsUpperIndex (α : σ) : Prop := ∃ π, e.up π = α

variable {q : σ → ℕ}

def shear5 (v : ℤ) (X : Box q) : Box q := fun α =>
  match e.symm α with
  | Sum.inl (π, i) =>
      if i = 0 then X α + (((v * ((X (e.lo π)).val : ℤ) : ℤ)) : ZMod (q α)) else X α
  | Sum.inr _ => X α

theorem shear_up (v : ℤ) (X : Box q) (π : Pl) :
    e.shear5 v X (e.up π) = X (e.up π) + (((v * ((X (e.lo π)).val : ℤ) : ℤ)) : ZMod (q (e.up π))) := by
  simp [shear5, up]

theorem shear_lo (v : ℤ) (X : Box q) (π : Pl) : e.shear5 v X (e.lo π) = X (e.lo π) := by
  simp [shear5, lo]

theorem shear_rest (v : ℤ) (X : Box q) (j : Rest) : e.shear5 v X (e (Sum.inr j)) = X (e (Sum.inr j)) := by
  simp [shear5]

theorem shear_neg_shear2 (v : ℤ) (X : Box q) : e.shear5 (-v) (e.shear5 v X) = X := by
  funext α
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, i⟩ | j
  · fin_cases i
    · show e.shear5 (-v) (e.shear5 v X) (e.up π) = X (e.up π)
      rw [shear_up, shear_up, shear_lo]
      push_cast
      ring
    · show e.shear5 (-v) (e.shear5 v X) (e.lo π) = X (e.lo π)
      rw [shear_lo, shear_lo]
  · rw [shear_rest, shear_rest]

theorem shear_shear_neg (v : ℤ) (X : Box q) : e.shear5 v (e.shear5 (-v) X) = X := by
  have h := e.shear_neg_shear2 (-v) X
  rwa [neg_neg] at h

def shearMatrix (v : ℤ) : Box q ≃ Box q where
  toFun := e.shear5 v
  invFun := e.shear5 (-v)
  left_inv := e.shear_neg_shear2 v
  right_inv := e.shear_shear_neg v

theorem shear_matrix_of_not_upper (v : ℤ) (X : Box q) (α : σ) (hα : ¬ e.IsUpperIndex α) : e.shearMatrix v X α = X α := by
  show e.shear5 v X α = X α
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, i⟩ | j
  · fin_cases i
    · exact absurd ⟨π, rfl⟩ hα
    · exact e.shear_lo v X π
  · exact e.shear_rest v X j

theorem shear_matrix_up (v : ℤ) (X : Box q) (π : Pl) :
    e.shearMatrix v X (e.up π) = X (e.up π) + (((v * ((X (e.lo π)).val : ℤ) : ℤ)) : ZMod (q (e.up π))) :=
  e.shear_up v X π

theorem shear_matrix_balanced [Fintype σ] [DecidableEq σ] [∀ α, NeZero (q α)] (v : ℤ) :
    isBalancedMap (e.shearMatrix (q := q) v) :=
  uniform_fibers_equiv _

end PairDecomposition

end ZetaTheory.WeightedStepFiberCompatibility
