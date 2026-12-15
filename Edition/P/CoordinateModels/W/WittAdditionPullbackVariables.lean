/- Reading edition
Basic facts on Witt coordinate variables, expressing the addition pullback of a variable
as a coefficient of a sum of Witt vectors and characterizing equal truncations
coefficientwise.
-/

module
public import P.CoordinateModels.W.WeightedWittCoordinatePolynomials

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.AdditionPullback
open MvPolynomial

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

def mkCoord (l : ι) (i : ℕ) (h : i < dep l) : CoordIndex dep := ⟨(l, i), h⟩

theorem coord_ext {u v : CoordIndex dep} (h₁ : u.1.1 = v.1.1) (h₂ : u.1.2 = v.1.2) : u = v :=
  Subtype.ext (Prod.ext h₁ h₂)

theorem wittVariables_coeff {l : ι} {i : ℕ} (h : i < dep l) : (wittVariables p dep K l).coeff i = X (mkCoord l i h) := by
  simp only [wittVariables, WittVector.coeff_mk, h, dite_true]
  rfl

theorem witt_variable_coeff_of_lt (v : CoordIndex dep) : (wittVariables p dep K v.1.1).coeff v.1.2 = X v :=
  wittVariables_coeff v.2

variable [Fact p.Prime]

theorem additionPullback_X_eq_coeff_sum (v : CoordIndex dep) :
    wittAdditionPullback p dep K (X v) =
      (WittVector.map (C : CoordPolynomial K dep →+* CoordPolynomial (CoordPolynomial K dep) dep) (wittVariables p dep K v.1.1) +
        wittVariables p dep (CoordPolynomial K dep) v.1.1).coeff v.1.2 :=
  aeval_X _ _

theorem truncate_eq_iff_coeff {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this
  · intro h
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i i.2

end AuxiliaryTheory.CoordinateModels.WittPolynomials.AdditionPullback
