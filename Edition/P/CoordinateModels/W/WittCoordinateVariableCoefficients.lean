/- Reading edition
Builds coordinate indices for Witt variables, identifies coefficients of the generic Witt
vector with variables, expresses the addition pullback of a variable, and characterises
equal truncations coefficientwise.
-/

module
public import P.CoordinateModels.W.WittPolynomialCoreDefinitions

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.AdditionPullback
open MvPolynomial

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

def mkCoord (l : ι) (i : ℕ) (h : i < dep l) : CoordIndex dep := ⟨(l, i), h⟩

theorem coord_ext {u v : CoordIndex dep} (h₁ : u.1.1 = v.1.1) (h₂ : u.1.2 = v.1.2) : u = v := by
  obtain ⟨⟨a, i⟩, _⟩ := u; obtain ⟨⟨b, j⟩, _⟩ := v
  obtain rfl : a = b := h₁; obtain rfl : i = j := h₂; rfl

theorem wittVariables_coeff {l : ι} {i : ℕ} (h : i < dep l) :
    (wittVariables p dep K l).coeff i = X (mkCoord l i h) := by
  unfold wittVariables; exact dite_eq_left h

theorem witt_variable_coeff_of_lt (v : CoordIndex dep) : (wittVariables p dep K v.1.1).coeff v.1.2 = X v := by
  unfold wittVariables; exact dite_eq_left v.2

variable [Fact p.Prime]

theorem additionPullback_X_eq_coeff_sum (v : CoordIndex dep) :
    wittAdditionPullback p dep K (X v) =
      (WittVector.map (C : CoordPolynomial K dep →+* CoordPolynomial (CoordPolynomial K dep) dep) (wittVariables p dep K v.1.1) +
        wittVariables p dep (CoordPolynomial K dep) v.1.1).coeff v.1.2 := by
  simp [wittAdditionPullback, ev, CoordinateFamily.map]

theorem truncate_eq_iff_coeff {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  simp only [TruncatedWittVector.ext_iff, WittVector.coeff_truncate, Fin.forall_iff]

end AuxiliaryTheory.CoordinateModels.WittPolynomials.AdditionPullback
