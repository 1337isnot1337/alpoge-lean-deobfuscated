/- Reading edition
Defines expansion conditions for functions and polynomial coefficients, subgroups of ring
multiples, residue class q-series, multiplication matrices, and scaled Fricke functions.
-/

module
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane

def HasQExpansionIn (N : ℕ) (I : AddSubgroup ℂ) (f : ℍ → ℂ) : Prop :=
  ∃ (A : ℕ) (β : ℕ → ℂ), (∀ n, β n ∈ I) ∧ HasShiftedQExpansion N A f β

def multipleSubgroup (S : Subring ℂ) (l : ℕ) : AddSubgroup ℂ where
  carrier := {x | ∃ c ∈ S, x = l * c}
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, S.add_mem ha hb, by ring⟩
  zero_mem' := ⟨0, S.zero_mem, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨-a, S.neg_mem ha, by ring⟩

def HasCoeffQExpansionsIn {σ : Type*} (N : ℕ) (I : AddSubgroup ℂ) (P : ℍ → MvPolynomial σ ℂ) : Prop :=
  ∀ m, HasQExpansionIn N I fun τ => (P τ).coeff m

noncomputable def residueClassQSeries (N A l r : ℕ) (c : ℕ → ℂ) (τ : ℍ) : ℂ :=
  (Function.Periodic.qParam N τ ^ A)⁻¹ * ∑' s, c (l * s + r) * Function.Periodic.qParam N τ ^ s

def twistedShiftMatrix {R : Type*} [CommRing R] (l : ℕ) (t : R) : Matrix (Fin l) (Fin l) R :=
  Matrix.of fun s i => if (s : ℕ) = i + 1 then 1 else if (s : ℕ) = 0 ∧ (i : ℕ) + 1 = l then t else 0

def twistedCirculantMatrix {R : Type*} [CommRing R] (l : ℕ) (t : R) (g : Fin l → R) :
    Matrix (Fin l) (Fin l) R :=
  ∑ r, g r • twistedShiftMatrix l t ^ (r : ℕ)

noncomputable def scaledFrickeFunction (k : Fin 3) (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  frickeScale k p * frickeFunction k p v τ

end ArithmeticResults
