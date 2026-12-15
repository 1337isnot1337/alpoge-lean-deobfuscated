/- Reading edition
States that adic limits of Galois actions at a point are unique, have rational centralizer
fixed vectors, and act semisimply with every invariant subspace admitting an invariant
complement.
-/

import P.PureShimura.A.ArithmeticPeriodDomainDatum

set_option autoImplicit false
noncomputable section
namespace PureShimura2
open Matrix

variable (ℓ : ℕ) [Fact ℓ.Prime]

def HasTaggedMatrixLimit {n : ℕ} (u : ℕ → SquareMatrix n ℤ) (g : SquareMatrix n ℚ_[ℓ]) : Prop := ∀ (j : ℕ) i k, ‖g i k - u (ℓ ^ j) i k‖ ≤ (ℓ : ℝ) ^ (-(j : ℤ))

def Datum2.ThetaFamilyData.rho2 {D : Datum2} (C : D.ThetaFamilyData) (s : Finset ℂ) (y : Vec2 D.n ℝ) : Set (SquareMatrix D.n ℚ_[ℓ]) :=
  {g | ∃ σ u, (∀ z ∈ s, σ z = z) ∧ C.GaloisCompatibleData σ y y u ∧ HasTaggedMatrixLimit ℓ u g}

def PreservesSubmodule {n : ℕ} {K : Type} [Field K] (H : Set (SquareMatrix n K)) (W : Submodule K (Vec2 n K)) : Prop := ∀ g ∈ H, ∀ w ∈ W, g *ᵥ w ∈ W

def MonodromySemisimplicity : Prop := Nonempty Scheme2 ∧ ∀ (S : Scheme2) (D : Datum2) (ℓ : ℕ) [Fact ℓ.Prime], ∀ y ∈ D.X,
  (∃ s : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∃! g, ∃ u, (S.C D).GaloisCompatibleData σ y y u ∧ HasTaggedMatrixLimit ℓ u g) ∧ ∀ s,
    (∀ a, (∀ g ∈ (S.C D).rho2 ℓ s y, g *ᵥ a = a) ↔
      a ∈ Submodule.span ℚ_[ℓ] ((fun b i => (b i : ℚ_[ℓ])) '' {b : Vec2 D.n ℚ | ad D.L ℝ y *ᵥ countable_algebraicClosure_rat b = 0})) ∧
    ∀ W, PreservesSubmodule ((S.C D).rho2 ℓ s y) W → ∃ W', IsCompl W W' ∧ PreservesSubmodule ((S.C D).rho2 ℓ s y) W'

end PureShimura2
