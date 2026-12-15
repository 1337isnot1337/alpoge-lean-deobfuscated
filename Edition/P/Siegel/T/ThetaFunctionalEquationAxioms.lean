/- Reading edition
Defines abstract theta-like coefficient families satisfying additive character, evenness,
quasi-periodicity and Riemann quartic relations, together with nonvanishing, primitivity,
growth and inertia conditions relative to a valuation.
-/

import P.Siegel.S.SiegelThetaAndLieDomainFoundations

set_option autoImplicit false

noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix
variable {g : ℕ}

abbrev AuxVar2 (g : ℕ) := SymplecticIndex g → ℤ
def toFamily2 (a b : AuxVar2 g) : ℤ := a ⬝ᵥ J (Fin g) ℤ *ᵥ b
def basisThreePointLimit (m : SymplecticIndex g → Fin 2) : AuxVar2 g := fun i => ((m i : ℕ) : ℤ)
def signMatrix (n : AuxVar2 g) : ℤ := ∑ j, n (.inl j) * n (.inr j)

structure Scheme2 {F : Type} [CommRing F] (h : ℤ) (ζ : ℤ → F) (u : AuxVar2 g → F) : Prop where
  z0 : ζ 0 = 1
  map_add_mul2 : ∀ a b, ζ (a + b) = ζ a * ζ b
  zetaFourSq : ζ (4 * h ^ 2) = -1
  even : ∀ a, u (-a) = u a
  remaining_condition : ∀ a n, u (a + (2 * h) • n) = ζ (4 * h ^ 2 * signMatrix n + 2 * h * toFamily2 n a) * u a
  exists_complex_compatible_form : ∃ s : (SymplecticIndex g → Fin 2) → ℤ, ∀ a b c d y : AuxVar2 g, a + b + c + d + (2 : ℤ) • y = 0 →
    2 ^ g * (u a * u b * u c * u d) = ∑ m : SymplecticIndex g → Fin 2, ζ (4 * h ^ 2 * s m + 2 * h * toFamily2 y (basisThreePointLimit m)) *
      (u (a + y + h • basisThreePointLimit m) * u (b + y + h • basisThreePointLimit m) * u (c + y + h • basisThreePointLimit m) * u (d + y + h • basisThreePointLimit m))
def arithmeticSubgroup {F : Type} [CommRing F] (h : ℤ) (u : AuxVar2 g → F) : Prop := ∀ a, ∃ m : AuxVar2 g, u (a + h • m) ≠ 0
def HasExactLevel {F : Type} [CommRing F] (l : ℤ) (ζ : ℤ → F) : Prop := ∀ n : ℤ, ζ (32 * l * n) = 1 → l ∣ n
def intToComplex (h : ℕ) (n : ℤ) : ℂ := ex (n / (8 * h ^ 2))
def hShiftIndep2 (h : ℕ) (τ : CoordinateFamily g) (a : AuxVar2 g) : ℂ := exceptionRateNNReal τ fun i => (a i : ℚ) / (2 * h)
def AdaptedProfileScheme : Prop := ∀ g (h : ℕ), 0 < h → ∀ τ ∈ siegelProof g, Scheme2 h (intToComplex h) (hShiftIndep2 h τ) ∧ arithmeticSubgroup h (hShiftIndep2 h τ)

section
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ]
def Top (v : Valuation F Γ) (h : ℤ) (u : AuxVar2 g → F) (a : AuxVar2 g) : Prop := ∀ m : AuxVar2 g, v (u (a + h • m)) ≤ v (u a)
def Good (v : Valuation F Γ) (l : ℤ) (u : AuxVar2 g → F) : Prop :=
  ∀ c : AuxVar2 g, v (u (l • c)) ≤ 1 ∧ ∃ m : AuxVar2 g, v (u (l • c + (2 * l) • m)) = 1
def IsInertiaElement3 (v : Valuation F Γ) (σ : F ≃+* F) : Prop :=
  (∀ a, v (σ a) = v a) ∧ ∀ a, v a ≤ 1 → v (σ a - a) < 1
end

end Siegel2.uniformHeightOrSubspace
