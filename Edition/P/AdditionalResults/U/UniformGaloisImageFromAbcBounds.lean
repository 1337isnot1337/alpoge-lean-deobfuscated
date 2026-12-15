/- Reading edition
Defines explicit height inequalities and full, special linear, normalizer and cyclic
Galois image conditions for elliptic curves without complex multiplication, and states
that the inequality yields uniform image bounds.
-/

module
public import Mathlib

@[expose] public section

open NumberField IsDedekindDomain Module WeierstrassCurve Height Matrix Real
open scoped Classical MatrixGroups

namespace GaloisImages2

def ArithBounds (A E : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 → logHeight₁ x ≤ 12 / 11 *
    (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
      log (Ideal.absNorm v.asIdeal)) +
    A * (log |(discr F : ℝ)| + finrank ℚ F * (1 + log (finrank ℚ F)) ^ E)

variable {F : Type} [Field F]

abbrev AlgClosurePoints (W : WeierstrassCurve F) := (W.baseChange (AlgebraicClosure F)).toAffine.Point

noncomputable def act2 (W : WeierstrassCurve F) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    AlgClosurePoints W →+ AlgClosurePoints W :=
  Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)

def WithoutComplexMultiplication2 (W : WeierstrassCurve F) : Prop :=
  ∀ (σ : F →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 → ∀ α : ℂ,
    (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n

def ContainsSpecialLinear2 (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e : (Fin 2 → ZMod p) →+ AlgClosurePoints W, Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
    ∀ g : SL(2, ZMod p), ∃ σ, ∀ v, act2 W σ (e v) = e (g.1 *ᵥ v)

def Full2 (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e : (Fin 2 → ZMod p) →+ AlgClosurePoints W, Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
    ∀ g : GL (Fin 2) (ZMod p), ∃ σ, ∀ v, act2 W σ (e v) = e (g.1 *ᵥ v)

def HasNormalizerImage (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ (e : (Fin 2 → ZMod p) →+ AlgClosurePoints W) (φ : Matrix (Fin 2) (Fin 2) (ZMod p)), Function.Injective e ∧
    φ.trace = 0 ∧ φ.det ≠ 0 ∧ ∀ σ, ∃ M, (∀ v, act2 W σ (e v) = e (M *ᵥ v)) ∧ (M * φ = φ * M ∨ M * φ = -(φ * M))

def hasStableCyclicSubgroup (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ T : AlgClosurePoints W, addOrderOf T = p ∧ ∀ σ, act2 W σ T ∈ AddSubgroup.zmultiples T

def Uniform3 (c : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic], WithoutComplexMultiplication2 W → ∀ p : ℕ, p.Prime →
    (c * finrank ℚ F ^ 4 < p → ContainsSpecialLinear2 W p ∧ (¬(p : ℤ) ∣ discr F → Full2 W p)) ∧
      (c * finrank ℚ F ^ 2 < p → (ContainsSpecialLinear2 W p ∨ hasStableCyclicSubgroup W p) ∧ ¬HasNormalizerImage W p)

def UniformBoundStatement5 : Prop := ∀ A E : ℕ, ArithBounds A E → Uniform3 ((A + E + 10 ^ 80) ^ (10 ^ 10 * (E + 4)))

end GaloisImages2
