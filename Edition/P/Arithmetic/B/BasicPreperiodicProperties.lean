/- Reading edition
States homogeneity and nonvanishing of the lift, invariance of preperiodicity under
scaling and iteration, and a count bound from an affine set containing preperiodic
parameters.
-/

module
public import P.Arithmetic.B.BinaryFormDynamicsDefinitions

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

open MvPolynomial

def LiftHomogeneous : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : HomogeneousMap2 F δ) (a : F) (x : Fin 2 → F), f.lift (a • x) = a ^ δ • f.lift x

def LiftNonvanishing : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : HomogeneousMap2 F δ) (x : Fin 2 → F), x ≠ 0 → f.lift x ≠ 0

def PreperiodicScaleInvariant : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : HomogeneousMap2 F δ) (a : F) (x : Fin 2 → F), a ≠ 0 →
    (f.isPreperiodic (a • x) ↔ f.isPreperiodic x)

def PreperiodicForwardInvariant : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : HomogeneousMap2 F δ) (x : Fin 2 → F), f.isPreperiodic x → f.isPreperiodic (f.lift x)

def BoundFromAffineCount : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : HomogeneousMap2 F δ) (S : Set F) (B : ℕ),
    {t : F | f.isPreperiodic ![t, 1]} ⊆ S → S.encard ≤ B → f.preperiodicCountAtMost (B + 1)

end ArithmeticCore.UniformDegreeBound2
