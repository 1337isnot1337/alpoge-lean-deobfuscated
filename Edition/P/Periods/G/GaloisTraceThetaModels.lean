/- Reading edition
Defines trace-weighted products of Galois conjugate theta forms, a structure packaging
theta sections with algebraic coordinates, and explicit factorial bounds used in height
estimates.
-/

import P.Periods.T.ThetaUniformizationHeightCriteria
import P.Periods.T.TraceDescentAndThetaJetData
import P.Periods.V.VanishingAlongMultiplesFromInitial
import P.Periods.E.ExplicitThetaHeightAndPeriodTransfers

namespace PeriodLatticeRealization

open Transcendence.K Matrix MvPolynomial

variable {L κ β : Type} [Field L] [NumberField L] (K : Type) [Field K] [NumberField K] [Algebra K L] {g : ℕ}

noncomputable def traceProductCoord (δ : κ → L) (p : β → L) (v : κ × ((L ≃ₐ[K] L) → β)) : K :=
  Algebra.trace K L (δ v.1 * ∏ s : L ≃ₐ[K] L, s (p (v.2 s)))

structure GaloisThetaFamily (L : Type) [Field L] [Algebra K L] (Ω : Matrix (Fin g) (Fin g) ℂ) (M N : ℕ) where
  form : (L ≃ₐ[K] L) → LayeredIndex (Fin g) N → V (Fin g) → ℂ
  isSection : ∀ s b, IsWeightedAutomorphic M Ω (N ^ 2) (form s b)
  formOne : ∀ b a, form 1 b a = trivialAbelianVariety N Ω ((N : ℝ) • a) b

variable {K} in
noncomputable def GaloisThetaFamily.trace {Ω : Matrix (Fin g) (Fin g) ℂ} {M N : ℕ} (D : GaloisThetaFamily K L Ω M N)
    (i : L →+* ℂ) (δ : κ → L) (v : κ × ((L ≃ₐ[K] L) → LayeredIndex (Fin g) N)) (a : V (Fin g)) : ℂ :=
  ∑ u : L ≃ₐ[K] L, i (u (δ v.1)) * ∏ s, D.form (u * s) (v.2 s) a

structure ThetaTraceModel (L : Type) [Field L] [Algebra K L] (g k N m : ℕ) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  a : V (Fin g)
  i : L →+* ℂ
  form : Fin m → V (Fin g) → ℂ
  z : ℕ → Fin m → K
  matrix : Matrix (LayeredIndex (Fin g) N) (Fin m) L
  factor : ℂ
  siegelProof : CellAssignment Ω
  ne_zero : k ≠ 0
  isSection : ∀ l, IsWeightedAutomorphic (2 * k) Ω (N ^ 2) (form l)
  hMatchesClass : ∀ j, LatticeDescription (i.comp (algebraMap K L)) (z j) (form · (j • a))
  scaled_form_eq : ∀ x b, trivialAbelianVariety N Ω ((N : ℝ) • x) b = factor * ∑ l, i (matrix b l) * form l x
  dense : ∀ (Q : MvPolynomial (Fin m) ℂ) n, Q.IsHomogeneous n → (∀ j : ℕ, eval (form · (j • a)) Q = 0) →
    ∀ x, eval (form · x) Q = 0

def traceModelDegreeBound (g k N d : ℕ) : ℕ := (((4 * N ^ 2 * k) ^ (2 * g)).factorial * d * 16).factorial

def heightIterationBound (g N d H : ℕ) : ℕ :=
  let B := 3 ^ (H + d)
  thetaSectionDimBound g N (1 + ((boundedIntLists ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1)).map List.length).sum)

end PeriodLatticeRealization
