/- Reading edition
Defines logarithmic Jacobians and formulates results on dual derivations, pole valuations,
nonzero minors and integrality of logarithmic Jacobian ratios.
-/

import Mathlib

section

namespace ArithBounds.Verification

section Defs

variable {K : Type} [Field K] [CharZero K]

def PreservesSubfield (κ : IntermediateField ℚ K) (d : Derivation ℚ K K) : Prop := ∀ x ∈ κ, d x ∈ κ

def VanishesOn (κ : IntermediateField ℚ K) (d : Derivation ℚ K K) : Prop := ∀ x ∈ κ, d x = 0

noncomputable def logWronskian {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → Derivation ℚ K K)
    (u : ι → K) : K :=
  (Matrix.of fun i j => d j (u i) / u i).det

def DualDerivationBasis (κ : IntermediateField ℚ K) {ι : Type} [DecidableEq ι] (D : ι → Derivation ℚ K K)
    (T : ι → K) : Prop :=
  (∀ i, VanishesOn κ (D i)) ∧ ∀ i j, D i (T j) = if i = j then 1 else 0

end Defs

end ArithBounds.Verification

namespace ArithmeticCore.V.Verification

open ArithBounds.Verification

def DualDerivationsExist2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K)
  (ι : Type) [DecidableEq ι] (T : ι → K), IsTranscendenceBasis κ T →
    ∃ D : ι → Derivation ℚ K K, DualDerivationBasis κ D T

def DerivationBasisExtensionality : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K)
  (L : Type) [Field L] [CharZero L] [Algebra K L] (ι : Type) (T : ι → K), IsTranscendenceBasis κ T →
    ∀ d : Derivation ℚ K L, (∀ x ∈ κ, d x = 0) → (∀ i, d (T i) = 0) → d = 0

def PoleValuationExistence : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ (s : ℕ) (T : Fin s → K), IsTranscendenceBasis κ T →
  ∀ ρ : K, ¬ IsIntegral (Algebra.adjoin κ (Set.range T)) ρ →
  ∃ (q : MvPolynomial (Fin s) κ) (v : Valuation K (WithZero (Multiplicative ℤ)))
    (R B : Subalgebra ℚ K) (e : Finset K),
    Prime q ∧ 1 < v ρ ∧ v (MvPolynomial.aeval T q) < 1 ∧
    (∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin s) κ, ¬ q ∣ b ∧
      x * MvPolynomial.aeval T b = MvPolynomial.aeval T a) ∧
    (∀ x, x ∈ B ↔ IsIntegral R x) ∧ (∀ x, x ∈ B ↔ x ∈ Submodule.span R (e : Set K)) ∧
    (∀ b ∈ B, v b ≤ 1) ∧ ∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a

end ArithmeticCore.V.Verification

namespace ArithBounds.Verification

def WronskianRatioAdjoin : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ (c s : ℕ) (δ : Fin c → Derivation ℚ K K)
  (D : Fin s → Derivation ℚ K K), (∀ a, PreservesSubfield κ (δ a)) →
  (∀ E, VanishesOn κ E → E ∈ Submodule.span K (Set.range D)) →
  ∀ (ξ : Fin c ⊕ Fin s → K) (B₀ : Fin s → Fin c ⊕ Fin s), logWronskian D (ξ ∘ B₀) ≠ 0 →
  IsIntegral (Algebra.adjoin κ (Set.range fun B : Fin s → Fin c ⊕ Fin s =>
      logWronskian D (ξ ∘ B) / logWronskian D (ξ ∘ B₀)))
    (logWronskian (Sum.elim δ D) ξ / logWronskian D (ξ ∘ B₀))

def ExistsNonzeroSubWronskian : Prop := ∀ (K : Type) [Field K] [CharZero K] (c s : ℕ)
  (δ : Fin c → Derivation ℚ K K) (D : Fin s → Derivation ℚ K K) (ξ : Fin c ⊕ Fin s → K),
  logWronskian (Sum.elim δ D) ξ ≠ 0 → ∃ B₀ : Fin s → Fin c ⊕ Fin s, logWronskian D (ξ ∘ B₀) ≠ 0

end ArithBounds.Verification

end
