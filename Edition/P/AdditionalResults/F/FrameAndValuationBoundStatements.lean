/- Reading edition
Formulates conditions for dual derivations, Jacobian valuation comparisons, eventual
containment of coordinate span powers and degree bounds on traces.
-/

import P.AdditionalResults.D.DerivationFramesAndCartierReduction
set_option autoImplicit false

namespace DerivationHeights.Frame2
open IntermediateField Filter BoundContext Submodule Set
def FrameExistence4 : Prop := ∀ (L σ : Type) [Field L] [CharZero L] [Fintype σ] [DecidableEq σ] (z : σ → L), (⊤ : IntermediateField ℚ L).FG →
  IsTranscendenceBasis ℚ z → (∃ D, Frame2 (k := ℚ) z D) ∧ ∀ z' D, Frame2 (k := ℚ) z' D → base_scale_input D z ≠ 0
def ValuationLowerBound3 : Prop := ∀ (E L σ : Type) [Field E] [boundedStrip E] [Field L] [IsAlgClosed L] [CharZero L] [Fintype σ] [DecidableEq σ] (ψ : E →+* L)
  (Z : σ → E) D₀ n D (y : Fin (n + 1) → L), Frame2 (k := ℚ) Z D₀ → DualTranscendenceBasis ℚ D y → (∀ i, y i ∈ ψ.fieldRange) → ∃ j : E, j ≠ 0 ∧
    ∀ O u, LogJacobianApprox ℚ O u → logJacobianDet2 D u ≠ 0 ∧ ∃ u' i D', Frame2 (k := ℚ) u' D' ∧ IsUniformizingCoord (O.comap ψ) u' i ∧
      O.valuation (ψ j) ≤ O.valuation (ψ (base_scale_input D' Z * u' i) * logJacobianDet2 D u)
def SpanPowerContainment : Prop := ∀ (Ω R ι ι' : Type) [Field Ω] [Field R] [Algebra Ω R] [Fintype ι] [Fintype ι'] (x : ι → R) (X : ι' → R) (s : ℕ), 0 < s →
  (∀ O, Over Ω O → maxValuation2 O x ^ s ≤ maxValuation2 O X) → (∀ j, X j ∈ span Ω (range x) ^ s) →
    ∀ᶠ c in atTop, span Ω (range x) ^ (s + c) ≤ span Ω (range X) * span Ω (range x) ^ c
def traceDegreeBoundOfValuation : Prop := ∀ (Ω Y R : Type) [Field Ω] [CharZero Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] [IsScalarTower Ω Y R]
  [FiniteDimensional Y R] κ (y : Fin κ → Y) (g : R) (j : ℕ), AlgebraicIndependent Ω y → adjoin Ω (range y) = ⊤ →
  (∀ O : ValuationSubring R, Over Ω O → O.valuation g ≤ max 1 (maxValuation2 O (algebraMap Y R ∘ y)) ^ j) →
    Algebra.trace Y R g ∈ span Ω (insert 1 (range y)) ^ j
end DerivationHeights.Frame2
