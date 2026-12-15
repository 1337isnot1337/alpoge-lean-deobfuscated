/- Reading edition
States propositions describing reduction modulo primes of finitely generated fields over
k, including residue span, trace, derivation and Jacobian valuation bounds, and the
implication chain assembling them into the main product bound.
-/

import P.AdditionalResults.D.DerivationFramesAndCartierReduction
import P.AdditionalResults.H.HeightReductionAndTensorCriteria
set_option autoImplicit false

namespace DerivationHeights.ModPReduction
open IntermediateField Filter BoundContext Submodule
open Frame2 hiding boundedStrip ValuationFamily IntegralChangeOfBasis DefiningMatrixHeightBound ForAllFieldPairs ReductionAxioms degreeTraceAndFrameReduction ReductionPreservesFrame Good IsUniformizingCoord ForAllGaloisExtensions boundedRepresentatives DescendingChainBound EquationHeightBound LogDerivativeBound2 productSpaceJacobianBound cartierReductionImpliesProductBound stabilityAndProductBoundImplyMatrix
noncomputable section
variable (k : Type) [Field k]
class boundedStrip (K : Type) [Field K] [Algebra k K] : Prop extends CharZero K where
  fg : (⊤ : IntermediateField k K).FG
  reg : ∀ a : K, IsAlgebraic k a → a ∈ (⊥ : IntermediateField k K)
abbrev ValuationFamily := ∀ (K : Type) [Field K] [Algebra k K], ℕ → ValuationSubring K
variable {k} in
structure IntegralChangeOfBasis (W : ValuationFamily k) : Prop where
  tailWittPolynomial : ∀ᶠ p in primesAtTop, (W k p).valuation p < 1
  mem : ∀ (K : Type) [Field K] [Algebra k K] [boundedStrip k K] (a : K), ∀ᶠ p in primesAtTop, a ∈ W K p
  map : ∀ (K K' : Type) [Field K] [Field K'] [Algebra k K] [boundedStrip k K] [Algebra k K'] [boundedStrip k K'] (α : K →ₐ[k] K'),
    ∀ᶠ p in primesAtTop, (W K' p).comap (α : K →+* K') = W K p
  ind : ∀ (K K' ι : Type) [Field K] [Field K'] [Algebra k K] [boundedStrip k K] [Algebra k K'] [boundedStrip k K'] [Algebra K K'] [IsScalarTower k K K'] [Finite ι] (g : ι → K'), LinearIndependent K g →
    ∀ᶠ p in primesAtTop, ∀ [Corresponds (W K p) (W K' p)], LinearIndependent (upperThreshold (W K p)) (residueImage2 (W K' p) ∘ g)
  gauss_norm_mul : ∀ (K ι : Type) [Field K] [Algebra k K] [boundedStrip k K] [Finite ι] (z : ι → K), AlgebraicIndependent k z →
    ∀ᶠ p in primesAtTop, ∀ [Corresponds (W k p) (W K p)], AlgebraicIndependent (upperThreshold (W k p)) (residueImage2 (W K p) ∘ z)
def DefiningMatrixHeightBound : Prop := ∃ W : ValuationFamily k, IntegralChangeOfBasis W
def ForAllFieldPairs (P : ∀ (_ : ValuationFamily k) (K K' : Type) [Field K] [Field K'] [Algebra k K] [boundedStrip k K] [Algebra k K'] [boundedStrip k K'] [Algebra K K'] [IsScalarTower k K K'], Prop) : Prop :=
  ∀ W : ValuationFamily k, IntegralChangeOfBasis W → ∀ (K K' : Type) [Field K] [Field K'] [Algebra k K] [boundedStrip k K] [Algebra k K'] [boundedStrip k K'] [Algebra K K'] [IsScalarTower k K K'], P W K K'
def ReductionAxioms : Prop := ForAllFieldPairs k fun W K K' _ _ _ _ _ _ _ _ => (∀ᶠ p in primesAtTop, Nonempty (Corresponds (W K p) (W K' p)) ∧ CharP (upperThreshold (W K p)) p ∧ PerfectField (upperThreshold (W k p))) ∧
  (∀ p [Corresponds (W K p) (W K' p)] U a, a ∈ residueImageSpan (W K p) (W K' p) U ↔ ∃ g ∈ U, g ∈ W K' p ∧ residueImage2 _ g = a) ∧
  (∀ s : Set K', s.Finite → ∀ᶠ p in primesAtTop, ∀ [Corresponds (W K p) (W K' p)], residueImageSpan (W K p) (W K' p) (span K s) = span _ (residueImage2 _ '' s) ∧
    (adjoin K s = ⊤ → adjoin (upperThreshold (W K p)) (residueImage2 (W K' p) '' s) = ⊤)) ∧
  ∀ U U' : Submodule K K', U.FG → U'.FG → (∀ᶠ p in primesAtTop, ∀ [Corresponds (W K p) (W K' p)], residueImageSpan (W K p) (W K' p) (U * U') = residueImageSpan _ _ U * residueImageSpan _ _ U' ∧
    residueImageSpan (W K p) (W K' p) (U ⊔ U') = residueImageSpan _ _ U ⊔ residueImageSpan _ _ U' ∧ (residueImageSpan (W K p) (W K' p) U ≤ residueImageSpan _ _ U' → U ≤ U')) ∧
    ∀ T : K' →ₗ[K] K', ∀ᶠ p in primesAtTop, ∀ g ∈ U, g ∈ W K' p → T g ∈ W K' p ∧
      (residueImage2 (W K' p) (T g) = 0 → ∃ g' ∈ U, T g' = 0 ∧ residueImage2 (W K' p) g' = residueImage2 _ g)
def degreeTraceAndFrameReduction : Prop := ForAllFieldPairs k fun W K K' _ _ _ _ _ _ _ _ => (FiniteDimensional K K' → ∀ᶠ p in primesAtTop, ∀ [Corresponds (W K p) (W K' p)],
    Module.finrank (upperThreshold (W K p)) (upperThreshold (W K' p)) = Module.finrank K K' ∧ ∀ a ∈ W K' p, Algebra.trace K K' a ∈ W K p ∧
      Algebra.trace (upperThreshold (W K p)) _ (residueImage2 (W K' p) a) = residueImage2 _ (Algebra.trace K K' a)) ∧
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D, Frame2 (k := k) z D → ∀ᶠ p in primesAtTop, ∀ [Corresponds (W k p) (W K p)],
    ∃ D', Frame2 (k := upperThreshold (W k p)) (residueImage2 (W K p) ∘ z) D' ∧ ∀ i, ∀ a ∈ W K p, D i a ∈ W K p ∧ D' i (residueImage2 _ a) = residueImage2 _ (D i a)
def ReductionPreservesFrame : Prop := ∀ W : ValuationFamily k, IntegralChangeOfBasis W → ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [Algebra k Ω] [boundedStrip k Ω] [Algebra k Y] [boundedStrip k Y] [Algebra k R] [boundedStrip k R] [Algebra Ω R] [Algebra Ω Y]
  [Algebra Y R] (S : FrameSetup2 ν Ω Y R), S.withinBounds k → S.Full2 a n e → ∀ᶠ p in primesAtTop, ∀ [Corresponds (W Ω p) (W R p)] [Corresponds (W Ω p) (W Y p)] [Corresponds (W Y p) (W R p)]
    [Corresponds (W k p) (W Ω p)] [Corresponds (W k p) (W Y p)] [Corresponds (W k p) (W R p)], ∃ S' : FrameSetup2 ν (upperThreshold (W Ω p)) (upperThreshold (W Y p)) (upperThreshold (W R p)),
      S'.withinBounds (upperThreshold (W k p)) ∧ S'.Full2 a n e ∧ S'.t = residueImage2 _ ∘ S.t ∧ S'.y = residueImage2 _ ∘ S.y ∧ S'.x = residueImage2 _ ∘ S.x ∧ S'.E n a = residueImageSpan _ _ (S.E n a)

section
variable {k} {L σ : Type} [Field L] [Algebra k L] [boundedStrip k L] [Fintype σ] [DecidableEq σ]
def Good (W : ValuationFamily k) (z : σ → L) (s : ℕ) (G : Submodule k L) (I : Finset ℕ) (H : ℕ → Submodule k L) (U : Set L) : Prop :=
  ∀ᶠ p in primesAtTop, ∀ [Corresponds (W k p) (W L p)] C, IsCartierOperator2 p (residueImage2 (W L p) ∘ z) C → ∀ j, ∀ r ∈ I, p = s * j + r →
    ∀ g ∈ residueImageSpan (W k p) (W L p) G ^ j * residueImageSpan _ _ (H r), C g ∈ residueImage2 (W L p) '' U
variable (k) in
def IsUniformizingCoord {L σ : Type} [Field L] [Algebra k L] (O : ValuationSubring L) (u : σ → L) (i : σ) : Prop := Over k O ∧ O.valuation (u i) < 1 ∧
  ∀ P : MvPolynomial {j // j ≠ i} k, P ≠ 0 → O.valuation (MvPolynomial.aeval (fun j => u j.1) P) = 1
end
def ForAllGaloisExtensions (P : ∀ {L σ : Type} [Field L] [Algebra k L] [boundedStrip k L] [Fintype σ] [DecidableEq σ], (σ → L) → ℕ → Submodule k L → Finset ℕ → (ℕ → Submodule k L) →
    (Set L → Prop) → Prop) : Prop := ∀ W : ValuationFamily k, IntegralChangeOfBasis W → ∀ (L σ : Type) [Field L] [Algebra k L] [boundedStrip k L] [Fintype σ] [DecidableEq σ] (z : σ → L) D s G I H,
  Frame2 (k := k) z D → 0 < s → G.FG → (∀ r, (H r).FG) → P z s G I H (Good W z s G I H)
def boundedRepresentatives : Prop := ForAllGaloisExtensions k fun {L _ _ _ _ _ _} _ _ _ _ _ TaggedIndex => ∃ M : Submodule k L, M.FG ∧ TaggedIndex M
def DescendingChainBound : Prop := ForAllGaloisExtensions k fun {L _ _ _ _ _ _} z s G I H TaggedIndex => ∀ (M : Submodule k L) O u i D (w : L), M.FG → TaggedIndex M → Frame2 (k := k) u D → IsUniformizingCoord k O u i →
  w ≠ 0 → (∀ g ∈ G, O.valuation g < O.valuation w) ∨ ((∀ g ∈ G, O.valuation g ≤ O.valuation w) ∧ ∀ r ∈ I, ∀ η ∈ H r,
    O.valuation (η * base_scale_input D z * u i) ^ s < O.valuation w ^ r) → ∀ g ∈ M, O.valuation (g * base_scale_input D z * u i) ^ s < O.valuation w ∨
      ∃ M' < M, TaggedIndex M'
def EquationHeightBound : Prop := ForAllGaloisExtensions k fun {L _ _ _ _ _ _} _ _ _ _ _ TaggedIndex => ∀ (M : Submodule k L) (Ω : Type) [Field Ω] [Algebra k Ω] [boundedStrip k Ω] [Algebra Ω L] [IsScalarTower k Ω L] (U : Submodule Ω L),
  M.FG → U.FG → TaggedIndex M → TaggedIndex U → TaggedIndex (M ∩ U)
def LogDerivativeBound2 : Prop := ∀ (L σ : Type) [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ] O (u z : σ → L) i D, Frame2 (k := k) u D → IsUniformizingCoord k O u i →
  O.valuation (base_scale_input D z * u i) ≤ ∏ j, O.valuation (z j) ∧ ((∀ j, z j ∈ O) → O.valuation (base_scale_input D z * u i) < 1)
def productSpaceJacobianBound : Prop := ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [Algebra k Ω] [boundedStrip k Ω] [Algebra k Y] [boundedStrip k Y] [Algebra k R] [boundedStrip k R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
  (S : FrameSetup2 ν Ω Y R), S.withinBounds k → S.Full2 a n e → ∀ (L : Type) [Field L] [Algebra k L] [boundedStrip k L] [Algebra Ω L] [IsScalarTower k Ω L] m (ι : Fin m → R →ₐ[Ω] L) l (X : Fin l → R) (s c l' : ℕ)
  (b : Fin l' → Ω), (∃ D, Frame2 (k := k) (S.Z ι) D) → 0 < s → span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c) → Set.range S.t ⊆ Set.range b →
  (∀ O : ValuationSubring R, Over k O → (∀ j, algebraMap Ω R (b j) ∈ O) → maxValuation2 O S.x ^ s ≤ maxValuation2 O X) →
  ∃ M : Set L, span Ω M = ∏ i, (S.E n a).map (ι i).toLinearMap ∧ ∀ g ∈ M, ∀ O u i D, Frame2 (k := k) u D → IsUniformizingCoord k O u i →
    O.valuation (g * base_scale_input D (S.Z ι) * u i) ^ s < max 1 (maxValuation2 O (algebraMap Ω L ∘ b)) ^ ((ν.q + 1) * s) * ∏ j, maxValuation2 O (ι j ∘ X) ^ a
def cartierReductionImpliesProductBound : Prop := cartierOperatorExistence → RationalCurveNotGeneralType → CartierProductStatement → DefiningMatrixHeightBound k → ReductionAxioms k → degreeTraceAndFrameReduction k → ReductionPreservesFrame k → boundedRepresentatives k → DescendingChainBound k → EquationHeightBound k → LogDerivativeBound2 k → productSpaceJacobianBound k
def RationalAlgebraicInBase (Ω L : Type) [Field Ω] [Field L] [CharZero L] [Algebra Ω L] : Prop := ∀ a : L, IsAlgebraic ℚ a → a ∈ (⊥ : IntermediateField Ω L)
def RationalProductJacobianBound : Prop := ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [CharZero Ω] [CharZero Y] [CharZero R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
  (S : FrameSetup2 ν Ω Y R), RationalAlgebraicInBase Ω Y → RationalAlgebraicInBase Ω R → S.withinBounds ℚ → S.Full2 a n e → ∀ (L : Type) [Field L] [CharZero L] [Algebra Ω L] m (ι : Fin m → R →ₐ[Ω] L) l (X : Fin l → R) (s c l' : ℕ)
  (b : Fin l' → Ω), RationalAlgebraicInBase Ω L → (∃ D, Frame2 (k := ℚ) (S.Z ι) D) → 0 < s → span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c) → Set.range S.t ⊆ Set.range b →
  (∀ O : ValuationSubring R, Over ℚ O → (∀ j, algebraMap Ω R (b j) ∈ O) → maxValuation2 O S.x ^ s ≤ maxValuation2 O X) →
  ∃ M : Set L, span Ω M = ∏ i, (S.E n a).map (ι i).toLinearMap ∧ ∀ g ∈ M, ∀ O u i D, Frame2 (k := ℚ) u D → Frame2.IsUniformizingCoord O u i →
    O.valuation (g * base_scale_input D (S.Z ι) * u i) ^ s < max 1 (maxValuation2 O (algebraMap Ω L ∘ b)) ^ ((ν.q + 1) * s) * ∏ j, maxValuation2 O (ι j ∘ X) ^ a
def JacobianBoundDescendsToRationals : Prop := (∀ (k : Type) [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k], productSpaceJacobianBound k) → RationalProductJacobianBound
def stabilityAndProductBoundImplyMatrix : Prop := TaggedSpanBound → RationalProductJacobianBound → S.HomogeneousReductionInterpolation

end
end DerivationHeights.ModPReduction
