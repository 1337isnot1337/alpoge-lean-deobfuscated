/- Reading edition
Defines derivation frames, Cartier operators, recursive submodules and residue field
compatibility, and formulates the implications needed to obtain valuation bounds for
matrices.
-/

import P.AdditionalResults.P.ProjectiveDynamicsUniformityReduction
set_option autoImplicit false

namespace DerivationHeights.Frame2
open IntermediateField Filter BoundContext Submodule
noncomputable section
section
variable {k K L σ : Type} [Field k] [Field K] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ]
structure Frame2 (z : σ → L) (D : σ → Derivation k L L) : Prop where
  dual : ∀ a b, D a (z b) = if a = b then 1 else 0
  ind : AlgebraicIndependent k z
  fin : FiniteDimensional (adjoin k (Set.range z)) L
  sep : Algebra.IsSeparable (adjoin k (Set.range z)) L
def base_scale_input (D : σ → Derivation k L L) (h : σ → L) : L := (Matrix.of fun a b => D a (h b)).det
def traceAlong (α : K →+* L) (g : L) : K := letI := α.toAlgebra; Algebra.trace K L g
structure IsCartierOperator2 (p : ℕ) (z : σ → L) (C : L →+ L) : Prop where
  gen : ∀ g, ∃ h : (σ → Fin p) → L, g = ∑ α, h α ^ p * ∏ i, z i ^ (α i).1
  lin : ∀ a b, C (a ^ p * b) = a * C b
  mon : ∀ α : σ → Fin p, C (∏ i, z i ^ (α i).1) = if ∀ i, (α i).1 + 1 = p then 1 else 0
end
def ForAllPrimeFrames (P : ∀ (_ : ℕ) (k L σ : Type) [Field k] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ], (σ → L) → (σ → Derivation k L L) → Prop) :
    Prop := ∀ (p : ℕ) (k L σ : Type) [Field k] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ] [CharP k p] [PerfectField k] z D,
  p.Prime → Frame2 z D → P p k L σ z D
def cartierOperatorExistence : Prop := ForAllPrimeFrames fun p _ _ _ _ _ _ _ _ z _ => ∃ C, IsCartierOperator2 p z C
def boundedHeightCoordinateReduction : Prop := ForAllPrimeFrames fun p _ _ _ _ _ _ _ _ z D => ∀ C h, IsCartierOperator2 p z C → base_scale_input D h ≠ 0 → ∃ C', IsCartierOperator2 p h C' ∧ ∀ g, C (g * base_scale_input D h) = C' g * base_scale_input D h
def CartierNaturality : Prop := ∀ (p : ℕ) (K L σ : Type) [Field K] [Field L] [Fintype σ] [DecidableEq σ] [CharP K p] (α : K →+* L) (z : σ → K) C C',
  p.Prime → IsCartierOperator2 p z C → IsCartierOperator2 p (α ∘ z) C' → (∀ a, C' (α a) = α (C a)) ∧ ∀ g, traceAlong α (C' g) = C (traceAlong α g)

structure IsPlaneNorm where (q κ M δ c d D : ℕ)
structure FrameSetup2 (ν : IsPlaneNorm) (Ω Y R : Type) [Field Ω] [Field R] [Algebra Ω R] where
  t : Fin ν.q → Ω
  y : Fin ν.κ → Y
  x : Fin (ν.M + 1) → R
  m : Fin ν.D → R
  φ : R →ₐ[Ω] R
  lam : R
  τ : R →ₗ[Ω] R
namespace FrameSetup2
variable {ν : IsPlaneNorm} {Ω Y R : Type} [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] (S : FrameSetup2 ν Ω Y R)
def V : Submodule Ω R := span Ω (Set.range S.x)
def P : Submodule Ω R := span Ω (insert 1 (Set.range (algebraMap Y R ∘ S.y)))
def FiniteHeightLogJacobianCondition : Submodule Ω R := span Ω (Set.range fun i => S.lam * S.φ (S.x i))
def z : Fin ν.q ⊕ Fin ν.κ → R := algebraMap Y R ∘ Sum.elim (algebraMap Ω Y ∘ S.t) S.y
def T (a : ℕ) : R →ₗ[Ω] R := S.τ ∘ₗ LinearMap.mulLeft Ω (S.lam⁻¹ ^ a)
def E : ℕ → ℕ → Submodule Ω R
  | 0, a => S.V ^ (a - (ν.κ + 1))
  | n + 1, a => S.V ^ (a - (ν.κ + 1)) ⊔ (E n (a * ν.δ)).map (S.T a)
structure withinBounds (k : Type) [Field k] [Algebra k Ω] [Algebra k Y] [Algebra k R] : Prop where
  tow : IsScalarTower Ω Y R ∧ IsScalarTower k Ω Y ∧ IsScalarTower k Y R
  two : 2 ≤ ν.δ
  fr : (∃ D, Frame2 (k := k) S.t D) ∧ (∃ D, Frame2 (k := k) (Sum.elim (algebraMap Ω Y ∘ S.t) S.y) D) ∧
    ∃ D, Frame2 (k := k) S.z D ∧ base_scale_input D (S.φ ∘ S.z) ≠ 0 ∧ ∀ g, S.τ g = traceAlong (S.φ : R →+* R) (g / base_scale_input D (S.φ ∘ S.z))
  lin : insert 1 (Set.range (algebraMap Y R ∘ S.y)) ⊆ span k (Set.range S.x)
  top : adjoin Ω (Set.range S.y) = ⊤
  bas : LinearIndependent Y S.m ∧ span Y (Set.range S.m) = ⊤ ∧ ∀ l, S.m l ∈ S.V ^ ν.d
  int : S.V ^ (ν.c + 1) ≤ S.P * S.V ^ ν.c ∧ ∀ j ≤ ν.c, ∀ g ∈ S.V ^ j, algebraMap Y R (Algebra.trace Y R g) ∈ S.P ^ j
  right_base_of_compatible_forms : S.lam ≠ 0 ∧ S.τ ≠ 0 ∧ S.FiniteHeightLogJacobianCondition ≤ S.V ^ ν.δ ∧ S.V ^ (ν.c + ν.δ) ≤ S.FiniteHeightLogJacobianCondition * S.V ^ ν.c
structure Full2 (a n e : ℕ) : Prop where
  le : ν.κ + 1 ≤ a
  diagonal_equalizer_stable : ∀ j ≤ ν.c, (S.V ^ ((a + j) * ν.δ - a) * S.E n a).map (S.T (a + j)) ≤ S.V ^ j * S.E n a
  del : ∃ Δ ∈ S.V ^ e, Δ ≠ 0 ∧ ∀ g ∈ S.E n a, Δ * g ∈ S.V ^ (e + a - (ν.κ + 1))
variable {L : Type} [Field L] [Algebra Ω L] {m : ℕ} (ι : Fin m → R →ₐ[Ω] L)
def Z : Fin ν.q ⊕ Fin m × Fin ν.κ → L := Sum.elim (algebraMap Ω L ∘ S.t) fun i => ι i.1 (algebraMap Y R (S.y i.2))
variable (k : Type) [Field k] [Algebra k L]
def G {l : ℕ} (X : Fin l → R) (j j' : ℕ) : Submodule k L :=
  span k (insert 1 (Set.range (algebraMap Ω L ∘ S.t))) ^ j * ∏ i, span k (Set.range (ι i ∘ X)) ^ j'
end FrameSetup2
def ForAllPeriodSetups (ν : IsPlaneNorm) (k : Type) [Field k] (P : ∀ {Ω Y R : Type} [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
    [Algebra k Ω], FrameSetup2 ν Ω Y R → Prop) : Prop := ∀ (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
  [Algebra k Ω] [Algebra k Y] [Algebra k R] (S : FrameSetup2 ν Ω Y R), S.withinBounds k → P S
def TaggedSpanBound : Prop := ∀ ν, ForAllPeriodSetups ν ℚ fun S => ∃ a n e, S.Full2 a n e ∧ S.Full2 (a + 1) n e ∧ S.E n (a + 1) = S.V * S.E n a
def CartierImageCompatible {ν : IsPlaneNorm} {Ω Y R : Type} [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] (S : FrameSetup2 ν Ω Y R) (p a n : ℕ) :
    Prop := ∀ C, IsCartierOperator2 p S.z C → (∀ g ∈ S.V ^ (a * p - (ν.κ + 1)), C g ∈ S.E n a) ∧ ∀ h ∈ S.E n a,
  ∃ g ∈ S.V ^ (a * p - (ν.κ + 1)), ∀ c : Ω, C (c • g) = C (c • ∏ i, algebraMap Y R (S.y i) ^ (p - 1)) * h
def RationalCurveNotGeneralType : Prop := ∀ ν a n e, ∀ᶠ p in atTop, p.Prime → ∀ (k : Type) [Field k] [CharP k p] [PerfectField k],
  ForAllPeriodSetups ν k fun S => S.Full2 a n e → CartierImageCompatible S p a n
def CartierProductStatement : Prop := ∀ ν (p a n : ℕ), p.Prime → ∀ (k : Type) [Field k] [CharP k p] [PerfectField k], ForAllPeriodSetups ν k fun {Ω _ R _ _ _ _ _ _ _} S =>
  CartierImageCompatible S p a n → ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] m (ι : Fin m → R →ₐ[Ω] L) l (X : Fin l → R)
    (s c j r : ℕ) C, IsCartierOperator2 p (S.Z ι) C → span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c) → p = s * j + r → c + ν.κ + 1 ≤ a * r →
      span Ω (C '' (S.G ι k X (ν.q * s) a ^ j * S.G ι k S.x (ν.q * r) (a * r - (ν.κ + 1)) :)) = ∏ i, (S.E n a).map (ι i).toLinearMap

section
variable {K K' : Type} [Field K] [Field K'] (W : ValuationSubring K) (W' : ValuationSubring K')
def upperThreshold : Type := IsLocalRing.ResidueField W
instance : Field (upperThreshold W) := inferInstanceAs (Field (IsLocalRing.ResidueField W))
open Classical in
def residueImage2 (a : K) : upperThreshold W := if h : a ∈ W then IsLocalRing.residue W ⟨a, h⟩ else 0
def CompatibleReduction (α : K →+* K') (β : upperThreshold W →+* upperThreshold W') : Prop := W'.comap α = W ∧ ∀ a, β (residueImage2 W a) = residueImage2 W' (α a)
class Corresponds [Algebra K K'] where
  β : upperThreshold W →+* upperThreshold W'
  bounded_of_le9 : CompatibleReduction W W' (algebraMap K K') β
instance [Algebra K K'] [o : Corresponds W W'] : Algebra (upperThreshold W) (upperThreshold W') := o.β.toAlgebra
def residueImageSpan [Algebra K K'] [Corresponds W W'] (U : Submodule K K') : Submodule (upperThreshold W) (upperThreshold W') := span _ (residueImage2 W' '' U)
variable (K) in
class boundedStrip : Prop extends CharZero K where
  fg : (⊤ : IntermediateField ℚ K).FG
  reg : ∀ a : K, IsAlgebraic ℚ a → a ∈ (⊥ : IntermediateField ℚ K)
end
def primesAtTop : Filter ℕ := atTop ⊓ principal {p | p.Prime}
abbrev ValuationFamily := ∀ (K : Type) [Field K], ℕ → ValuationSubring K
structure IntegralChangeOfBasis (W : ValuationFamily) : Prop where
  tailWittPolynomial : ∀ᶠ p in primesAtTop, (W ℚ p).valuation p < 1
  mem : ∀ (K : Type) [Field K] [boundedStrip K] (a : K), ∀ᶠ p in primesAtTop, a ∈ W K p
  map : ∀ (K K' : Type) [Field K] [Field K'] [boundedStrip K] [boundedStrip K'] (α : K →+* K'), ∀ᶠ p in primesAtTop, (W K' p).comap α = W K p
  ind : ∀ (K K' ι : Type) [Field K] [Field K'] [boundedStrip K] [boundedStrip K'] [Algebra K K'] [Finite ι] (g : ι → K'), LinearIndependent K g →
    ∀ᶠ p in primesAtTop, ∀ [Corresponds (W K p) (W K' p)], LinearIndependent (upperThreshold (W K p)) (residueImage2 (W K' p) ∘ g)
  gauss_norm_mul : ∀ (K ι : Type) [Field K] [boundedStrip K] [Finite ι] (z : ι → K), AlgebraicIndependent ℚ z →
    ∀ᶠ p in primesAtTop, ∀ [Corresponds (W ℚ p) (W K p)], AlgebraicIndependent (upperThreshold (W ℚ p)) (residueImage2 (W K p) ∘ z)
def DefiningMatrixHeightBound : Prop := ∃ W, IntegralChangeOfBasis W
def ForAllFieldPairs (P : ∀ (_ : ValuationFamily) (K K' : Type) [Field K] [Field K'] [boundedStrip K] [boundedStrip K'] [Algebra K K'], Prop) : Prop :=
  ∀ W, IntegralChangeOfBasis W → ∀ (K K' : Type) [Field K] [Field K'] [boundedStrip K] [boundedStrip K'] [Algebra K K'], P W K K'
def ReductionAxioms : Prop := ForAllFieldPairs fun W K K' _ _ _ _ _ => (∀ᶠ p in primesAtTop, Nonempty (Corresponds (W K p) (W K' p)) ∧ CharP (upperThreshold (W K p)) p ∧ PerfectField (upperThreshold (W ℚ p))) ∧
  (∀ p [Corresponds (W K p) (W K' p)] U a, a ∈ residueImageSpan (W K p) (W K' p) U ↔ ∃ g ∈ U, g ∈ W K' p ∧ residueImage2 _ g = a) ∧
  (∀ s : Set K', s.Finite → ∀ᶠ p in primesAtTop, ∀ [Corresponds (W K p) (W K' p)], residueImageSpan (W K p) (W K' p) (span K s) = span _ (residueImage2 _ '' s) ∧
    (adjoin K s = ⊤ → adjoin (upperThreshold (W K p)) (residueImage2 (W K' p) '' s) = ⊤)) ∧
  ∀ U U' : Submodule K K', U.FG → U'.FG → (∀ᶠ p in primesAtTop, ∀ [Corresponds (W K p) (W K' p)], residueImageSpan (W K p) (W K' p) (U * U') = residueImageSpan _ _ U * residueImageSpan _ _ U' ∧
    residueImageSpan (W K p) (W K' p) (U ⊔ U') = residueImageSpan _ _ U ⊔ residueImageSpan _ _ U' ∧ (residueImageSpan (W K p) (W K' p) U ≤ residueImageSpan _ _ U' → U ≤ U')) ∧
    ∀ T : K' →ₗ[K] K', ∀ᶠ p in primesAtTop, ∀ g ∈ U, g ∈ W K' p → T g ∈ W K' p ∧
      (residueImage2 (W K' p) (T g) = 0 → ∃ g' ∈ U, T g' = 0 ∧ residueImage2 (W K' p) g' = residueImage2 _ g)
def degreeTraceAndFrameReduction : Prop := ForAllFieldPairs fun W K K' _ _ _ _ _ => (FiniteDimensional K K' → ∀ᶠ p in primesAtTop, ∀ [Corresponds (W K p) (W K' p)],
    Module.finrank (upperThreshold (W K p)) (upperThreshold (W K' p)) = Module.finrank K K' ∧ ∀ a ∈ W K' p, Algebra.trace K K' a ∈ W K p ∧
      Algebra.trace (upperThreshold (W K p)) _ (residueImage2 (W K' p) a) = residueImage2 _ (Algebra.trace K K' a)) ∧
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D, Frame2 (k := ℚ) z D → ∀ᶠ p in primesAtTop, ∀ [Corresponds (W ℚ p) (W K p)],
    ∃ D', Frame2 (k := upperThreshold (W ℚ p)) (residueImage2 (W K p) ∘ z) D' ∧ ∀ i, ∀ a ∈ W K p, D i a ∈ W K p ∧ D' i (residueImage2 _ a) = residueImage2 _ (D i a)
def ReductionPreservesFrame : Prop := ∀ W, IntegralChangeOfBasis W → ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [boundedStrip Ω] [boundedStrip Y] [boundedStrip R] [Algebra Ω R] [Algebra Ω Y]
  [Algebra Y R] (S : FrameSetup2 ν Ω Y R), S.withinBounds ℚ → S.Full2 a n e → ∀ᶠ p in primesAtTop, ∀ [Corresponds (W Ω p) (W R p)] [Corresponds (W Ω p) (W Y p)] [Corresponds (W Y p) (W R p)]
    [Corresponds (W ℚ p) (W Ω p)] [Corresponds (W ℚ p) (W Y p)] [Corresponds (W ℚ p) (W R p)], ∃ S' : FrameSetup2 ν (upperThreshold (W Ω p)) (upperThreshold (W Y p)) (upperThreshold (W R p)),
      S'.withinBounds (upperThreshold (W ℚ p)) ∧ S'.Full2 a n e ∧ S'.t = residueImage2 _ ∘ S.t ∧ S'.y = residueImage2 _ ∘ S.y ∧ S'.x = residueImage2 _ ∘ S.x ∧ S'.E n a = residueImageSpan _ _ (S.E n a)

section
variable {L σ : Type} [Field L] [boundedStrip L] [Fintype σ] [DecidableEq σ]
def Good (W : ValuationFamily) (z : σ → L) (s : ℕ) (G : Submodule ℚ L) (I : Finset ℕ) (H : ℕ → Submodule ℚ L) (U : Set L) : Prop :=
  ∀ᶠ p in primesAtTop, ∀ [Corresponds (W ℚ p) (W L p)] C, IsCartierOperator2 p (residueImage2 (W L p) ∘ z) C → ∀ j, ∀ r ∈ I, p = s * j + r →
    ∀ g ∈ residueImageSpan (W ℚ p) (W L p) G ^ j * residueImageSpan _ _ (H r), C g ∈ residueImage2 (W L p) '' U
def IsUniformizingCoord {L σ : Type} [Field L] [CharZero L] (O : ValuationSubring L) (u : σ → L) (i : σ) : Prop := Over ℚ O ∧ O.valuation (u i) < 1 ∧
  ∀ P : MvPolynomial {j // j ≠ i} ℚ, P ≠ 0 → O.valuation (MvPolynomial.aeval (fun j => u j.1) P) = 1
end
def ForAllGaloisExtensions (P : ∀ {L σ : Type} [Field L] [boundedStrip L] [Fintype σ] [DecidableEq σ], (σ → L) → ℕ → Submodule ℚ L → Finset ℕ → (ℕ → Submodule ℚ L) →
    (Set L → Prop) → Prop) : Prop := ∀ W, IntegralChangeOfBasis W → ∀ (L σ : Type) [Field L] [boundedStrip L] [Fintype σ] [DecidableEq σ] (z : σ → L) D s G I H,
  Frame2 (k := ℚ) z D → 0 < s → G.FG → (∀ r, (H r).FG) → P z s G I H (Good W z s G I H)
def boundedRepresentatives : Prop := ForAllGaloisExtensions fun {L _ _ _ _ _} _ _ _ _ _ TaggedIndex => ∃ M : Submodule ℚ L, M.FG ∧ TaggedIndex M
def DescendingChainBound : Prop := ForAllGaloisExtensions fun {L _ _ _ _ _} z s G I H TaggedIndex => ∀ (M : Submodule ℚ L) O u i D (w : L), M.FG → TaggedIndex M → Frame2 (k := ℚ) u D → IsUniformizingCoord O u i →
  w ≠ 0 → (∀ g ∈ G, O.valuation g < O.valuation w) ∨ ((∀ g ∈ G, O.valuation g ≤ O.valuation w) ∧ ∀ r ∈ I, ∀ η ∈ H r,
    O.valuation (η * base_scale_input D z * u i) ^ s < O.valuation w ^ r) → ∀ g ∈ M, O.valuation (g * base_scale_input D z * u i) ^ s < O.valuation w ∨
      ∃ M' < M, TaggedIndex M'
def EquationHeightBound : Prop := ForAllGaloisExtensions fun {L _ _ _ _ _} _ _ _ _ _ TaggedIndex => ∀ (M : Submodule ℚ L) (Ω : Type) [Field Ω] [boundedStrip Ω] [Algebra Ω L] (U : Submodule Ω L),
  M.FG → U.FG → TaggedIndex M → TaggedIndex U → TaggedIndex (M ∩ U)
def LogDerivativeBound2 : Prop := ∀ (L σ : Type) [Field L] [CharZero L] [Fintype σ] [DecidableEq σ] O (u z : σ → L) i D, Frame2 (k := ℚ) u D → IsUniformizingCoord O u i →
  O.valuation (base_scale_input D z * u i) ≤ ∏ j, O.valuation (z j) ∧ ((∀ j, z j ∈ O) → O.valuation (base_scale_input D z * u i) < 1)
def productSpaceJacobianBound : Prop := ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [boundedStrip Ω] [boundedStrip Y] [boundedStrip R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
  (S : FrameSetup2 ν Ω Y R), S.withinBounds ℚ → S.Full2 a n e → ∀ (L : Type) [Field L] [boundedStrip L] [Algebra Ω L] m (ι : Fin m → R →ₐ[Ω] L) l (X : Fin l → R) (s c l' : ℕ)
  (b : Fin l' → Ω), (∃ D, Frame2 (k := ℚ) (S.Z ι) D) → 0 < s → span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c) → Set.range S.t ⊆ Set.range b →
  (∀ O : ValuationSubring R, Over ℚ O → (∀ j, algebraMap Ω R (b j) ∈ O) → maxValuation2 O S.x ^ s ≤ maxValuation2 O X) →
  ∃ M : Set L, span Ω M = ∏ i, (S.E n a).map (ι i).toLinearMap ∧ ∀ g ∈ M, ∀ O u i D, Frame2 (k := ℚ) u D → IsUniformizingCoord O u i →
    O.valuation (g * base_scale_input D (S.Z ι) * u i) ^ s < max 1 (maxValuation2 O (algebraMap Ω L ∘ b)) ^ ((ν.q + 1) * s) * ∏ j, maxValuation2 O (ι j ∘ X) ^ a
def cartierReductionImpliesProductBound : Prop := cartierOperatorExistence → RationalCurveNotGeneralType → CartierProductStatement → DefiningMatrixHeightBound → ReductionAxioms → degreeTraceAndFrameReduction → ReductionPreservesFrame → boundedRepresentatives → DescendingChainBound → EquationHeightBound → LogDerivativeBound2 → productSpaceJacobianBound
def stabilityAndProductBoundImplyMatrix : Prop := TaggedSpanBound → productSpaceJacobianBound → HomogeneousReductionInterpolation

end
end DerivationHeights.Frame2
