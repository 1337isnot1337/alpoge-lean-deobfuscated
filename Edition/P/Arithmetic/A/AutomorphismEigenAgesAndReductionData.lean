/- Reading edition
Defines eigenvalue ages of finite-order operators, the action of automorphisms on places,
pulled-back quadratic differentials, configuration group actions, branch length data and
adapted bases used throughout the argument.
-/

import P.Arithmetic.S.SemistableModelAxiomPackage
import P.Arithmetic.C.CurveFunctionFieldStatementCatalog

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

section VectorSpaces
variable {L V : Type} [Field L] [AddCommGroup V] [Module L V]

def eigenspaceDim (ζ : L) (T : End L V) (W : Submodule L V) (j : ℕ) : ℕ := finrank L ↥(W ⊓ T.eigenspace (ζ ^ j))

def eigenAge (e : ℕ) (ζ : L) (T : End L V) (W : Submodule L V) : ℝ := ∑ j ∈ range e, eigenspaceDim ζ T W j * ((j : ℝ) / e)

def nontrivialEigenDim (e : ℕ) (ζ : L) (T : End L V) (W : Submodule L V) : ℝ := ∑ j ∈ Ico 1 e, (eigenspaceDim ζ T W j : ℝ)

structure IsCyclicOperator (e : ℕ) (ζ : L) (T : End L V) (W : Submodule L V) : Prop where
  pos : 0 < e
  prim : IsPrimitiveRoot ζ e
  fin : Module.Finite L W
  map : ∀ v ∈ W, T v ∈ W
  pow : ∀ v ∈ W, (T ^ e) v = v

variable (L) in
def edgeSpan {α : Type} (E : Finset α) (proximity2 : α → α) : Submodule L (α → L) :=
  .span L {h | ∃ β ∈ E, h = Pi.single β 1 + Pi.single (proximity2 β) 1}

end VectorSpaces

section Derivations4
variable {L K : Type} [Field L] [Field K] [Algebra L K]

def act2 (φ : K ≃ₐ[L] K) (P : Place5 L K) : Place5 L K := P.mapPlace ⟨φ.toRingEquiv, .refl L, φ.commutes⟩

def orbitLength (φ : K ≃ₐ[L] K) (P : Place5 L K) : ℕ := Function.minimalPeriod (act2 φ) P

def localMultiplier (φ : K ≃ₐ[L] K) (P : Place5 L K) : L := P.val (φ P.uniformizer5 / P.uniformizer5)

def pull (X : Frame L K) (φ : K ≃ₐ[L] K) : End L K := LinearMap.mulRight L (X.D (φ X.x) ^ 2) ∘ₗ φ.toLinearMap

structure CyclicCoverData (X : Frame L K) (E : Divisor2 L K) (φ : K ≃ₐ[L] K) (e : ℕ) (ζ : L) (d s : ℕ) : Prop where
  pos : 0 < e
  prim : IsPrimitiveRoot ζ e
  pow : φ ^ e = 1
  red : ∀ P, E P = 0 ∨ E P = 1
  inv : ∀ P, E (act2 φ P) = E P
  card : E.indexWeight = s
  deg : d + 2 = 2 * genus2 L K + s
  stability_of_bounds : 0 < d

end Derivations4

def forAllMainAssembly (p : ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (_ : Frame L K) (_ : Divisor2 L K)
    (_ : K ≃ₐ[L] K) (_ : ℕ) (_ : L) (_ _ : ℕ), Prop) : Prop :=
  ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K] (X : Frame L K) (E : Divisor2 L K) (φ : K ≃ₐ[L] K)
    (e : ℕ) (ζ : L) (d s : ℕ), CyclicCoverData X E φ e ζ d s → p L K X E φ e ζ d s

section NodalConfiguration
variable {L : Type} [Field L]

structure GraphAutomorphism (S : NodalConfiguration L) where
  I : S.ComponentEquiv S
  Φ : (∀ i, S.K i) ≃ₐ[L] (∀ i, S.K i)
  π : Equiv.Perm S.ComponentPlace
  map : ∀ f i, Φ f (I.π i) = I.φ i (f i)
  mapBranch : ∀ β, π β = I.mapBranch β
  other4 : ∀ β, π (S.other4 β) = S.other4 (π β)

namespace GraphAutomorphism
variable {S : NodalConfiguration L} (G : GraphAutomorphism S)

def σ : Equiv.Perm S.ι := G.I.π

def T : End L (∀ i, S.K i) :=
  LinearMap.mulRight L ((fun i => (S.X i).D (G.Φ (fun j => (S.X j).x) i)) ^ 2) ∘ₗ G.Φ.toLinearMap

def ActsLocallyBy (k : ℕ) (i : S.ι) (φ : S.K i ≃ₐ[L] S.K i) : Prop :=
  (G.σ ^ k) i = i ∧ (∀ f, (G.Φ ^ k) f i = φ (f i)) ∧ ∀ P, (G.π ^ k) ⟨i, P⟩ = ⟨i, act2 φ P⟩

def Invariant2 (i : S.ι) : Prop := G.ActsLocallyBy 1 i 1

def movedEdges : Finset S.ComponentPlace := S.positiveDegreeBranches.filter fun β => G.π β ≠ β ∧ G.π β ≠ S.proximity2 β

def A (e : ℕ) (ζ : L) : ℝ := eigenAge e ζ G.T (S.gluedDifferentials 2 0)

end GraphAutomorphism

def componentSubmodule (S : NodalConfiguration L) (i : S.ι) : Submodule L (∀ i, S.K i) :=
  ((S.X i).R 2 (S.indicatorDivisor i)).map (LinearMap.single L S.K i)

def edgeWeight2 (S : NodalConfiguration L) (e : ℕ) (lam : S.ComponentPlace → ℕ) (β : S.ComponentPlace) : ℝ := ((lam β + lam (S.proximity2 β) : ℕ) : ℝ) / e

structure CyclicGraphData (S : NodalConfiguration L) (G : GraphAutomorphism S) (e : ℕ) (ζ : L) (lam : S.ComponentPlace → ℕ) : Prop where
  pos : 0 < e
  prim : IsPrimitiveRoot ζ e
  validity : S.IsStableDegreeData
  conn : S.IsConnected2
  pow : G.Φ ^ e = 1
  len : ∀ β ∈ S.nodeSupport2, 0 < lam β ∧ lam (G.π β) = lam β
  edge : ∀ β ∈ S.nodeSupport2, ∀ k φ φ', (G.π ^ k) β = β → G.ActsLocallyBy k β.1 φ → G.ActsLocallyBy k (S.other4 β).1 φ' →
    localMultiplier φ β.2 * localMultiplier φ' (S.other4 β).2 = ζ ^ (k * lam β)

def FractionalMatchingBound (S : NodalConfiguration L) (l : S.ComponentPlace → ℝ) (p : ℝ) : Prop :=
  (∃ τ : S.ComponentPlace → ℝ, (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ (∀ i, ∑ β ∈ S.positiveDegreeBranches with β.1 = i, τ β ≤ S.d i) ∧
    p ≤ ∑ β ∈ S.positiveDegreeBranches, (2 * τ β - τ β ^ 2) * l β / 2) ∨
  ∃ β ∈ S.positiveDegreeBranches, genus2 L (S.K β.1) = 1 ∧ S.d β.1 = 1 ∧ p ≤ 4 * l β

end NodalConfiguration

def ForallCyclicGraphData (p : ∀ (L : Type) [Field L] (S : NodalConfiguration L) (_ : GraphAutomorphism S) (_ : ℕ) (_ : L) (_ : S.ComponentPlace → ℕ), Prop) : Prop :=
  ∀ (L : Type) [Field L] (S : NodalConfiguration L) (G : GraphAutomorphism S) (e : ℕ) (ζ : L) (lam : S.ComponentPlace → ℕ), CyclicGraphData S G e ζ lam → p L S G e ζ lam

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

def galoisTransport (C : WeightedCopyFamily L F t) (γ : Ω ≃ₐ[C.N.1] Ω) : SemilinearFieldIso Ω F F := ⟨C.ρ γ, γ.toRingEquiv, C.hFixed66 γ⟩

structure IterateCompatible {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S) (j : SemilinearFieldIso Ω F F) (G : GraphAutomorphism S) (k : ℕ) : Prop where
  v : ∀ i f, M.v ((G.σ ^ k) i) (j.σ f) = M.v i f
  red : ∀ i i' f (y : ∀ i, S.K i), (G.σ ^ k) i = i' → M.v i f ≤ 1 → y i = M.red i f →
    (G.Φ ^ k) y i' = M.red i' (j.σ f)
  cls : ∀ β x, M.Over (x.mapPlace j) ((G.π ^ k) β) ↔ M.Over x β

def IsReductionInvariant (C : WeightedCopyFamily L F t) (b : NormalizedPlace L t) {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S) (N' : FiniteIntermediateField L t) : Prop :=
  ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.IsPullbackBy γ b → (∀ a ∈ N'.1, γ a = a) →
    ∀ i f, M.v i (C.ρ γ f) = M.v i f ∧ (M.v i f ≤ 1 → M.v i (C.ρ γ f - f) < 1)

structure CyclicInertiaData (N N' : FiniteIntermediateField L t) (b : NormalizedPlace L t) (e : ℕ) (u : Ω) (ζ : L) (γ : Ω ≃ₐ[N.1] Ω) : Prop where
  pos : 0 < e
  prim : IsPrimitiveRoot ζ e
  size : 0 < size2 (b.1 u) ∧ e * size2 (b.1 u) = b.positiveOrderInf N
  basisAction : b.IsPullbackBy γ b
  hGammaU : γ u = algebraMap L Ω ζ * u
  pow : ∀ a ∈ N'.1, (γ ^ e) a = a
  int : ∀ a ∈ N'.1, ∃ n : ℤ, size2 (b.1 a) = n * size2 (b.1 u)
  gen : ∀ γ' : Ω ≃ₐ[N.1] Ω, b.IsPullbackBy γ' b → ∃ j : ℕ, ∀ a ∈ N'.1, γ' a = (γ ^ j) a

structure IsAdaptedBasis (C : WeightedCopyFamily L F t) (b : NormalizedPlace L t) {r : ℕ} (q : Fin r → F) (c : Fin r → Ω) : Prop where
  span : Submodule.span Ω (Set.range q) = C.X.R 2 0
  inv : ∀ γ j, C.ρ γ (q j) = q j
  on : IsOrthonormal2 b.1 (C.ν 2 b) fun j => c j • q j
  size : ∀ j, 0 ≤ size2 (b.1 (c j)) ∧ size2 (b.1 (c j)) < b.positiveOrderInf C.N

def heightCorrection (N : FiniteIntermediateField L t) (b : NormalizedPlace L t) : ℝ := 1 - b.positiveOrderInf N + 2 * min 0 (size2 (b.1 t))

def wronskianDet (X : Frame Ω F) {r : ℕ} (a₀ : Derivation ℤ F F) (a : Fin r → Derivation ℤ F F) (e : Fin (r + 1) → F) : Ω :=
  (Matrix.of fun i j => derivationResidueSum X (Matrix.vecCons a₀ a i) (e j)).det

def wronskianDefect (C : WeightedCopyFamily L F t) {r : ℕ} (a₀ : Derivation ℤ F F) (a : Fin r → Derivation ℤ F F) (e : Fin (r + 1) → F)
    (b : NormalizedPlace L t) : ℝ := size2 (determinantNorm Ω (C.ν 2 b) e) - size2 (b.1 (wronskianDet C.X a₀ a e)) - heightCorrection C.N b

def forAllReductionModels (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (t : Ω)
    (_ : WeightedCopyFamily L F t) (_ : NormalizedPlace L t) (S : NodalConfiguration L), GaussianRayAgreement Ω F S → Prop) : Prop :=
  forAllCopyFamilies fun L Ω F _ _ _ _ _ _ t C => ∀ (b : NormalizedPlace L t) (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S), IsAdaptedModel C.X b.1 M →
    S.IsStableDegreeData → C.HasInvariantValuations b M → p L Ω F t C b S M

def forAllDerivationFamilies (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (t : Ω)
    (_ : WeightedCopyFamily L F t) (r : ℕ) (_ : Derivation ℤ Ω Ω) (_ : Fin r → Derivation ℤ Ω Ω) (_ : Derivation ℤ F F),
    (Fin r → Derivation ℤ F F) → Prop) : Prop :=
  forAllCopyFamilies fun L Ω F _ _ _ _ _ _ t C => ∀ (r : ℕ) d₀ (d : Fin r → _) a₀ a, SpanningDerivationFamily C d₀ d a₀ a →
    p L Ω F t C r d₀ d a₀ a

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
