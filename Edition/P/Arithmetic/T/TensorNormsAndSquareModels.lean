/- Reading edition
Defines tensor products of subspaces, tensor norms, derived multiplication maps and their
kernels, approximation sets, transfer costs, forward chains, and the square model
structure for a curve frame.
-/

import P.Arithmetic.F.FrameDerivationAtUniformizer
import P.Arithmetic.S.SemistableModelAxiomPackage

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

section Linear
variable {k V V' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

def box (U : Submodule k V) (U' : Submodule k V') : Submodule k (V ⊗[k] V') :=
  Submodule.map₂ (TensorProduct.mk k V V') U U'

variable (k) in
def tensorClosure (A : Set V) (A' : Set V') : AddSubgroup (V ⊗[k] V') :=
  .closure (Set.image2 (fun v v' => v ⊗ₜ[k] v') A A')

def unitBall (ν : V → ℝ≥0) (W : Submodule k V) : Set V := {v | v ∈ W ∧ ν v ≤ 1}

def tensorNorm (b : Valuation k ℝ≥0) (ν : V → ℝ≥0) (ν' : V' → ℝ≥0) (W : Submodule k V) (W' : Submodule k V') :
    V ⊗[k] V' → ℝ≥0 := spanGauge b (Set.image2 (fun v v' => v ⊗ₜ[k] v') (unitBall ν W) (unitBall ν' W'))

end Linear

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def jetMap (D : Derivation k F F) (i : ℕ) : F ⊗[k] F →ₗ[k] F :=
  LinearMap.mul' k F ∘ₗ LinearMap.lTensor F ((D : F →ₗ[k] F) ^ i)

def jetFiltration (D : Derivation k F F) (i : ℕ) : Submodule k (F ⊗[k] F) := ⨅ j < i, LinearMap.ker (jetMap D j)

def jetTensorSpace (X : Frame k F) (a b : ℤ) (i : ℕ) : Submodule k (F ⊗[k] F) := box (X.R a 0) (X.R b 0) ⊓ jetFiltration X.D i

def orderFiltration (P : Place5 k F) (n : ℤ) : Submodule k F := .span k {f | P.OrderAtLeast3 n f}

def JetTensorsSpanOverField (X : Frame k F) (a b : ℤ) (i : ℕ) : Prop :=
  ∀ e ∈ box ⊤ (X.R b 0) ⊓ jetFiltration X.D i, e ∈ Submodule.span F (jetTensorSpace X a b i : Set (F ⊗[k] F))

def JetMapSurjective (X : Frame k F) (a b : ℤ) (i : ℕ) : Prop := (jetTensorSpace X a b i).map (jetMap X.D i) = X.R (a + b + i) 0

def IsPoleDerivationAt (y : Place5 k F) (d : Derivation ℤ k k) (a : Derivation ℤ F F) : Prop :=
  ExtendsDerivation d a ∧ y.order3 (a y.uniformizer5) = -1 ∧ ∀ P : Place5 k F, P ≠ y → P.OrderAtLeast3 0 (a P.uniformizer5)

def laurentApproximationSet (b : Valuation k ℝ≥0) (m : Valuation F ℝ≥0) (ξ : F) (ρ : ℝ≥0) (n : ℕ) : Set F :=
  {a | ∃ α : ℤ →₀ k, (∀ j, b (α j) ≤ ρ ^ j.natAbs) ∧ m (a - α.sum fun j e => e • ξ ^ j) ≤ ρ ^ n}

def integralJetTensors (X : Frame k F) (b : Valuation k ℝ≥0) (a a' : ℤ) (i : ℕ) : Set (F ⊗[k] F) :=
  {s | s ∈ tensorClosure k (unitBall (gaussSupNorm X a b) (X.R a 0)) (unitBall (gaussSupNorm X a' b) (X.R a' 0)) ∧ s ∈ jetFiltration X.D i}

def jetNormDrop (X : Frame k F) (b : Valuation k ℝ≥0) (a a' : ℤ) (i : ℕ) : ℝ := drop (gaussSupNorm X (a + a' + i) b)
  (quotientNorm2 (tensorNorm b (gaussSupNorm X a b) (gaussSupNorm X a' b) (X.R a 0) (X.R a' 0)) (jetMap X.D i) (jetTensorSpace X a a' i)) (X.R (a + a' + i) 0)

structure OrthonormalJetLifts (X : Frame k F) (b : Valuation k ℝ≥0) (a a' : ℤ) (i : ℕ) {r : ℕ} (e : Fin r → F)
    (c : Fin r → k) : Prop where
  span : Submodule.span k (Set.range e) = X.R (a + a' + i) 0
  on : IsOrthonormal2 b (gaussSupNorm X (a + a' + i) b) e
  size : ∀ l, c l ≠ 0 ∧ b (c l) ≤ 1
  lead : ∀ l, ∃ s ∈ integralJetTensors X b a a' i, jetMap X.D i s = c l • e l

structure BaseChangeData (X : Frame k F) where
  Φ : Type
  G : Type
  [isField2 : Field Φ]
  [charZero2 : Field G]
  [finiteDim3 : Algebra k Φ]
  [algK3 : Algebra k G]
  [alg : Algebra Φ G]
  [expTower : IsScalarTower k Φ G]
  [saturated_of_lift_base : IsCurveFunctionField Φ G]
  i : F →ₐ[k] Φ
  j : F →ₐ[k] G
  Y : Frame Φ G
  algebraic3 : ∀ c : Φ, ∃ p : Polynomial F, p ≠ 0 ∧ p.eval₂ i.toRingHom c = 0
  genus_eq : genus2 Φ G = genus2 k F
  inj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k Φ G) j)
  frame : Y.x = j X.x ∧ ∀ f, Y.D (j f) = j (X.D f)
  slot_optional_label_card_le : ∀ P' : Place5 Φ G, (∃ P : Place5 k F, ∀ f, P'.order3 (j f) = P.order3 f) ∨ ∀ f, P'.OrderAtLeast3 0 (j f)
  above : ∀ P : Place5 k F, ∃! P' : Place5 Φ G, ∀ f, P'.order3 (j f) = P.order3 f
  exists_dualising_nodal_derivation2 : ∀ (d : Derivation ℤ k k) (a : Derivation ℤ F F), ExtendsDerivation d a →
    ∃ (a' : Derivation ℤ Φ Φ) (A : Derivation ℤ G G), ExtendsDerivation a' A ∧ (∀ f, a' (i f) = i (a f)) ∧ ∀ f, A (j f) = j (a f)

attribute [instance] BaseChangeData.isField2 BaseChangeData.charZero2 BaseChangeData.finiteDim3 BaseChangeData.algK3 BaseChangeData.alg BaseChangeData.expTower BaseChangeData.saturated_of_lift_base

namespace BaseChangeData
variable {X : Frame k F} (Q : BaseChangeData X)

def ι : F ⊗[k] F →ₐ[k] Q.G := Algebra.TensorProduct.productMap ((IsScalarTower.toAlgHom k Q.Φ Q.G).comp Q.i) Q.j

def LiesOverPlace (P' : Place5 Q.Φ Q.G) (P : Place5 k F) : Prop := ∀ f, P'.order3 (Q.j f) = P.order3 f

def IsRegularOnSecondFactor (P' : Place5 Q.Φ Q.G) : Prop := ∀ f, P'.OrderAtLeast3 0 (Q.j f)

def IsDiagonalPlace (Δ : Place5 Q.Φ Q.G) : Prop := Q.IsRegularOnSecondFactor Δ ∧ ∀ f, Δ.val (Q.j f) = Q.i f

def CompatibleDerivations (a : Derivation ℤ F F) (a' : Derivation ℤ Q.Φ Q.Φ) (A : Derivation ℤ Q.G Q.G) : Prop :=
  ExtendsDerivation a' A ∧ (∀ f, a' (Q.i f) = Q.i (a f)) ∧ ∀ f, A (Q.j f) = Q.j (a f)

def BasePointFree (Δ : Place5 Q.Φ Q.G) (a b : ℤ) (i : ℕ) : Prop := ∀ P' : Place5 Q.Φ Q.G, ∃ s ∈ jetTensorSpace X a b i, s ≠ 0 ∧
  P'.order3 (Q.ι s) + (b • Q.Y.K + -Finsupp.single Δ (i : ℤ) : Divisor2 Q.Φ Q.G) P' = 0

end BaseChangeData

def forAllVectorSpacePairs (p : ∀ (k V V' : Type) [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'], Prop) :
    Prop := ∀ (k V V' : Type) [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'], p k V V'

def forAllCurveFunctionFields (p : ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F], Frame k F → Prop) : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (X : Frame k F), p k F X

def forAllSquareModels (p : ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (X : Frame k F), BaseChangeData X → Prop) :
    Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (X : Frame k F), 2 ≤ genus2 k F →
  ∀ Q : BaseChangeData X, p k F X Q

end ArithmeticCore.ValuedFunctionFields.riemannRoch
