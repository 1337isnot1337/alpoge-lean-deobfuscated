/- Reading edition
Defines an abstract fiber model of complex differential forms with wedge, contraction,
pullback action and Hermitian pairing, and states its derivative, Lefschetz, mollifier and
L² holomorphic-limit properties as propositions.
-/

import P.Varieties.H.HodgePackageHarmonicTheory

noncomputable section

open Filter Topology Metric Complex MeasureTheory
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties2.OperatorModel

abbrev E (n : ℕ) : Type := Fin n → ℂ
abbrev SquareMatrix (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

def coordProj2 (j : Fin n) : E n →L[ℝ] ℂ := ContinuousLinearMap.proj j
def conjForm (ξ : E n →L[ℝ] ℂ) : E n →L[ℝ] ℂ := (conjCLE : ℂ →L[ℝ] ℂ) ∘L ξ
def complexStructure3 (n : ℕ) : E n →L[ℝ] E n := I • ContinuousLinearMap.id ℝ (E n)

def isComplexLinear (A : E n →L[ℝ] E n) : Prop := ∀ y, A (I • y) = I • A y
def toMatrix5 (A : E n →L[ℝ] E n) : SquareMatrix n := Matrix.of fun i j => A (Pi.single j 1) i
def complexLinearPart3 (X : E n →L[ℝ] E n) : E n →L[ℝ] E n := (1 / 2 : ℝ) • (X + complexStructure3 n ∘L X ∘L complexStructure3 n)

def pull (A : E n →L[ℝ] E n) (g : SquareMatrix n) : SquareMatrix n := (toMatrix5 A)ᵀ * g * (toMatrix5 A).map (starRingEnd ℂ)

def holomorphicPartial {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (j : Fin n) (f : E n → F) (y : E n) : F :=
  (1 / 2 : ℂ) • (fderiv ℝ f y (Pi.single j 1) - I • fderiv ℝ f y (Pi.single j I))
def antiholomorphicPartial {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (j : Fin n) (f : E n → F) (y : E n) : F :=
  (1 / 2 : ℂ) • (fderiv ℝ f y (Pi.single j 1) + I • fderiv ℝ f y (Pi.single j I))

structure FormFiberModel (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] where
  e : (E n →L[ℝ] ℂ) →L[ℂ] V →L[ℂ] V
  i : E n →L[ℝ] V →L[ℂ] V
  pairing_gamma_eq_det_mul : V
  Γ : (E n →L[ℝ] E n) → V →L[ℂ] V
  q : V →L⋆[ℂ] V →L[ℂ] ℂ
  wedge_anticomm : ∀ ξ ζ, e ξ * e ζ + e ζ * e ξ = 0
  ii : ∀ X Y, i X * i Y + i Y * i X = 0
  anticomm_eq_smul_one : ∀ ξ X, e ξ * i X + i X * e ξ = ξ X • 1
  annihilateVacuum : ∀ X, i X pairing_gamma_eq_det_mul = 0
  cyc : ∀ W : Submodule ℂ V, pairing_gamma_eq_det_mul ∈ W → (∀ ξ, ∀ u ∈ W, e ξ u ∈ W) → W = ⊤
  fixVacuum : ∀ A, Γ A pairing_gamma_eq_det_mul = pairing_gamma_eq_det_mul
  conj4 : ∀ A ξ, Γ A * e ξ = e (ξ ∘L A) * Γ A
  adjoint_powAct : ∀ ξ u v, q (e ξ u) v = q u (e (conjForm ξ) v)
  contraction_symm : ∀ X u v, q (i X u) v = q u (i X v)
  hermitian : ∀ u v, starRingEnd ℂ (q u v) = q v u
  top_pairing_self_eq_one : q ((List.ofFn fun j => e (coordProj2 j)).prod pairing_gamma_eq_det_mul) ((List.ofFn fun j => e (coordProj2 j)).prod pairing_gamma_eq_det_mul) = 1

namespace FormFiberModel
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : FormFiberModel n V)

def top : V := (List.ofFn fun j => G.e (coordProj2 j)).prod G.pairing_gamma_eq_det_mul
def a (j : Fin n) : V →L[ℂ] V := G.e (coordProj2 j)
def b (j : Fin n) : V →L[ℂ] V := G.e (conjForm (coordProj2 j))
def conjLinearPart (w : E n) : V →L[ℂ] V := (1 / 2 : ℂ) • (G.i w - I • G.i (I • w))
def antiholContraction (w : E n) : V →L[ℂ] V := (1 / 2 : ℂ) • (G.i w + I • G.i (I • w))
def a' (j : Fin n) : V →L[ℂ] V := G.conjLinearPart (Pi.single j 1)
def b' (j : Fin n) : V →L[ℂ] V := G.antiholContraction (Pi.single j 1)
def shiftDerivation (X : E n →L[ℝ] E n) : V →L[ℂ] V := ∑ j, (G.e (coordProj2 j ∘L X) * G.a' j + G.e (conjForm (coordProj2 j) ∘L X) * G.b' j)
def endoAction (X : E n →L[ℝ] E n) : V →L[ℂ] V := ∑ j, G.e (coordProj2 j ∘L complexLinearPart3 X) * G.a' j
def beltramiBarAction (X : E n →L[ℝ] E n) : V →L[ℂ] V := -∑ j, G.e (conjForm (coordProj2 j) ∘L complexLinearPart3 X) * G.b' j
def N : V →L[ℂ] V := ∑ j, (G.a j * G.a' j - G.b j * G.b' j)
def h : V →L[ℂ] V := ∑ j, (G.a j * G.a' j + G.b j * G.b' j - 1)
def L (g : SquareMatrix n) : V →L[ℂ] V := I • ∑ j, ∑ k, g j k • (G.a j * G.b k)
def Λ (g : SquareMatrix n) : V →L[ℂ] V := -I • ∑ j, ∑ k, g⁻¹ k j • (G.b' k * G.a' j)
def T (g : SquareMatrix n) : V →L[ℂ] V := G.N + I • (G.L g - G.Λ g)
def σ (g : SquareMatrix n) : V →L[ℂ] V := alternatingProjectorSum n (G.T g)
def IsPairingAdjoint (X Y : V →L[ℂ] V) : Prop := ∀ u v, G.q (X u) v = G.q u (Y v)
def delOp (f : E n → V) (y : E n) : V := ∑ j, G.a j (holomorphicPartial j f y)
def zerothOrderOp (f : E n → V) (y : E n) : V := ∑ j, G.b j (antiholomorphicPartial j f y)
def fullOperator (f : E n → V) (y : E n) : V := G.delOp f y + G.zerothOrderOp f y

end FormFiberModel

def forallFormModels (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (_G : FormFiberModel n V), Prop) : Prop :=
  ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (G : FormFiberModel n V), p n V G

def FormModelsExist : Prop := ∀ n : ℕ, ∃ m : ℕ, Nonempty (FormFiberModel n (Fin m → ℂ))

def PullbackActionProperties : Prop := forallFormModels fun n _ _ _ _ G => G.Γ (ContinuousLinearMap.id ℝ (E n)) = 1 ∧
  (∀ A B, G.Γ (A ∘L B) = G.Γ B * G.Γ A) ∧ ContDiff ℝ ∞ G.Γ ∧ (∀ A X, G.Γ A * G.i (A X) = G.i X * G.Γ A) ∧
  (∀ A u v, G.q (G.Γ A u) (G.Γ A v) = (A.det : ℝ) * G.q u v) ∧
  ∀ A, isComplexLinear A → G.Γ A G.top = (toMatrix5 A).det • G.top ∧ A.det = ‖(toMatrix5 A).det‖ ^ 2 ∧
    (∀ w, G.Γ A * G.conjLinearPart (A w) = G.conjLinearPart w * G.Γ A) ∧ ∀ B g, isComplexLinear B → pull (A ∘L B) g = pull B (pull A g)

def ContractionIdentities : Prop := forallFormModels fun n _ _ _ _ G =>
  (∀ ξ w, G.e ξ * G.conjLinearPart w + G.conjLinearPart w * G.e ξ = ((1 / 2 : ℂ) * (ξ w - I * ξ (I • w))) • 1 ∧
    G.e ξ * G.antiholContraction w + G.antiholContraction w * G.e ξ = ((1 / 2 : ℂ) * (ξ w + I * ξ (I • w))) • 1 ∧ G.IsPairingAdjoint (G.conjLinearPart w) (G.antiholContraction w) ∧
    G.conjLinearPart w = ∑ j, w j • G.a' j) ∧
  (∀ X ξ, G.shiftDerivation X * G.e ξ - G.e ξ * G.shiftDerivation X = G.e (ξ ∘L X)) ∧ (∀ X, G.shiftDerivation X G.pairing_gamma_eq_det_mul = 0) ∧
  (∀ A X X', X ∘L A = A ∘L X' → G.Γ A * G.shiftDerivation X = G.shiftDerivation X' * G.Γ A ∧
    (isComplexLinear A → G.Γ A * G.endoAction X = G.endoAction X' * G.Γ A ∧ G.Γ A * G.beltramiBarAction X = G.beltramiBarAction X' * G.Γ A)) ∧
  G.N = -I • G.shiftDerivation (complexStructure3 n) ∧ G.h = G.shiftDerivation (ContinuousLinearMap.id ℝ (E n)) - (n : ℂ) • 1 ∧
  (∀ j, IsAdEigenvector G.N (G.a j) 1 ∧ IsAdEigenvector G.N (G.b j) (-1) ∧ IsAdEigenvector G.N (G.a' j) (-1) ∧ IsAdEigenvector G.N (G.b' j) 1 ∧
    IsAdEigenvector G.h (G.a j) 1 ∧ IsAdEigenvector G.h (G.b j) 1 ∧ IsAdEigenvector G.h (G.a' j) (-1) ∧ IsAdEigenvector G.h (G.b' j) (-1)) ∧
  G.IsPairingAdjoint G.N G.N ∧ G.N G.top = (n : ℂ) • G.top ∧ G.h G.top = 0 ∧ (∀ j, G.a j G.top = 0 ∧ G.b' j G.top = 0) ∧
  (∀ u, (∀ j, G.a j u = 0 ∧ G.b' j u = 0) → ∃ c : ℂ, u = c • G.top) ∧
  ∀ X, IsAdEigenvector G.N (G.endoAction X) (-2) ∧ G.IsPairingAdjoint (G.endoAction X) (G.beltramiBarAction X) ∧
    -I • G.shiftDerivation (complexStructure3 n ∘L X - X ∘L complexStructure3 n) = (2 : ℂ) • (G.endoAction X + G.beltramiBarAction X)

def LefschetzTripleProperties : Prop := forallFormModels fun n _ _ _ _ G => ∀ g : SquareMatrix n, g.PosDef → IsSl2Triple2 (G.L g) (G.Λ g) G.h ∧ Commute G.N (G.L g) ∧
  Commute G.N (G.Λ g) ∧ (∀ ξ, Commute (G.L g) (G.e ξ)) ∧ G.IsPairingAdjoint (G.L g) (-G.L g) ∧ G.IsPairingAdjoint (G.Λ g) (-G.Λ g) ∧
  G.T g G.top = (n : ℂ) • G.top ∧ ∀ A, isComplexLinear A → A.det ≠ 0 → (pull A g).PosDef ∧ (pull A g).det = (A.det : ℝ) * g.det ∧
    G.Γ A * G.L g = G.L (pull A g) * G.Γ A ∧ G.Γ A * G.Λ g = G.Λ (pull A g) * G.Γ A ∧
      G.Γ A * G.σ g = G.σ (pull A g) * G.Γ A

def hermQuadForm (g : SquareMatrix n) (w : E n) : ℝ := (w ⬝ᵥ g *ᵥ star w).re

def ComplexLinearPullFacts : Prop := ∀ n : ℕ, (∀ A : E n →L[ℝ] E n, isComplexLinear A → A.det = ‖(toMatrix5 A).det‖ ^ 2 ∧ (∀ w, A w = toMatrix5 A *ᵥ w) ∧
    (∀ B, toMatrix5 (A ∘L B) = toMatrix5 A * toMatrix5 B) ∧ (∀ X, complexLinearPart3 (A ∘L X) = A ∘L complexLinearPart3 X ∧ complexLinearPart3 (X ∘L A) = complexLinearPart3 X ∘L A) ∧ complexLinearPart3 A = 0 ∧
    ∀ g : SquareMatrix n, (∀ B, pull (A ∘L B) g = pull B (pull A g)) ∧ (∀ w, hermQuadForm (pull A g) w = hermQuadForm g (A w)) ∧
      (pull A g).det = (A.det : ℝ) * g.det ∧ (g.PosDef → A.det ≠ 0 → (pull A g).PosDef)) ∧
  (∀ g : SquareMatrix n, g.PosDef → 0 < g.det.re ∧ g.det = (g.det.re : ℝ) ∧
    ∃ A A' : E n →L[ℝ] E n, isComplexLinear A ∧ isComplexLinear A' ∧ A ∘L A' = .id ℝ _ ∧ A' ∘L A = .id ℝ _ ∧ 0 < A.det ∧ g = pull A 1) ∧
  ∀ (a : ℂ) (X Y : E n →L[ℝ] E n), complexLinearPart3 (a • X + Y) = a • complexLinearPart3 X + complexLinearPart3 Y ∧ complexLinearPart3 (complexLinearPart3 X) = complexLinearPart3 X

def HodgeSignPositivity : Prop := forallFormModels fun n _ _ _ _ G => ∀ g : SquareMatrix n, g.PosDef → HasSl2Weights n (G.T g) ∧ G.IsPairingAdjoint (G.σ g) (G.σ g) ∧
  (∀ u, u ≠ 0 → 0 < (G.q u (G.σ g u)).re) ∧ G.σ g * G.Λ g = -(G.L g * G.σ g) ∧ Commute G.N (G.σ g)

def BeltramiActionBound : Prop := forallFormModels fun n _ _ _ _ G => ∀ (g : SquareMatrix n) (X : E n →L[ℝ] E n) (c : ℝ), g.PosDef →
  (∀ w, hermQuadForm g (complexLinearPart3 X w) ≤ c ^ 2 * hermQuadForm g w) → ∀ u,
    (G.q (G.endoAction X u) (G.σ g (G.endoAction X u))).re ≤ (n * c) ^ 2 * (G.q u (G.σ g u)).re

def Sl2FormLaws : Prop := forallFormModels fun n _ _ _ _ G => HasSl2Weights n (G.N - G.h) ∧ HasSl2Weights n (G.N + G.h) ∧
  (∀ u, prob n 0 (G.N - G.h) u = u ↔ ∀ j, G.b' j u = 0) ∧ (∀ u, prob n 0 (G.N + G.h) u = u ↔ ∀ j, G.a j u = 0) ∧
  (∀ u, (∀ j, G.b' j u = 0) → prob n 1 (G.N + G.h) u = u → u = G.conjLinearPart (fun j => G.q G.top (G.a j u)) G.top) ∧
  (∀ w j, G.a j (G.conjLinearPart w G.top) = w j • G.top ∧ G.b' j (G.conjLinearPart w G.top) = 0) ∧
  (∀ X, prob n 1 (G.N - G.h) (G.endoAction X G.top) = G.endoAction X G.top ∧ prob n 1 (G.N + G.h) (G.endoAction X G.top) = G.endoAction X G.top ∧
    (G.endoAction X G.top = 0 → complexLinearPart3 X = 0)) ∧
  ∀ (g : SquareMatrix n) w, G.L g (G.conjLinearPart w G.top) = -I • ∑ k, (∑ j, w j * g j k) • G.b k G.top

def DelBarIdentities : Prop := forallFormModels fun n V _ _ _ G => ∀ (f : E n → V) (y : E n), ContDiffAt ℝ ∞ f y →
  ContDiffAt ℝ ∞ (G.delOp f) y ∧ ContDiffAt ℝ ∞ (G.zerothOrderOp f) y ∧ G.fullOperator (G.fullOperator f) y = 0 ∧ G.zerothOrderOp (G.zerothOrderOp f) y = 0 ∧
  G.N (G.fullOperator f y) - G.fullOperator (fun z => G.N (f z)) y = G.delOp f y - G.zerothOrderOp f y ∧
  G.N (G.delOp f y) - G.delOp (fun z => G.N (f z)) y = G.delOp f y ∧
  G.N (G.zerothOrderOp f y) - G.zerothOrderOp (fun z => G.N (f z)) y = -G.zerothOrderOp f y ∧
  G.h (G.fullOperator f y) - G.fullOperator (fun z => G.h (f z)) y = G.fullOperator f y ∧
  (∀ X, G.i X (G.fullOperator f y) + G.fullOperator (fun z => G.i X (f z)) y = fderiv ℝ f y X) ∧
  (∀ φ : E n → ℂ, ContDiffAt ℝ ∞ φ y → G.fullOperator (fun z => φ z • f z) y = φ y • G.fullOperator f y + G.e (fderiv ℝ φ y) (f y) ∧
    G.fullOperator (fun z => G.e (fderiv ℝ φ z) (f z)) y = -G.e (fderiv ℝ φ y) (G.fullOperator f y)) ∧
  (∀ φ : E n → ℂ, ContDiffAt ℝ ∞ φ y → G.zerothOrderOp (fun z => φ z • f z) y = φ y • G.zerothOrderOp f y + ∑ k, antiholomorphicPartial k φ y • G.b k (f y)) ∧
  ∀ W : E n → E n, ContDiffAt ℝ ∞ W y →
    G.zerothOrderOp (fun z => G.conjLinearPart (W z) (f z)) y + G.conjLinearPart (W y) (G.zerothOrderOp f y) = G.endoAction (fderiv ℝ W y) (f y) ∧
    G.zerothOrderOp (fun z => G.endoAction (fderiv ℝ W z) (f z)) y = G.endoAction (fderiv ℝ W y) (G.zerothOrderOp f y)

def DiffeoNaturality : Prop := forallFormModels fun n V _ _ _ G => ∀ (f : E n → V) (τ : E n → E n) (y : E n), ContDiffAt ℝ ∞ τ y →
  ContDiffAt ℝ ∞ f (τ y) → ContDiffAt ℝ ∞ (fun z => G.Γ (fderiv ℝ τ z) (f (τ z))) y ∧
    G.fullOperator (fun z => G.Γ (fderiv ℝ τ z) (f (τ z))) y = G.Γ (fderiv ℝ τ y) (G.fullOperator f (τ y))

def IsTestFunction {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Set (E n)) (f : E n → F) : Prop :=
  IsCompact K ∧ ContDiff ℝ ∞ f ∧ ∀ y ∉ K, f y = 0

def l2Norm {F : Type} [NormedAddCommGroup F] (f : E n → F) : ℝ := Real.sqrt (∫ y, ‖f y‖ ^ 2)

def IntegrationByParts2 : Prop := forallFormModels fun n V _ _ _ G => ∀ (K K' : Set (E n)) (f f' : E n → V), IsTestFunction K f → IsTestFunction K' f' →
  ∫ y, G.q (G.fullOperator f y) (f' y) = -∫ y, G.q (f y) (G.fullOperator f' y)

def ConvolutionEstimates : Prop := ∀ (n : ℕ) (F F' Z : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] [MeasurableSpace Z] (ν : Measure Z) [SFinite ν]
  (φ : Z → E n) (K : Set (E n)) (f : E n → F), Measurable φ → IsTestFunction K f →
  (∀ (m : Z → ℝ) (u : E n → F'), Integrable m ν → (∀ z, 0 ≤ m z) → Continuous u →
    (∀ y, ‖u y‖ ≤ ∫ z, m z * ‖f (y - φ z)‖ ∂ν) → l2Norm u ≤ (∫ z, m z ∂ν) * l2Norm f) ∧
  ∀ (c : Z → F →L[ℝ] F') (ε : ℝ), Integrable c ν → (∀ᵐ z ∂ν, c z ≠ 0 → ‖φ z‖ ≤ ε) →
    IsTestFunction (cthickening ε K) (fun y => ∫ z, c z (f (y - φ z)) ∂ν) ∧
      ∀ y X, fderiv ℝ (fun y => ∫ z, c z (f (y - φ z)) ∂ν) y X = ∫ z, c z (fderiv ℝ f (y - φ z) X) ∂ν

structure isRadialMollifier (κ : E n → ℝ) : Prop where
  test : IsTestFunction (closedBall 0 1) κ
  nonneg : ∀ z, 0 ≤ κ z
  circleInvariant : ∀ (u : ℂ) z, ‖u‖ = 1 → κ (u • z) = κ z
  mass : ∫ z, κ z = 1
def mollify2 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (κ : E n → ℝ) (ε : ℝ) (f : E n → F) (y : E n) : F :=
  ∫ z, κ z • f (y - ε • z)
def FormFiberModel.hom {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : FormFiberModel n V) (κ : E n → ℝ) (ε : ℝ) (f : E n → V)
    (y : E n) : V := -∫ z, ∫ s in (0 : ℝ)..ε, κ z • G.i z (f (y - s • z))

def MollifierHomotopyFacts : Prop := (∀ n, ∃ κ : E n → ℝ, isRadialMollifier κ) ∧ forallFormModels fun n V _ _ _ G => ∀ κ, isRadialMollifier κ → ∃ C, ∀ ε > (0 : ℝ),
  ∀ (K : Set (E n)) (f : E n → V), IsTestFunction K f → IsTestFunction (cthickening ε K) (mollify2 κ ε f) ∧ IsTestFunction (cthickening ε K) (G.hom κ ε f) ∧
    l2Norm (mollify2 κ ε f) ≤ l2Norm f ∧ l2Norm (G.hom κ ε f) ≤ C * ε * l2Norm f ∧ IsTestFunction K (G.fullOperator f) ∧ G.fullOperator (mollify2 κ ε f) = mollify2 κ ε (G.fullOperator f) ∧
    mollify2 κ ε f - f = G.fullOperator (G.hom κ ε f) + G.hom κ ε (G.fullOperator f) ∧
    ∀ (K' : Set (E n)) (f' : E n → V) (c : ℂ), IsTestFunction K' f' → mollify2 κ ε (c • f + f') = c • mollify2 κ ε f + mollify2 κ ε f' ∧
      G.hom κ ε (c • f + f') = c • G.hom κ ε f + G.hom κ ε f' ∧
      ∫ y, G.q (mollify2 κ ε f y) (f' y) = ∫ y, G.q (f y) (mollify2 κ ε f' y)

def FriedrichsCommutatorBound : Prop := forallFormModels fun n V _ _ _ G => ∀ κ : E n → ℝ, isRadialMollifier κ →
  (∀ (K₀ : Set (E n)) (b : E n → V →L[ℂ] V), IsTestFunction K₀ b → ∃ C, ∀ ε > (0 : ℝ), ∀ (K : Set (E n)) (f : E n → V), IsTestFunction K f →
    l2Norm (G.fullOperator fun y => b y (mollify2 κ ε f y) - mollify2 κ ε (fun z => b z (f z)) y) ≤ C * l2Norm f) ∧
  ∀ ε > (0 : ℝ), ∃ C, ∀ (K : Set (E n)) (f : E n → V), IsTestFunction K f → l2Norm (G.fullOperator (mollify2 κ ε f)) ≤ C * l2Norm f ∧
    ∀ y, ‖mollify2 κ ε f y‖ ≤ C * l2Norm f ∧ ‖fderiv ℝ (mollify2 κ ε f) y‖ ≤ C * l2Norm f

def HolomorphicL2Limit : Prop := ∀ (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (y₀ : E n) (R : ℝ)
  (f : ℕ → E n → F), 0 < R → (∀ k, ContDiffOn ℝ ∞ (f k) (ball y₀ (3 * R))) →
  (∀ ε > (0 : ℝ), ∀ᶠ p : ℕ × ℕ in atTop, ∫ y in ball y₀ (2 * R), ‖f p.1 y - f p.2 y‖ ^ 2 ≤ ε) →
  (∀ j, Tendsto (fun k => ∫ y in ball y₀ (2 * R), ‖antiholomorphicPartial j (f k) y‖ ^ 2) atTop (𝓝 0)) →
    ∃ u : E n → F, DifferentiableOn ℂ u (ball y₀ R) ∧ Tendsto (fun k => ∫ y in ball y₀ R, ‖f k y - u y‖ ^ 2) atTop (𝓝 0) ∧
      ∃ C, ∀ y ∈ ball y₀ R, ‖u y‖ ≤ C

end ProjectiveVarieties2.OperatorModel
