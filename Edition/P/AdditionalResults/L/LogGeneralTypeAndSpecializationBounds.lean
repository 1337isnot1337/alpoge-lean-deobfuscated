/- Reading edition
Defines logarithmic general type through valuation bounds on logarithmic Jacobians and
formulates height, hyperbolicity and descent statements for partial homomorphisms into
function fields.
-/

import P.AdditionalResults.U.UniformGeneralTypePointBounds
import P.AdditionalResults.D.DiscreteValuationPlacesAndOrders

set_option autoImplicit false
noncomputable section
namespace PartialHomomorphisms
open MvPolynomial IntermediateField ArithmeticBackground UniformBounds2 GT Set

section cmFieldPropertiesProof
variable (k E : Type) [Field k] [Field E] [Algebra k E] {Ω R ι α : Type} [Field Ω] [Field R] [Algebra Ω R] {n : ℕ}
def genus2 : ℕ :=
  sInf {g | ∀ D : IndexSet k E →₀ ℕ, ∃ f : Fin (D.degree + 1 - g) → E, LinearIndependent k f ∧ ∀ i (v : IndexSet k E), v.OrderGE (f i) (-D v)}
variable {E}
def CoordinateFamily (Λ : Type) [CommRing Λ] [Algebra Λ R] [Algebra Λ E] (G : Finset R) (p : R → E) : Prop :=
  ∃ φ : Algebra.adjoin Λ (G : Set R) →ₐ[Λ] E, ∀ a, φ a = p a
def IsAdapted {Γ : Type} [LinearOrderedCommMonoidWithZero Γ] (J : Set ι) (w : Valuation E Γ) (x : ι → E) : Prop := ∃ j ∈ J, ∀ i, w (x i) ≤ w (x j)
def count2 (J : Set ι) (y : ι → E) : ℕ := {v : IndexSet k E | ¬ IsAdapted J v.val y}.ncard
def IsDualTranscendenceFrame (z : Fin n → R) (D : Fin n → Derivation Ω R R) : Prop :=
  (⊤ : IntermediateField Ω R).FG ∧ IsTranscendenceBasis Ω z ∧ (Matrix.of fun i j => D i (z j)) = 1
def Log2 (D : Fin n → Derivation Ω R R) (J : Set ι) (x : ι → R) (m : ℕ) (a : α → R) (f : R) : Prop :=
  ∀ O : ValuationSubring R, IsDiscreteValuationRing O → (∀ c : Ω, algebraMap Ω R c ∈ O) → ∃ (l : α) (u : Fin n → R),
    (IsAdapted J O.valuation x → ∀ j, O.valuation (u j) = 1) ∧ O.valuation f ≤ O.valuation (a l * (Matrix.of fun i j => D i (u j) / u j).det ^ m)
variable (Ω) in
def LogGeneralType (J : Set ι) (x : ι → R) : Prop := ∃ (n : ℕ) (z : Fin n → R) (D : Fin n → Derivation Ω R R) (m : ℕ) (g : R),
  IsDualTranscendenceFrame z D ∧ 0 < m ∧ g ≠ 0 ∧ Log2 D J x m ![1] g ∧ ∀ i, Log2 D J x m ![1] (g * z i)
variable (R) in
def UniformlyOnCurveSpecializations [Algebra k R] (q : ℕ → ∀ (E : Type) [Field E] [Algebra k E], (R → E) → Prop) : Prop :=
  ∃ (G : Finset R) (C : ℕ), ∀ (E : Type) [Field E] [Algebra k E] [OneVariableFunctionField k E] (p : R → E), CoordinateFamily k G p → q C E p
end cmFieldPropertiesProof

def AdmissiblePathPair (q : ∀ (k Ω R ι β : Type) [Field k] [Field Ω] [Field R] [Algebra Ω R] [Algebra k R] [Fintype ι] [Fintype β], Set ι → (ι → R) → (β → R) → Prop) : Prop :=
  PrimeDefects fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → ∀ (ι β : Type) [Fintype ι] [Fintype β] (J : Set ι) (x : ι → R) (b : β → Ω),
    (∃ j ∈ J, x j ≠ 0) → Algebra.IsAlgebraic (adjoin k (range b)) Ω → q k Ω R ι β J x (algebraMap Ω R ∘ b)

def LogFormHeightBound : Prop := AdmissiblePathPair fun k Ω R _ _ _ _ _ _ _ _ _ J x b => Algebra.IsAlgebraic (adjoin Ω {c | ∃ i j, c = x i / x j}) R →
  ∀ n z (D : Fin n → Derivation Ω R R), IsDualTranscendenceFrame z D → ∀ m > 0, ∀ (r s : ℕ) (a : Fin r → R) (f : Fin s → R), a ≠ 0 → (∀ i, Log2 D J x m a (f i)) → ∀ ε > (0 : ℝ),
    UniformlyOnCurveSpecializations k R fun C E _ _ p => (ht k (p ∘ f) : ℝ) ≤ m * count2 k J (p ∘ x) + ht k (p ∘ a) + ε * ht k (p ∘ x) + (C * (genus2 k E + ∑ i, indexWeight k (p (b i))) : ℕ)
def HeightConductorBound : Prop := AdmissiblePathPair fun k Ω R _ _ _ _ _ _ _ _ _ J x b => LogGeneralType Ω J x →
  UniformlyOnCurveSpecializations k R fun C E _ _ p => ht k (p ∘ x) ≤ (C * (2 * genus2 k E + count2 k J (p ∘ x) - 2 + ∑ i, indexWeight k (p (b i))) : ℕ)
def Hyperbolic2 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N δ : ℕ), ∃ B : ℕ, ∀ X : Set (Fin N → k), GeneralPosition2.CutOutInWeight2 δ X →
  ∀ (R : Type) [Field R] [Algebra k R] (ξ : Fin N → R), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → GeneralType2 k (adjoin k (range ξ)) →
    ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ B ∧ aeval ξ P ≠ 0 ∧ ∀ (E : Type) [Field E] [Algebra k E] [OneVariableFunctionField k E] (y : Fin N → E),
      (∀ Q : MvPolynomial (Fin N) k, aeval ξ Q = 0 → aeval y Q = 0) → aeval y P ≠ 0 → ∀ i, indexWeight k (y i) ≤ B * (genus2 k E - 1)
def SmoothHypersurfaceHeightBound : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N d : ℕ) (F : MvPolynomial (Fin N) k), F.IsHomogeneous d →
  (∀ x, (∀ i, eval x (pderiv i F) = 0) → x = 0) → ∀ ε > (0 : ℝ), ∃ (P : MvPolynomial (Fin N) k) (C : ℕ), P ≠ 0 ∧
    ∀ (E : Type) [Field E] [Algebra k E] [OneVariableFunctionField k E] (y : Fin N → E), aeval y P ≠ 0 →
      (d - N - ε) * ht k y ≤ {v : IndexSet k E | d * v.placeOrder3 y < v.ord2 (aeval y F)}.ncard + C * genus2 k E

def GeneralTypeSpecializationDescent : Prop := PrimeDefects fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → (⊤ : IntermediateField k Ω).FG → GeneralType2 Ω R →
  (∀ G : Finset R, ∃ p : R → Ω, CoordinateFamily Ω G p) → ∃ K : IntermediateField k R, GeneralType2 k K ∧ adjoin Ω (K : Set R) = ⊤ ∧
    Algebra.trdeg Ω R = Algebra.trdeg k K ∧ ∀ a ∈ K, ∃ G : Finset R, ∀ p : R → Ω, CoordinateFamily Ω G p → p a ∈ range (algebraMap k Ω)
def HyperellipticGeneralTypeCriterion : Prop := (∀ (k E : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field E] [Algebra k E] [OneVariableFunctionField k E], ratIndicator k E = 2 - 2 * genus2 k E) ∧
  ∀ (Ω R ι : Type) [Field Ω] [CharZero Ω] [Field R] [Algebra Ω R] [Fintype ι] [Nonempty ι] (x : ι → R), LogGeneralType Ω univ x ↔ GeneralType2 Ω R

def Quantitative2 : Prop := LogFormHeightBound ∧ HeightConductorBound ∧ Hyperbolic2 ∧ SmoothHypersurfaceHeightBound ∧ GeneralTypeSpecializationDescent ∧ HyperellipticGeneralTypeCriterion

end PartialHomomorphisms
