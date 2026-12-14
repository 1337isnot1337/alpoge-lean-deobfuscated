import P.M53904
import P.M71087
import P.M56484
import P.M71008
import P.M52671
import P.M58801

/-!
# The two-stage polynomial argument for rational abc

These are the definitions from project 11, P.M41697, in a separate namespace.
The six implications at the end describe how the pieces fit together. They
state proof obligations. No theorem is assumed here.

Start with a positive coprime triple a + b = c. Suppose its radical is too
small. The point in PointAndWeights records factorizations of a, b and c.
The first stage uses the factors in these decompositions. The second uses
b and c themselves. A prime selected to avoid bc forces vanishing at the
point, while the second stage supplies a polynomial whose value is nonzero.

The names below keep the original Witt coordinates, weight filtration,
radical and prime selection predicate. The definitions in this module are
independent of the original P.M41697 and of the standalone reading edition.
-/

open MvPolynomial
open scoped BigOperators
noncomputable section
namespace RationalAbcReading.Original.Predicates

open w357961.w560388.w846893 renaming
  v129527 → WittCoordinatePolynomial,
  w158898 → constantDepth,
  w271546 → weightAtMost,
  w502878 → indicatorWeight,
  w530030 → vanishingConditions,
  ev → evalWitt,
  w317477 → wittVariables,
  w300491 → WittFamily,
  w199037 → frobeniusLift,
  v514491 → distinguishedCoordinate,
  w296434 → pairSubstitution
open w357961.w560388.w846893.w300491 renaming
  map → mapWittFamily
open w357961.w080701 renaming
  w702044 → ResidueClosure
open w439130 renaming
  null → nullFiltration,
  w783971 → relationSpace,
  v665907 → PolynomialBound,
  v023688 → integerLogHeight,
  v285448 → PrimeSelectionBound
open w439130.w286904 renaming
  w111917 → HarmonicBalance,
  w506519 → AuxiliaryPolynomialExistence
open w439130.w846084 renaming
  w858573 → certificateDegreeBound,
  w711835 → Elimination
open w351061 renaming
  w856042 → radical

-- Project 11 · P.M41697 · lines 15–32
-- The coordinates encode a and b, three residual factors, and r power factors
-- for each of a, b and c. At a zero of the relations each x is a residual
-- factor times the product of its factors raised to powers 1 through r.
abbrev PointIndex (r : ℕ) : Type := Fin 2 ⊕ Fin 3 ⊕ Fin 3 × Fin r
abbrev StageIndex (r : ℕ) : Type := Fin 3 × Fin r ⊕ Fin 2

def tripleForm (r : ℕ) : Fin 3 → MvPolynomial (PointIndex r) ℤ := ![X (.inl 0), X (.inl 1), X (.inl 0) + X (.inl 1)]
def relationPoly (r : ℕ) (v : Fin 3) : MvPolynomial (PointIndex r) ℤ :=
  tripleForm r v - X (.inr (.inl v)) * ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1)

-- Stage zero uses the 3r factors. At positive stages the two active
-- forms are Y and X + Y. The unused factors are one.
def stageFactor (r : ℕ) : ℕ → StageIndex r → MvPolynomial (PointIndex r) ℤ
  | 0, .inl x => X (.inr (.inr x))
  | _ + 1, .inr i => tripleForm r i.succ
  | _, _ => 1

-- The subtraction in the first case is natural subtraction, truncated at zero.
def stageExponent (r m D κ : ℕ) : ℕ → StageIndex r → ℕ
  | 0, .inl x => (x.2 : ℕ) * D - 4 * (m + 1) ^ 2 * ((x.2 : ℕ) + 1)
  | _ + 1, .inr _ => 3 * κ + 2
  | _, _ => 0

-- Each stage carries a threshold for the weighted logarithms of its factors.
def stageWeight {r : ℕ} (D N κ : ℕ) (τ : PointIndex r → ℝ) : ℕ → ℝ
  | 0 => (τ (.inl 0) + τ (.inl 1)) * D + ((N : ℝ) - 2 * D) / 4
  | _ + 1 => (2 * κ + 1) / 2
def minimumSize (r N κ : ℕ) : ℕ := (r + 2) ^ 3 * (N + 1) + 4 * κ + 2

-- Project 11 · P.M41697 · lines 34–46
section Prime
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

-- Intersect bounds on total weight and each coordinate with vanishing
-- conditions for every one of the three forms and every exponent from 1 to r.
def certificateSpace (D N : ℕ) : Submodule K (WittCoordinatePolynomial K (constantDepth 2 (m + 1))) :=
  weightAtMost p _ K 1 N ⊓ (⨅ i : Fin 2, weightAtMost p _ K (indicatorWeight {i}) ((N : ℝ) - D)) ⊓
    ⨅ (v : Fin 3) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r),
      vanishingConditions p K m v e (((e : ℝ) - 1) * D - (e + m + 1) * (4 * m + 3))

-- Embed the binary variables into the first two slots of the larger point.
def embedTwoVariables : WittCoordinatePolynomial K (constantDepth 2 (m + 1)) →ₐ[K]
    WittCoordinatePolynomial K fun _ : PointIndex r => m + 1 :=
  evalWitt K _ fun i => wittVariables p (fun _ : PointIndex r => m + 1) K (.inl i)

def wittRelations : WittFamily p (Fin 3) (WittCoordinatePolynomial K fun _ : PointIndex r => m + 1) :=
  fun v => aeval (wittVariables p (fun _ : PointIndex r => m + 1) K) (relationPoly r v)

-- The recursive filtration itself comes from P.M56484, lines 82–87.
def stageSpace (D N κ k : ℕ) (τ : PointIndex r → ℝ) :
    ℕ → Submodule K (WittCoordinatePolynomial K fun _ : PointIndex r => m + 1) :=
  nullFiltration p K (m + 1) k (wittRelations p K r m) τ (stageWeight D N κ τ)
    fun j f => frobeniusLift p _ _ (MvPolynomial.map (Int.castRingHom K) (stageFactor r j f))
      ^ stageExponent r m D κ j f
end Prime

-- Project 11 · P.M41697 · lines 48–58
-- At every eligible prime, find a nonzero homogeneous binary form of degree
-- at most κ. Its lift lies in a product of two submodules.
def HasCertificate (r m D N κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], r < p → κ < p →
    ∃ (h : MvPolynomial (Fin 2) (ResidueClosure p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧
    δ ≤ κ ∧ frobeniusLift p _ (ResidueClosure p) h ∈
      certificateSpace p (ResidueClosure p) r m D N * weightAtMost p _ (ResidueClosure p) 1 δ

def CertificateFromBalance : Prop := ∀ (r m D i N : ℕ) (T : ℝ), 0 < T → 1 ≤ m → 1 ≤ i → 1 ≤ N →
  HarmonicBalance 3 m D i N T → HasCertificate r m D N (certificateDegreeBound 2 m N)

-- Embedding preserves weight bounds and commutes with the Frobenius lift.
def WeightTransferSpec : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ),
  (∀ (τ : PointIndex r → ℝ) (γ : ℝ) (P : WittCoordinatePolynomial K (constantDepth 2 (m + 1))),
    P ∈ weightAtMost p _ K (fun i => τ (.inl i)) γ →
    embedTwoVariables p K r m P ∈ weightAtMost p _ K τ γ) ∧
  ∀ f : MvPolynomial (Fin 2) K, embedTwoVariables p K r m (frobeniusLift p _ K f) =
    frobeniusLift p _ K (rename Sum.inl f)

-- Project 11 · P.M41697 · lines 60–77
-- Isolate one power factor by a substitution. The discrepancy in evaluating
-- a binary polynomial is accounted for by the corresponding relation.
def FactorSubstitution : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (v : Fin 3) (e : Fin r),
  ∃ ψ : WittCoordinatePolynomial K (constantDepth 3 (m + 1)) →ₐ[K]
      WittCoordinatePolynomial K fun _ : PointIndex r => m + 1,
    ψ (X (distinguishedCoordinate m)) = X ⟨(.inr (.inr (v, e)), 0), Nat.succ_pos m⟩ ∧
    (∀ (γ : ℝ) (Q : WittCoordinatePolynomial K (constantDepth 3 (m + 1))), 0 ≤ γ →
      Q ∈ weightAtMost p _ K 1 γ → ψ Q ∈ weightAtMost p _ K 1 ((r ^ 2 + 1) * γ)) ∧
    ∀ P : WittCoordinatePolynomial K (constantDepth 2 (m + 1)), embedTwoVariables p K r m P =
      evalWitt K _ (mapWittFamily (ψ : _ →+* _) (pairSubstitution p K m v (e + 1)) +
        Pi.single (![0, 1, 0] v) (wittRelations p K r m v)) P

def SubstitutionWeightBounds : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ),
  (∀ (v : Fin 3) (e : ℕ) (γ : ℝ) (P : WittCoordinatePolynomial K (constantDepth 2 (m + 1))),
    0 ≤ γ → P ∈ weightAtMost p _ K 1 γ →
    evalWitt K _ (pairSubstitution p K m v e) P ∈ weightAtMost p _ K 1 ((e + 1) * γ)) ∧
  ∀ (γ : ℝ) (Q : WittCoordinatePolynomial K fun _ : Fin 3 => m + 1), 0 ≤ γ → Q ∈ weightAtMost p _ K 1 γ →
    evalWitt K _ (wittRelations p K r m) Q ∈ weightAtMost p _ K 1 ((r ^ 2 + 1) * γ)

-- Use vanishing to get divisibility by the G-th power modulo the relation
-- space, with a weight bound on the multiplier.
def FactorMembership : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (r m N G k : ℕ) (v : Fin 3) (e : Fin r) (g : ℝ)
  (P : WittCoordinatePolynomial K (constantDepth 2 (m + 1))),
    (r + 2) ^ 3 * (N + 1) ≤ k → P ∈ weightAtMost p _ K 1 N → P ∈ vanishingConditions p K m v (e + 1) g →
  (G : ℝ) + (e + m + 2) ≤ g → embedTwoVariables p K r m P ∈
    (Submodule.span K {frobeniusLift p _ K (X (.inr (.inr (v, e)))) ^ G} ⊔
      relationSpace p K (m + 1) k (wittRelations p K r m)) *
      weightAtMost p _ K 1 k

-- Project 11 · P.M41697 · lines 79–85
-- The first step puts every embedded certificate-space polynomial in stage one.
-- The second step targets the lift of (Y(X + Y))^(2κ + 1).
def FirstStageMembership : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m D N κ k : ℕ) (τ : PointIndex r → ℝ), 1 ≤ m →
  2 * D ≤ N → minimumSize r N κ ≤ k → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → ∀ P ∈ certificateSpace p K r m D N,
    embedTwoVariables p K r m P ∈ stageSpace p K r m D N κ k τ 1

def SecondStageMembership : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m D N κ k : ℕ) (τ : PointIndex r → ℝ), HasCertificate r m D N κ →
  1 ≤ m → 2 * D ≤ N → minimumSize r N κ ≤ k → k < p → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  frobeniusLift p _ (ResidueClosure p) ((X (.inl 1) * (X (.inl 0) + X (.inl 1))) ^ (2 * κ + 1)) ∈
    stageSpace p (ResidueClosure p) r m D N κ k τ 2

-- Project 11 · P.M41697 · lines 87–105
-- The indexed factors are pairwise coprime. Their exponents beyond the first
-- power control the difference between the logarithms of x and its radical.
def CoprimePowerDecomposition : Prop := ∀ x r : ℕ, 0 < x → 0 < r → ∃ (w : ℕ) (u : Fin r → ℕ), x = w * ∏ e, u e ^ ((e : ℕ) + 1) ∧
  Pairwise (fun e e' => (u e).Coprime (u e')) ∧
  (1 - 2 / r) * Real.log x - Real.log (radical x) ≤ ∑ e : Fin r, (e : ℕ) * Real.log (u e)

def PolynomialBounds : Prop := ∀ (r k Q : ℕ) (J : ℝ), r ^ 2 + 1 ≤ k → 2 * Q ≤ J →
  (∀ v, PolynomialBound k Q J (relationPoly r v)) ∧ ∀ j f, PolynomialBound k Q J (stageFactor r j f)

def DegreeBalance (j r m D N : ℕ) : Prop := (N + 12 * (m + 1) ^ 2 + 1) * (j * r) + 6 * j * D ≤ r * D + 2 * D * (j * r)

-- Assume the logarithmic radical bound fails and order the summands a ≤ b.
-- The point z and weights τ must meet the input conditions for prime selection
-- at height 4 log c. The factor conditions are imposed separately at each stage.
def PointAndWeights : Prop := ∀ (j r m D N κ k a b c : ℕ), 0 < j → 0 < r → 2 * D ≤ N → DegreeBalance j r m D N → minimumSize r N κ ≤ k →
  0 < a → a ≤ b → a.Coprime b → a + b = c → 4 ≤ c → Real.log (radical (a * b * c)) ≤ (1 - 1 / j) * Real.log c →
  ∃ (z : PointIndex r → ℤ) (τ : PointIndex r → ℝ), z (.inl 0) = a ∧ z (.inl 1) = b ∧
    (∀ l, 0 ≤ τ l ∧ integerLogHeight (z l) ≤ τ l * (4 * Real.log c) ∧ τ l ≤ 1 / 4) ∧ (∀ v, eval z (relationPoly r v) = 0) ∧
    ∀ s < 2, (∀ f, stageExponent r m D κ s f ≤ k ∧ 0 < eval z (stageFactor r s f) ∧
      integerLogHeight (eval z (stageFactor r s f)) ≤ Real.log c) ∧
      Pairwise (fun f f' => IsCoprime (eval z (stageFactor r s f)) (eval z (stageFactor r s f'))) ∧
      0 ≤ stageWeight D N κ τ s ∧
      stageWeight D N κ τ s + 1 / k ≤
        ∑ f, stageExponent r m D κ s f * (integerLogHeight (eval z (stageFactor r s f)) / (4 * Real.log c))

def LogRadicalAbove (j B : ℕ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → B ≤ Real.log c →
  (1 - 1 / j) * Real.log c < Real.log (radical (a * b * c))

-- Project 11 · P.M41697 · lines 107–115
-- Combine the certificate with prime selection at the common cutoff B.
def LogBoundFromCertificate : Prop := ∀ j r m D N κ k B : ℕ,
  0 < j → 0 < r → 1 ≤ m → 2 * D ≤ N → DegreeBalance j r m D N → minimumSize r N κ ≤ k →
  2 ≤ B → HasCertificate r m D N κ →
    PrimeSelectionBound (PointIndex r) (Fin 3) (StageIndex r) (m + 1) 2 k B B → LogRadicalAbove j B

-- Read each implication as a list of inputs followed by its output.
def CertificateReduction : Prop := AuxiliaryPolynomialExistence → Elimination → CertificateFromBalance
def FactorMembershipReduction : Prop := FactorSubstitution → SubstitutionWeightBounds → FactorMembership
def FirstStageImplication : Prop := WeightTransferSpec → FactorMembership → FirstStageMembership
def SecondStageReduction : Prop := WeightTransferSpec → FirstStageMembership → SecondStageMembership
def PointAndWeightsReduction : Prop := CoprimePowerDecomposition → PointAndWeights
def ContradictionReduction : Prop := PolynomialBounds → PointAndWeights → SecondStageMembership → LogBoundFromCertificate

end RationalAbcReading.Original.Predicates

end
