/- Reading edition
Defines effective versions of key statements with explicit constant bounds, covering
minimal prime counts, algebraic relations, generic specializations, Hilbert function
bounds, Macaulay representations and height growth for maps.
-/

import P.AdditionalResults.P.ProjectiveDynamicsEstimateReductions
import P.AdditionalResults.A.AdelicHeightDistanceFramework
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace SupplementaryConditions.K
open MvPolynomial Module
open ArithmeticBackground (Qbar)
open BoundContext (defectIdeal Over maxValuation2)

def EffectiveMinimalPrimeCount : Prop := ∀ (ι : Type) [Fintype ι], ∃ c ≤ SupplementaryConsequences.Q.T 20 (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι Qbar)), 2 ≤ T → filtrationScore S T →
  ∃ Ps : Finset (Ideal (MvPolynomial ι Qbar)), Ps.card ≤ T ^ c ∧
    (∀ (Ω : Type) [Field Ω] [Algebra Qbar Ω] (z : ι → Ω), Top S z → defectIdeal Qbar z ∈ Ps) ∧ ∀ a : ι → Qbar, On2 S a →
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra Qbar Ω) (_ : IsAlgClosed Ω) (z : ι → Ω), Top S z ∧ defectIdeal Qbar z ≤ defectIdeal Qbar a
def EffectiveAlgebraicRelation : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c ≤ SupplementaryConsequences.Q.T 20 (Fintype.card ι + Fintype.card κ), ∀ (T : ℕ) (S : Set (MvPolynomial ι Qbar)) (Ω : Type) [Field Ω]
  [Algebra Qbar Ω] (z : ι → Ω) (q : κ → MvPolynomial ι Qbar), 2 ≤ T → filtrationScore S T → Top S z → (∀ i, (q i).totalDegree ≤ T) →
  ¬ AlgIndependent (fun i => aeval z (q i)) → ∃ χ : MvPolynomial κ Qbar, χ ≠ 0 ∧ χ.totalDegree ≤ T ^ c ∧ aeval (fun i => aeval z (q i)) χ = 0
def EffectiveGenericSpecialization : Prop := ∀ (ι : Type) [Fintype ι], ∃ c ≤ SupplementaryConsequences.Q.T 20 (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι Qbar)) (Ω : Type) [Field Ω]
  [Algebra Qbar Ω] (z : ι → Ω), 2 ≤ T → filtrationScore S T → Top S z → ∃ r : MvPolynomial ι Qbar, r.totalDegree ≤ T ^ c ∧ aeval z r ≠ 0 ∧
    ∀ a : ι → Qbar, On2 S a → eval a r ≠ 0 → defectIdeal Qbar z ≤ defectIdeal Qbar a
def EffectiveLocalHeightBound : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c ≤ SupplementaryConsequences.Q.T 20 (Fintype.card ι + Fintype.card κ), ∀ (T : ℕ) (S : Set (MvPolynomial ι Qbar)) (Ω : Type) [Field Ω]
  [Algebra Qbar Ω] (z : ι → Ω) (e : κ → ι) (q : MvPolynomial ι Qbar), 2 ≤ T → filtrationScore S T → Top S z →
  (∀ i, IsAlgebraicOverAdjoin3 Qbar (z ∘ e) (z i)) → q.totalDegree ≤ T → aeval z q ≠ 0 → ∃ r : MvPolynomial κ Qbar, r.totalDegree ≤ T ^ c ∧
    aeval (z ∘ e) r ≠ 0 ∧ (∀ i, BoundedPoleOrder Qbar (z ∘ e) (T ^ c) (aeval (z ∘ e) r * z i)) ∧
      BoundedPoleOrder Qbar (z ∘ e) (T ^ c) (aeval (z ∘ e) r / aeval z q)
def SharpAlgebraicFiberBound : Prop := ∀ N, ∃ c ≤ SupplementaryConsequences.Q.T 20 N, ∀ (T : ℕ) (S : Set (BinaryPolynomial2 N)) (Ω : Type) [Field Ω] [Algebra Qbar Ω] (ξ : Fin N → Ω), 2 ≤ T →
  filtrationScore S T → AlgIndependent ξ → {η | Top S (Sum.elim ξ η) ∧ ∀ l, IsAlgebraicOverAdjoin3 Qbar ξ (η l)}.encard ≤ (T ^ c : ℕ)
def EffectiveGenericPairWitness : Prop := ∀ N, ∃ c ≤ SupplementaryConsequences.Q.T 20 N, ∀ (T : ℕ) (S : Set (BinaryPolynomial2 N)), 2 ≤ T → filtrationScore S T → ∃ q q' : hMulBound6 N, q ≠ 0 ∧ q' ≠ 0 ∧
  q.totalDegree ≤ T ^ c ∧ q'.totalDegree ≤ T ^ c ∧ ∀ a b : Fin N → Qbar, On2 S (Sum.elim a b) → eval a q ≠ 0 → eval b q' ≠ 0 →
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra Qbar Ω) (_ : IsAlgClosed Ω) (ξ η : Fin N → Ω), AlgIndependent ξ ∧ AlgIndependent η ∧
      On2 S (Sum.elim ξ η) ∧ defectIdeal Qbar (Sum.elim ξ η) ≤ defectIdeal Qbar (Sum.elim a b)
def SharpDegreeBound : Prop := ∀ N, ∃ c ≤ SupplementaryConsequences.Q.T 20 N, ∀ (T : ℕ) (S : Set (BinaryPolynomial2 N)) (Φ : ArithmeticBackground.HomogeneousSelfMap Qbar N) (Ω : Type) [Field Ω] [Algebra Qbar Ω]
  [IsAlgClosed Ω] (ξ η : Fin N → Ω) (E : IntermediateField Qbar Ω), 2 ≤ T → filtrationScore S T → den Φ η ≠ 0 →
  Top S (Sum.elim ξ (act2 Φ η)) → (∀ l, ξ l ∈ E) → (∀ x ∈ E, IsAlgebraicOverAdjoin3 Qbar ξ x) →
  (∀ l, η l ∈ E ⊔ IntermediateField.adjoin Qbar (Set.range (act2 Φ η))) → (∃ l, ¬ IsAlgebraicOverAdjoin3 Qbar ξ (act2 Φ η l)) → Φ.d ≤ T ^ c
def EffectiveBigradedHilbertBounds : Prop := ∀ N, ∃ c ≤ SupplementaryConsequences.Q.T 20 N, ∀ (T : ℕ) (S : Set (BinaryPolynomial2 N)) (Ω : Type) [Field Ω] [Algebra Qbar Ω] (ξ η : Fin N → Ω), 2 ≤ T →
  filtrationScore S T → Top S (Sum.elim ξ η) → AlgIndependent ξ → (∀ l, IsAlgebraicOverAdjoin3 Qbar ξ (η l)) → ∃ a : ℕ, 0 < a ∧ a ≤ T ^ c ∧ ∀ p q,
    a * (p + N).choose N ≤ finrank Qbar (bidegreeSpan Qbar ξ η p a) ∧
      finrank Qbar (bidegreeSpan Qbar ξ η p q) ≤ a * (p + (q + 1) * T ^ c + N).choose N
def EffectiveMacaulayRepresentation : Prop := ∀ N, ∃ c ≤ SupplementaryConsequences.Q.T 20 N, ∀ (K : Type) [Field K] [CharZero K] (s : ℕ) (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K),
  2 ≤ s → (∀ i, (F i).IsHomogeneous s) → (∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0) →
  ∀ (m : ℕ) (G : MvPolynomial (Fin (N + 1)) K), s ^ c ≤ m → G.IsHomogeneous (m + s) →
    ∃ A : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K, (∀ i, (A i).IsHomogeneous m) ∧ G = ∑ i, A i * F i
def EffectiveDistanceSpecialization : Prop := ∀ N, ∃ c ≤ SupplementaryConsequences.Q.T 40 N, ∀ E p₀ D θ (μ : AdelicMeasure E p₀ D θ) [FiniteDimensional ℚ E]
  (Φ Φ' : ArithmeticBackground.HomogeneousSelfMap Qbar N) (Ω : Type) [Field Ω] [Algebra Qbar Ω] (ξ η : Fin N → Ω) (R : ℕ) (H β₀ : ℝ) (cc : μ.X → Qbar) ψ B,
  2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → finrank ℚ E ≤ R → 1 ≤ H → H ≤ θ * R → AlgIndependent ξ → IsRationalOver E R ψ B → aeval η B ≠ 0 →
  denseSpecializations ξ η (Φ.d ^ c) (fun a b => Condition Φ H a ∧ Condition Φ' H b ∧ μ.pairDistance cc ψ a b ≤ β₀) → ∃ q : BinaryPolynomial2 N, q.totalDegree ≤ Φ.d ^ c ∧
    aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b, defectIdeal Qbar (Sum.elim ξ η) ≤ defectIdeal Qbar (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 →
      Condition Φ H a → Condition Φ' H b → μ.pairDistance cc ψ a b ≤ β₀ + 1 / R
def EffectiveHeightSpecialization : Prop := ∀ N, ∃ c ≤ SupplementaryConsequences.Q.T 40 N, ∀ (S : Set (BinaryPolynomial2 N)) (Φ Φ' : ArithmeticBackground.HomogeneousSelfMap Qbar N) (Ω : Type) [Field Ω] [Algebra Qbar Ω]
  (ξ η : Fin N → Ω) (R : ℕ) (U h₀ : ℝ), 2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → 1 ≤ U → 0 ≤ h₀ → filtrationScore S R → Top S (Sum.elim ξ η) →
  AlgIndependent ξ → (∀ l, IsAlgebraicOverAdjoin3 Qbar ξ (η l)) →
  denseSpecializations ξ η (Φ.d ^ c) (fun a b => HeightNondecreasing Φ U a ∧ HeightNondecreasing Φ' U b ∧ projLogHeight (act2 Φ a) ≤ U ∧ ∀ l, logHeightOne (act2 Φ' b l) ≤ h₀) →
  ∃ q : BinaryPolynomial2 N, q.totalDegree ≤ Φ.d ^ c ∧ aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b,
    defectIdeal Qbar (Sum.elim ξ η) ≤ defectIdeal Qbar (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 → HeightNondecreasing Φ U a → HeightNondecreasing Φ' U b →
      ∀ l, logHeightOne (act2 Φ' b l) ≤ (1 + 1 / R) * h₀ + R ^ c * (U + projLogHeight (act2 Φ a))
def EffectiveHeightGrowthLowerBound : Prop := ∀ N, ∃ c ≤ SupplementaryConsequences.Q.T 40 N, ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (f : HomogeneousSelfMap K N e) (X Y : Set (CoordSpace K N)) (U : ℝ),
  2 ≤ e → 1 ≤ U → f.MapsToProj X Y → ActiveKeysBounded U X → ActiveKeysBounded U Y → GeneralPosition2 (e ^ c) X → ∀ σ g, Lift σ f g → ∀ a, den g a ≠ 0 →
    e * projLogHeight a ≤ projLogHeight (act2 g a) + e ^ c * U
def EffectiveCutOutSectionBounds : Prop := ∀ N, ∃ c ≤ SupplementaryConsequences.Q.T 40 N, ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (f : HomogeneousSelfMap K N e) (X Y : Set (CoordSpace K N)) (U : ℝ),
  2 ≤ e → 1 ≤ U → f.MapsToProj X Y → ActiveKeysBounded U X → ActiveKeysBounded U Y → GeneralPosition2 (e ^ c) X → ∃ (n m : ℕ) (A : Fin n → MvPolynomial (Fin N) K),
    n ≤ e ^ c ∧ m ≤ e ^ c ∧ (∀ i, A i ≠ 0 ∧ (A i).totalDegree ≤ e ^ c) ∧ ∀ σ g, Lift σ f g →
      SeparatedByPoints g (e ^ c) (fun i => map σ (A i)) m ∧ ∀ (a : Fin N → K) (t : K), t • consOne a ∈ X → ∀ i,
        logHeightOne (totalVariationDistance g (map σ (A i)) m (σ ∘ a)) ≤ e ^ c * U
def BoundedLinearRelation : Prop := ∀ N c₀, ∃ L k : ℕ, L + k ≤ SupplementaryConsequences.Q.T (105 + 20 * N) (N + c₀) ∧ ∀ W, k ≤ W → ∀ w : OrbitPairSetup N L W c₀ (W ^ k), ∃ (q q' : hMulBound6 N) (G : Fin N → hMulBound6 N), q ≠ 0 ∧
  q' ≠ 0 ∧ q.totalDegree ≤ W ^ k ∧ q'.totalDegree ≤ W ^ k ∧ (∀ l, (G l).totalDegree ≤ W ^ k) ∧
    ∀ a b, w.Dg a b → eval a q ≠ 0 → eval b q' ≠ 0 → ∀ l, eval a q * b l = eval a (G l)
end SupplementaryConditions.K
