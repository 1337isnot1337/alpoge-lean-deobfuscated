/- Reading edition
States the effective hypotheses used later, including bounded degrees for generic points,
specialization, height comparison, Hilbert-function bounds for bigraded spans, and a
homogeneous effective Nullstellensatz over characteristic zero.
-/

import P.AdditionalResults.H.HomogeneousMapsAndJacobianIteration
import P.AdditionalResults.V.ValuationCentersAndReductionMaps
import P.AdditionalResults.P.PolynomialGrowthOfValuationBoundedSpaces
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace SupplementaryConditions.K
open MvPolynomial Module
open ArithmeticBackground (Qbar)
open BoundContext (defectIdeal Over maxValuation2)

section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] {N : ℕ}
def consOne {R : Type} [One R] (a : Fin N → R) : Fin (N + 1) → R := Fin.cons 1 a
def den (f : ArithmeticBackground.HomogeneousSelfMap k N) (a : Fin N → Ω) : Ω := f.map_mem2 (consOne a) 0
def act2 (f : ArithmeticBackground.HomogeneousSelfMap k N) (a : Fin N → Ω) : Fin N → Ω := fun l => f.map_mem2 (consOne a) l.succ / den f a
variable (k) in
def growthRate (z : ι → Ω) : ℕ∞ := (AlgebraicIndependent.matroid k Ω).eRk (Set.range z)
variable (k) in
def IsAlgebraicOverAdjoin3 (z : ι → Ω) (a : Ω) : Prop := IsAlgebraic (Algebra.adjoin k (Set.range z)) a
def On2 (S : Set (MvPolynomial ι k)) (z : ι → Ω) : Prop := ∀ q ∈ S, aeval z q = 0
def filtrationScore (S : Set (MvPolynomial ι k)) (T : ℕ) : Prop := ∀ q ∈ S, q.totalDegree ≤ T
def Top (S : Set (MvPolynomial ι k)) (z : ι → Ω) : Prop := On2 S z ∧ ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] [IsAlgClosed Ω']
  (z' : ι → Ω'), On2 S z' → defectIdeal k z' ≤ defectIdeal k z → growthRate k z' ≤ growthRate k z
variable (k) in
def BoundedPoleOrder [Fintype ι] (z : ι → Ω) (D : ℕ) (a : Ω) : Prop :=
  ∀ O : ValuationSubring Ω, Over k O → O.valuation a ≤ max 1 (maxValuation2 O z) ^ D
variable (k) in
def bidegreeSpan (ξ η : Fin N → Ω) (p q : ℕ) : Submodule k Ω := Submodule.span k
  {a | ∃ A B : MvPolynomial (Fin N) k, A.totalDegree ≤ p ∧ B.totalDegree ≤ q ∧ a = aeval ξ A * aeval η B}
end
abbrev hMulBound6 (N : ℕ) := MvPolynomial (Fin N) Qbar
abbrev BinaryPolynomial2 (N : ℕ) := MvPolynomial (Fin N ⊕ Fin N) Qbar
abbrev AlgIndependent {Ω ι : Type} [Field Ω] [Algebra Qbar Ω] (ξ : ι → Ω) : Prop := AlgebraicIndependent Qbar ξ
def Corresponds {ι : Type} (E : IntermediateField ℚ Qbar) (A : MvPolynomial ι Qbar) : Prop := ∀ m, A.coeff m ∈ E

def MinimalPrimeCountBound2 : Prop := ∀ (ι : Type) [Fintype ι], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι Qbar)), 2 ≤ T → filtrationScore S T →
  ∃ Ps : Finset (Ideal (MvPolynomial ι Qbar)), Ps.card ≤ T ^ c ∧
    (∀ (Ω : Type) [Field Ω] [Algebra Qbar Ω] (z : ι → Ω), Top S z → defectIdeal Qbar z ∈ Ps) ∧ ∀ a : ι → Qbar, On2 S a →
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra Qbar Ω) (_ : IsAlgClosed Ω) (z : ι → Ω), Top S z ∧ defectIdeal Qbar z ≤ defectIdeal Qbar a
def EliminationDegreeBound : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι Qbar)) (Ω : Type) [Field Ω]
  [Algebra Qbar Ω] (z : ι → Ω) (q : κ → MvPolynomial ι Qbar), 2 ≤ T → filtrationScore S T → Top S z → (∀ i, (q i).totalDegree ≤ T) →
  ¬ AlgIndependent (fun i => aeval z (q i)) → ∃ χ : MvPolynomial κ Qbar, χ ≠ 0 ∧ χ.totalDegree ≤ T ^ c ∧ aeval (fun i => aeval z (q i)) χ = 0
def GenericSpecializationBound2 : Prop := ∀ (ι : Type) [Fintype ι], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι Qbar)) (Ω : Type) [Field Ω]
  [Algebra Qbar Ω] (z : ι → Ω), 2 ≤ T → filtrationScore S T → Top S z → ∃ r : MvPolynomial ι Qbar, r.totalDegree ≤ T ^ c ∧ aeval z r ≠ 0 ∧
    ∀ a : ι → Qbar, On2 S a → eval a r ≠ 0 → defectIdeal Qbar z ≤ defectIdeal Qbar a
def IntegralityDegreeBound : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι Qbar)) (Ω : Type) [Field Ω]
  [Algebra Qbar Ω] (z : ι → Ω) (e : κ → ι) (q : MvPolynomial ι Qbar), 2 ≤ T → filtrationScore S T → Top S z →
  (∀ i, IsAlgebraicOverAdjoin3 Qbar (z ∘ e) (z i)) → q.totalDegree ≤ T → aeval z q ≠ 0 → ∃ r : MvPolynomial κ Qbar, r.totalDegree ≤ T ^ c ∧
    aeval (z ∘ e) r ≠ 0 ∧ (∀ i, BoundedPoleOrder Qbar (z ∘ e) (T ^ c) (aeval (z ∘ e) r * z i)) ∧
      BoundedPoleOrder Qbar (z ∘ e) (T ^ c) (aeval (z ∘ e) r / aeval z q)
def AlgebraicFiberCountBound2 : Prop := ∀ N, ∃ c : ℕ, ∀ (T : ℕ) (S : Set (BinaryPolynomial2 N)) (Ω : Type) [Field Ω] [Algebra Qbar Ω] (ξ : Fin N → Ω), 2 ≤ T →
  filtrationScore S T → AlgIndependent ξ → {η | Top S (Sum.elim ξ η) ∧ ∀ l, IsAlgebraicOverAdjoin3 Qbar ξ (η l)}.encard ≤ (T ^ c : ℕ)
def GenericPointLifting : Prop := ∀ N, ∃ c : ℕ, ∀ (T : ℕ) (S : Set (BinaryPolynomial2 N)), 2 ≤ T → filtrationScore S T → ∃ q q' : hMulBound6 N, q ≠ 0 ∧ q' ≠ 0 ∧
  q.totalDegree ≤ T ^ c ∧ q'.totalDegree ≤ T ^ c ∧ ∀ a b : Fin N → Qbar, On2 S (Sum.elim a b) → eval a q ≠ 0 → eval b q' ≠ 0 →
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra Qbar Ω) (_ : IsAlgClosed Ω) (ξ η : Fin N → Ω), AlgIndependent ξ ∧ AlgIndependent η ∧
      On2 S (Sum.elim ξ η) ∧ defectIdeal Qbar (Sum.elim ξ η) ≤ defectIdeal Qbar (Sum.elim a b)
def MapAlgebraicOverSource : Prop := ∀ N (Φ : ArithmeticBackground.HomogeneousSelfMap Qbar N) (Ω : Type) [Field Ω] [Algebra Qbar Ω] [IsAlgClosed Ω] (η : Fin N → Ω),
  den Φ η ≠ 0 → ∀ l, IsAlgebraicOverAdjoin3 Qbar (act2 Φ η) (η l)
def DegreeBoundOfNonAlgebraic : Prop := ∀ N, ∃ c : ℕ, ∀ (T : ℕ) (S : Set (BinaryPolynomial2 N)) (Φ : ArithmeticBackground.HomogeneousSelfMap Qbar N) (Ω : Type) [Field Ω] [Algebra Qbar Ω]
  [IsAlgClosed Ω] (ξ η : Fin N → Ω) (E : IntermediateField Qbar Ω), 2 ≤ T → filtrationScore S T → den Φ η ≠ 0 →
  Top S (Sum.elim ξ (act2 Φ η)) → (∀ l, ξ l ∈ E) → (∀ x ∈ E, IsAlgebraicOverAdjoin3 Qbar ξ x) →
  (∀ l, η l ∈ E ⊔ IntermediateField.adjoin Qbar (Set.range (act2 Φ η))) → (∃ l, ¬ IsAlgebraicOverAdjoin3 Qbar ξ (act2 Φ η l)) → Φ.d ≤ T ^ c
def GaloisFixedDescent : Prop := ∀ (F Ω : Type) [Field F] [CharZero F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] (a : Ω), IsAlgebraic F a →
  (∀ g : Ω ≃ₐ[F] Ω, g a = a) → a ∈ (algebraMap F Ω).range
def FieldEnlargementBound : Prop := ∀ N (E : IntermediateField ℚ Qbar) (Ω : Type) [Field Ω] [Algebra Qbar Ω] [IsAlgClosed Ω] (η : Fin N → Ω)
  (s : Ω) (A B : hMulBound6 N) (T : ℕ), AlgIndependent η → B ≠ 0 → A.totalDegree ≤ T → B.totalDegree ≤ T → aeval η B * s = aeval η A →
  (∀ g : Ω ≃+* Ω, (∀ c ∈ E, g (algebraMap Qbar Ω c) = algebraMap Qbar Ω c) → (∀ l, g (η l) = η l) → g s = s) →
    ∃ A' B' : hMulBound6 N, Corresponds E A' ∧ Corresponds E B' ∧ B' ≠ 0 ∧ A'.totalDegree ≤ T ∧ B'.totalDegree ≤ T ∧ aeval η B' * s = aeval η A'
def SpecializationExtension : Prop := ∀ N (Ω Ω' : Type) [Field Ω] [Algebra Qbar Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra Qbar Ω'] (ξ : Fin N → Ω)
  (compositeMap η' : Fin N → Ω'), AlgIndependent ξ → AlgIndependent compositeMap → (∀ l, IsAlgebraicOverAdjoin3 Qbar compositeMap (η' l)) →
    ∃ η : Fin N → Ω, defectIdeal Qbar (Sum.elim ξ η) = defectIdeal Qbar (Sum.elim compositeMap η')
def BigradedHilbertFunctionBounds : Prop := ∀ N, ∃ c : ℕ, ∀ (T : ℕ) (S : Set (BinaryPolynomial2 N)) (Ω : Type) [Field Ω] [Algebra Qbar Ω] (ξ η : Fin N → Ω), 2 ≤ T →
  filtrationScore S T → Top S (Sum.elim ξ η) → AlgIndependent ξ → (∀ l, IsAlgebraicOverAdjoin3 Qbar ξ (η l)) → ∃ a : ℕ, 0 < a ∧ a ≤ T ^ c ∧ ∀ p q,
    a * (p + N).choose N ≤ finrank Qbar (bidegreeSpan Qbar ξ η p a) ∧
      finrank Qbar (bidegreeSpan Qbar ξ η p q) ≤ a * (p + (q + 1) * T ^ c + N).choose N
def EffectiveHomogeneousNullstellensatz2 : Prop := ∀ N, ∃ c : ℕ, ∀ (K : Type) [Field K] [CharZero K] (s : ℕ) (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K),
  2 ≤ s → (∀ i, (F i).IsHomogeneous s) → (∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0) →
  ∀ (m : ℕ) (G : MvPolynomial (Fin (N + 1)) K), s ^ c ≤ m → G.IsHomogeneous (m + s) →
    ∃ A : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K, (∀ i, (A i).IsHomogeneous m) ∧ G = ∑ i, A i * F i

end SupplementaryConditions.K
