/- Reading edition
Defines obstruction levels for complex setup data and compactness and collision
principles, then combines them with bounded generators to derive bounds on regular
subfields and their embeddings.
-/

import P.UniformPoints.A.AutomorphicZilberPinkAssembly
import P.UniformPoints.S.SubfieldAndEmbeddingCountStatements
import P.AdditionalResults.G.GeneralTypeSubfieldFiniteness

set_option autoImplicit false
noncomputable section
namespace UniformPoints2
open MvPolynomial IntermediateField Set
open SmoothHypersurfaces2.Vojta (HasBoundedRationalExpression HasBoundedAlgebraicRelation HasComputableWitness)
open UniformBounds2 (ForAllAlgClosedCharZero)
open BoundContext (defectIdeal)
open Complexes.FirstOrder3
section cmFieldPropertiesProof
variable {L : Type} {N s r : ℕ}
def pairedSequence2 (C : ℕ) (e : ℕ → L) (i : ℕ) (l : Fin C) : L := e (i.pair l)
def hasObstructionAt (n m C : ℕ) (e : ℕ → ℂ) (ξ : Fin N → ℂ) (η : ℕ → Fin s ⊕ Fin r → ℂ) (f : ℕ → Option (Fin r) → ℂ) : Prop := let y := pre e n
  ∃ i ≤ n, ¬ AdmissibleData2 m (pairedSequence2 C e i) ξ (η i) (f i) ∨ (∃ A ≠ 0, IsThetaSystemPolynomial n y A ∧ eval (fun l => f i (some l) / f i none) A = 0) ∨ (∃ o, encodedChartWitness n y (η i) m (f i o)) ∨ ∃ j ≤ n, j ≠ i ∧
    (∃ a : Fin n → ℂ, (∀ l, HasBoundedAlgebraicRelation n y (a l)) ∧ ∀ o, HasBoundedRationalExpression n (Sum.elim a (η i)) (η j o) ∧ HasBoundedRationalExpression n (Sum.elim a (η j)) (η i o)) ∧ (η i = η j ∨ ∃ P, IsThetaSystemPolynomial n y P ∧ eval (η i) P = 0 ∧ eval (η j) P ≠ 0)
end cmFieldPropertiesProof
def ForAllCutOutTuples (P : ℕ → ℕ → ∀ (k L W : Type) [Field k] [Field L] [Field W] [Algebra k L] [Algebra k W] {N : ℕ}, (Fin N → L) → Prop) : Prop := HasComputableWitness fun σ C => σ ≤ C ∧ ForAllAlgClosedCharZero fun k _ =>
  ∀ (L W : Type) [Field L] [Field W] [Algebra k L] [Algebra k W], ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (ξ : Fin N → L), UniformBounds2.GeneralPosition2.CutOutInWeight2 σ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) →
    adjoin k (range ξ) = ⊤ → recursiveStep σ k W → Nonempty (W →ₐ[k] L) → P σ C k L W ξ
def boundedRationalGenerators : Prop := ForAllCutOutTuples fun _ C k L W _ _ _ _ _ {N} ξ => ∃ w : Fin C → W, adjoin k (range w) = ⊤ ∧ ∀ j : W →ₐ[k] L, ∃ (a : Fin C → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
  (∀ i, (a i).totalDegree ≤ C) ∧ b.totalDegree ≤ C ∧ ∀ i, j (w i) = aeval ξ (a i) / aeval ξ b
def admissibleSetupExists : Prop := ForAllCutOutTuples fun σ C k L W _ _ _ _ _ _ ξ => (⊤ : IntermediateField k W) ≠ ⊥ → ∃ r ≤ σ, ∃ m ≤ σ, ∃ (η : Fin C ⊕ Fin r → W) (f : _), ∀ j : W →ₐ[k] L, ∃ κ : Fin C → k, hRankMul m κ ξ j η f
def ForAllPointCountData (P : ℕ → (ℕ → Prop) → Prop) : Prop := ∀ m C N s r e (ξ : Fin N → ℂ) (η : ℕ → Fin s ⊕ Fin r → ℂ) f, P (m + C + N + s + r) fun n => hasObstructionAt n m C e ξ η f
def obstructionEventuallyOccurs : Prop := ForAllPointCountData fun _ O => ∃ n, O n
def obstructionUniformlyBounded : Prop := HasComputableWitness fun σ c => ForAllPointCountData fun s O => s ≤ σ → ∃ n ≤ c, O n
def obstructionCompactness : Prop := obstructionEventuallyOccurs → obstructionUniformlyBounded
def setupFamiliesCollide (h : ∀ (L : Type) [Field L], Prop) : Prop := HasComputableWitness fun σ c => ForAllAlgClosedCharZero fun k _ => ∀ (L : Type) [Field L] [Algebra k L] m C N s r (ξ : Fin N → L) (W : Fin (c + 1) → IntermediateField k L)
  (κ : Fin (c + 1) → Fin C → k) (η : ∀ i, Fin s ⊕ Fin r → W i) (f : ∀ i, Option (Fin r) → W i), h L → m + C + N + s + r ≤ σ → (∀ i, hRankMul m (κ i) ξ (W i).val (η i) (f i)) →
    ∃ i j, i ≠ j ∧ W i = W j ∧ ((∀ o, (η i o : L) = η j o) ∨ defectIdeal k (η i) ≠ defectIdeal k (η j))
def collideOverComplexEmbeddable : Prop := obstructionUniformlyBounded → setupFamiliesCollide fun L _ => Nonempty (L →+* ℂ)
def collideWithoutEmbedding : Prop := (setupFamiliesCollide fun L _ => Nonempty (L →+* ℂ)) → setupFamiliesCollide fun _ _ => True
def setupsGiveFieldCountBounds : Prop := admissibleSetupExists → (setupFamiliesCollide fun _ _ => True) → RegularSubfieldCount ∧ FiniteGeneralTypeEmbeddings
theorem field_and_embedding_counts_bounded (hSpec69 : admissibleSetupExists) (c : obstructionEventuallyOccurs) (s : obstructionCompactness) (n : collideOverComplexEmbeddable) (d : collideWithoutEmbedding) (t : setupsGiveFieldCountBounds) : RegularSubfieldCount ∧ FiniteGeneralTypeEmbeddings := t hSpec69 (d (n (s c)))
end UniformPoints2
