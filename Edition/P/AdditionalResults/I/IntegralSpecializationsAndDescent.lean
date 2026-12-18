/- Reading edition
Defines valuation profiles, bounded coefficient spaces and specialization conditions, then
combines a permutation ratio criterion with field descent to derive the stated Diophantine
conclusion.
-/

import P.AdditionalResults.P.PartialHomomorphismDescentAssembly
import P.AdditionalResults.I.IntegralSpecializationDescent
import P.AdditionalResults.V.ValuationControlAssignments

set_option autoImplicit false
noncomputable section
namespace PartialHomomorphisms
open IntermediateField ArithmeticBackground BoundContext UniformBounds2 GT Set
open Classical in
def segmentProfile (Ω : Type) {R ι : Type} [Field Ω] [Field R] [Algebra Ω R] (J : Set ι) (x : ι → R) : MultiplicityFunction Ω R := fun _ _ _ _ e O => if ∀ i, IsAdapted J O.valuation (e i ∘ x) then 1 else 0
def ForNonzeroAdmissibleTuples (q : ∀ (Ω R ι : Type) [Field Ω] [Field R] [Algebra Ω R] [Fintype ι], Set ι → (ι → R) → Prop) : Prop :=
  ForAllFieldExtensions fun Ω R _ _ _ => ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → R), (∃ j ∈ J, x j ≠ 0) → LogGeneralType Ω J x → q Ω R ι J x
def LogFormIffProfileControl : Prop := UniformOverIndependentParameters fun Ω R _ _ _ _ _ D => ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → R), ∀ m > 0, ∀ g, Log2 D J x m ![1] g ↔ AdaptedHeightBound D (segmentProfile Ω J x).one2 m (fun _ => 1) g
def AdaptedProfileCondition : Prop := ForNonzeroAdmissibleTuples fun Ω R _ _ _ _ _ J x => ∀ n y (D : Fin n → Derivation Ω R R), IsDualTranscendenceFrame y D → HasAdaptedMultipliers D (segmentProfile Ω J x).one2
def FiniteLogJacobianWitnesses : Prop := UniformOverIndependentParameters fun Ω R _ _ _ n _ D => ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → R), (∃ j ∈ J, x j ≠ 0) → ∀ m > 0, ∀ g, AdaptedHeightBound D (segmentProfile Ω J x).one2 m (fun _ => 1) g → UniformLevelControl D m g →
  ∃ (U : Finset (Fin n → R)) (T : Finset Ω), ∀ O : ValuationSubring R, ∃ u ∈ U, O.valuation g ≤ UniformBounds2.ht (fun c : T => algebraMap Ω R c) O * O.valuation (logJacobianDet2 D u) ^ m ∧
    ((∀ c ∈ T, algebraMap Ω R c ∈ O) → IsAdapted J O.valuation x → ∀ j, O.valuation (u j) = 1)
def AdaptedProfileScheme : Prop := ForNonzeroAdmissibleTuples fun Ω R _ _ _ _ _ J x => ∀ [Algebra Coordinates4.Qbar Ω] [Algebra Coordinates4.Qbar R] [IsScalarTower Coordinates4.Qbar Ω R] q (t : Fin q → Ω) n y (D : Fin n → Derivation Ω R R),
  FinitelyGeneratedExtension Coordinates4.Qbar Ω → IsTranscendenceBasis Coordinates4.Qbar t → IsDualTranscendenceFrame y D → FinitenessOverClosure Ω R → Scheme2 Coordinates4.Qbar (segmentProfile Ω J x) t y D
def FiniteTypeLogGeneralTypeDescent : Prop := ForNonzeroAdmissibleTuples fun Ω R ι _ _ _ _ J x => ∀ [Algebra Coordinates4.Qbar Ω], FinitenessOverClosure Ω R → ∀ S : Finset Ω, ∃ (Ω₀ R₀ : Type) (_ : Field Ω₀) (_ : Field R₀) (_ : Algebra Coordinates4.Qbar Ω₀)
  (_ : Algebra Ω₀ Ω) (_ : Algebra Ω₀ R₀) (_ : Algebra Ω₀ R) (_ : IsScalarTower Coordinates4.Qbar Ω₀ Ω) (_ : IsScalarTower Ω₀ Ω R) (j : R₀ →ₐ[Ω₀] R) (x₀ : ι → R₀),
    FinitelyGeneratedExtension Coordinates4.Qbar Ω₀ ∧ (S : Set Ω) ⊆ range (algebraMap Ω₀ Ω) ∧ GridBoundary Ω j ∧ FinitenessOverClosure Ω₀ R₀ ∧ j ∘ x₀ = x ∧ LogGeneralType Ω₀ J x₀
def PermutedMonomialOrderBound : Prop := ForNonzeroAdmissibleTuples fun Ω R _ _ _ _ _ J x => Nonempty (Coordinates4.Qbar →+* Ω) → FinitenessOverClosure Ω R → ∀ S : Finset Ω, ∃ (r : ℕ) (ψ : Fin r → R) (m c : ℕ) (T : Finset Ω), RatioGeneratingBasis Ω ψ ∧
  ∀ (Λ L : Type) [Fintype Λ] [Field L] [Algebra Ω L] (e : Λ × Fin r → R →ₐ[Ω] L), IsIndependentCompositum e → ForAllCurveModels fun F M _ _ _ => ∀ α : L →+* M, (∃ s ∈ S, Transcendental F (α (algebraMap Ω L s))) →
    (∀ v : IndexSet F M, (∀ s ∈ S, v.OrderGE (α (algebraMap Ω L s)) 0) → ∀ i, IsAdapted J v.val (α ∘ e i ∘ x)) → ∃ g ≠ (0 : M), ∀ (π : Equiv.Perm (Λ × Fin r)) (v : IndexSet F M),
      v.OrderGE (g * α (commutator3 ψ (e ∘ π))) (m * v.derivOrd (shiftDerivation F M) + c * ∑ t ∈ T, min (v.ord2 (α (algebraMap Ω L t))) 0)
def GenusAndDegreeUnderBaseChange : Prop := ForAllCurveModels fun k E _ _ _ => ForAllCurveModels fun F M _ _ _ => ∀ j : E →+* M, (∀ c, j (algebraMap k E c) ∈ range (algebraMap F M)) → adjoin F (range j) = ⊤ →
  genus2 F M ≤ genus2 k E ∧ ∀ a, indexWeight F (j a) ≤ indexWeight k a
def FiniteIntersectionOfConstantFields : Prop := ForAllFieldExtensions fun k Ω _ _ _ => IsAlgClosed k → FinitelyGeneratedExtension k Ω → ∃ (q : ℕ) (t : Fin q → Ω) (N : Fin q → Set Ω), (⋂ i, N i) ⊆ range (algebraMap k Ω) ∧ ∀ i,
  ∃ (F E : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : CharZero F) (_ : Field E) (_ : Algebra F E) (_ : OneVariableFunctionField F E) (_ : Algebra Ω E),
    Transcendental F (algebraMap Ω E (t i)) ∧ range (algebraMap k Ω) ⊆ N i ∧ N i = algebraMap Ω E ⁻¹' range (algebraMap F E)
def IsSpannedWithCoefficientsIn {k E ι : Type} [Field k] [Field E] [Algebra k E] [Fintype ι] (U : Submodule k E) (J : Set ι) (y : ι → E) : Prop :=
  ∀ i, ∃ a : ι → E, (∀ j, a j ∈ U ∧ (j ∉ J → a j = 0)) ∧ y i = ∑ j, a j * y j
def BoundedIntegralCoefficientSpace : Prop := ForAllCurveModels fun k E _ _ _ => ∀ (Y : Finset E) (C : ℕ), (∃ t ∈ Y, Transcendental k t) → ∃ U : Submodule k E, U.FG ∧ (∀ a ∈ U, IsIntegral (Algebra.adjoin k (Y : Set E)) a) ∧
  (∀ w, indexWeight k w ≤ C → IsQuotientOfElements U w) ∧ ∀ (ι : Type) [Fintype ι] (J : Set ι) (y : ι → E), ArithmeticBackground.ht k y ≤ C → (∃ j ∈ J, y j ≠ 0) →
    (∀ v : IndexSet k E, (∀ t ∈ Y, v.OrderGE t 0) → IsAdapted J v.val y) → IsSpannedWithCoefficientsIn U J y
def CommonFieldRealization : Prop := ForAllCurveModels fun k E _ _ _ => ∀ (Ω L : Type) [Field Ω] [Field L] [Algebra Ω L] [Algebra Ω E] (Y : Finset L) (U : Submodule k E) (p : Finset L → L → E),
  adjoin Ω (Y : Set L) = ⊤ → U.FG → (∀ G, CoordinateFamily Ω G (p G) ∧ ∀ y ∈ Y, IsQuotientOfElements U (p G y)) → ∃ (F M : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : CharZero F) (_ : Field M) (_ : Algebra F M)
    (_ : OneVariableFunctionField F M) (j : E →+* M) (α : L →+* M), j ⁻¹' range (algebraMap F M) = range (algebraMap k E) ∧ adjoin F (range j) = ⊤ ∧ (∀ c, α (algebraMap Ω L c) = j (algebraMap Ω E c)) ∧
      (∀ a, α a ∈ range (algebraMap F M) → ∃ G, p G a ∈ range (algebraMap k E)) ∧
      ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → L), (∀ G, IsSpannedWithCoefficientsIn U J (p G ∘ x)) → IsSpannedWithCoefficientsIn (Submodule.span F (j '' U)) J (α ∘ x)
def DenseSpecializations (Ω : Type) {R κ : Type} [Field Ω] [Field R] [Algebra Ω R] (y : κ → R) (Q : (κ → Ω) → Prop) : Prop := ∀ G : Finset R, ∃ p : R → Ω, CoordinateFamily Ω G p ∧ Q (p ∘ y)
def SingleCoordinateSpecializationLifting : Prop := ForAllAlgClosedComplexEmbeddings fun Ω R L I _ _ _ _ _ _ _ e => ∀ (κ : Type) [Fintype κ] (y : κ → R) Q, DenseSpecializations Ω y Q → ∀ (G' : Finset L) (z : I), ∃ (q : I → R → Ω) (G : Finset R),
  (∀ i, Q (q i ∘ y)) ∧ ∀ p, CoordinateFamily Ω G p → ∃ p' : L → Ω, CoordinateFamily Ω G' p' ∧ ∀ i n, p' (e i (y n)) = Function.update q z p i (y n)
def Col (k Ω : Type) {R ι : Type} [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] (x : ι → R) (Q : (ι → Ω) → Prop) : Prop :=
  ∃ (r : ℕ) (ψ : Fin r → R), RatioGeneratingBasis Ω ψ ∧ ForAllIndependentEmbeddings k Ω R (Fin 4 × Fin r) fun L _ _ _ _ e => ∀ π : Equiv.Perm (Fin 4 × Fin r), ∃ G : Finset L,
    ∀ p : L → Ω, CoordinateFamily Ω G p → (∀ i, Q (p ∘ e i ∘ x)) → p (commutator3 ψ (e ∘ π) / commutator3 ψ e) ∈ range (algebraMap k Ω)
def IntegralPermutationRatioCriterion : Prop := PrimeDefects fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → FinitelyGeneratedExtension k Ω → FinitenessOverClosure Ω R → ∀ (ι β : Type) [Fintype ι] [Fintype β] (J : Set ι) (x : ι → R) (b : β → Ω),
  (∃ j ∈ J, x j ≠ 0) → LogGeneralType Ω J x → Col k Ω x (Integral k b J)
def CompanionAndDescentOfConstantRatios : Prop := PrimeDefects fun k Ω R _ _ _ _ _ _ => FinitelyGeneratedExtension Ω R → ∀ (ι : Type) [Fintype ι] (x : ι → R) Q, DenseSpecializations Ω x Q → FinitenessOverClosure Ω R ∧ (Col k Ω x Q → ∃ K : IntermediateField k R,
  K.FG ∧ GridBoundary Ω K.val ∧ ∀ a ∈ K, ∃ G : Finset R, ∀ p : R → Ω, CoordinateFamily Ω G p → Q (p ∘ x) → p a ∈ range (algebraMap k Ω))
theorem integral_descent_of_permutation_ratios (hReduce16 : IntegralPermutationRatioCriterion) (constants6 : CompanionAndDescentOfConstantRatios) : IntegralSpecializationDescent := fun k Ω R _ _ _ _ _ _ _ _ c f ι β _ _ J x b h l d => by
  obtain ⟨g, H⟩ := constants6 k Ω R (let ⟨_, _, _, _, _, a, _⟩ := l; a.1) ι x _ d
  obtain ⟨K, a, e, q⟩ := H (hReduce16 k Ω R c f g ι β J x b h l)
  exact ⟨K, a, by simpa using e.1, e.2, q⟩
end PartialHomomorphisms
