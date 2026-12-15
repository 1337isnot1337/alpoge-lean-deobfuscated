/- Reading edition
Defines specialisation-based small homogeneous matrix presentations and the propositional
ingredients, such as kernel descriptions, lifting syzygies and assembling resolutions,
used for explicit syzygy bounds.
-/

module
public import P.AbelianHeights.C.CechFlatnessRegularityThreshold
public import P.Arithmetic.E.EffectivePolynomialAlgebraFramework

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.WittVectors2

open MvPolynomial Matrix ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 AlgebraicTools
open scoped Nat

section BoundCalc

variable {c ι B : Type} [CommRing B]

def specializeRight3 (c : Type) (w : ι → B) : MvPolynomial (c ⊕ ι) ℤ →+* MvPolynomial c B :=
  eval₂Hom (Int.castRingHom _) (Sum.elim X fun i => C (w i))

def generatesAfterInverting (N : ℕ) (w : ι → B) : Prop :=
  ∀ b : B, ∃ (k : ℕ) (P : MvPolynomial ι ℤ), (N : B) ^ k * b = aeval w P

def shiftedHomogeneousComponent {κ : Type} (t : κ → ℤ) (d : ℤ) (v : κ → MvPolynomial c B) :
    κ → MvPolynomial c B :=
  fun l => if t l ≤ d then homogeneousComponent (d - t l).toNat (v l) else 0

def isDegreeCompatible {μ κ : Type} (ta : μ → ℤ) (tb : κ → ℤ)
    (D : Matrix μ κ (MvPolynomial c B)) : Prop :=
  ∀ k l, D k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = tb l - ta k ∧ (D k l).IsHomogeneous n

structure SmallHomogeneousPresentation [Fintype c] [Fintype ι] (w : ι → B) (g : ℕ) {a b : ℕ} (ta : Fin a → ℤ)
    (tb : Fin b → ℤ) (D : Matrix (Fin a) (Fin b) (MvPolynomial c B)) : Prop where
  exists_small : ∃ A : Matrix (Fin a) (Fin b) (MvPolynomial (c ⊕ ι) ℤ),
    Small2 g A ∧ A.map (specializeRight3 c w) = D
  homogeneous : isDegreeCompatible ta tb D
  taBounds : ∀ k, 0 ≤ ta k ∧ ta k ≤ g
  tbBounds : ∀ l, 0 ≤ tb l ∧ tb l ≤ g

end BoundCalc

theorem smallPresentation_trivial (B : Type) [CommRing B] :
    SmallHomogeneousPresentation (c := Unit) (ι := Empty) (B := B) Empty.elim 3 (a := 1) (b := 1) (fun _ => 0)
      (fun _ => 1) (Matrix.of fun _ _ => X ()) where
  exists_small := by
    refine ⟨Matrix.of fun _ _ => X (.inl ()), ⟨by simp, fun _ _ => ⟨by simp, ?_⟩⟩, ?_⟩
    · simp [support_X]
    · ext : 2
      simp [specializeRight3]
  homogeneous _ _ _ := ⟨1, by simp, isHomogeneous_X _ _⟩
  taBounds _ := by simp
  tbBounds _ := by simp

def hasUniformSyzygyBound (G : ℕ → ℕ) : Prop :=
  ∀ (E : IndependentParameterField) (s : ℕ) (ι c : Type) [Fintype ι] [Fintype c] [LinearOrder c] (w : ι → E.K)
    (y : c → E.K) (N : ℕ), E.StructuralData s w → E.StructuralData s y → N ≠ 0 → (G s)! ∣ N →
    let 𝔞 := RingHom.ker (aeval (R := adjoinWithInverse N w) y)
    (∀ F ∈ 𝔞, ∀ m, homogeneousComponent m F ∈ 𝔞) →
    (∀ a, Module.Flat (adjoinWithInverse N w) (Localization.Away (Ideal.Quotient.mk 𝔞 (X a)))) →
    ∀ (B' ν : Type) [CommRing B'] [Algebra (adjoinWithInverse N w) B'] (q m : ℕ), G s ≤ m →
      CechCocycleIsCoboundary (mulVarTensor 𝔞 (ν →₀ B')) (gradedImageTensor 𝔞 (ν →₀ B')) q m

def PolynomialDenominatorClearing : Prop :=
  ∀ (c ι B : Type) [CommRing B] (N : ℕ) (w : ι → B), generatesAfterInverting N w →
    ∀ F : MvPolynomial c B, ∃ (k : ℕ) (P : MvPolynomial (c ⊕ ι) ℤ),
      (N : MvPolynomial c B) ^ k * F = specializeRight3 c w P

def kernelSpecialiseStatement : Prop :=
  ∀ (c ι B : Type) [CommRing B] (w : ι → B), RingHom.ker (specializeRight3 c w) =
    (RingHom.ker (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] B)).map
      (rename Sum.inr : MvPolynomial ι ℤ →ₐ[ℤ] MvPolynomial (c ⊕ ι) ℤ)

def componentSpecialiseStatement : Prop :=
  ∀ (c ι B : Type) [CommRing B] (w : ι → B) (n : ℕ) (P : MvPolynomial (c ⊕ ι) ℤ),
    specializeRight3 c w (weightedHomogeneousComponent (Sum.elim (fun _ => 1) fun _ => 0) n P) =
      homogeneousComponent n (specializeRight3 c w P) ∧
    (specializeRight3 c w P).totalDegree ≤ P.totalDegree ∧
    ∀ g, Bounded2 g P →
      Bounded2 g (weightedHomogeneousComponent (Sum.elim (fun _ => 1) fun _ => 0) n P)

def syzygyLiftStatement : Prop :=
  ∀ G : ℕ → ℕ, SyzygyModuloIdealStatement G → ∀ (c ι κ B : Type) [Fintype c] [Fintype ι] [Fintype κ]
    [CommRing B] (N n g a b : ℕ) (w : ι → B) (h : κ → MvPolynomial ι ℤ)
    (A : Matrix (Fin a) (Fin b) (MvPolynomial (c ⊕ ι) ℤ)), generatesAfterInverting N w → IsUnit (N : B) →
    IsUnit (n : B) → IsUnit ((G g)! : B) → Fintype.card κ ≤ g →
    (∀ j, aeval w (h j) = 0 ∧ Bounded2 g (h j)) →
    (∀ F : MvPolynomial ι ℤ, aeval w F = 0 → ∃ e : ℕ, n ^ e • F ∈ Ideal.span (Set.range h)) →
    Small2 g A → ∃ (m : ℕ) (A' : Matrix (Fin b) (Fin m) (MvPolynomial (c ⊕ ι) ℤ)),
      Small2 (G g) A' ∧
        ∀ v, A.map (specializeRight3 c w) *ᵥ v = 0 ↔ ∃ z, A'.map (specializeRight3 c w) *ᵥ z = v

def syzygyLiftReduction : Prop := PolynomialDenominatorClearing → kernelSpecialiseStatement → syzygyLiftStatement

def kernelPresentationStatement : Prop :=
  ∀ (c ι κ B K : Type) [CommRing B] [CommRing K] [Algebra B K] (N n : ℕ) (w : ι → B) (y : c → K)
    (f : κ → MvPolynomial (c ⊕ ι) ℤ), generatesAfterInverting N w → IsUnit (N : B) → IsUnit (n : B) →
    (∀ j, aeval (Sum.elim y fun i => algebraMap B K (w i)) (f j) = 0) →
    (∀ F : MvPolynomial (c ⊕ ι) ℤ, aeval (Sum.elim y fun i => algebraMap B K (w i)) F = 0 →
      ∃ e : ℕ, n ^ e • F ∈ Ideal.span (Set.range f)) →
    RingHom.ker (aeval (R := B) y) = Ideal.span (Set.range fun j => specializeRight3 c w (f j))

def kernelPresentationReduction : Prop := PolynomialDenominatorClearing → kernelPresentationStatement

def twistedComponentKernelStatement : Prop :=
  ∀ (c B μ κ : Type) [CommRing B] [Fintype κ] (ta : μ → ℤ) (tb : κ → ℤ)
    (D : Matrix μ κ (MvPolynomial c B)), isDegreeCompatible ta tb D →
    ∀ v, D *ᵥ v = 0 → ∀ d, D *ᵥ shiftedHomogeneousComponent tb d v = 0

def homogeneousPresentationStatement : Prop :=
  ∀ (c ι B : Type) [Fintype c] [Fintype ι] [CommRing B] (w : ι → B) (g b m : ℕ) (tb : Fin b → ℤ)
    (U : Submodule (MvPolynomial c B) (Fin b → MvPolynomial c B))
    (A : Matrix (Fin b) (Fin m) (MvPolynomial (c ⊕ ι) ℤ)), (∀ l, 0 ≤ tb l ∧ tb l ≤ g) →
    (∀ v ∈ U, ∀ d, shiftedHomogeneousComponent tb d v ∈ U) → Small2 g A →
    (∀ v, v ∈ U ↔ ∃ z, A.map (specializeRight3 c w) *ᵥ z = v) →
    ∃ (n : ℕ) (coeffs9 : Fin n → ℤ) (D : Matrix (Fin b) (Fin n) (MvPolynomial c B)),
      SmallHomogeneousPresentation w (2 * g * (g + 1)) tb coeffs9 D ∧ ∀ v, v ∈ U ↔ ∃ z, D *ᵥ z = v

def homogeneousPresentationReduction : Prop := componentSpecialiseStatement → homogeneousPresentationStatement

def resolutionAssemblyStatement : Prop :=
  ∀ (c B : Type) [CommRing B] (r : ℕ) (P : ℕ → ∀ a b : ℕ, (Fin a → ℤ) → (Fin b → ℤ) →
      Matrix (Fin a) (Fin b) (MvPolynomial c B) → Prop),
    (∀ j a b ta tb D, P j a b ta tb D → isDegreeCompatible ta tb D) →
    (∀ j < r, ∀ a b ta tb D, P j a b ta tb D → ∃ n coeffs9 D', P (j + 1) b n tb coeffs9 D' ∧
      ∀ v, D *ᵥ v = 0 ↔ ∃ z, D' *ᵥ z = v) →
    ∀ a b ta tb D, P 0 a b ta tb D →
      ∃ (C : GradedFreeComplex c B) (h₀ : C.rank 0 = a) (h₁ : C.rank 1 = b),
        (∀ k, C.twist 0 k = ta (Fin.cast h₀ k)) ∧
        (∀ k l, C.diff 0 k l = D (Fin.cast h₀ k) (Fin.cast h₁ l)) ∧
        (∀ j < r, ∀ v, C.diff j *ᵥ v = 0 → ∃ z, C.diff (j + 1) *ᵥ z = v) ∧
        ∀ j ≤ r, P j (C.rank j) (C.rank (j + 1)) (C.twist j) (C.twist (j + 1)) (C.diff j)

end ArithmeticCore.AbelianHeights2.WittVectors2
