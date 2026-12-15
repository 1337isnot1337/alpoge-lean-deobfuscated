/- Reading edition
Iteratively chooses kernel matrices to build a graded complex whose successive matrices
compose to zero, proving the resolution assembly statement.
-/

module
public import P.AbelianHeights.E.ExplicitPresentationStatements

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.WittVectors2

open MvPolynomial Matrix ArithmeticCore.AbelianHeights2.AlgebraicTools

private structure HomogeneousMatrix (c B : Type) [CommRing B] where
  currentStep : ℕ
  rankStep : ℕ
  prevStep : Fin currentStep → ℤ
  nextStep : Fin rankStep → ℤ
  mat : Matrix (Fin currentStep) (Fin rankStep) (MvPolynomial c B)
  isHomogeneous : isDegreeCompatible prevStep nextStep mat

namespace HomogeneousMatrix

variable {c B : Type} [CommRing B] {r : ℕ}
  {P : ℕ → ∀ a b : ℕ, (Fin a → ℤ) → (Fin b → ℤ) → Matrix (Fin a) (Fin b) (MvPolynomial c B) → Prop}
  (hP : ∀ j a b ta tb D, P j a b ta tb D → isDegreeCompatible ta tb D)
  (hStep17 : ∀ j < r, ∀ a b ta tb D, P j a b ta tb D → ∃ n coeffs9 D', P (j + 1) b n tb coeffs9 D' ∧
    ∀ v, D *ᵥ v = 0 ↔ ∃ z, D' *ᵥ z = v)

include hP hStep17 in
private theorem exists_next_homogeneous_matrix (j : ℕ) (M : HomogeneousMatrix c B) :
    ∃ (n : ℕ) (coeffs9 : Fin n → ℤ) (D' : Matrix (Fin M.rankStep) (Fin n) (MvPolynomial c B)),
      isDegreeCompatible M.nextStep coeffs9 D' ∧ M.mat * D' = 0 ∧
        (j < r → P j M.currentStep M.rankStep M.prevStep M.nextStep M.mat →
          P (j + 1) M.rankStep n M.nextStep coeffs9 D' ∧ ∀ v, M.mat *ᵥ v = 0 → ∃ z, D' *ᵥ z = v) := by
  by_cases h : j < r ∧ P j M.currentStep M.rankStep M.prevStep M.nextStep M.mat
  · obtain ⟨n, coeffs9, D', hD', hDegLe⟩ := hStep17 j h.1 _ _ _ _ _ h.2
    refine ⟨n, coeffs9, D', hP _ _ _ _ _ _ hD', ext_of_mulVec_single fun l => ?_,
      fun _ _ => ⟨hD', fun v => (hDegLe v).1⟩⟩
    rw [← mulVec_mulVec, (hDegLe _).2 ⟨_, rfl⟩, zero_mulVec]
  · exact ⟨0, Fin.elim0, 0, fun _ l => l.elim0, Matrix.ext fun _ l => l.elim0,
      fun hj hj2 => (h ⟨hj, hj2⟩).elim⟩

private def next (j : ℕ) (M : HomogeneousMatrix c B) : HomogeneousMatrix c B where
  currentStep := M.rankStep
  rankStep := (exists_next_homogeneous_matrix hP hStep17 j M).choose
  prevStep := M.nextStep
  nextStep := (exists_next_homogeneous_matrix hP hStep17 j M).choose_spec.choose
  mat := (exists_next_homogeneous_matrix hP hStep17 j M).choose_spec.choose_spec.choose
  isHomogeneous := (exists_next_homogeneous_matrix hP hStep17 j M).choose_spec.choose_spec.choose_spec.1

private theorem next_spec (j : ℕ) (M : HomogeneousMatrix c B) :
    M.mat * (show Matrix (Fin M.rankStep) (Fin (next hP hStep17 j M).rankStep) (MvPolynomial c B) from
      (next hP hStep17 j M).mat) = 0 ∧
      (j < r → P j M.currentStep M.rankStep M.prevStep M.nextStep M.mat →
        P (j + 1) M.rankStep (next hP hStep17 j M).rankStep M.nextStep (next hP hStep17 j M).nextStep
          (next hP hStep17 j M).mat ∧
        ∀ v, M.mat *ᵥ v = 0 → ∃ z, (next hP hStep17 j M).mat *ᵥ z = v) :=
  (exists_next_homogeneous_matrix hP hStep17 j M).choose_spec.choose_spec.choose_spec.2

private def iterateNext (M : HomogeneousMatrix c B) : ℕ → HomogeneousMatrix c B
  | 0 => M
  | j + 1 => next hP hStep17 j (iterateNext M j)

private theorem property_iterate_next (M : HomogeneousMatrix c B)
    (hM : P 0 M.currentStep M.rankStep M.prevStep M.nextStep M.mat) :
    ∀ j ≤ r, P j (iterateNext hP hStep17 M j).currentStep (iterateNext hP hStep17 M j).rankStep
      (iterateNext hP hStep17 M j).prevStep (iterateNext hP hStep17 M j).nextStep
      (iterateNext hP hStep17 M j).mat
  | 0, _ => hM
  | j + 1, hj => ((next_spec hP hStep17 j _).2 hj (property_iterate_next M hM j (by omega))).1

private def toGradedComplex2 (M : HomogeneousMatrix c B) : GradedFreeComplex c B where
  rank j := (iterateNext hP hStep17 M j).currentStep
  twist j := (iterateNext hP hStep17 M j).prevStep
  diff j := (iterateNext hP hStep17 M j).mat
  homogeneous j := (iterateNext hP hStep17 M j).isHomogeneous
  diff_mul_diff j := (next_spec hP hStep17 j _).1

end HomogeneousMatrix

open HomogeneousMatrix in
theorem resolution_assembly_holds : resolutionAssemblyStatement := by
  intro c B _ r P hP hStep17 a b ta tb D hD
  let M : HomogeneousMatrix c B := ⟨a, b, ta, tb, D, hP 0 a b ta tb D hD⟩
  refine ⟨toGradedComplex2 hP hStep17 M, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun j hj v hv => ?_,
    property_iterate_next hP hStep17 M hD⟩
  exact ((next_spec hP hStep17 j _).2 hj (property_iterate_next hP hStep17 M hD j hj.le)).2 v hv

end ArithmeticCore.AbelianHeights2.WittVectors2
