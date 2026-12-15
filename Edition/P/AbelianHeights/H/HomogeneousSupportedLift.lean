/- Reading edition
Shows that a supported Laurent vector whose image is homogeneous can be replaced by a
supported homogeneous vector with the same image, by taking the total-degree component.
-/

module
public import P.AbelianHeights.C.CechComplexStatementCatalog
import Mathlib.Algebra.MonoidAlgebra.Grading

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.AlgebraicTools

open GradedFreeComplex DirectSum

variable {ι B : Type*} [Fintype ι] [CommRing B]

private def totalDegreeHom (ι : Type*) [Fintype ι] : (ι → ℤ) →+ ℤ where
  toFun a := ∑ i, a i
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]

private lemma mem_gradeBy_iff_homogeneous {m : ℤ} {f : LaurentRing ι B} :
    f ∈ AddMonoidAlgebra.gradeBy B (totalDegreeHom ι) m ↔ hasTotalDegree m f :=
  Iff.rfl

private lemma decompose_coeff (f : LaurentRing ι B) (d : ℤ) (a : ι → ℤ) :
    (decompose (AddMonoidAlgebra.gradeBy B (totalDegreeHom ι)) f d : LaurentRing ι B).coeff a =
      if totalDegreeHom ι a = d then f.coeff a else 0 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [decompose_add, add_apply, Submodule.coe_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hf, hg]
    split_ifs <;> simp
  | single b r =>
    rw [AddMonoidAlgebra.GradesBy.decompose_single, of_apply]
    by_cases hb : totalDegreeHom ι b = d
    · subst hb
      by_cases hab : b = a
      · subst hab
        simp
      · simp [hab]
    · simp only [hb, dite_false, ZeroMemClass.coe_zero, AddMonoidAlgebra.coeff_zero,
        Finsupp.coe_zero, Pi.zero_apply]
      split_ifs with ha
      · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs with h
        · exact absurd (h ▸ ha) hb
        · rfl
      · rfl

private lemma supportedOn_decompose {J : Finset ι} {f : LaurentRing ι B} (hf : NonnegExponentsOutside J f) (d : ℤ) :
    NonnegExponentsOutside J
      (decompose (AddMonoidAlgebra.gradeBy B (totalDegreeHom ι)) f d : LaurentRing ι B) := by
  intro a ha
  rw [Finsupp.mem_support_iff, decompose_coeff] at ha
  split_ifs at ha
  · exact hf a (Finsupp.mem_support_iff.2 ha)
  · exact absurd rfl ha

private lemma laurentHomogeneous_toLaurent {p : MvPolynomial ι B} {n : ℕ} (hp : p.IsHomogeneous n) :
    hasTotalDegree n (toLaurent2 ι B p) := by
  intro a ha
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
  have hn : (e.degree : ℤ) = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact_mod_cast hp (Finsupp.mem_support_iff.1 he)
  rw [Finsupp.degree_eq_sum] at hn
  simpa [expToInt] using hn

theorem supported_homogeneous_lift : HomogeneousSupportedLift := by
  intro ι B _ _ C j J m u hu hw
  set 𝒢 := AddMonoidAlgebra.gradeBy B (totalDegreeHom ι)
  set D := (C.diff j).map (toLaurent2 ι B)
  have hD : ∀ k l, D k l ∈ 𝒢 (C.twist (j + 1) l - C.twist j k) := by
    intro k l
    by_cases h0 : C.diff j k l = 0
    · simp [D, h0]
    obtain ⟨n, hn, hh⟩ := C.homogeneous j k l h0
    rw [← hn]
    exact laurentHomogeneous_toLaurent hh
  refine ⟨fun l => decompose 𝒢 (u l) (C.degreeShift (j + 1) m l),
    fun l => supportedOn_decompose (hu l) _, fun l => (decompose 𝒢 (u l) _).2, ?_⟩
  ext k : 1
  have key : ∀ l, (decompose 𝒢 (D k l * u l) (C.degreeShift j m k) : LaurentRing ι B) =
      D k l * decompose 𝒢 (u l) (C.degreeShift (j + 1) m l) := by
    intro l
    have hWronskianStep : C.degreeShift j m k = (C.twist (j + 1) l - C.twist j k) + C.degreeShift (j + 1) m l := by
      simp only [degreeShift]
      ring
    rw [hWronskianStep, coe_decompose_mul_add_of_left_mem 𝒢 (hD k l)]
  rw [← decompose_of_mem_same 𝒢 (mem_gradeBy_iff_homogeneous.2 (hw k))]
  simp only [Matrix.mulVec, dotProduct, decompose_sum, DirectSum.sum_apply,
    Submodule.coe_sum, key]

end ArithmeticCore.AbelianHeights2.AlgebraicTools
