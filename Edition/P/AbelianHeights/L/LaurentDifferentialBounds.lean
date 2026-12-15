/- Reading edition
Shows the Laurent-lifted complex differential preserves cardinality bounds, supports and
the shifted homogeneity bounds on cochains, via support lemmas for products with
polynomial images.
-/

module
public import P.AbelianHeights.C.CechComplexStatementCatalog

public section

namespace ArithmeticCore.AbelianHeights2.AlgebraicTools

open MvPolynomial GradedFreeComplex

variable {ι B : Type*} [CommRing B]

private lemma exists_mem_support_of_sum {κ : Type*} {s : Finset κ}
    {g : κ → LaurentRing ι B} {a : ι → ℤ} (ha : a ∈ (∑ l ∈ s, g l).coeff.support) :
    ∃ l ∈ s, a ∈ (g l).coeff.support := by
  classical
  rw [AddMonoidAlgebra.coeff_sum] at ha
  simpa using Finsupp.support_finsetSum ha

private lemma exists_exponent_of_mem_toLaurent_support {p : MvPolynomial ι B}
    {a : ι → ℤ} (ha : a ∈ (toLaurent2 ι B p).coeff.support) :
    ∃ e ∈ p.support, expToInt ι e = a := by
  classical
  simpa [toLaurent2] using Finsupp.mapDomain_support ha

private lemma mem_support_toLaurent_mul {p : MvPolynomial ι B} {f : LaurentRing ι B}
    {a : ι → ℤ} (ha : a ∈ (toLaurent2 ι B p * f).coeff.support) :
    ∃ e ∈ p.support, ∃ b ∈ f.coeff.support, expToInt ι e + b = a := by
  classical
  obtain ⟨c, hc, b, hb, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset _ _ ha)
  obtain ⟨e, he, rfl⟩ := exists_exponent_of_mem_toLaurent_support hc
  exact ⟨e, he, b, hb, rfl⟩

private lemma supportedOn_toLaurent_mul {J : Finset ι} (p : MvPolynomial ι B) {f : LaurentRing ι B}
    (hf : NonnegExponentsOutside J f) : NonnegExponentsOutside J (toLaurent2 ι B p * f) := by
  intro a ha i hi
  obtain ⟨e, -, b, hb, rfl⟩ := mem_support_toLaurent_mul ha
  exact add_nonneg (Int.natCast_nonneg (e i)) (hf b hb i hi)

private lemma homogeneous_toLaurent_mul [Fintype ι] {p : MvPolynomial ι B} {n : ℕ}
    (hp : p.IsHomogeneous n) {f : LaurentRing ι B} {d : ℤ} (hf : hasTotalDegree d f) :
    hasTotalDegree (n + d) (toLaurent2 ι B p * f) := by
  intro a ha
  obtain ⟨e, he, b, hb, rfl⟩ := mem_support_toLaurent_mul ha
  have hn : ∑ i, e i = n := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.1 he)
  simp only [Pi.add_apply, Finset.sum_add_distrib, hf b hb, ← hn]
  simp [expToInt]

namespace GradedFreeComplex

variable (C : GradedFreeComplex ι B)

private lemma complexDiff_apply (j : ℕ) (c : Finset ι → Fin (C.rank (j + 1)) → LaurentRing ι B)
    (J : Finset ι) (k : Fin (C.rank j)) :
    C.resolutionDiff j c J k = ∑ l, toLaurent2 ι B (C.diff j k l) * c J l := by
  simp [resolutionDiff, Matrix.mulVec, dotProduct]

end GradedFreeComplex

theorem complexDiff_preserves_bounds : ComplexDiffPreservesBounds := by
  intro ι B _ _ _ C j n m c
  refine ⟨fun hc => ⟨fun J hNonzero => hc.card_eq J fun h0 => hNonzero ?_, fun J k => ?_⟩, fun hc J k => ?_⟩
  · simp [resolutionDiff, h0]
  · intro a ha i hi
    rw [C.complexDiff_apply] at ha
    obtain ⟨l, -, hl⟩ := exists_mem_support_of_sum ha
    exact supportedOn_toLaurent_mul _ (hc.hLift38 J l) a hl i hi
  · intro a ha
    rw [C.complexDiff_apply] at ha
    obtain ⟨l, -, hl⟩ := exists_mem_support_of_sum ha
    by_cases h0 : C.diff j k l = 0
    · simp [h0] at hl
    obtain ⟨d, hd, hh⟩ := C.homogeneous j k l h0
    have := homogeneous_toLaurent_mul hh (hc J l) a hl
    simp only [GradedFreeComplex.degreeShift] at this ⊢
    omega

end ArithmeticCore.AbelianHeights2.AlgebraicTools
