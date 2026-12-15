/- Reading edition
Develops supports and total degree gradings for multivariate Laurent polynomials,
including supported submodules, uniform monomial shifts clearing denominators, and degree
projections compatible with products and supports.
-/

module
public import P.AbelianHeights.L.LaurentCechComplexSetup
public import Mathlib.Algebra.MonoidAlgebra.Grading

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.AlgebraicTools.LaurentSupport

open MvPolynomial

variable {ι B : Type*} [CommRing B]

section Laurent

theorem toIntExponent_injective2 : Function.Injective (expToInt ι) :=
  fun _ _ h => Finsupp.ext fun i => by simpa [expToInt] using congrFun h i

theorem nonneg_of_mem_support_toLaurent {p : MvPolynomial ι B} {a : ι → ℤ}
    (ha : a ∈ (toLaurent2 ι B p).coeff.support) (i : ι) : 0 ≤ a i := by
  classical
  obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
  exact Int.natCast_nonneg (d i)

theorem exists_polynomial_of_nonneg_exponents2 [Finite ι] (f : LaurentRing ι B)
    (hf : ∀ a ∈ f.coeff.support, ∀ i, 0 ≤ a i) : ∃ p, toLaurent2 ι B p = f := by
  refine ⟨AddMonoidAlgebra.comapDomain _ toIntExponent_injective2 f,
    AddMonoidAlgebra.mapDomain_comapDomain (fun a ha => ?_) _⟩
  refine ⟨Finsupp.equivFunOnFinite.symm fun i => (a i).toNat, funext fun i => ?_⟩
  simp [expToInt, hf a ha i]

theorem neg_add_mem_support_of_mem_single_mul {b a : ι → ℤ} {f : LaurentRing ι B}
    (ha : a ∈ (AddMonoidAlgebra.single b 1 * f).coeff.support) : -b + a ∈ f.coeff.support := by
  simpa [Finsupp.mem_support_iff] using ha

theorem toLaurent_monomial (d : ι →₀ ℕ) (r : B) :
    toLaurent2 ι B (monomial d r) = AddMonoidAlgebra.single (expToInt ι d) r := by
  simp only [toLaurent2, AddMonoidAlgebra.mapDomainRingHom_apply]
  exact AddMonoidAlgebra.mapDomain_single

def supportedSubmodule (J : Finset ι) : Submodule B (LaurentRing ι B) :=
  AddMonoidAlgebra.supported B B {a | ∀ i ∉ J, 0 ≤ a i}

theorem mem_supportedSubmodule_iff {J : Finset ι} {f : LaurentRing ι B} :
    f ∈ supportedSubmodule J ↔ NonnegExponentsOutside J f := by
  simp [supportedSubmodule, AddMonoidAlgebra.mem_supported, Set.subset_def, NonnegExponentsOutside]

theorem nonnegExponentsOutside_toLaurent (J : Finset ι) (p : MvPolynomial ι B) :
    NonnegExponentsOutside J (toLaurent2 ι B p) :=
  fun _ ha i _ => nonneg_of_mem_support_toLaurent ha i

theorem supportedOn_single {J : Finset ι} {b : ι → ℤ} (hb : ∀ i ∉ J, 0 ≤ b i) (r : B) :
    NonnegExponentsOutside J (AddMonoidAlgebra.single b r) := fun a ha i hi => by
  rw [AddMonoidAlgebra.coeff_single] at ha
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset ha)]
  exact hb i hi

theorem supportedOn_single_mul {J : Finset ι} {b : ι → ℤ} (hb : ∀ i ∉ J, 0 ≤ b i)
    {f : LaurentRing ι B} (hf : NonnegExponentsOutside J f) : NonnegExponentsOutside J (AddMonoidAlgebra.single b 1 * f) :=
  fun a ha i hi => by
    have h1 := hf _ (neg_add_mem_support_of_mem_single_mul ha) i hi
    have h2 := hb i hi
    simp only [Pi.add_apply, Pi.neg_apply] at h1
    omega

variable [DecidableEq ι]

def blockShift (J : Finset ι) (N : ℤ) : ι → ℤ := fun i => if i ∈ J then N else 0

theorem neg_blockShift_nonneg_off {J : Finset ι} (N : ℤ) : ∀ i ∉ J, 0 ≤ (-blockShift J N) i :=
  fun i hi => by simp [blockShift, hi]

omit [DecidableEq ι] in
theorem exists_neg_exponent_bound [Finite ι] (f : LaurentRing ι B) :
    ∃ N : ℕ, ∀ a ∈ f.coeff.support, ∀ i, -a i ≤ N := by
  have := Fintype.ofFinite ι
  exact ⟨f.coeff.support.sup fun a => Finset.univ.sup fun i => (-a i).toNat, fun a ha i => by
    have h1 : (-a i).toNat ≤ Finset.univ.sup fun i => (-a i).toNat :=
      Finset.le_sup (f := fun i => (-a i).toNat) (Finset.mem_univ i)
    have h2 := Finset.le_sup (f := fun a : ι → ℤ => Finset.univ.sup fun i => (-a i).toNat) ha
    omega⟩

theorem exists_polynomial_of_supportedOn [Finite ι] {J : Finset ι} {f : LaurentRing ι B}
    (hf : NonnegExponentsOutside J f) {N : ℕ} (hN : ∀ a ∈ f.coeff.support, ∀ i, -a i ≤ N) :
    ∃ p, f = AddMonoidAlgebra.single (-blockShift J N) 1 * toLaurent2 ι B p := by
  have hSupportCoeff : ∀ a ∈ (AddMonoidAlgebra.single (blockShift J N) 1 * f).coeff.support, ∀ i,
      0 ≤ a i := by
    intro a ha i
    have ha' := neg_add_mem_support_of_mem_single_mul ha
    by_cases hi : i ∈ J
    · have := hN _ ha' i
      simp only [Pi.add_apply, Pi.neg_apply, blockShift, hi, ite_true] at this
      omega
    · have := hf _ ha' i hi
      simpa [blockShift, hi] using this
  obtain ⟨p, hp⟩ := exists_polynomial_of_nonneg_exponents2 _ hSupportCoeff
  refine ⟨p, ?_⟩
  rw [hp, ← mul_assoc, AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one,
    ← AddMonoidAlgebra.one_def, one_mul]

theorem exists_common_shift_of_supportedOn [Finite ι] {n : ℕ} {J : Finset ι} (v : Fin n → LaurentRing ι B)
    (hWitness : ∀ l, NonnegExponentsOutside J (v l)) : ∃ (N : ℕ) (p : Fin n → MvPolynomial ι B),
      v = AddMonoidAlgebra.single (-blockShift J N) (1 : B) • (toLaurent2 ι B ∘ p) := by
  choose N hN using fun l => exists_neg_exponent_bound (v l)
  have hle : ∀ l, ∀ a ∈ (v l).coeff.support, ∀ i, -a i ≤ ((∑ l, N l : ℕ) : ℤ) :=
    fun l a ha i => (hN l a ha i).trans (by
      exact_mod_cast Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  choose p hp using fun l => exists_polynomial_of_supportedOn (hWitness l) (hle l)
  exact ⟨_, p, funext hp⟩

end Laurent

section Grading

variable [Fintype ι]

def exponentSum4 : (ι → ℤ) →+ ℤ where
  toFun a := ∑ i, a i
  map_zero' := by simp
  map_add' a b := by simp [Finset.sum_add_distrib]

abbrev degreeSubmodule2 (m : ℤ) : Submodule B (LaurentRing ι B) :=
  AddMonoidAlgebra.gradeBy B (exponentSum4 (ι := ι)) m

theorem isHomogeneous_iff_mem_degreeSubmodule {m : ℤ} {f : LaurentRing ι B} :
    hasTotalDegree m f ↔ f ∈ degreeSubmodule2 m := by
  simp [hasTotalDegree, AddMonoidAlgebra.mem_gradeBy_iff, Set.subset_def, exponentSum4]

def degreeProjection (m : ℤ) : LaurentRing ι B →ₗ[B] LaurentRing ι B :=
  (degreeSubmodule2 m).subtype ∘ₗ DirectSum.component B ℤ (fun i => degreeSubmodule2 (B := B) i) m ∘ₗ
    (DirectSum.decomposeLinearEquiv (degreeSubmodule2 (ι := ι) (B := B))).toLinearMap

theorem degreeProjection_eq_decompose (m : ℤ) (f : LaurentRing ι B) :
    degreeProjection m f =
      (DirectSum.decompose (degreeSubmodule2 (ι := ι) (B := B)) f m : LaurentRing ι B) :=
  rfl

theorem degreeProjection_mem (m : ℤ) (f : LaurentRing ι B) : degreeProjection m f ∈ degreeSubmodule2 m := by
  rw [degreeProjection_eq_decompose]
  exact SetLike.coe_mem _

theorem degreeProjection_of_mem {m : ℤ} {f : LaurentRing ι B} (h : f ∈ degreeSubmodule2 m) :
    degreeProjection m f = f := by
  rw [degreeProjection_eq_decompose, DirectSum.decompose_of_mem_same _ h]

theorem degreeProjection_mul_homogeneous {n m : ℤ} {a : LaurentRing ι B} (f : LaurentRing ι B)
    (ha : a ∈ degreeSubmodule2 n) : degreeProjection (n + m) (a * f) = a * degreeProjection m f := by
  rw [degreeProjection_eq_decompose, degreeProjection_eq_decompose,
    DirectSum.coe_decompose_mul_add_of_left_mem _ ha]

theorem supportedOn_degreeProjection {J : Finset ι} (m : ℤ) {f : LaurentRing ι B} (hf : NonnegExponentsOutside J f) :
    NonnegExponentsOutside J (degreeProjection m f) := by
  have key : supportedSubmodule J ≤ (supportedSubmodule J).comap (degreeProjection (B := B) m) := by
    conv_lhs => rw [supportedSubmodule, AddMonoidAlgebra.supported_eq_span_single]
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    have hs : AddMonoidAlgebra.single a (1 : B) ∈ degreeSubmodule2 (exponentSum4 a) :=
      AddMonoidAlgebra.single_mem_gradeBy _ _ _
    rw [SetLike.mem_coe, Submodule.mem_comap]
    by_cases h : exponentSum4 a = m
    · subst h
      rw [degreeProjection_of_mem hs]
      exact mem_supportedSubmodule_iff.2 (supportedOn_single ha 1)
    · rw [degreeProjection_eq_decompose, DirectSum.decompose_of_mem_ne _ hs h]
      exact zero_mem _
  exact mem_supportedSubmodule_iff.1 (key (mem_supportedSubmodule_iff.2 hf))

theorem toLaurent_mem_degree_of_homogeneous {p : MvPolynomial ι B} {n : ℕ}
    (h : p.IsHomogeneous n) : toLaurent2 ι B p ∈ degreeSubmodule2 n := by
  classical
  rw [← isHomogeneous_iff_mem_degreeSubmodule]
  intro a ha
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
  have hw : Finsupp.degree d = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact h (Finsupp.mem_support_iff.1 hd)
  rw [← hw, Finsupp.degree_eq_sum]
  simp [expToInt]

end Grading

end ArithmeticCore.AbelianHeights2.AlgebraicTools.LaurentSupport
