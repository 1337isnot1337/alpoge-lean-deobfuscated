/- Reading edition
Shows that homogeneous polynomials of the Macaulay degree lie in the span of monomial
multiples of a zero-free homogeneous family, by taking homogeneous components of ideal
membership.
-/

import P.Arithmetic.H.HomogeneousHeightLowerBoundSetup

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.MapsToProj

open MvPolynomial

namespace HomogeneousSpanOfNoCommonZero

theorem homogeneousComponent_mul_homogeneous2 {σ R : Type*} [CommSemiring R] {f : MvPolynomial σ R} {m E : ℕ}
    (hf : f.IsHomogeneous m) (hmLe19 : m ≤ E) (h : MvPolynomial σ R) :
    homogeneousComponent E (h * f) = homogeneousComponent (E - m) h * f := by
  have key : ∀ j, homogeneousComponent E (homogeneousComponent j h * f) =
      if j = E - m then homogeneousComponent j h * f else 0 := by
    intro j
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
      ((homogeneousComponent_isHomogeneous j h).mul hf))]
    split_ifs <;> first | rfl | omega
  conv_lhs => rw [← sum_homogeneousComponent h, Finset.sum_mul, map_sum]
  simp_rw [key, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [homogeneousComponent_eq_zero, zero_mul]
    rw [Finset.mem_range] at hmem
    omega

theorem mem_degreeExponents_of_mem_support {R : Type*} [CommSemiring R] {q D : ℕ} {h : MvPolynomial (Fin q) R}
    {μ : Fin q →₀ ℕ} (hμ : μ ∈ (homogeneousComponent D h).support) : μ ∈ degreeExponents3 q D := by
  rw [mem_support_iff, coeff_homogeneousComponent] at hμ
  have hDegEq : μ.degree = D := by
    by_contra hNonzero
    simp [hNonzero] at hμ
  simp only [degreeExponents3, Finset.mem_map, Equiv.coe_toEmbedding, Finset.Nat.mem_antidiagonalTuple]
  exact ⟨μ, by rw [← Finsupp.degree_eq_sum]; exact hDegEq, Finsupp.equivFunOnFinite_symm_coe μ⟩

theorem homogeneous_component_mul_mem_span {F ι : Type*} [Field F] {q : ℕ} (D : ℕ) (f : ι → MvPolynomial (Fin q) F)
    (h : MvPolynomial (Fin q) F) (a : ι) :
    homogeneousComponent D h * f a ∈
      Submodule.span F (Set.range fun p : degreeExponents3 q D × ι => monomial p.1.1 1 * f p.2) := by
  rw [as_sum (homogeneousComponent D h), Finset.sum_mul]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  have hMonomialMul : monomial μ ((homogeneousComponent D h).coeff μ) * f a =
      (homogeneousComponent D h).coeff μ • (monomial μ 1 * f a) := by
    rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
  rw [hMonomialMul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨μ, mem_degreeExponents_of_mem_support hμ⟩, a), rfl⟩)

theorem le_nullstellensatz_degree_bound {q : ℕ} (m : ℕ) (hq : 0 < q) : m ≤ nullstellensatzDegreeBound q m := by
  have h1 : m ≤ m ^ 2 ^ q := Nat.le_self_pow (by positivity) m
  have h2 : m ^ 2 ^ q ≤ q * m ^ 2 ^ q := Nat.le_mul_of_pos_left _ hq
  unfold nullstellensatzDegreeBound
  omega

end HomogeneousSpanOfNoCommonZero

open HomogeneousSpanOfNoCommonZero in
theorem homogeneous_span_of_no_common_zero : HomogeneousSpanOfNoCommonZero := by
  intro hN q m ι F _ _ _ f hq hf hGMem g hg
  have : Infinite F := CharZero.infinite F
  obtain ⟨h, hsum⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hN q m ι F f hf hGMem g hg)
  have hGHomog : g = homogeneousComponent (nullstellensatzDegreeBound q m) g := by
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 hg)]
    simp
  rw [hGHomog, ← hsum, map_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [homogeneousComponent_mul_homogeneous2 (hf a) (le_nullstellensatz_degree_bound m hq)]
  exact homogeneous_component_mul_mem_span _ f (h a) a

end ArithmeticCore.WeightedCopyFamily.MapsToProj
