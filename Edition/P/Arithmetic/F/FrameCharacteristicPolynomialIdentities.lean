/- Reading edition
Establishes monicity, degree bounds and annihilation for frame characteristic polynomials
and uses Newton identities to show that vanishing power traces force a regular element to
vanish.
-/

module
public import P.Arithmetic.T.TracePolynomialLinearity
public import P.Arithmetic.N.NewtonIdentitiesForMultiplicationCharpoly

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

namespace Frame

variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] {η : Frame F K}

private instance instCharZeroAdjoinSimple (x : K) : CharZero F⟮x⟯ :=
  charZero_of_injective_algebraMap (algebraMap F F⟮x⟯).injective

omit [CharZero F] in
private theorem IsIntegralOverParameter.pow {u : K} (hu : η.IsIntegralOverParameter u) (k : ℕ) : η.IsIntegralOverParameter (u ^ k) :=
  IsIntegral.pow hu k

omit [CharZero F] in
private theorem aeval_eq_coe_aeval_gen2 (Q : F[X]) : aeval η.T Q = (aeval (AdjoinSimple.gen F η.T) Q : K) :=
  aeval_algHom_apply F⟮η.T⟯.val (AdjoinSimple.gen F η.T) Q

omit [CharZero F] in
private theorem aeval_gen_injective : Function.Injective (aeval (R := F) (AdjoinSimple.gen F η.T)) := by
  refine Function.Injective.of_comp (f := F⟮η.T⟯.val) ?_
  convert transcendental_iff_injective.1 η.transcendental using 1
  funext Q
  exact (aeval_eq_coe_aeval_gen2 Q).symm

omit [CharZero F] in
private theorem asUnivariate_zero : η.polynomialRepresentative 0 = 0 := by
  simpa using asUnivariate_aeval (η := η) (0 : F[X])

omit [CharZero F] in
private theorem asUnivariate_one : η.polynomialRepresentative 1 = 1 := by
  simpa using asUnivariate_aeval (η := η) (1 : F[X])

private theorem charPoly_coeff (u : K) (j : ℕ) :
    (η.charPoly u).coeff j = η.polynomialRepresentative ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j) := by
  rw [charPoly, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [coeff_eq_zero_of_natDegree_lt (by rw [LinearMap.charpoly_natDegree]; exact h), asUnivariate_zero]

private theorem lmul_charpoly_coeff_degree (u : K) : (Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff η.degree3 = 1 := by
  have h := (LinearMap.charpoly_monic (Algebra.lmul F⟮η.T⟯ K u)).coeff_natDegree
  rwa [LinearMap.charpoly_natDegree] at h

theorem isIntegral_lmul_charpoly_coeff (A : Subring K) (hA : ∀ a ∈ A, a ∈ F⟮η.T⟯) {u : K}
    (hu : IsIntegral A u) (j : ℕ) : IsIntegral A ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j : K) := by
  let : Algebra A F⟮η.T⟯ := (A.subtype.codRestrict F⟮η.T⟯ fun a ↦ hA a a.2).toAlgebra
  have : IsScalarTower A F⟮η.T⟯ K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact (charpoly_coeff_isIntegral hu j).map (IsScalarTower.toAlgHom A F⟮η.T⟯ K)

private theorem IsIntegralOverParameter.lmul_charpoly_coeff_regular {u : K} (hu : η.IsIntegralOverParameter u) (j : ℕ) :
    η.IsIntegralOverParameter ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j : K) :=
  isIntegral_lmul_charpoly_coeff (Algebra.adjoin F {η.T}).toSubring
    (fun _ ha ↦ algebra_adjoin_le_adjoin F {η.T} ha) hu j

theorem IsIntegralOverParameter.map_charPoly_eq_lmul_charpoly {u : K} (hu : η.IsIntegralOverParameter u) :
    (η.charPoly u).map (aeval (R := F) (AdjoinSimple.gen F η.T)).toRingHom =
      (Algebra.lmul F⟮η.T⟯ K u).charpoly := by
  ext j : 1
  rw [coeff_map, charPoly_coeff]
  exact aeval_polynomial_representative (hu.lmul_charpoly_coeff_regular j)

theorem natDegree_charPoly (u : K) : (η.charPoly u).natDegree = η.degree3 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun N hN ↦ ?_) ?_
  · rw [charPoly_coeff, coeff_eq_zero_of_natDegree_lt (by rw [LinearMap.charpoly_natDegree]; exact hN), asUnivariate_zero]
  · rw [charPoly_coeff, lmul_charpoly_coeff_degree, asUnivariate_one]
    exact one_ne_zero

theorem charPoly_monic (u : K) : (η.charPoly u).Monic := by
  rw [Monic, leadingCoeff, natDegree_charPoly, charPoly_coeff, lmul_charpoly_coeff_degree, asUnivariate_one]

theorem IsIntegralOverParameter.aevalAeval_charPoly_eq_zero {u : K} (hu : η.IsIntegralOverParameter u) : aevalAeval η.T u (η.charPoly u) = 0 := by
  have key : aevalAeval η.T u = ((aeval u).restrictScalars F).comp (mapAlgHom (aeval (R := F) η.T)) :=
    algHom_ext' (by ext; simp) (by simp)
  have hMapEq12 : (η.charPoly u).map (aeval (R := F) η.T).toRingHom =
      ((η.charPoly u).map (aeval (R := F) (AdjoinSimple.gen F η.T)).toRingHom).map (algebraMap F⟮η.T⟯ K) := by
    rw [Polynomial.map_map]
    congr 1
    exact Polynomial.ringHom_ext (fun a ↦ by simp) (by simp)
  rw [key]
  change aeval u ((η.charPoly u).map (aeval (R := F) η.T).toRingHom) = 0
  rw [hMapEq12, aeval_map_algebraMap,
    hu.map_charPoly_eq_lmul_charpoly, Algebra.aeval_self_charpoly_lmul]

theorem HasPoleBound2.natDegree_charPoly_coeff_le {D : ℕ} {u : K} (hu : η.HasPoleBound2 D u) (j : ℕ) :
    ((η.charPoly u).coeff j).natDegree ≤ (η.degree3 - j) * D := by
  obtain ⟨hr, hi⟩ := hu
  set c : F⟮η.T⟯ := (AdjoinSimple.gen F η.T ^ D)⁻¹ with hcDef
  have hc : c • u = u / η.T ^ D := by
    rw [Algebra.smul_def, div_eq_mul_inv, mul_comm]
    simp [c]
  have hsub : ∀ a ∈ (Algebra.adjoin F {η.T⁻¹}).toSubring, a ∈ F⟮η.T⟯ := fun _ ha ↦
    Algebra.adjoin_le (S := F⟮η.T⟯.toSubalgebra)
      (Set.singleton_subset_iff.2 (show η.T⁻¹ ∈ F⟮η.T⟯ from inv_mem (mem_adjoin_simple_self F η.T))) ha
  have hi' : IsIntegral (Algebra.adjoin F {η.T⁻¹})
      ((c ^ (η.degree3 - j) * (Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j : F⟮η.T⟯) : K) := by
    have h := isIntegral_lmul_charpoly_coeff _ hsub (u := c • u) (by rw [hc]; exact hi) j
    rwa [charpoly_coeff_smul] at h
  rw [charPoly_coeff]
  apply nat_degree_le_of_has_pole_bound (η := η)
  rw [aeval_eq_coe_aeval_gen2, aeval_polynomial_representative (hr.lmul_charpoly_coeff_regular j)]
  refine ⟨hr.lmul_charpoly_coeff_regular j, ?_⟩
  convert hi' using 2
  simp only [c, IntermediateField.coe_mul, IntermediateField.coe_pow, IntermediateField.coe_inv,
    AdjoinSimple.coe_gen]
  rw [div_eq_mul_inv, mul_comm, pow_mul', ← inv_pow]

theorem IsIntegralOverParameter.charPoly_newton_identity {u : K} (hu : η.IsIntegralOverParameter u) {j : ℕ} (hj : j ≤ η.degree3) :
    ∑ i ∈ Finset.range j, (η.charPoly u).coeff (η.degree3 - i) * η.tracePoly (u ^ (j - i)) =
      -(j : F[X]) * (η.charPoly u).coeff (η.degree3 - j) := by
  apply aeval_gen_injective (η := η)
  unfold degree3 at hj ⊢
  rw [map_sum, map_mul, map_neg, map_natCast, charPoly_coeff, aeval_polynomial_representative (hu.lmul_charpoly_coeff_regular _),
    ← newton_identity_trace_powers (k := F⟮η.T⟯) (K := K) u hj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, charPoly_coeff, aeval_polynomial_representative (hu.lmul_charpoly_coeff_regular _), ← (hu.pow _).trace_eq_aeval_trace_poly]

theorem IsIntegralOverParameter.norm_eq_signed_aeval_char_poly_coeff_zero {u : K} (hu : η.IsIntegralOverParameter u) :
    Algebra.norm F⟮η.T⟯ u =
      (-1) ^ η.degree3 * aeval (AdjoinSimple.gen F η.T) ((η.charPoly u).coeff 0) := by
  rw [charPoly_coeff, aeval_polynomial_representative (hu.lmul_charpoly_coeff_regular 0), Algebra.norm_apply, LinearMap.det_eq_sign_charpoly_coeff]
  rfl

theorem IsIntegralOverParameter.charPoly_smul_coeff {u : K} (hu : η.IsIntegralOverParameter u) (c : F) (j : ℕ) :
    (η.charPoly (c • u)).coeff j = c ^ (η.degree3 - j) • (η.charPoly u).coeff j := by
  have hcu : η.IsIntegralOverParameter (c • u) := IsIntegral.smul c hu
  apply aeval_gen_injective (η := η)
  rw [charPoly_coeff, charPoly_coeff, aeval_polynomial_representative (hcu.lmul_charpoly_coeff_regular j), ← algebraMap_smul F⟮η.T⟯ c u,
    charpoly_coeff_smul, map_smul (aeval (R := F) (AdjoinSimple.gen F η.T)), aeval_polynomial_representative (hu.lmul_charpoly_coeff_regular j),
    Algebra.smul_def, map_pow]
  rfl

theorem IsIntegralOverParameter.eq_zero_of_power_tracePoly_eq_zero {u : K} (hu : η.IsIntegralOverParameter u)
    (h : ∀ j, j < η.degree3 → η.tracePoly (u ^ (j + 1)) = 0) : u = 0 := by
  refine eq_zero_of_trace_pow_zero (k := F⟮η.T⟯) (K := K) fun j hj ↦ ?_
  rw [(hu.pow _).trace_eq_aeval_trace_poly, h j hj, map_zero]

end Frame

end ArithmeticCore.FrobeniusProjectiveFiltration
