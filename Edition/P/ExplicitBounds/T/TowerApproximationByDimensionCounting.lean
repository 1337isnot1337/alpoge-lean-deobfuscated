/- Reading edition
Counts linear constraints on polynomial remainders and compares them with a quotient rank
bound to construct a weighted tower approximation whose second remainder is not divisible
by G.
-/

import P.ExplicitBounds.D.DerivativeQuotientRankLowerBound

noncomputable section
namespace ArithBounds.Curves2
open Polynomial Module

section
variable {K : Type} [Field K]

private def reducedCoeffMap (G : K[X][X]) (E : K[X]) (i : ℕ) : K[X][X] →ₗ[K] K[X] :=
  (modByMonicHom E).comp (((lcoeff K[X] i).comp (modByMonicHom G)).restrictScalars K)

private theorem reduced_coeff_map_apply (G : K[X][X]) (E : K[X]) (i : ℕ) (x : K[X][X]) :
    reducedCoeffMap G E i x = (x %ₘ G).coeff i %ₘ E := by
  simp [reducedCoeffMap]

private def doubleRemainder (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range N, monomial i (reducedCoeffMap G E i x)

private def coeffwiseQuotient (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range N, monomial i ((x %ₘ G).coeff i /ₘ E)

private theorem double_division_decomposition {G : K[X][X]} (hG : G.Monic) {N : ℕ}
    (hN : G.natDegree = N) (hNNeZero3 : N ≠ 0) (E : K[X]) (x : K[X][X]) :
    x = G * (x /ₘ G) + C E * coeffwiseQuotient G E N x + doubleRemainder G E N x := by
  have hGNeOne : G ≠ 1 := by
    rintro rfl
    exact hNNeZero3 (by simpa using hN.symm)
  have h : x %ₘ G = C E * coeffwiseQuotient G E N x + doubleRemainder G E N x := by
    rw [as_sum_range' (x %ₘ G) N (hN ▸ natDegree_modByMonic_lt x hG hGNeOne), coeffwiseQuotient, doubleRemainder,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [reduced_coeff_map_apply, C_mul_monomial, ← map_add, add_comm, modByMonic_add_div]
  linear_combination -(modByMonic_add_div x G) + h

private theorem coeff_double_remainder (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) (i : ℕ) :
    (doubleRemainder G E N x).coeff i = if i < N then reducedCoeffMap G E i x else 0 := by
  simp [doubleRemainder, coeff_monomial]

private def boundedCoeffAssembly (N M : ℕ) : (Fin N → degreeLT K M) →ₗ[K] K[X][X] :=
  ∑ i : Fin N,
    ((monomial (i : ℕ)).restrictScalars K).comp ((degreeLT K M).subtype.comp (LinearMap.proj i))

private theorem bounded_coeff_assembly_apply (N M : ℕ) (v : Fin N → degreeLT K M) :
    boundedCoeffAssembly N M v = ∑ i : Fin N, monomial (i : ℕ) (v i : K[X]) := by
  simp [boundedCoeffAssembly, LinearMap.sum_apply]

private def adjoinRootQuotientMap (G : K[X][X]) (I : Ideal (AdjoinRoot G)) : K[X][X] →ₗ[K] AdjoinRoot G ⧸ I where
  toFun x := Ideal.Quotient.mk I (AdjoinRoot.mk G x)
  map_add' x y := by simp only [map_add]
  map_smul' r x := by
    have h : AdjoinRoot.mk G (algebraMap K K[X][X] r) = algebraMap K (AdjoinRoot G) r := by
      rw [Polynomial.algebraMap_apply, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq',
        RingHom.comp_apply]
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, h,
      Ideal.Quotient.mk_algebraMap]

private theorem adjoin_root_quotient_map_apply (G : K[X][X]) (I : Ideal (AdjoinRoot G)) (x : K[X][X]) :
    adjoinRootQuotientMap G I x = Ideal.Quotient.mk I (AdjoinRoot.mk G x) := rfl

private theorem exists_mem_kernels_map_ne_zero {ι D Q : Type} [Fintype ι] [AddCommGroup D]
    [Module K D] [FiniteDimensional K D] [AddCommGroup Q] [Module K Q] (ℓ : ι → D →ₗ[K] K)
    (φ : D →ₗ[K] Q) (h : Fintype.card ι < finrank K (LinearMap.range φ)) :
    ∃ v, (∀ j, ℓ j v = 0) ∧ φ v ≠ 0 := by
  by_contra hcon
  have hle : LinearMap.ker (LinearMap.pi ℓ) ≤ LinearMap.ker φ := fun v hWitness => by
    rw [LinearMap.mem_ker] at hWitness ⊢
    by_contra hNonzero
    exact hcon ⟨v, fun j => by simpa using congrFun hWitness j, hNonzero⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi ℓ)
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  have h3 := Submodule.finrank_mono hle
  have h4 : finrank K (LinearMap.range (LinearMap.pi ℓ)) ≤ Fintype.card ι :=
    (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card K).le
  omega

private theorem nat_degree_add_le_of_top_coeffs_eq_zero {r : K[X]} {M T : ℕ} (hr : r.natDegree < M)
    (h : ∀ m < T, r.coeff (M - 1 - m) = 0) (hr0 : r ≠ 0) : r.natDegree + T ≤ M := by
  by_contra hlt
  have h' := h (M - 1 - r.natDegree) (by omega)
  rw [show M - 1 - (M - 1 - r.natDegree) = r.natDegree by omega, coeff_natDegree] at h'
  exact hr0 (leadingCoeff_eq_zero.1 h')

private theorem card_sum_sigma_affine_fin (N k a q : ℕ) :
    Fintype.card ((Σ i : Fin N, Fin (k + a * i)) ⊕ (Σ i : Fin N, Fin (k + q + a * i))) =
      2 * (N * k) + N * q + a * (N * (N - 1)) := by
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i => k + a * i) N,
    Fin.sum_univ_eq_sum_range (fun i => k + q + a * i) N, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [← Finset.sum_range_id_mul_two N, ← Finset.mul_sum]
  ring

private theorem constraint_count_lt_dimension {p a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N)
    (hp : 12 * a * N ^ 2 < p) :
    2 * (N * (ceilDivFourN p N + 2 * a * N)) + N * (2 * p) + a * (N * (N - 1)) <
      p * (2 * N + 1) := by
  have hk : ceilDivFourN p N * (4 * N) + 1 ≤ p + 4 * N := by
    have h := Nat.div_mul_le_self (p + 4 * N - 1) (4 * N)
    unfold ceilDivFourN
    omega
  have hT : a * (N * (N - 1)) ≤ a * (N * N) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hFourNLe : 4 * N ≤ 2 * (a * (N * N)) := by nlinarith
  have hp' : 12 * (a * (N * N)) < p := by nlinarith
  nlinarith

end

theorem exists_bounded_tower_approximation2 {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {a N : ℕ}
    {G b c : K[X][X]} {Δ : K[X]} (hA : TowerCurveData p a N G b c Δ) (hp : 12 * a * N ^ 2 < p) :
    ∃ q qs lhsPoly R R' : K[X][X], CongruenceRelations p G b c Δ q qs lhsPoly R R' ∧
      HasRemainderWeightBounds p a N ((ceilDivFourN p N + 2 * a * N : ℕ) : ℤ) R R' ∧ ¬ G
        ∣ R' := by
  have hNNeZero3 : N ≠ 0 := by have := hA.two_le; omega
  have hδ : 0 < p * (a * N * (N - 1)) := Nat.mul_pos (Fact.out : p.Prime).pos
    (Nat.mul_pos (Nat.mul_pos hA.one_le (by omega)) (by have := hA.two_le; omega))
  have hDeltaNeZero : Δ ≠ 0 := by
    rintro rfl
    have h := hA.hDeltaDeg2
    rw [natDegree_zero] at h
    exact hδ.ne' (by rw [← h, mul_zero])
  set E := Δ ^ p * C (leadingCoeff (Δ ^ p))⁻¹ with hE
  set w := (leadingCoeff (Δ ^ p))⁻¹
  have hEMonic : E.Monic := monic_mul_leadingCoeff_inv (pow_ne_zero _ hDeltaNeZero)
  have hM : E.natDegree = p * (a * N * (N - 1)) := by
    rw [hE, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 (pow_ne_zero _ hDeltaNeZero))),
      natDegree_pow, hA.hDeltaDeg2]
  have hENeOne : E ≠ 1 := by
    rintro h
    rw [h, natDegree_one] at hM
    exact hδ.ne hM
  have : IsDomain (AdjoinRoot G) :=
    AdjoinRoot.isDomain_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp
      hA.irreducible)
  have hDeltaFactor : AdjoinRoot.mk G (C Δ) = AdjoinRoot.mk G b * AdjoinRoot.mk G (derivative G) := by
    rw [← map_mul]
    exact AdjoinRoot.mk_eq_mk.mpr hA.hGDvdDeltaSub
  have hBNeZero : AdjoinRoot.mk G b ≠ 0 := by
    intro h0
    have h1 : G ∣ C Δ := by rw [← AdjoinRoot.mk_eq_zero, hDeltaFactor, h0, zero_mul]
    have h2 := natDegree_le_of_dvd h1 (C_ne_zero.2 hDeltaNeZero)
    rw [natDegree_C, hA.natDegree_eq] at h2
    exact hNNeZero3 (Nat.le_zero.1 h2)
  set I := Ideal.span {AdjoinRoot.mk G (derivative G ^ p)}
  have hCE : ∀ z, AdjoinRoot.mk G (C E * z) ∈ I := fun z => by
    have h : AdjoinRoot.mk G (C E * z) = AdjoinRoot.mk G (derivative G ^ p) *
        (AdjoinRoot.mk G b ^ p * AdjoinRoot.mk G (C (C w)) * AdjoinRoot.mk G z) := by
      simp only [hE, map_mul, map_pow, hDeltaFactor]
      ring
    rw [h]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have : Module.Finite K (degreeLT K E.natDegree) :=
    Module.Finite.equiv (degreeLTEquiv K E.natDegree).symm
  have hmem : ∀ i x, reducedCoeffMap G E i x ∈ degreeLT K E.natDegree := fun i x => by
    rw [mem_degreeLT, reduced_coeff_map_apply, ← degree_eq_natDegree hEMonic.ne_zero]
    exact degree_modByMonic_lt _ hEMonic
  have hlt : ∀ i x, (reducedCoeffMap G E i x).natDegree < E.natDegree := fun i x => by
    rw [reduced_coeff_map_apply]
    exact natDegree_modByMonic_lt _ hEMonic hENeOne
  set S := boundedCoeffAssembly N E.natDegree (K := K)
  have hsurj : LinearMap.range ((adjoinRootQuotientMap G I).comp S) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨fun i => ⟨reducedCoeffMap G E i x, hmem i x⟩, ?_⟩
    have h1 : S (fun i => ⟨reducedCoeffMap G E i x, hmem i x⟩) = doubleRemainder G E N x := by
      rw [bounded_coeff_assembly_apply, doubleRemainder]
      exact Fin.sum_univ_eq_sum_range (fun i => monomial i (reducedCoeffMap G E i x)) N
    have hx := double_division_decomposition hA.monic hA.natDegree_eq hNNeZero3 E x
    rw [LinearMap.comp_apply, h1, adjoin_root_quotient_map_apply, Ideal.Quotient.eq, ← map_sub,
      show doubleRemainder G E N x - x = -(C E * coeffwiseQuotient G E N x) - G * (x /ₘ G) by
        linear_combination -hx,
      map_sub, map_neg, map_mul (AdjoinRoot.mk G) G, AdjoinRoot.mk_self, zero_mul, sub_zero]
    exact neg_mem (hCE _)
  set φ := (LinearMap.mulLeft K (Ideal.Quotient.mk I (AdjoinRoot.mk G (innerDerivative G ^ p)))).comp
    ((adjoinRootQuotientMap G I).comp S)
  have hrank : p * (2 * N + 1) ≤ finrank K (LinearMap.range φ) := by
    rw [LinearMap.range_comp_of_range_eq_top _ hsurj]
    exact common_divisor_reduction K p a N G b c Δ hA hp
  set k := ceilDivFourN p N + 2 * a * N
  set coeffFamily := fun j : Σ i : Fin N, Fin (k + a * i) => (lcoeff K (E.natDegree - 1 - j.2)).comp
    ((reducedCoeffMap G E j.1).comp ((LinearMap.mulLeft K (-(b ^ p * c))).comp S))
  set shiftedCoeffFamily := fun j : Σ i : Fin N, Fin (k + 2 * p + a * i) =>
    (lcoeff K (E.natDegree - 1 - j.2)).comp
      ((reducedCoeffMap G E j.1).comp ((LinearMap.mulLeft K (-(b ^ p * innerDerivative G ^ p))).comp S))
  have hcard : Fintype.card ((Σ i : Fin N, Fin (k + a * i)) ⊕
      (Σ i : Fin N, Fin (k + 2 * p + a * i))) < p * (2 * N + 1) := by
    rw [card_sum_sigma_affine_fin]
    exact constraint_count_lt_dimension hA.one_le hA.two_le hp
  obtain ⟨v, hWitness, hφ⟩ :=
    exists_mem_kernels_map_ne_zero (Sum.elim coeffFamily shiftedCoeffFamily) φ (hcard.trans_le hrank)
  set qs := S v
  have hCoeffVanish : ∀ i (hi : i < N), ∀ m < k + a * i,
      (reducedCoeffMap G E i (-(b ^ p * c) * qs)).coeff (E.natDegree - 1 - m) = 0 :=
    fun i hi m hm => hWitness (Sum.inl ⟨⟨i, hi⟩, ⟨m, hm⟩⟩)
  have hShiftedCoeffVanish : ∀ i (hi : i < N), ∀ m < k + 2 * p + a * i,
      (reducedCoeffMap G E i (-(b ^ p * innerDerivative G ^ p) * qs)).coeff (E.natDegree - 1 - m) = 0 :=
    fun i hi m hm => hWitness (Sum.inr ⟨⟨i, hi⟩, ⟨m, hm⟩⟩)
  have hx1 := double_division_decomposition hA.monic hA.natDegree_eq hNNeZero3 E (-(b ^ p * c) * qs)
  have hx2 := double_division_decomposition hA.monic hA.natDegree_eq hNNeZero3 E
    (-(b ^ p * innerDerivative G ^ p) * qs)
  have hCE2 : C E = C (Δ ^ p) * C (C w) := by rw [hE, map_mul]
  rw [hCE2] at hx1 hx2
  set lhsPoly := -(C (C w) * coeffwiseQuotient G E N (-(b ^ p * innerDerivative G ^ p) * qs))
  set R' := doubleRemainder G E N (-(b ^ p * innerDerivative G ^ p) * qs)
  have hGDvd : G ∣ C (Δ ^ p) * lhsPoly - b ^ p * innerDerivative G ^ p * qs - R' :=
    ⟨(-(b ^ p * innerDerivative G ^ p) * qs) /ₘ G, by linear_combination hx2⟩
  have hCoeffVanishInduct : ∀ (x : K[X][X]) (j : ℕ),
      (∀ i (hi : i < N), ∀ m < k + j + a * i,
        (reducedCoeffMap G E i x).coeff (E.natDegree - 1 - m) = 0) →
      HasWeightedDegreeBound a ((p * (a * N * (N - 1)) : ℕ) - (k : ℤ) - j) (doubleRemainder G E N x) := by
    intro x j hc i hi
    rw [coeff_double_remainder] at hi ⊢
    split_ifs at hi ⊢ with hiLt2
    · have h := nat_degree_add_le_of_top_coeffs_eq_zero (hlt _ _) (hc i hiLt2) hi
      rw [hM] at h
      have h' : ((reducedCoeffMap G E i x).natDegree + (k + j + a * i) : ℤ) ≤
          ((p * (a * N * (N - 1)) : ℕ) : ℤ) := by exact_mod_cast h
      linarith
    · exact absurd rfl hi
  refine ⟨-(C (C w) * coeffwiseQuotient G E N (-(b ^ p * c) * qs)), qs, lhsPoly,
    doubleRemainder G E N (-(b ^ p * c) * qs), R',
    ⟨⟨(-(b ^ p * c) * qs) /ₘ G, by linear_combination hx1⟩, hGDvd⟩,
    ⟨by simpa using hCoeffVanishInduct _ 0 (by simpa using hCoeffVanish),
      by simpa [R'] using hCoeffVanishInduct _ (2 * p) hShiftedCoeffVanish⟩, ?_⟩
  intro hdvd
  apply hφ
  have h4 := AdjoinRoot.mk_eq_mk.mpr (by simpa using dvd_add hGDvd hdvd :
    G ∣ C (Δ ^ p) * lhsPoly - b ^ p * innerDerivative G ^ p * qs)
  have h5 : AdjoinRoot.mk G (innerDerivative G ^ p * qs) =
      AdjoinRoot.mk G (derivative G ^ p) * AdjoinRoot.mk G lhsPoly := by
    apply mul_left_cancel₀ (pow_ne_zero p hBNeZero)
    simp only [map_mul, map_pow, hDeltaFactor] at h4 ⊢
    linear_combination -h4
  simp only [φ, LinearMap.comp_apply, LinearMap.mulLeft_apply, adjoin_root_quotient_map_apply]
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, h5]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end ArithBounds.Curves2
