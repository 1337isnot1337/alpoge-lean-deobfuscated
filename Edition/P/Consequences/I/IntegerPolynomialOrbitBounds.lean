/- Reading edition
Turns a rational polynomial of positive degree into a projective map, matches its iterates
with integer orbits, and combines height and valuation facts to bound integer orbits of
bounded polynomials.
-/

module

public import P.Consequences.P.ProjectiveOrbitPrimitivePrimeReductions

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open Polynomial IsDedekindDomain NumberField ProjectiveDynamics StatementData ArithmeticCore.V.Vojta

section Roots

variable {K : Type*} [Field K] [IsAlgClosed K]

private theorem eq_leading_coeff_mul_pow_of_unique_root {p : K[X]} {c : K} (h : ∀ r, p.IsRoot r → r = c) :
    p = C p.leadingCoeff * (X - C c) ^ p.natDegree := by
  have hroots : p.roots = Multiset.replicate p.natDegree c :=
    Multiset.eq_replicate.2
      ⟨IsAlgClosed.card_roots_eq_natDegree, fun r hr ↦ h r (isRoot_of_mem_roots hr)⟩
  conv_lhs =>
    rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p) IsAlgClosed.card_roots_eq_natDegree]
  rw [hroots, Multiset.map_replicate, Multiset.prod_replicate]

private theorem exists_nonzero_root_of_comp_self [CharZero K] {p : K[X]} (hd : 2 ≤ p.natDegree)
    (hp : ∀ c, p ≠ C c * X ^ p.natDegree) : ∃ z ≠ 0, p.eval (p.eval z) = 0 := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hd
  have hdeg : 0 < p.degree := natDegree_pos_iff_degree_pos.1 (by omega)
  by_cases h : ∃ r, p.IsRoot r ∧ r ≠ p.eval 0
  · obtain ⟨r, hr, hr0⟩ := h
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (p - C r) (by rw [degree_sub_C hdeg]; exact hdeg.ne')
    have hpz : p.eval z = r := by simpa [sub_eq_zero] using hz
    refine ⟨z, ?_, by rw [hpz]; exact hr⟩
    rintro rfl
    exact hr0 hpz.symm
  push Not at h
  set c := p.eval 0 with hc
  have hpc := eq_leading_coeff_mul_pow_of_unique_root h
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, C_0, sub_zero] at hpc
    exact hp _ hpc
  obtain ⟨u, hu⟩ : X ∣ p - C c := X_dvd_iff.2 (by simp [hc, coeff_zero_eq_eval_zero])
  have hu0 : u.eval 0 ≠ 0 := by
    have h1 : (derivative (X * u)).eval 0 = u.eval 0 := by simp [derivative_mul]
    have h2 : (derivative (p - C c)).eval 0 =
        p.leadingCoeff * p.natDegree * (-c) ^ (p.natDegree - 1) := by
      rw [derivative_sub, derivative_C, sub_zero]
      conv_lhs => rw [hpc]
      simp [derivative_X_sub_C_pow, mul_assoc]
    rw [← h1, ← hu, h2]
    exact mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.2 hp0) (Nat.cast_ne_zero.2 (by omega)))
      (pow_ne_zero _ (neg_ne_zero.2 hc0))
  have hDegreeNeZero2 : u.degree ≠ 0 := by
    intro h0
    rw [eq_C_of_degree_eq_zero h0] at hu
    have h3 := congrArg natDegree hu
    rw [natDegree_sub_C] at h3
    have h4 : (X * C (u.coeff 0)).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
    omega
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root u hDegreeNeZero2
  have hpz : p.eval z = c := by
    have h5 := congrArg (eval z) hu
    simp only [eval_sub, eval_C, eval_mul, eval_X, hz.eq_zero, mul_zero] at h5
    exact sub_eq_zero.1 h5
  refine ⟨z, ?_, ?_⟩
  · rintro rfl
    exact hu0 hz
  · rw [hpz, hpc]
    simp [zero_pow (by omega : p.natDegree ≠ 0)]

end Roots

private theorem aeval_homogenize_of_second_zero {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (p : R[X]) (hn : p.natDegree ≠ 0) (x : Fin 2 → A) (hx : x 1 = 0) :
    MvPolynomial.aeval x (p.homogenize p.natDegree) =
      algebraMap R A p.leadingCoeff * x 0 ^ p.natDegree := by
  have hsplit : p.homogenize p.natDegree =
      (p.eraseLead * 1).homogenize (p.natDegree - 1 + 1) +
        (C p.leadingCoeff * X ^ p.natDegree).homogenize p.natDegree := by
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn), mul_one, ← homogenize_add,
      eraseLead_add_C_mul_X_pow]
  rw [hsplit, homogenize_mul _ _ (eraseLead_natDegree_le p) (by simp), homogenize_C_mul,
    homogenize_X_pow le_rfl]
  simp [hx]

private def polynomialProjectiveMap (g : ℚ[X]) (hg : g.natDegree ≠ 0) : ProjectiveDynamics ℚ g.natDegree where
  form := g.toTupleMvPolynomial
  homogeneous := g.isHomogeneous_toTupleMvPolynomial
  onlyTrivialZero x hx := by
    have hg0 : g ≠ 0 := by rintro rfl; simp at hg
    have h1 : x 1 = 0 := (pow_eq_zero_iff hg).1 (by simpa [toTupleMvPolynomial] using hx 1)
    have h0 : x 0 = 0 := by
      have h := hx 0
      rw [toTupleMvPolynomial_zero_eq, aeval_homogenize_of_second_zero g hg x h1] at h
      exact (pow_eq_zero_iff hg).1 ((mul_eq_zero.1 h).resolve_left
        ((_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 hg0)))
    ext i
    fin_cases i <;> simpa

private theorem apply_affine_point (g : ℚ[X]) (hg : g.natDegree ≠ 0) (a : ℚ) :
    (polynomialProjectiveMap g hg).apply ![a, 1] = ![g.eval a, 1] := by
  ext i
  fin_cases i <;> simp [ProjectiveDynamics.apply, polynomialProjectiveMap, toTupleMvPolynomial, eval_homogenize]

private theorem algClosure_apply_affine_point (g : ℚ[X]) (hg : g.natDegree ≠ 0)
    (z : AlgebraicClosure ℚ) :
    (polynomialProjectiveMap g hg).applyOverClosure ![z, 1] = ![aeval z g, 1] := by
  ext i
  fin_cases i <;>
    simp [ProjectiveDynamics.applyOverClosure, polynomialProjectiveMap, toTupleMvPolynomial, aeval_homogenize_of_eq_one]

private theorem iterate_int_orbit_eq (f : ℤ[X]) (hf : (f.map (Int.castRingHom ℚ)).natDegree ≠ 0)
    (α : ℤ) (n : ℕ) :
    (polynomialProjectiveMap _ hf).iterateApply ![(α : ℚ), 1] n = ![(((fun t ↦ f.eval t)^[n] α : ℤ) : ℚ), 1] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ProjectiveDynamics.iterateApply, Function.iterate_succ_apply', ← ProjectiveDynamics.iterateApply, ih,
      apply_affine_point, Function.iterate_succ_apply', eval_intCast_map, eq_intCast, Int.cast_id]

private theorem orbit_finite_of_repeat {α : Type*} {T : α → α} {x : α} {i j : ℕ} (hij : i < j)
    (h : T^[i] x = T^[j] x) : (Set.range fun n ↦ T^[n] x).Finite := by
  refine ((Set.finite_Iio j).image fun n ↦ T^[n] x).subset ?_
  rintro _ ⟨n, rfl⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < j
    · exact ⟨n, hn, rfl⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + j := ⟨n - j, by omega⟩
    change T^[k + j] x ∈ _
    rw [Function.iterate_add_apply, ← h, ← Function.iterate_add_apply]
    exact ih (k + i) (by omega)

private theorem exists_prime_of_height_one (v : HeightOneSpectrum (𝓞 ℚ)) :
    ∃ p : ℕ, p.Prime ∧ ∀ z : ℤ, (p : ℤ) ∣ z ↔ v.valuation ℚ (z : ℚ) < 1 := by
  refine ⟨Rat.HeightOneSpectrum.natGenerator v, Rat.HeightOneSpectrum.prime_natGenerator v,
    fun z ↦ ?_⟩
  rw [← Ideal.mem_span_singleton, Rat.HeightOneSpectrum.span_natGenerator, ← Ideal.comap_symm,
    Ideal.mem_comap, ← v.valuation_lt_one_iff_mem (K := ℚ)]
  simp

private theorem ht_rat_int_cast_le_of_abs_le (hR : RationalCastHeightComparison) {g : ℕ} (hg : 1 ≤ g) {n : ℤ}
    (hn : |n| ≤ g) : ht (n : ℚ) ≤ g := by
  have hb : RatHeightBound g (n : ℚ) := by
    refine ⟨?_, by simpa using hg⟩
    rw [Rat.num_intCast, ← Int.ofNat_le, Int.natCast_natAbs]
    exact hn
  simpa using (hR ℚ n g).1 hb

private theorem projectiveMap_height_bounded (hR : RationalCastHeightComparison) {g : ℕ} {f : ℤ[X]}
    (hf : IntPolynomialBound g f) (hfNeZero2 : (f.map (Int.castRingHom ℚ)).natDegree ≠ 0) :
    ProjectiveMapHeightBound g (polynomialProjectiveMap _ hfNeZero2) := by
  have hdeg : (f.map (Int.castRingHom ℚ)).natDegree ≤ g :=
    (natDegree_map_le).trans hf.1
  have hg : 1 ≤ g := by omega
  refine ⟨hdeg, fun e ↦ ⟨((isHomogeneous_toTupleMvPolynomial _ e).totalDegree_le).trans hdeg,
    fun m ↦ ?_⟩⟩
  have h1 : ht (1 : ℚ) ≤ g := by simp
  have h0 : ht (0 : ℚ) ≤ g := by simp
  fin_cases e
  · change ht (((f.map _).homogenize (f.map (Int.castRingHom ℚ)).natDegree).coeff m) ≤ g
    rw [coeff_homogenize]
    split_ifs
    · simpa using ht_rat_int_cast_le_of_abs_le hR hg (hf.2 (m 0))
    · exact h0
  · change ht ((MvPolynomial.X 1 ^ (f.map (Int.castRingHom ℚ)).natDegree).coeff m) ≤ g
    rw [MvPolynomial.coeff_X_pow]
    split_ifs
    · exact h1
    · exact h0

theorem integer_orbit_bound : IntegerOrbitFromRationalDynamics := by
  intro B hR h g f α hf hd hmono hinf n hn
  have hdeg : (f.map (Int.castRingHom ℚ)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective Int.cast_injective f
  have hg : (f.map (Int.castRingHom ℚ)).natDegree ≠ 0 := by omega
  have hfin : ¬ (polynomialProjectiveMap _ hg).isPreperiodic2 ![(α : ℚ), 1] := by
    rintro ⟨i, j, hij, hDetAux4⟩
    exact hinf (orbit_finite_of_repeat hij
      (by simpa [projectiveDet, iterate_int_orbit_eq, sub_eq_zero] using hDetAux4))
  have hIdentity : (polynomialProjectiveMap _ hg).hasDistinctSecondPreimage 0 := by
    set P := (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ (AlgebraicClosure ℚ))
    have hP : P.natDegree = f.natDegree := by simp [P, hdeg]
    obtain ⟨z, hZero, hz⟩ := exists_nonzero_root_of_comp_self (p := P) (by omega) (by
      intro c hc
      apply hmono f.leadingCoeff
      rw [hP] at hc
      ext k
      have hk := congrArg (coeff · k) hc
      by_cases projHeight_factorial : k = f.natDegree
      · subst projHeight_factorial
        simp
      · simp only [P, coeff_map, coeff_C_mul_X_pow, projHeight_factorial, ↓reduceIte] at hk ⊢
        simpa using hk)
    refine ⟨![z, 1], fun h0 ↦ by simpa using congrFun h0 1, ?_, by simpa using hZero⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, algClosure_apply_affine_point]
    simpa [P, eval_map_algebraMap] using hz
  have hgd : 2 ≤ g := hd.trans hf.1
  obtain ⟨v, hWitness, hv'⟩ := h g (by simp only [Module.finrank_self]; omega) _ (polynomialProjectiveMap _ hg)
    ![(α : ℚ), 1] 0 (by omega) (projectiveMap_height_bounded hR hf hg) (by simp)
    (fun h0 ↦ by simpa using congrFun h0 1) hfin hIdentity n hn
  obtain ⟨p, hp, hvAux6⟩ := exists_prime_of_height_one v
  refine ⟨p, hp, (hvAux6 _).2 ?_, fun m hm hm0 ↦ ?_⟩
  · simpa [ProjectiveDynamics.IsValuationCloseTo, iterate_int_orbit_eq] using hWitness
  · rw [hvAux6]
    simpa [ProjectiveDynamics.IsValuationCloseTo, iterate_int_orbit_eq] using
      hv' m hm (by simpa [iterate_int_orbit_eq] using hm0)

end ArithmeticResults.HomogeneousMap
