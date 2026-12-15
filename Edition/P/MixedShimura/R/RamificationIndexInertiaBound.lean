/- Reading edition
Relates valuations along a number field extension through the count of inertia elements
fixing a subfield, and bounds ramification exponents of p times that count by the inertia
group size.
-/

import P.MixedShimura.G.GaloisClosureInertiaLifting

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.IsUniformizerLike
open NumberField IsDedekindDomain WithZero Siegel2.ValuationGaloisDescent

section
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (u : HeightOneSpectrum (𝓞 L))
  (F : Type) [Field F] [NumberField F] [Algebra F L]
def binaryEquiv : ℕ := Nat.card {g : L ≃ₐ[ℚ] L // g ∈ Support2 u ∧ ∀ y : F, g (algebraMap F L y) = algebraMap F L y}
lemma mem_ideal_pow_iff_valuation_le {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) (n : ℕ) :
    x ∈ v.asIdeal ^ n ↔ v.valuation K x ≤ exp (-(n : ℤ)) := by
  rw [← v.intValuation_le_pow_iff_mem, ← v.valuation_of_algebraMap (K := K)]
lemma valuation_algebra_map_eq_pow2 (x : 𝓞 F) : u.valuation L (algebraMap (𝓞 F) (𝓞 L) x : 𝓞 L) = (u.under (𝓞 F)).valuation F x ^ binaryEquiv u F :=
  valuation_pow2 u F x
lemma up (e : ℕ) {I : Ideal (𝓞 F)} (h : (u.under (𝓞 F)).asIdeal ^ e ∣ I) :
    u.asIdeal ^ (e * binaryEquiv u F) ∣ I.map (algebraMap (𝓞 F) (𝓞 L)) := by
  rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Ideal.mem_comap, mem_ideal_pow_iff_valuation_le, valuation_algebra_map_eq_pow2]
  refine (pow_le_pow_left' ((mem_ideal_pow_iff_valuation_le _ x e).1 (Ideal.dvd_iff_le.1 h hx)) _).trans_eq ?_
  rw [← exp_nsmul]; congr 1; simp; ring
lemma dropUnit (e : ℕ) {I : Ideal (𝓞 F)} (h : ¬ (u.under (𝓞 F)).asIdeal ^ (e + 1) ∣ I) :
    emultiplicity u.asIdeal (I.map (algebraMap (𝓞 F) (𝓞 L))) ≤ (e * binaryEquiv u F : ℕ) := by
  rw [Ideal.dvd_iff_le, SetLike.not_le_iff_exists] at h
  obtain ⟨x, hx, h⟩ := h
  rw [mem_ideal_pow_iff_valuation_le, not_le] at h
  have x0 : (u.under (𝓞 F)).valuation F x ≠ 0 := (zero_le.trans_lt h).ne'
  rw [← exp_log x0, exp_lt_exp] at h
  refine Order.le_of_lt_add_one (lt_of_lt_of_eq (emultiplicity_lt_iff_not_dvd (k := e * binaryEquiv u F + 1).2 fun c => ?_) (by simp))
  have := (mem_ideal_pow_iff_valuation_le u _ _).1 (Ideal.dvd_iff_le.1 c (Ideal.mem_map_of_mem _ hx))
  rw [valuation_algebra_map_eq_pow2, ← exp_log x0, ← exp_nsmul, exp_le_exp, nsmul_eq_mul] at this
  push_cast at this h
  nlinarith [mul_le_mul_of_nonneg_left (show -(e : ℤ) ≤ _ from by omega : -(e : ℤ) ≤ log ((u.under (𝓞 F)).valuation F x))
    (Int.natCast_nonneg (binaryEquiv u F))]
lemma ramification_mul_fixed_card_le_inertia {p : ℕ} (hp : p.Prime) (e : ℕ) (h : (u.under (𝓞 F)).asIdeal ^ e ∣ Ideal.span {(p : 𝓞 F)}) :
    e * binaryEquiv u F ≤ Nat.card (Support2 u) := by
  have h1 := up u F e h
  have h2 : ¬ (u.under (𝓞 ℚ)).asIdeal ^ (1 + 1) ∣ Ideal.span {(p : 𝓞 ℚ)} := fun c => by
    have pr : Prime (p : 𝓞 ℚ) := by
      rw [← MulEquiv.prime_iff Rat.ringOfIntegersEquiv.toMulEquiv]
      simpa using Nat.prime_iff_prime_int.1 hp
    have := ((Ideal.prime_span_singleton_iff.2 pr).squarefree _ (by rwa [pow_add, pow_one] at c))
    exact (u.under (𝓞 ℚ)).prime.not_unit this
  have h3 := dropUnit u ℚ 1 h2
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at h1 h3
  have h4 := (le_emultiplicity_of_pow_dvd h1).trans h3
  have : binaryEquiv u ℚ = Nat.card (Support2 u) := Nat.card_congr ⟨fun g => ⟨g.1, g.2.1⟩, fun g => ⟨g.1, g.2, g.1.commutes⟩,
    fun _ => rfl, fun _ => rfl⟩
  rw [one_mul, this] at h4
  exact_mod_cast h4
end

theorem additional_joint_input_proof (A : Siegel2.F.domainAutomorphismProperties) : OrderDiscriminantBound := by
  classical
  intro K _
  obtain ⟨N, hNPos, hN⟩ := exists_unramified_level K
  refine ⟨Real.log 4 + Real.log N, fun κ _ ξ k _ T lam hk hT hW => ?_⟩
  obtain ⟨L, _, _, hLContains⟩ := exists_galois_closure_containing k
  have : NumberField L := NumberField.of_module_finite ℚ L
  have hXiMem : ∀ i, ξ i ∈ k := fun i => hk ▸ le_sup_right (a := K) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have hBaseLe : K ≤ k := hk ▸ le_sup_left
  have hMemT : ∀ t, t ∈ T ↔ t ∈ HasBoundedDuplicationModel K ξ ∧ t ≠ ξ := fun t => by rw [← Finset.mem_coe, hT]; rfl
  let F : T → ComplexSubfield := fun t => k ⊔ IntermediateField.adjoin ℚ (Set.range t.1)
  have hTupleMem : ∀ t : T, ∀ i, t.1 i ∈ F t := fun t i => le_sup_right (a := k) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have hFLeL : ∀ t, F t ≤ L := fun t => sup_le hLContains (IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨σ, -, e⟩ := ((hMemT t).1 t.2).1
    have := (σ : ℂ →+* ℂ).toRatAlgHom.restrictNormal_commutes L ⟨ξ i, hLContains (hXiMem i)⟩
    have e' : t.1 i = _ := (congrFun e i).trans this.symm
    rw [e']; exact Subtype.prop _))
  letI algKL : Algebra k L := (IntermediateField.inclusion hLContains).toRingHom.toAlgebra
  letI algFamily : ∀ t, Algebra (F t) L := fun t => (IntermediateField.inclusion (hFLeL t)).toRingHom.toAlgebra
  have hNumberFieldF : ∀ t, NumberField (F t) := fun t =>
    have := FiniteDimensional.of_injective (IntermediateField.inclusion (hFLeL t)).toLinearMap
      (IntermediateField.inclusion_injective (hFLeL t))
    NumberField.of_module_finite ℚ _
  have fix : ∀ (g : L ≃ₐ[ℚ] L) (E : ComplexSubfield) (s : κ → ℂ) (h : E ⊔ IntermediateField.adjoin ℚ (Set.range s) ≤ L),
      (∀ y : L, y.1 ∈ E → g y = y) → (∀ y : L, y.1 ∈ Set.range s → g y = y) →
      ∀ y : L, y.1 ∈ E ⊔ IntermediateField.adjoin ℚ (Set.range s) → g y = y := fun g E s h h1 h2 y hy => by
    have m : ∀ y : L, y.1 ∈ IntermediateField.lift (IntermediateField.fixedField (Subgroup.zpowers g)) ↔ g y = y := fun y => by
      rw [IntermediateField.mem_lift, IntermediateField.mem_fixedField_iff]
      exact ⟨fun c => c g (Subgroup.mem_zpowers g), fun c f hf =>
        (Subgroup.zpowers_le (H := MulAction.stabilizer _ y)).2 c hf⟩
    refine (m y).1 ((sup_le (fun x hx => (m ⟨x, h (le_sup_left (a := E) hx)⟩).2 (h1 _ hx))
      (IntermediateField.adjoin_le_iff.2 fun x hx => (m ⟨x, h (le_sup_right (a := E)
        (IntermediateField.subset_adjoin _ _ hx))⟩).2 (h2 _ hx)) : _ ≤ IntermediateField.lift _) hy)
  choose O hO using fun u : HeightOneSpectrum (𝓞 L) => exists_valuationSubring_comap2 (algebraMap L ℂ) (u.valuation L).valuationSubring
  have hValEquiv : ∀ u : HeightOneSpectrum (𝓞 L), (u.valuation L).IsEquiv ((O u).comap (algebraMap L ℂ)).valuation :=
    fun u => hO u ▸ Valuation.isEquiv_valuation_valuationSubring _
  have lt : ∀ (u : HeightOneSpectrum (𝓞 L)) (x : 𝓞 L), (O u).valuation ((x : L) : ℂ) < 1 ↔ x ∈ u.asIdeal := fun u x => by
    rw [← u.valuation_lt_one_iff_mem (K := L), (hValEquiv u).lt_one_iff_lt_one, valuation_comap_lt_one_iff]; rfl
  set D := (differentIdeal ℤ (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 L)) with hD
  have hDNeBot : D ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot differentIdeal_ne_bot
  let U := (Ideal.finite_factors hDNeBot).toFinset
  let S : ∀ t : T, Finset (HeightOneSpectrum (𝓞 (F t))) := fun t =>
    (U.filter fun u => isInertConjugate ξ t.1 (O u)).image fun u => u.under (𝓞 (F t))
  set d := Module.finrank ℚ k with hd
  set m := primorial d * N with hm
  have hDDvd : D ∣ (Ideal.span {(m : 𝓞 k)} ^ d).map (algebraMap (𝓞 k) (𝓞 L)) *
      ∏ t : T, (∏ v ∈ S t, v.asIdeal).map (algebraMap (𝓞 (F t)) (𝓞 L)) := by
    rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hDNeBot]
    intro primeIdeal hPrime
    by_cases hCoeffDegLe : primeIdeal ∣ D
    swap
    · rw [emultiplicity_eq_zero.mpr hCoeffDegLe]; exact zero_le
    let u : HeightOneSpectrum (𝓞 L) := ⟨primeIdeal, (Ideal.prime_iff_isPrime hPrime.ne_zero).1 hPrime, hPrime.ne_zero⟩
    change emultiplicity u.asIdeal _ ≤ emultiplicity u.asIdeal _
    obtain ⟨p, hp, hpP, -⟩ := DiscriminantPrimeFactorBound.P.exists_prime_below_ideal _ (u.under (𝓞 k)).prime
    by_cases pm : p ∣ m
    · obtain ⟨e, -, h1, h2⟩ := DiscriminantPrimeFactorBound.P.different_count_lt_prime_pow_count _ (u.under (𝓞 k)).prime p hp hpP
      refine (dropUnit u k (e * d) fun c => h2 ((pow_dvd_pow _ (Nat.le_succ _)).trans c)).trans
        (le_emultiplicity_of_pow_dvd ((up u k _ ?_).mul_right _))
      rw [pow_mul]
      refine pow_dvd_pow_of_dvd (h1.trans ?_) d
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_span_singleton]
      exact Nat.cast_dvd_cast pm
    have dp : d < p := not_le.1 fun c => pm (Dvd.dvd.mul_right
      (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp⟩)) _)
    have pu : (p : 𝓞 L) ∈ u.asIdeal := by simpa using (Ideal.mem_comap.1 hpP : algebraMap (𝓞 k) (𝓞 L) p ∈ u.asIdeal)
    have vp : (O u).valuation (p : ℂ) < 1 := by simpa using (lt u p).2 pu
    have hValNatOne : (O u).valuation (N : ℂ) = 1 := by
      refine le_antisymm (((O u).valuation_le_one_iff _).2 (natCast_mem _ N)) (not_lt.1 fun c => ?_)
      have : (N : 𝓞 L) ∈ u.asIdeal := (lt u N).1 (by simpa using c)
      obtain ⟨x, y, e⟩ := (Nat.Coprime.cast (R := 𝓞 L) (hp.coprime_iff_not_dvd.2 fun c => pm (c.mul_left _)))
      exact u.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ add_mem (Ideal.mul_mem_left _ _ pu) (Ideal.mul_mem_left _ _ this)))
    obtain ⟨e, h1, h2⟩ := pairModel_property _ (u.under (𝓞 k)).prime p hp hpP dp
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at h2)
    have hLift := lift (isAut_of A) L u (O u) (hValEquiv u) hp.ne_zero vp
    have hFixBase : ∀ g ∈ Support2 u, ∀ y : L, y.1 ∈ K → g y = y := fun g hg y hy => by
      obtain ⟨σ, s1, s2⟩ := hLift g hg
      exact Subtype.ext ((s2 y).symm.trans (hN _ σ hValNatOne s1 _ hy))
    let x : κ → L := fun i => ⟨ξ i, hLContains (hXiMem i)⟩
    have hFixOfGens : ∀ g ∈ Support2 u, (∀ i, g (x i) = x i) → ∀ y : L, y.1 ∈ k → g y = y := fun g hg h y hy =>
      fix g K ξ (hk ▸ hLContains) (hFixBase g hg) (by rintro ⟨_, _⟩ ⟨i, rfl⟩; exact h i) y (hk ▸ hy)
    let φ : (L ≃ₐ[ℚ] L) → κ → ℂ := fun g i => g (x i)
    let T' := Finset.univ.filter fun t : T => isInertConjugate ξ t.1 (O u)
    have hCardLe : Nat.card (Support2 u) ≤ binaryEquiv u k + ∑ t ∈ T', binaryEquiv u (F t) := by
      have sub : (Finset.univ.filter fun g => g ∈ Support2 u) ⊆ (Finset.univ.filter fun g => g ∈ Support2 u ∧ φ g = ξ) ∪
          T'.biUnion fun t => Finset.univ.filter fun g => g ∈ Support2 u ∧ φ g = t.1 := fun g hg => by
        have hg := (Finset.mem_filter.1 hg).2
        by_cases c : φ g = ξ
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg, c⟩)
        obtain ⟨σ, s1, s2⟩ := hLift g hg
        have e : φ g = fun i => σ (ξ i) := funext fun i => (s2 (x i)).symm
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨⟨φ g, (hMemT _).2 ⟨⟨σ, hN _ σ hValNatOne s1, e⟩, c⟩⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, σ, s1, e⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg, rfl⟩⟩)
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (add_le_add ?_
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ => ?_))))
      · rw [binaryEquiv, Nat.card_eq_fintype_card, Fintype.card_subtype]
        exact Finset.card_le_card (Finset.monotone_filter_right _ fun g _ h => ⟨h.1, fun y =>
          hFixOfGens g h.1 (fun i => Subtype.ext (congrFun h.2 i)) _ y.2⟩)
      rw [binaryEquiv, Nat.card_eq_fintype_card, Fintype.card_subtype]
      rcases (Finset.univ.filter fun g => g ∈ Support2 u ∧ φ g = t.1).eq_empty_or_nonempty with c | ⟨b, hb⟩
      · rw [c, Finset.card_empty]; exact Nat.zero_le _
      obtain ⟨-, hbFix, hb⟩ := Finset.mem_filter.1 hb
      refine Finset.card_le_card_of_injOn (fun g => b⁻¹ * g) (fun g hg => ?_) fun _ _ _ _ h => mul_left_cancel h
      obtain ⟨-, hgFix, hg⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hg)
      have aI := mul_mem (inv_mem hbFix) hgFix
      have hFixGens : ∀ i, (b⁻¹ * g) (x i) = x i := fun i => by
        rw [AlgEquiv.mul_apply, (Subtype.ext ((congrFun hg i).trans (congrFun hb i).symm) : g (x i) = b (x i)),
          ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, aI, fun y => fix _ k t.1 (hFLeL t) (hFixOfGens _ aI hFixGens) ?_ _ y.2⟩)
      rintro y ⟨i, hi⟩
      obtain ⟨n, hn⟩ := inertia_commutator_pow_prime_eq_one u hp (by simpa using (u.valuation_lt_one_iff_mem (K := L) p).2 pu) aI hbFix
      have w : _ = x i := prime_power_order_fixes_small_field k hp dp hn ⟨ξ i, hXiMem i⟩
      have e : y = b (x i) := Subtype.ext (hi.symm.trans (congrFun hb i).symm)
      have w' := congrArg (b * (b⁻¹ * g)) w
      rw [← AlgEquiv.mul_apply, mul_inv_cancel_left, AlgEquiv.mul_apply b, hFixGens] at w'
      rw [e]; exact w'
    have r := ramification_mul_fixed_card_le_inertia u k hp _ h1
    refine (dropUnit u k e h2).trans (le_emultiplicity_of_pow_dvd (Dvd.dvd.mul_left ?_ _))
    refine (pow_dvd_pow _ (show _ ≤ ∑ t ∈ T', binaryEquiv u (F t) by rw [add_mul] at r; omega)).trans ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    refine (Finset.prod_dvd_prod_of_dvd _ _ fun t ht => ?_).trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ T'))
    have := up u (F t) 1 (I := ∏ v ∈ S t, v.asIdeal) (by
      rw [pow_one]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2
        ⟨(Set.Finite.mem_toFinset _).2 hCoeffDegLe, (Finset.mem_filter.1 ht).2⟩)))
    rwa [one_mul] at this
  have m0 : 0 < m := mul_pos (primorial_pos d) hNPos
  have nz : ∀ {F : Type} [Field F] [NumberField F] [Algebra F L] {I : Ideal (𝓞 F)}, I ≠ ⊥ →
      (Ideal.absNorm (I.map (algebraMap (𝓞 F) (𝓞 L))) : ℝ) ≠ 0 := fun h => by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.2 (Ideal.map_ne_bot_of_ne_bot h)
  have hSpanPowNeBot : Ideal.span {(m : 𝓞 k)} ^ d ≠ ⊥ := pow_ne_zero _ (Ideal.span_singleton_eq_bot.not.2 (by exact_mod_cast m0.ne'))
  have hProdNeBot : ∀ t, (∏ v ∈ S t, v.asIdeal) ≠ ⊥ := fun t => Finset.prod_ne_zero_iff.2 fun v _ => v.ne_bot
  have h1 := map_dvd Ideal.absNorm hDDvd
  rw [map_mul, map_prod] at h1
  have h2 := Real.log_le_log (lt_of_le_of_ne (Nat.cast_nonneg _) (nz differentIdeal_ne_bot).symm) (Nat.cast_le.2 (Nat.le_of_dvd
    (Nat.pos_of_ne_zero (mul_ne_zero (by exact_mod_cast nz hSpanPowNeBot) (Finset.prod_ne_zero_iff.2 fun t _ => by exact_mod_cast nz (hProdNeBot t)))) h1))
  rw [Nat.cast_mul, Nat.cast_prod, Real.log_mul (nz hSpanPowNeBot) (Finset.prod_ne_zero_iff.2 fun t _ => nz (hProdNeBot t)),
    Real.log_prod fun t _ => nz (hProdNeBot t)] at h2
  have n0 : (0 : ℝ) < Module.finrank ℚ L := Nat.cast_pos.2 Module.finrank_pos
  have d1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 Module.finrank_pos
  have e1 := log_norm_map_mul_finrank k L (differentIdeal ℤ (𝓞 k))
  rw [NumberField.absNorm_differentIdeal k (𝓞 k), Nat.cast_natAbs, Int.cast_abs] at e1
  have e2 := log_norm_map_mul_finrank k L (Ideal.span {(m : 𝓞 k)} ^ d)
  rw [map_pow Ideal.absNorm, Ideal.absNorm_span_singleton, show (m : 𝓞 k) = algebraMap ℤ (𝓞 k) m by simp,
    Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast, Nat.cast_pow, Nat.cast_pow,
    Real.log_pow, Real.log_pow, map_natCast, ← hd] at e2
  have hLogNormLe : ∀ t : T, Real.log (Ideal.absNorm ((∏ v ∈ S t, v.asIdeal).map (algebraMap (𝓞 (F t)) (𝓞 L)))) ≤
      lam t * Module.finrank ℚ L := fun t => by
    have w := hW t t.2 (F t) le_sup_left (hTupleMem t) (S t) fun v hvMem => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hvMem
      exact ⟨O u, (Finset.mem_filter.1 hu).2, fun a => lt u (algebraMap (𝓞 (F t)) (𝓞 L) a)⟩
    have e := log_norm_map_mul_finrank (F t) L (∏ v ∈ S t, v.asIdeal)
    rw [map_prod Ideal.absNorm, Nat.cast_prod, Real.log_prod fun v _ => by
      exact_mod_cast Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot] at e
    refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.2 (Module.finrank_pos (R := ℚ) (M := F t)))
    rw [e, mul_right_comm]
    exact mul_le_mul_of_nonneg_right w n0.le
  have hSumLe := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hLogNormLe t
  rw [← Finset.sum_mul, Finset.sum_coe_sort T lam] at hSumLe
  have lm : Real.log m ≤ (Real.log 4 + Real.log N) * d := by
    have : (m : ℝ) ≤ 4 ^ d * N := by exact_mod_cast Nat.mul_le_mul_right N (primorial_le_four_pow d)
    have := Real.log_le_log (Nat.cast_pos.2 m0) this
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
    nlinarith [Real.log_natCast_nonneg N]
  rw [logRootDiscriminant2, div_le_iff₀ (by linarith)]
  refine le_of_mul_le_mul_right ?_ n0
  rw [← e1, ← hd]
  have := mul_le_mul_of_nonneg_right (h2.trans (add_le_add le_rfl hSumLe)) (show (0 : ℝ) ≤ d by linarith)
  rw [add_mul, e2] at this
  nlinarith [mul_le_mul_of_nonneg_left lm (show (0 : ℝ) ≤ d * d * Module.finrank ℚ L by positivity)]
end MixedShimura2.Special2.IsUniformizerLike
