/- Reading edition
Establishes basic facts on finite places, including monotone nonnegative weighted prime
sums, finiteness of places over finite sets, and identification of rational places with
primes whose log sum gives the radical.
-/

import P.GeometricBounds.A.AbcConsequenceAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.ArithmeticModel

open NumberField Height Module Polynomial

lemma log_absNorm_nonneg4 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) :
    0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
  Real.log_natCast_nonneg _

lemma primeSum_nonneg_and_mono {F : Type} [Field F] [NumberField F] (S T : Set (FinitePlace F)) :
    0 ≤ primeSum2 S ∧ (T.Finite → S ⊆ T → primeSum2 S ≤ primeSum2 T) := by
  refine ⟨finsum_nonneg fun w => finsum_nonneg fun _ => log_absNorm_nonneg4 w,
    fun hT hST => ?_⟩
  have hS := hT.subset hST
  unfold primeSum2
  rw [finsum_mem_eq_finite_toFinset_sum _ hS, finsum_mem_eq_finite_toFinset_sum _ hT]
  exact Finset.sum_le_sum_of_subset_of_nonneg (by simpa using hST)
    fun w _ _ => log_absNorm_nonneg4 w

lemma collisionPlaces_finite {F : Type} [Field F] [NumberField F] (d : ℕ) (y : Fin d → F)
    (hy : Function.Injective y) : (collisionPlaces y).Finite := by
  have hfin : (⋃ p : Fin d × Fin d,
      {w : FinitePlace F | p.1 ≠ p.2 ∧ w (y p.1 - y p.2) ≠ 1}).Finite := by
    refine Set.finite_iUnion fun p => ?_
    by_cases hp : p.1 = p.2
    · simp [hp]
    · have hySubNeZero : y p.1 - y p.2 ≠ 0 := sub_ne_zero.mpr (hy.ne hp)
      have h := FinitePlace.hasFiniteMulSupport (K := F) hySubNeZero
      exact Set.Finite.subset h fun w hw => hw.2
  refine hfin.subset fun w hw => ?_
  obtain ⟨i, j, a, b, hij, hlt⟩ := hw
  by_contra hnot
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_and, not_not] at hnot
  have h1 : w (y i - y j) = 1 := hnot (i, j) hij
  by_cases hab : a = b
  · subst hab
    rw [sub_self, map_zero] at hlt
    exact absurd hlt (not_lt.mpr (apply_nonneg w _))
  · rw [h1, hnot (a, b) hab] at hlt
    exact lt_irrefl _ hlt

lemma place_over_eq_pow {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (w : FinitePlace F) (v : FinitePlace L) (hWitness : v ∈ four_point_height_bound L {w}) (x : F) :
    ∃ n : ℕ, 0 < n ∧ v (algebraMap F L x) = w x ^ n := by
  obtain ⟨w', hw', h⟩ := hWitness
  rw [Set.mem_singleton_iff] at hw'
  subst hw'
  have : v.maximalIdeal.asIdeal.LiesOver w'.maximalIdeal.asIdeal := ⟨h.symm⟩
  refine ⟨_, mul_pos (v.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 F))
    (v.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 F)), ?_⟩
  have key := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap w'.maximalIdeal
    v.maximalIdeal x
  have e1 : FinitePlace.equivHeightOneSpectrum.symm v.maximalIdeal = v :=
    FinitePlace.equivHeightOneSpectrum.symm_apply_apply v
  have e2 : FinitePlace.equivHeightOneSpectrum.symm w'.maximalIdeal = w' :=
    FinitePlace.equivHeightOneSpectrum.symm_apply_apply w'
  rw [e1, e2] at key
  exact key

lemma place_over_le_one_iff {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (w : FinitePlace F) (v : FinitePlace L) (hWitness : v ∈ four_point_height_bound L {w}) (x : F) :
    (v (algebraMap F L x) ≤ 1 ↔ w x ≤ 1) ∧ (v (algebraMap F L x) = 1 ↔ w x = 1) := by
  obtain ⟨n, hn, h⟩ := place_over_eq_pow w v hWitness x
  rw [h]
  exact ⟨pow_le_one_iff_of_nonneg (apply_nonneg w x) hn.ne',
    pow_eq_one_iff_of_nonneg (apply_nonneg w x) hn.ne'⟩

lemma placesOver_univ {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] : four_point_height_bound L (Set.univ : Set (FinitePlace F)) = Set.univ := by
  refine Set.eq_univ_of_forall fun v =>
    ⟨FinitePlace.mk (v.maximalIdeal.under (𝓞 F)), Set.mem_univ _, ?_⟩
  rw [FinitePlace.maximalIdeal_mk]
  rfl

lemma placesOver_finite {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (S : Set (FinitePlace F)) (hS : S.Finite) : (four_point_height_bound L S).Finite := by
  have hsub : four_point_height_bound L S ⊆ ⋃ w ∈ S, four_point_height_bound L {w} := fun v ⟨w, hw, h⟩ =>
    Set.mem_biUnion hw ⟨w, rfl, h⟩
  refine Set.Finite.subset (hS.biUnion fun w _ => ?_) hsub
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.maximalIdeal.ne_bot
  have hMapNeZero : algebraMap F L (algebraMap (𝓞 F) F x) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap F L).injective,
      map_eq_zero_iff _ (IsFractionRing.injective (𝓞 F) F)]
    exact hx0
  have hw : w (algebraMap (𝓞 F) F x) < 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact (FinitePlace.norm_lt_one_iff_mem (R := 𝓞 F) (K := F) (v := w.maximalIdeal) x).mpr hx
  have h := FinitePlace.hasFiniteMulSupport (K := L) hMapNeZero
  refine Set.Finite.subset h fun v hWitness => ?_
  exact fun h1 => hw.ne ((place_over_le_one_iff w v hWitness _).2.mp h1)

def placePrime (w : FinitePlace ℚ) : ℕ :=
  Rat.HeightOneSpectrum.natGenerator w.maximalIdeal

lemma placePrime_injective : Function.Injective placePrime :=
  fun _ _ h => FinitePlace.maximalIdeal_injective
    (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h))

lemma lt_one_iff_placePrime_dvd (w : FinitePlace ℚ) (m : ℤ) :
    w (m : ℚ) < 1 ↔ placePrime w ∣ m.natAbs := by
  have h1 : (m : ℚ) = algebraMap (𝓞 ℚ) ℚ (m : 𝓞 ℚ) := (map_intCast _ m).symm
  have h2 : (m : 𝓞 ℚ) ∈ w.maximalIdeal.asIdeal ↔
      m ∈ w.maximalIdeal.asIdeal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) := by
    rw [← Ideal.apply_mem_of_equiv_iff (f := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))
      (x := (m : 𝓞 ℚ)), map_intCast, Int.cast_id]
  rw [h1, ← FinitePlace.norm_embedding_eq,
    FinitePlace.norm_lt_one_iff_mem (R := 𝓞 ℚ) (K := ℚ) (v := w.maximalIdeal), h2,
    placePrime, Rat.HeightOneSpectrum.natGenerator_dvd_iff, Int.natCast_natAbs]
  rcases abs_choice m with h | h <;> simp [h]

lemma absNorm_eq_placePrime (w : FinitePlace ℚ) :
    Ideal.absNorm w.maximalIdeal.asIdeal = placePrime w := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, placePrime,
    Nat.card_congr (Ideal.quotientEquiv w.maximalIdeal.asIdeal
      (Ideal.span {((Rat.HeightOneSpectrum.natGenerator w.maximalIdeal : ℕ) : ℤ)})
      (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))
      (by rw [Rat.HeightOneSpectrum.span_natGenerator]; rfl)).toEquiv]
  exact Int.card_ideal_quot _

lemma primeSum_lt_one_eq_log_radical (m : ℤ) (hm : m ≠ 0) :
    {w : FinitePlace ℚ | w m < 1}.Finite ∧
      primeSum2 {w : FinitePlace ℚ | w m < 1} = Real.log (radical3 m) := by
  have hS : {w : FinitePlace ℚ | w m < 1} =
      placePrime ⁻¹' (m.natAbs.primeFactors : Set ℕ) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, Nat.mem_primeFactors,
      lt_one_iff_placePrime_dvd]
    exact ⟨fun h => ⟨Rat.HeightOneSpectrum.prime_natGenerator _, h, Int.natAbs_ne_zero.mpr hm⟩,
      fun h => h.2.1⟩
  have himage : placePrime ''
      (placePrime ⁻¹' (m.natAbs.primeFactors : Set ℕ)) = m.natAbs.primeFactors := by
    refine Set.image_preimage_eq_of_subset fun p hp => ?_
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨v, hWitness⟩ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).surjective ⟨p, hp'⟩
    refine ⟨FinitePlace.mk v, ?_⟩
    rw [placePrime, FinitePlace.maximalIdeal_mk]
    exact congrArg Subtype.val hWitness
  rw [hS]
  refine ⟨Set.Finite.preimage placePrime_injective.injOn (Finset.finite_toSet _), ?_⟩
  have key := finsum_mem_image (f := fun n : ℕ => Real.log (n : ℝ))
    (placePrime_injective.injOn
      (s := placePrime ⁻¹' (m.natAbs.primeFactors : Set ℕ)))
  rw [himage, finsum_mem_coe_finset] at key
  unfold primeSum2 radical3
  rw [Real.log_prod fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero,
    key]
  refine finsum_congr fun w => finsum_congr fun _ => ?_
  rw [absNorm_eq_placePrime]

theorem finite_place_facts : FinitePlaceFacts := by
  refine ⟨fun F _ _ S T => primeSum_nonneg_and_mono S T,
    fun F _ _ d y hy => collisionPlaces_finite d y hy,
    fun F L _ _ _ _ _ => ⟨placesOver_univ, fun S hS => placesOver_finite S hS,
      fun w v hWitness x => place_over_le_one_iff w v hWitness x⟩,
    fun m hm => primeSum_lt_one_eq_log_radical m hm⟩

end ArithmeticCore.MilnorWood2.ArithmeticModel
