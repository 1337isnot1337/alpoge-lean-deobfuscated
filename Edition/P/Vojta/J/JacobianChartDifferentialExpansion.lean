/- Reading edition
Shows that differentials of Jacobian chart elements and their localizations expand in the
distinguished coordinate differentials with coefficients in the corresponding rings.
-/

module

public import P.Vojta.E.EffectiveAtlasAndHeightStatements
public import P.Vojta.J.JacobianChartLocalRegularity

@[expose] public section

noncomputable section

namespace ArithmeticCore.V.SchemeSetting2

open MvPolynomial ArithmeticCore.V.Vojta JacobianChart

variable {K : Type} [Field K]

section DiscriminantUnits

variable {k : Type} [Field k] [Algebra k K] {B : Subalgebra k K} {q : PrimeSpectrum B}

private theorem mem_localRing_of_mem_subalgebra {w : K} (hw : w ∈ B) : w ∈ localizationSet B q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hw⟩

private theorem inv_mem_localRing_of_notMem_prime {t : B} (ht : t ∉ q.asIdeal) : (t : K)⁻¹ ∈ localizationSet B q := by
  have hScalarCondition : (t : K) ≠ 0 := fun h => ht (by
    have : t = 0 := Subtype.ext h
    rw [this]; exact q.asIdeal.zero_mem)
  exact ⟨t, ht, by rw [mul_inv_cancel₀ hScalarCondition]; exact B.one_mem⟩

private theorem mul_mem_localRing {a b : K} (ha : a ∈ localizationSet B q) (hb : b ∈ localizationSet B q) :
    a * b ∈ localizationSet B q := by
  obtain ⟨s, hs, hsa⟩ := ha
  obtain ⟨t, ht, htBound5⟩ := hb
  refine ⟨s * t, q.isPrime.mul_notMem hs ht, ?_⟩
  have := B.mul_mem hsa htBound5
  simpa [mul_mul_mul_comm] using this

private theorem add_mem_localRing {a b : K} (ha : a ∈ localizationSet B q) (hb : b ∈ localizationSet B q) :
    a + b ∈ localizationSet B q := by
  obtain ⟨s, hs, hsa⟩ := ha
  obtain ⟨t, ht, htBound5⟩ := hb
  refine ⟨s * t, q.isPrime.mul_notMem hs ht, ?_⟩
  have := B.add_mem (B.mul_mem t.2 hsa) (B.mul_mem s.2 htBound5)
  convert this using 1
  push_cast
  ring

private theorem neg_mem_localRing {a : K} (ha : a ∈ localizationSet B q) : -a ∈ localizationSet B q := by
  obtain ⟨s, hs, hsa⟩ := ha
  exact ⟨s, hs, by simpa using B.neg_mem hsa⟩

end DiscriminantUnits

private def fractionSubfield {k : Type} [Field k] [Algebra k K] (B : Subalgebra k K) :
    Subfield K where
  carrier := {w | ∃ a s : K, a ∈ B ∧ s ∈ B ∧ s ≠ 0 ∧ w = a / s}
  mul_mem' := by
    rintro _ _ ⟨a, s, ha, hs, hs0, rfl⟩ ⟨b, t, hb, ht, hScalarCondition, rfl⟩
    exact ⟨a * b, s * t, B.mul_mem ha hb, B.mul_mem hs ht, mul_ne_zero hs0 hScalarCondition,
      div_mul_div_comm a s b t⟩
  one_mem' := ⟨1, 1, B.one_mem, B.one_mem, one_ne_zero, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, s, ha, hs, hs0, rfl⟩ ⟨b, t, hb, ht, hScalarCondition, rfl⟩
    exact ⟨a * t + s * b, s * t, B.add_mem (B.mul_mem ha ht) (B.mul_mem hs hb),
      B.mul_mem hs ht, mul_ne_zero hs0 hScalarCondition, div_add_div a b hs0 hScalarCondition⟩
  zero_mem' := ⟨0, 1, B.zero_mem, B.one_mem, one_ne_zero, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, s, ha, hs, hs0, rfl⟩
    exact ⟨-a, s, B.neg_mem ha, hs, hs0, (neg_div s a).symm⟩
  inv_mem' := by
    rintro _ ⟨a, s, ha, hs, hs0, rfl⟩
    by_cases ha0 : a = 0
    · exact ⟨0, 1, B.zero_mem, B.one_mem, one_ne_zero, by simp [ha0]⟩
    · exact ⟨s, a, hs, ha, ha0, inv_div a s⟩

variable [CharZero K] {n : ℕ} {y : Fin 0 → K}


section Differentials

variable {k : Type} [Field k] [Algebra k K]

private theorem chart_differential_expansion (A : JacobianChart y n) {w : K}
    (hw : w ∈ Algebra.adjoin k (Set.range A.x)) :
    ∃ c : Fin n → K, (∀ i, c i ∈ Algebra.adjoin k (Set.range A.x)) ∧
      KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (A.x (.inl i)) := by
  classical
  set B := Algebra.adjoin k (Set.range A.x)
  induction hw using Algebra.adjoin_induction with
  | mem w hw =>
    obtain ⟨m, rfl⟩ := hw
    rcases m with l | j
    · refine ⟨Pi.single l 1, fun i => ?_, ?_⟩
      · by_cases h : i = l
        · subst h; simp
        · simp [h]
      · simp [Pi.single_apply]
    · refine ⟨fun l => aeval (Sum.elim y A.x) (implicitDerivativePoly A j l), fun l => ?_,
        derivation_dependent_coord _ A j⟩
      refine aeval_mem_subring4 (B := B.toSubring) _ (fun m => ?_) _
      rcases m with i | m
      · exact i.elim0
      · exact Algebra.subset_adjoin ⟨m, rfl⟩
  | algebraMap r => exact ⟨0, fun _ => B.zero_mem, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, hc, hca⟩ := ha
    obtain ⟨d, hd, hdb⟩ := hb
    exact ⟨c + d, fun i => B.add_mem (hc i) (hd i), by
      simp [hca, hdb, add_smul, Finset.sum_add_distrib]⟩
  | mul a b ha' hb' ha hb =>
    obtain ⟨c, hc, hca⟩ := ha
    obtain ⟨d, hd, hdb⟩ := hb
    refine ⟨fun i => a * d i + b * c i, fun i => B.add_mem (B.mul_mem ha' (hd i))
      (B.mul_mem hb' (hc i)), ?_⟩
    rw [Derivation.leibniz, hca, hdb]
    simp [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

private theorem localized_chart_differential_expansion (A : JacobianChart y n)
    (q : PrimeSpectrum (Algebra.adjoin k (Set.range A.x))) {w : K}
    (hw : w ∈ localizationSet (Algebra.adjoin k (Set.range A.x)) q) :
    ∃ c : Fin n → K, (∀ i, c i ∈ localizationSet (Algebra.adjoin k (Set.range A.x)) q) ∧
      KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (A.x (.inl i)) := by
  obtain ⟨t, ht, hSlotAdd⟩ := hw
  have hScalarCondition : (t : K) ≠ 0 := fun h => ht (by
    have : t = 0 := Subtype.ext h
    rw [this]; exact q.asIdeal.zero_mem)
  obtain ⟨c, hc, hca⟩ := chart_differential_expansion A hSlotAdd
  obtain ⟨d, hd, hdt⟩ := chart_differential_expansion A t.2
  refine ⟨fun i => (t : K)⁻¹ * (c i - w * d i), fun i => mul_mem_localRing (inv_mem_localRing_of_notMem_prime ht)
    (by
      rw [sub_eq_add_neg]
      exact add_mem_localRing (mem_localRing_of_mem_subalgebra (hc i))
        (neg_mem_localRing (mul_mem_localRing ⟨t, ht, hSlotAdd⟩ (mem_localRing_of_mem_subalgebra (hd i))))), ?_⟩
  · have h := Derivation.leibniz (KaehlerDifferential.D k K) (t : K) w
    rw [hca, hdt] at h
    have key : KaehlerDifferential.D k K w = (t : K)⁻¹ • ((t : K) • KaehlerDifferential.D k K w) :=
      by rw [smul_smul, inv_mul_cancel₀ hScalarCondition, one_smul]
    rw [key, eq_sub_of_add_eq h.symm]
    simp only [sub_eq_add_neg, mul_add, add_smul, Finset.sum_add_distrib, smul_add,
      Finset.smul_sum, mul_smul, mul_neg, neg_smul, Finset.sum_neg_distrib, smul_neg]

end Differentials

theorem jacobian_chart_differential_expansion : ChartDifferentialExpansion := by
  classical
  intro k K _ _ _ _ _ n y A hStepError
  have hloc : ∀ q, ∀ w ∈ localizationSet (Algebra.adjoin k (Set.range A.x)) q, ∃ c : Fin n → K,
      (∀ i, c i ∈ localizationSet (Algebra.adjoin k (Set.range A.x)) q) ∧
        KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (A.x (.inl i)) :=
    fun q w hw => localized_chart_differential_expansion A q hw
  refine ⟨⟨?_, fun w => ?_, fun q => isRegularLocalRing_chart_atPrime k A hStepError q, fun q =>
    ⟨fun l => A.x (.inl l), fun l => mem_localRing_of_mem_subalgebra (Algebra.subset_adjoin ⟨_, rfl⟩),
      hloc q⟩⟩, hloc⟩
  · exact ⟨Finset.univ.image A.x, by simp⟩
  · refine mem_subfield_of_gen_eq_top A.top (fractionSubfield (Algebra.adjoin k (Set.range A.x))) ?_ w
    rintro (i | m)
    · exact i.elim0
    · exact ⟨A.x m, 1, Algebra.subset_adjoin ⟨m, rfl⟩, one_mem _, one_ne_zero, (div_one _).symm⟩

end ArithmeticCore.V.SchemeSetting2
