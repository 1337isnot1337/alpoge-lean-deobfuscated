/- Reading edition
Establishes eventual statements along the prime-indexed filter, showing logarithms of
prime powers are negligible against the growth scale and that entropy of rarely nonzero
residue differences tends to zero.
-/

module
public import P.Auxiliary.J.JointBoxLawShiftAndResidues

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.TaggedLimits
variable {R : GrowthScale}

theorem eventually_exists_prime {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.indexedPrimeFilter, q p) :
    ∀ᶠ i in (R.U : Filter ℕ), ∃ P, q (i, P) := by
  by_contra hNonzero
  obtain ⟨p, hp, hq⟩ :=
    ((R.tendsto_fst_primesFilter.eventually (Ultrafilter.eventually_not.2 hNonzero)).and h).exists
  exact hp ⟨p.2, hq⟩

theorem rep_independent_of_decidableEq {σ : Type} [Fintype σ] (d d' : DecidableEq σ) {Z : σ → IntegerProcess} {E}
    (h : @GrowthScale.PrimePowerApproximation R σ _ d Z E) : @GrowthScale.PrimePowerApproximation R σ _ d' Z E := by
  obtain rfl := Subsingleton.elim d d'
  exact h

theorem tendsto_log_prime_pow_div_J :
    Tendsto (fun p : ℕ × Nat.Primes => Real.log ((p.2 : ℕ) ^ R.n : ℕ) / R.J p.1) R.indexedPrimeFilter (𝓝 0) := by
  have hLimitAux := GrowthScale.tendsto_scale_atTop (R := R)
  have hLogRatioTendsto : Tendsto (fun i => R.n * (Real.log (2 * R.J i ^ 10) / R.J i))
      (R.U : Filter ℕ) (𝓝 0) := by
    have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hLimitAux
    have h2 : Tendsto (fun i => Real.log 2 / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
      tendsto_const_nhds.div_atTop hLimitAux
    refine Tendsto.congr' ?_ (by simpa using (h2.add (hl.const_mul 10)).const_mul (R.n : ℝ))
    filter_upwards [hLimitAux.eventually_gt_atTop 0] with i hi
    rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
    push_cast
    ring
  have hmem : ∀ᶠ p in R.indexedPrimeFilter, (p.2 : ℕ) ∈ R.joinShiftedUnit p.1 :=
    R.eventually_primesFilter_iff.2 (R.eventually_mem_primeWindow.mono fun _ hp _ => hp)
  refine squeeze_zero' ?_ ?_ (hLogRatioTendsto.comp R.tendsto_fst_primesFilter)
  · filter_upwards [R.tendsto_fst_primesFilter.eventually (hLimitAux.eventually_gt_atTop 0)] with p hp
    exact div_nonneg (Real.log_natCast_nonneg _) hp.le
  · filter_upwards [hmem, R.tendsto_fst_primesFilter.eventually (hLimitAux.eventually_ge_atTop 1)] with p hp h1
    have hP := (R.mem_coefficient_window_iff hp h1).2.2.1
    have hpos : (0 : ℝ) < (p.2 : ℕ) := by exact_mod_cast p.2.2.pos
    simp only [Function.comp_apply]
    rw [Nat.cast_pow, Real.log_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.log_le_log hpos hP) (by linarith)) (Nat.cast_nonneg _)

theorem tendsto_entropy_of_rare_nonzero {D : ∀ p : ℕ × Nat.Primes, SampleDomain → ZMod ((p.2 : ℕ) ^ R.n)} (l : ∀ᶠ p in R.indexedPrimeFilter, Loc (D p))
    (h : (fun p => prob fun ω => D p ω ≠ 0) =O[R.indexedPrimeFilter] fun p => 1 / R.J p.1) :
    Tendsto (fun p => PrimeCoordinates.H (D p)) R.indexedPrimeFilter (𝓝 0) := by
  have hInvJTendstoZero : Tendsto (fun p : ℕ × Nat.Primes => 1 / R.J p.1) R.indexedPrimeFilter (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp ((GrowthScale.tendsto_scale_atTop (R := R)).comp R.tendsto_fst_primesFilter)
  have hε : Tendsto (fun p => prob fun ω => D p ω ≠ 0) R.indexedPrimeFilter (𝓝 0) := h.trans_tendsto hInvJTendstoZero
  have hNonzeroLogTendsto : Tendsto (fun p => (prob fun ω => D p ω ≠ 0) * Real.log (((p.2 : ℕ) ^ R.n : ℕ) : ℝ))
      R.indexedPrimeFilter (𝓝 0) := by
    refine (h.mul (isBigO_refl
      (fun p : ℕ × Nat.Primes => Real.log (((p.2 : ℕ) ^ R.n : ℕ) : ℝ)) _)).trans_tendsto ?_
    exact (tendsto_log_prime_pow_div_J (R := R)).congr fun p => by ring
  have hsum := ((Real.binEntropy_continuous.tendsto 0).comp hε).add hNonzeroLogTendsto
  rw [Real.binEntropy_zero, zero_add] at hsum
  refine squeeze_zero' (Eventually.of_forall fun p => PrimeCoordinates.entropy_nonneg _) ?_ hsum
  filter_upwards [l] with p hp
  have hF := PrimeCoordinates.entropy_le_fano_const hp 0
  rw [ZMod.card] at hF
  exact hF

theorem tendsto_entropy_sub_unit_reps {Z : Unit → IntegerProcess} {E E'} (h : R.PrimePowerApproximation Z E) (h' : R.PrimePowerApproximation Z E') :
    Tendsto (fun p => PrimeCoordinates.H fun ω => E p () ω - E' p () ω) R.indexedPrimeFilter (𝓝 0) := by
  refine tendsto_entropy_of_rare_nonzero ?_ ?_
  · filter_upwards [h.1, h'.1] with p hp hp'
    exact (hp.1.pair2 hp'.1).comp fun x => x.1 () - x.2 ()
  refine (isBigO_of_le _ fun p => ?_).trans (h.2.add h'.2)
  have hle : (prob fun ω => E p () ω - E' p () ω ≠ 0) ≤
      (prob fun ω => ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod _)) +
        prob fun ω => ∃ α, E' p α ω ≠ (Z α p.1 ω : ZMod _) := by
    refine (measureReal_mono fun ω (hω : E p () ω - E' p () ω ≠ 0) => ?_).trans
      (measureReal_union_le _ _)
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hn
    exact hω (by rw [hn.1 (), hn.2 (), sub_self])
  have h0 : ∀ A : SampleDomain → Prop, 0 ≤ prob A := fun _ => measureReal_nonneg
  rw [Real.norm_of_nonneg (h0 _), Real.norm_of_nonneg (add_nonneg (h0 _) (h0 _))]
  exact hle

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.TaggedLimits
