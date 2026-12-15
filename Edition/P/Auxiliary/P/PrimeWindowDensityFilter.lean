/- Reading edition
Studies the filter of prime windows of size about J¹⁰, proving card lower bounds,
non-triviality, avoidance of sparse bad sets and divisors, and selection of disjoint prime
subsets with prescribed logarithmic product growth.
-/

module

public import P.Auxiliary.T.TotalVariationAndBoxLawLemmas
import P.Auxiliary.U.UltrafilterLimitsOfRealSequences
import P.PrimeCoordinates.P.PrimesInDyadicIntervalCount
import P.Auxiliary.P.PrimeBlocksWithControlledLogProduct

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

namespace GrowthScale
variable (R : GrowthScale)

theorem eventually_primeWindow_card_ge : ∀ᶠ i in atTop, R.J i ^ 9 / 100 ≤ (R.joinShiftedUnit i).card := by
  filter_upwards [R.hIndexJ.eventually_ge_atTop (361 ^ 2)] with i hi
  have hJ1 : (1 : ℝ) ≤ R.J i ^ 10 := one_le_pow₀ (by linarith)
  set n := ⌊R.J i ^ 10⌋₊
  have hn1 : 1 ≤ n := Nat.one_le_floor_iff _ |>.2 hJ1
  have hlt : R.J i ^ 10 < n + 1 := Nat.lt_floor_add_one _
  have hle : (n : ℝ) ≤ R.J i ^ 10 := Nat.floor_le (by linarith)
  have hOneLeNReal : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hsub : PrimeCoordinates.InfiniteDepthScaling.dyadicPrimes n ⊆ R.joinShiftedUnit i := by
    intro P hP
    simp only [PrimeCoordinates.InfiniteDepthScaling.dyadicPrimes, Finset.mem_filter, Finset.mem_Ioc] at hP
    have h1 : (n : ℝ) + 1 ≤ P := by exact_mod_cast hP.1.1
    have h2 : (P : ℝ) ≤ 2 * n := by exact_mod_cast hP.1.2
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (by linarith), ?_⟩, hP.2⟩
    exact Nat.le_floor (by linarith)
  have hDepthEstimate := PrimeCoordinates.InfiniteDepthScaling.pow_nine_le_card_dyadicPrimes (n := n) hi (by linarith)
  have hc : ((PrimeCoordinates.InfiniteDepthScaling.dyadicPrimes n).card : ℝ) ≤ (R.joinShiftedUnit i).card := by
    exact_mod_cast Finset.card_le_card hsub
  have h0 : 0 ≤ R.J i ^ 9 := pow_nonneg (by linarith) _
  linarith

private theorem eventually_J_ge_one_and_card_ge :
    ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ R.J i ^ 9 / 100 ≤ (R.joinShiftedUnit i).card :=
  Filter.Eventually.and (R.hU (R.hIndexJ.eventually_ge_atTop 1)) (R.hU R.eventually_primeWindow_card_ge)

private theorem eventually_primeWindow_card_pos : ∀ᶠ i in (R.U : Filter ℕ), (0 : ℝ) < (R.joinShiftedUnit i).card :=
  R.eventually_J_ge_one_and_card_ge.mono fun i hi => lt_of_lt_of_le (by have := hi.1; positivity) hi.2

private theorem prime_of_mem_primeWindow {i P : ℕ} (h : P ∈ R.joinShiftedUnit i) : P.Prime :=
  (Finset.mem_filter.1 h).2

private theorem mem_primeFilter_iff {A : Set (ℕ × ℕ)} :
    A ∈ R.primeDensityFilter ↔ Tendsto (R.exists_rounded_average A) (R.U : Filter ℕ) (𝓝 0) := Iff.rfl

open Classical in
private noncomputable def badPrimes (A : Set (ℕ × ℕ)) (i : ℕ) : Finset ℕ :=
  (R.joinShiftedUnit i).filter fun P => (i, P) ∉ A

private theorem mem_badPrimes_iff {A : Set (ℕ × ℕ)} {i P : ℕ} :
    P ∈ R.badPrimes A i ↔ P ∈ R.joinShiftedUnit i ∧ (i, P) ∉ A := by
  classical
  simp [badPrimes]

private theorem badDensity_eq_card_div (A : Set (ℕ × ℕ)) (i : ℕ) :
    R.exists_rounded_average A i = ((R.badPrimes A i).card : ℝ) / (R.joinShiftedUnit i).card := by
  have e : ({P | P ∈ R.joinShiftedUnit i ∧ (i, P) ∉ A} : Set ℕ) = ↑(R.badPrimes A i) := by
    ext P
    simp [mem_badPrimes_iff]
  rw [exists_rounded_average, e, Set.ncard_coe_finset]

private theorem badDensity_nonneg (A : Set (ℕ × ℕ)) (i : ℕ) : 0 ≤ R.exists_rounded_average A i := by
  unfold exists_rounded_average
  positivity

private theorem mem_primeFilter_of_eventually_forall {A : Set (ℕ × ℕ)}
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ R.joinShiftedUnit i, (i, P) ∈ A) : A ∈ R.primeDensityFilter := by
  refine R.mem_primeFilter_iff.2 (tendsto_const_nhds.congr' (h.mono fun i hi => ?_))
  rw [badDensity_eq_card_div, Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun P hP =>
    (R.mem_badPrimes_iff.1 hP).2 (hi P (R.mem_badPrimes_iff.1 hP).1))]
  simp

instance : R.primeDensityFilter.NeBot := by
  refine ⟨fun hbot => ?_⟩
  have h0 : Tendsto (R.exists_rounded_average ∅) (R.U : Filter ℕ) (𝓝 0) := R.mem_primeFilter_iff.1 (by rw [hbot]; exact mem_bot)
  have h1 : Tendsto (R.exists_rounded_average ∅) (R.U : Filter ℕ) (𝓝 1) := by
    refine tendsto_const_nhds.congr' (R.eventually_primeWindow_card_pos.mono fun i hi => ?_)
    have hEmptyEqJoined : R.badPrimes ∅ i = R.joinShiftedUnit i := Finset.ext fun P => by simp [mem_badPrimes_iff]
    rw [badDensity_eq_card_div, hEmptyEqJoined, div_self hi.ne']
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

instance : R.indexedPrimeFilter.NeBot := by
  refine comap_neBot fun A hA => ?_
  have hprime : {p : ℕ × ℕ | p.2.Prime} ∈ R.primeDensityFilter :=
    R.mem_primeFilter_of_eventually_forall (Eventually.of_forall fun _ _ hP => R.prime_of_mem_primeWindow hP)
  obtain ⟨p, hPMemA, hp⟩ := nonempty_of_mem (inter_mem hA hprime)
  exact ⟨(p.1, ⟨p.2, hp⟩), hPMemA⟩

theorem tendsto_fst_primeFilter : Tendsto Prod.fst R.primeDensityFilter (R.U : Filter ℕ) :=
  fun _ hS => R.mem_primeFilter_of_eventually_forall (Eventually.mono hS fun _ hi _ _ => hi)

theorem tendsto_fst_primesFilter : Tendsto Prod.fst R.indexedPrimeFilter (R.U : Filter ℕ) :=
  R.tendsto_fst_primeFilter.comp tendsto_comap

theorem eventually_mem_primeWindow : ∀ᶠ p in R.primeDensityFilter, p.2 ∈ R.joinShiftedUnit p.1 :=
  R.mem_primeFilter_of_eventually_forall (Eventually.of_forall fun _ _ hP => hP)

theorem mem_coefficient_window_iff {i P : ℕ} (h : P ∈ R.joinShiftedUnit i) (hIndexJ : 1 ≤ R.J i) :
    P.Prime ∧ R.J i ^ 10 ≤ P ∧ (P : ℝ) ≤ 2 * R.J i ^ 10 ∧ P ≤ 2 * R.P₀ i := by
  obtain ⟨hI, hP⟩ := Finset.mem_filter.1 h
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hI
  have hhi : (P : ℝ) ≤ 2 * R.J i ^ 10 := (Nat.le_floor_iff (by positivity)).1 h2
  refine ⟨hP, Nat.ceil_le.1 h1, hhi, ?_⟩
  have := Nat.le_ceil (R.J i ^ 10)
  exact_mod_cast (hhi.trans (by simp [P₀]; linarith) : (P : ℝ) ≤ 2 * (R.P₀ i : ℝ))

theorem eventually_primesFilter_iff {q : ℕ × Nat.Primes → Prop} :
    (∀ᶠ p in R.indexedPrimeFilter, q p) ↔ ∀ᶠ p in R.primeDensityFilter, ∀ h : p.2.Prime, q (p.1, ⟨p.2, h⟩) := by
  refine eventually_comap.trans (eventually_congr (Eventually.of_forall fun b => ?_))
  refine ⟨fun H h => H _ rfl, ?_⟩
  rintro H ⟨i, P, hP⟩ rfl
  exact H hP

theorem eventually_not_mem_of_card_le_mul (badLocus : ℕ → Finset ℕ) (δ : ℕ → ℝ) (hδ : Tendsto δ (R.U : Filter ℕ) (𝓝 0))
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((badLocus i).card : ℝ) ≤ δ i * (R.joinShiftedUnit i).card) :
    ∀ᶠ p in R.primeDensityFilter, p.2 ∉ badLocus p.1 := by
  refine squeeze_zero' (Eventually.of_forall (R.badDensity_nonneg _)) ?_ hδ
  filter_upwards [h, R.eventually_primeWindow_card_pos] with i hi hpos
  rw [badDensity_eq_card_div, div_le_iff₀ hpos]
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun P hP => ?_)) hi
  exact not_not.1 (R.mem_badPrimes_iff.1 hP).2

private theorem eventually_not_mem_of_card_le_pow (badLocus : ℕ → Finset ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((badLocus i).card : ℝ) ≤ C * R.J i ^ 8) :
    ∀ᶠ p in R.primeDensityFilter, p.2 ∉ badLocus p.1 := by
  refine R.eventually_not_mem_of_card_le_mul badLocus (fun i => 100 * C / R.J i)
    (tendsto_const_nhds.div_atTop (R.hIndexJ.mono_left R.hU)) ?_
  filter_upwards [h, R.eventually_J_ge_one_and_card_ge] with i hi ⟨hIndexJ, hc⟩
  have hJNonneg : 0 < R.J i := by linarith
  calc ((badLocus i).card : ℝ) ≤ C * R.J i ^ 8 := hi
    _ = 100 * C / R.J i * (R.J i ^ 9 / 100) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

theorem exists_diagonal_goodPrimes (A : ℕ → Set (ℕ × ℕ)) (hA : ∀ m, A m ∈ R.primeDensityFilter) :
    ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.joinShiftedUnit i) ∧ {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.primeDensityFilter ∧
      ∀ m, ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ 𝒢 i, (i, P) ∈ A m := by
  classical
  let B : ℕ → Set (ℕ × ℕ) := fun n => {p | ∀ k ≤ n, p ∈ A k}
  have hB : ∀ n, B n ∈ R.primeDensityFilter := fun n =>
    (eventually_all_finite (Set.finite_le_nat n)).2 fun k _ => hA k
  obtain ⟨m, hm, hdiag⟩ := exists_nat_cutoff_of_le_atTop R.U R.hU (fun n i => R.exists_rounded_average (B n) i ≤ 1 / (n + 1))
    fun n => (R.mem_primeFilter_iff.1 (hB n)).eventually (ge_mem_nhds (by positivity))
  refine ⟨fun i => (R.joinShiftedUnit i).filter fun P => (i, P) ∈ B (m i), fun i => Finset.filter_subset _ _,
    R.mem_primeFilter_iff.2 ?_, fun k => ?_⟩
  · refine squeeze_zero' (Eventually.of_forall (R.badDensity_nonneg _)) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm)
    refine hdiag.mono fun i hi => le_of_eq_of_le ?_ (hi (m i) le_rfl)
    unfold exists_rounded_average
    congr 3
    ext P
    simp only [Set.mem_ofPred_eq, Finset.mem_filter, not_and]
    tauto
  · filter_upwards [hm.eventually_ge_atTop k] with i hi P hP
    exact (Finset.mem_filter.1 hP).2 k hi

theorem eventually_le_inv_sq_of_sum_log (f : ℕ → ℕ → ℝ) (h0 : ∀ i P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∑ P ∈ R.joinShiftedUnit i, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.primeDensityFilter, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  let badLocus : ℕ → Finset ℕ := fun i => (R.joinShiftedUnit i).filter fun P => 1 / R.J i ^ 2 < f i P
  have hEventually24 := R.eventually_not_mem_of_card_le_pow badLocus (C := 2) (by norm_num) ?_
  · filter_upwards [hEventually24, R.eventually_mem_primeWindow] with p h1 h2
    exact not_lt.1 fun hlt => h1 (Finset.mem_filter.2 ⟨h2, hlt⟩)
  filter_upwards [h, R.eventually_J_ge_one_and_card_ge] with i hi ⟨hIndexJ, _⟩
  have hJNonneg : 0 < R.J i := by linarith
  have hc := PrimeBlockPartition.card_large_weights_le (R.joinShiftedUnit i) (fun P hP => R.prime_of_mem_primeWindow hP) (f i)
    (fun P _ => h0 i P) (by positivity : (0 : ℝ) < 1 / R.J i ^ 2) hi
  have e : 2 * R.J i ^ 4 / (1 / R.J i ^ 2) = 2 * R.J i ^ 6 := by field_simp
  rw [e] at hc
  nlinarith [pow_le_pow_right₀ hIndexJ (by norm_num : 6 ≤ 8)]

theorem eventually_not_dvd_of_exp_bound (u : IntegerSequence) (hu : R.ExpBounded u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.primeDensityFilter, ¬ (p.2 : ℤ) ∣ u p.1 := by
  obtain ⟨C, hC⟩ := hu
  have hEventually24 := R.eventually_not_mem_of_card_le_pow (fun i => (u i).natAbs.primeFactors) (C := 2 * |C|)
    (by positivity) ?_
  · filter_upwards [hEventually24, R.eventually_mem_primeWindow, R.tendsto_fst_primeFilter.eventually h0] with p h1 h2 h3 hd
    exact h1 (Nat.mem_primeFactors.2 ⟨R.prime_of_mem_primeWindow h2, Int.natCast_dvd.1 hd,
      Int.natAbs_ne_zero.2 h3⟩)
  filter_upwards [hC, h0, R.eventually_J_ge_one_and_card_ge] with i hi hu0 ⟨hIndexJ, _⟩
  have hc := PrimeBlockPartition.card_primeFactors_le hu0 hi
  have hJLePowEight : R.J i ≤ R.J i ^ 8 := le_self_pow₀ hIndexJ (by norm_num)
  nlinarith [le_abs_self C, abs_nonneg C]

theorem eventually_primes_le_inv_sq (f : ℕ → Nat.Primes → ℝ) (h0 : ∀ᶠ i in (R.U : Filter ℕ), ∀ P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ s : Finset Nat.Primes,
      ∑ P ∈ s, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.indexedPrimeFilter, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  classical
  let g : ℕ → ℕ → ℝ := fun i P => if hP : P.Prime then max (f i ⟨P, hP⟩) 0 else 0
  have hg := R.eventually_le_inv_sq_of_sum_log g (fun i P => by unfold g; split_ifs <;> simp) ?_
  · refine R.eventually_primesFilter_iff.2 (hg.mono fun p hp hP => ?_)
    rw [show g p.1 p.2 = max (f p.1 ⟨p.2, hP⟩) 0 by simp [g, hP]] at hp
    exact (le_max_left _ _).trans hp
  filter_upwards [h0, h] with i hBoundI hi
  refine le_of_eq_of_le ?_ (hi ((R.joinShiftedUnit i).subtype Nat.Prime))
  rw [← Finset.sum_subtype_of_mem (fun P => g i P * Real.log P) (p := Nat.Prime)
    fun P hP => R.prime_of_mem_primeWindow hP]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp only [g, P.2, ↓reduceDIte]
  congr 1
  exact max_eq_left (hBoundI _)

theorem eventually_primes_not_dvd (u : IntegerSequence) (hu : R.ExpBounded u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.indexedPrimeFilter, ¬ ((p.2 : ℕ) : ℤ) ∣ u p.1 :=
  R.eventually_primesFilter_iff.2 ((R.eventually_not_dvd_of_exp_bound u hu h0).mono fun _ hp _ => hp)

private theorem eventually_card_ge_of_mem_primeFilter (S : ℕ → Finset ℕ) (hS : {p : ℕ × ℕ | p.2 ∈ S p.1} ∈ R.primeDensityFilter) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i ^ 9 / 200 ≤ (S i).card := by
  filter_upwards [R.mem_primeFilter_iff.1 hS |>.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    R.eventually_J_ge_one_and_card_ge, R.eventually_primeWindow_card_pos] with i hi ⟨_, hc⟩ hpos
  rw [badDensity_eq_card_div, div_le_iff₀ hpos] at hi
  have hsub : R.joinShiftedUnit i ⊆ S i ∪ R.badPrimes {p | p.2 ∈ S p.1} i := fun P hP => by
    by_cases hS : P ∈ S i
    · exact Finset.mem_union_left _ hS
    · exact Finset.mem_union_right _ (R.mem_badPrimes_iff.2 ⟨hP, hS⟩)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h' : ((R.joinShiftedUnit i).card : ℝ) ≤ (S i).card + (R.badPrimes {p | p.2 ∈ S p.1} i).card := by
    exact_mod_cast this
  linarith

private theorem tendsto_log_prime_bound_div_J :
    Tendsto (fun i => Real.log (2 * R.J i ^ 10) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have hIndexJ := R.hIndexJ.mono_left R.hU
  have h1 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hIndexJ
  have h2 := (tendsto_const_nhds (x := Real.log 2)).div_atTop hIndexJ
  have := h2.add (h1.const_mul 10)
  rw [mul_zero, add_zero] at this
  refine this.congr' ((hIndexJ.eventually_gt_atTop 0).mono fun i hi => ?_)
  simp only [Function.comp, id]
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  field_simp
  push_cast
  ring

private theorem eventually_mul_linear_le_pow (m : ℕ) (w : ℝ) :
    ∀ᶠ i in (R.U : Filter ℕ), m * (2 * (w * R.J i) + 1) ≤ R.J i ^ 9 / 200 := by
  filter_upwards [(R.hIndexJ.mono_left R.hU).eventually_ge_atTop (max 1 (200 * m * (2 * |w| + 1)))]
    with i hi
  have hJ1 : 1 ≤ R.J i := (le_max_left _ _).trans hi
  have e2 : 200 * (m * (2 * |w| + 1)) ≤ R.J i ^ 8 := by
    linarith [le_max_right 1 (200 * m * (2 * |w| + 1)), le_self_pow₀ hJ1 (by norm_num : 8 ≠ 0)]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hJNonneg : 0 ≤ R.J i := by linarith
  linarith [mul_le_mul_of_nonneg_left e2 hJNonneg, mul_le_mul_of_nonneg_left hJ1 hm,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self w) hJNonneg) hm]

theorem exists_disjoint_prime_products (𝒢 : ℕ → Finset ℕ) (h𝒢 : ∀ i, 𝒢 i ⊆ R.joinShiftedUnit i)
    (hm : {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.primeDensityFilter) (N : ℕ → ℕ) (hN : R.ExpBounded (constantLift N))
    (h0 : ∀ i, 0 < N i) (m : ℕ) {w : ℝ} (hw : 0 < w) :
    ∃ Ps : Fin m → ℕ → Finset ℕ, (∀ b i, Ps b i ⊆ 𝒢 i) ∧
      (∀ i, Pairwise fun b b' => Disjoint (Ps b i) (Ps b' i)) ∧
      (∀ b i, ∀ P ∈ Ps b i, ¬ P ∣ N i) ∧
      ∀ b, Tendsto (fun i => Real.log (∏ P ∈ Ps b i, P : ℕ) / R.J i) (R.U : Filter ℕ) (𝓝 w) := by
  classical
  let S : ℕ → Finset ℕ := fun i => (𝒢 i).filter fun P => ¬ P ∣ N i
  let L : ℕ → ℝ := fun i => Real.log (2 * R.J i ^ 10)
  have hS : {p : ℕ × ℕ | p.2 ∈ S p.1} ∈ R.primeDensityFilter := by
    have hEventuallyNonzero : ∀ᶠ i in (R.U : Filter ℕ), constantLift N i ≠ 0 :=
      Eventually.of_forall fun i => Int.natCast_ne_zero.2 (h0 i).ne'
    filter_upwards [hm, R.eventually_not_dvd_of_exp_bound (constantLift N) hN hEventuallyNonzero] with p h1 h2
    exact Finset.mem_filter.2 ⟨h1, fun hd => h2 (Int.natCast_dvd_natCast.2 hd)⟩
  have key : ∀ i, ∃ B : Fin m → Finset ℕ, (∀ b, B b ⊆ S i) ∧
      (Pairwise fun b b' => Disjoint (B b) (B b')) ∧
      (1 ≤ R.J i ∧ m * (2 * (w * R.J i) + 1) ≤ (S i).card →
        ∀ b, w * R.J i - L i ≤ Real.log (∏ P ∈ B b, P : ℕ)
          ∧ Real.log (∏ P ∈ B b, P : ℕ) ≤ w * R.J i) := by
    intro i
    by_cases hc : 1 ≤ R.J i ∧ m * (2 * (w * R.J i) + 1) ≤ (S i).card
    · have hSSubsetJoined : ∀ P ∈ S i, P ∈ R.joinShiftedUnit i := fun P hP => h𝒢 i (Finset.mem_filter.1 hP).1
      have hL : 0 ≤ L i := Real.log_nonneg (by nlinarith [one_le_pow₀ (n := 10) hc.1])
      obtain ⟨B, hB1, hTwoLe, hBlocksDisjoint⟩ := PrimeBlockPartition.exists_disjoint_prime_blocks (S i)
        (fun P hP => R.prime_of_mem_primeWindow (hSSubsetJoined P hP)) (by nlinarith [hc.1]) hL
        (fun P hP => Real.log_le_log (by exact_mod_cast (R.prime_of_mem_primeWindow (hSSubsetJoined P hP)).pos)
          (R.mem_coefficient_window_iff (hSSubsetJoined P hP) hc.1).2.2.1) m hc.2
      exact ⟨B, hB1, hTwoLe, fun _ => hBlocksDisjoint⟩
    · exact ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ _ => Finset.disjoint_empty_left _,
        fun h => (hc h).elim⟩
  choose B hB1 hTwoLe hBlocksDisjoint using key
  refine ⟨fun b i => B i b, fun b i => (hB1 i b).trans (Finset.filter_subset _ _), hTwoLe,
    fun b i P hP => (Finset.mem_filter.1 (hB1 i b hP)).2, fun b => ?_⟩
  have hEventuallyCardBound : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ m * (2 * (w * R.J i) + 1) ≤ (S i).card := by
    filter_upwards [R.eventually_J_ge_one_and_card_ge, R.eventually_card_ge_of_mem_primeFilter S hS, R.eventually_mul_linear_le_pow m w] with i h1 h2 h3
    exact ⟨h1.1, h3.trans h2⟩
  have hlo : Tendsto (fun i => w - L i / R.J i) (R.U : Filter ℕ) (𝓝 w) := by
    simpa using (tendsto_const_nhds (x := w)).sub R.tendsto_log_prime_bound_div_J
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [hEventuallyCardBound] with i hi
    have hJNonneg : 0 < R.J i := by linarith [hi.1]
    rw [le_div_iff₀ hJNonneg, sub_mul, div_mul_cancel₀ _ hJNonneg.ne']
    linarith [(hBlocksDisjoint i hi b).1]
  · filter_upwards [hEventuallyCardBound] with i hi
    exact (div_le_iff₀ (by linarith [hi.1])).2 (hBlocksDisjoint i hi b).2

end GrowthScale

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
