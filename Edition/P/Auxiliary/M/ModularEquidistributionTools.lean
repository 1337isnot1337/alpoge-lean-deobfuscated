/- Reading edition
Collects tools for equidistribution modulo prime powers, including total variation bounds
for reductions, couplings with nondegenerate uniform residues, surjective row operations,
eventual primality along the prime filter and transfer of residue approximations.
-/

module

public import P.Auxiliary.B.BoxLawTotalVariationLemmas
public import P.Auxiliary.P.PrimeWindowDensityFilter

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.ModularEquidistribution
open GrowthScale

section Index
variable {σ : Type} [Fintype σ]

theorem prob_mono {A B : SampleDomain → Prop} (h : ∀ ω, A ω → B ω) : prob A ≤ prob B := by
  exact measureReal_mono fun ω hω => h ω hω

theorem prob_nonneg (A : SampleDomain → Prop) : 0 ≤ prob A := by
  exact measureReal_nonneg

theorem tv_mod_le {Z : σ → SampleDomain → ℤ} (l : ∀ α, Loc (Z α)) (Q : σ → ℤ) (hQ : ∀ α, 1 ≤ Q α) (p : Measure (σ → ℤ))
    [IsProbabilityMeasure p] :
    totalVariationDistance (pairConsistencyIndicator.map fun ω α => Z α ω % Q α) (Measure.pi fun α => uniformMod (Q α)) ≤
      totalVariationDistance (pairConsistencyIndicator.map fun ω α => Z α ω) p + totalVariationDistance (p.map fun x α => x α % Q α) (Measure.pi fun α => uniformMod (Q α)) := by
  have := fun α => isProbabilityMeasure_uniformMod (hQ α)
  have hm' : Measurable fun ω α => Z α ω % Q α :=
    measurable_of_local ((PrimeCoordinates.Loc.stack l).comp fun x α => x α % Q α)
  have : IsProbabilityMeasure (pairConsistencyIndicator.map fun ω α => Z α ω % Q α) :=
    ⟨by rw [Measure.map_apply hm' MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hf : Measurable fun (x : σ → ℤ) α => x α % Q α := Measurable.of_discrete
  have : IsProbabilityMeasure (p.map fun x α => x α % Q α) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  exact (total_variation_triangle _ (p.map fun x α => x α % Q α) _).trans
    (add_le_add (tv_map_le (PrimeCoordinates.Loc.stack l) (fun x α => x α % Q α) p) le_rfl)

variable [DecidableEq σ] {q : ℕ} [NeZero q]

theorem map_val_eq_uniform {E : SampleDomain → σ → ZMod q} (h : Uniform2 E) :
    pairConsistencyIndicator.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun _ => uniformMod q := by
  classical
  have hq : (1 : ℤ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have := isProbabilityMeasure_uniformMod hq
  have hF : Measurable fun ω α => ((E ω α).val : ℤ) :=
    measurable_of_local (h.1.comp fun e α => ((e α).val : ℤ))
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    map_measureReal_apply hF (measurableSet_singleton c), Measure.pi_singleton, ENNReal.toReal_prod]
  simp only [← measureReal_def, uniformOn_real_singleton (Set.finite_Ico _ _)]
  by_cases hc : ∀ α, c α ∈ Set.Ico (0 : ℤ) q
  · rw [Finset.prod_congr rfl fun α _ => if_pos (hc α)]
    have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α : ZMod q)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
      constructor
      · rintro rfl
        funext α
        simp
      · intro hE
        funext α
        simp only [hE, ZMod.val_intCast]
        exact Int.emod_eq_of_lt (hc α).1 (hc α).2
    rw [e]
    have h2 := h.2 fun α => (c α : ZMod q)
    unfold prob at h2
    rw [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fun, ZMod.card, ← Finset.coe_Ico,
      Set.ncard_coe_finset, Int.card_Ico, sub_zero, Int.toNat_natCast]
    push_cast
    rw [one_div_pow]
  · push_neg at hc
    obtain ⟨α, hα⟩ := hc
    rw [Finset.prod_eq_zero (Finset.mem_univ α) (if_neg hα)]
    convert measureReal_empty (μ := pairConsistencyIndicator)
    refine Set.eq_empty_of_forall_notMem fun ω hω => hα ?_
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hω
    rw [← hω]
    show (0 : ℤ) ≤ ((E ω α).val : ℤ) ∧ ((E ω α).val : ℤ) < q
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt (E ω α)⟩

theorem tv_mod_le_prob_ne {Z : σ → SampleDomain → ℤ} (l : ∀ α, Loc (Z α)) {E : σ → SampleDomain → ZMod q} (h : Uniform2 fun ω α => E α ω) :
    totalVariationDistance (pairConsistencyIndicator.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => uniformMod q) ≤
      prob fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) := by
  rw [← map_val_eq_uniform h]
  refine (total_variation_le_disagreement ((PrimeCoordinates.Loc.stack l).comp fun x α => x α % (q : ℤ))
    (h.1.comp fun e α => ((e α).val : ℤ))).trans (measureReal_mono ?_ (measure_ne_top _ _))
  intro ω hω
  rw [Set.mem_setOf_eq] at hω ⊢
  by_contra hc
  push_neg at hc
  exact hω (funext fun α => by
    show Z α ω % (q : ℤ) = ((E α ω).val : ℤ)
    rw [hc α, ZMod.val_intCast])

theorem exists_uniform_coupling {Z : σ → SampleDomain → ℤ} (l : ∀ α, Loc (Z α)) : ∃ E : σ → SampleDomain → ZMod q,
    (Uniform2 fun ω α => E α ω) ∧ (prob fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤
      totalVariationDistance (pairConsistencyIndicator.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => uniformMod q) := by
  obtain ⟨U, hU⟩ : ∃ U : SampleDomain → σ → ZMod q, Uniform2 U := by
    classical
    by_cases h1 : Fintype.card (σ → ZMod q) ≤ 1
    · have : Subsingleton (σ → ZMod q) := Fintype.card_le_one_iff_subsingleton.1 h1
      refine ⟨fun _ => 0, ⟨⟨∅, fun _ _ _ => rfl⟩, fun c => ?_⟩⟩
      have hc : Fintype.card (σ → ZMod q) = 1 := le_antisymm h1 Fintype.card_pos
      rw [hc, PrimeCoordinates.Locality.prob_eq_one fun _ => Subsingleton.elim _ _]
      simp
    · push_neg at h1
      let n : CoordSlot := (Fintype.card (σ → ZMod q) - 2, 0)
      have hcard : Fintype.card (PrimeCoordinates.Locality.localConfig {n}) =
          Fintype.card (σ → ZMod q) := by
        rw [Fintype.card_pi]
        simp only [Fintype.card_fin]
        rw [Finset.prod_coe_sort ({n} : Finset CoordSlot) (fun a => SizedIndex.size a),
          Finset.prod_singleton]
        show Fintype.card (σ → ZMod q) - 2 + 2 = _
        omega
      let e := Fintype.equivOfCardEq hcard
      refine ⟨fun ω => e (PrimeCoordinates.restrictTo {n} ω),
        ⟨(PrimeCoordinates.Locality.loc_restrict {n}).comp e, fun c => ?_⟩⟩
      have h2 := PrimeCoordinates.Locality.map_restrict_singleton {n} (e.symm c)
      rw [map_measureReal_apply (PrimeCoordinates.Locality.measurable_restrict _)
          (measurableSet_singleton _), hcard] at h2
      exact Eq.trans (congrArg pairConsistencyIndicator.real (Set.ext fun ω => e.eq_symm_apply.symm)) h2
  have hLocIntValues : Loc fun ω α => ((U ω α).val : ℤ) := hU.1.comp fun e α => ((e α).val : ℤ)
  have hModLoc : Loc fun ω α => Z α ω % (q : ℤ) := (PrimeCoordinates.Loc.stack l).comp fun x α => x α % (q : ℤ)
  obtain ⟨g, hg⟩ := exists_renaming_coupling hLocIntValues hModLoc
  rw [map_val_eq_uniform hU, total_variation_symm] at hg
  refine ⟨fun α => rename2 g fun ω => U ω α, ⟨hU.1.rename2 g, fun c => ?_⟩,
    le_trans (prob_mono fun ω hω => ?_) hg⟩
  · exact (PrimeCoordinates.prob_rename g (hU.1.comp fun e => e = c)).trans (hU.2 c)
  · obtain ⟨α, hα⟩ := hω
    intro heq
    apply hα
    have h1 : ((U (g.1.symm ω) α).val : ℤ) = Z α ω % q := congrFun heq α
    show U (g.1.symm ω) α = (Z α ω : ZMod q)
    rw [← ZMod.intCast_mod (Z α ω) q, ← h1]
    simp

end Index

section Hom
variable {σ τ K : Type} [CommRing K]

def rowOp [DecidableEq σ] (α γ : σ) (b c : K) : (σ → K) →+ (σ → K) :=
  AddMonoidHom.mk' (fun x => Function.update x α (b * x α + c * x γ)) fun x y => by
    funext δ
    by_cases hδ : δ = α <;> simp [hδ]
    ring

theorem rowOp_surjective [DecidableEq σ] {α γ : σ} (hNonzero : α ≠ γ) {b : K} (hb : IsUnit b) (c : K) :
    Function.Surjective (rowOp α γ b c) := by
  obtain ⟨u, rfl⟩ := hb
  intro y
  refine ⟨Function.update y α (↑u⁻¹ * (y α - c * y γ)), funext fun δ => ?_⟩
  by_cases hδ : δ = α
  · subst hδ
    simp [rowOp, hNonzero.symm]
  · simp [rowOp, Function.update_apply, hδ]

end Hom

variable {R : GrowthScale} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem eventually_prime : ∀ᶠ p in R.primeDensityFilter, p.2.Prime := by
  exact R.eventually_mem_primeWindow.mono fun p hp => (Finset.mem_filter.1 hp).2

theorem isBigO_primes_iff {f g : ℕ × ℕ → ℝ} :
    f =O[R.primeDensityFilter] g ↔ (fun p : ℕ × Nat.Primes => f (p.1, p.2)) =O[R.indexedPrimeFilter] fun p => g (p.1, p.2) := by
  have hr : Set.range (fun p : ℕ × Nat.Primes => (p.1, (p.2 : ℕ))) ∈ R.primeDensityFilter :=
    mem_of_superset eventually_prime fun p hp => ⟨(p.1, ⟨p.2, hp⟩), rfl⟩
  have hm : Filter.map (fun p : ℕ × Nat.Primes => (p.1, (p.2 : ℕ))) R.indexedPrimeFilter = R.primeDensityFilter :=
    map_comap_of_mem hr
  have := isBigO_map (k := fun p : ℕ × Nat.Primes => (p.1, (p.2 : ℕ))) (l := R.indexedPrimeFilter)
    (f := f) (g := g)
  rw [hm] at this
  exact this

theorem equidist_iff {Z : σ → IntegerProcess} : R.UniformPrimePowerResidues Z ↔
    (fun p : ℕ × Nat.Primes => totalVariationDistance (pairConsistencyIndicator.map fun ω α => Z α p.1 ω % (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))
      (Measure.pi fun _ => uniformMod (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))) =O[R.indexedPrimeFilter] fun p => 1 / R.J p.1 := by
  rw [GrowthScale.UniformPrimePowerResidues, isBigO_primes_iff]
  simp only [uniformMod, Nat.cast_pow]

theorem eventually_J_mul_pow_le_exp : ∀ᶠ p in R.indexedPrimeFilter, R.J p.1 * (((p.2 : ℕ) ^ R.n : ℕ) : ℝ) ≤ Real.exp (R.logSquaredScale p.1) := by
  have hL : ∀ᶠ i in (R.U : Filter ℕ), (11 * R.n + 1 : ℝ) ≤ Real.log (R.J i) ∧ 1 ≤ R.J i :=
    ((Real.tendsto_log_atTop.comp tendsto_scale_atTop).eventually_ge_atTop _).and
      (tendsto_scale_atTop.eventually_ge_atTop 1)
  rw [R.eventually_primesFilter_iff]
  filter_upwards [R.eventually_mem_primeWindow, R.tendsto_fst_primeFilter.eventually hL] with p hw hBounds12 hP
  show R.J p.1 * ((p.2 ^ R.n : ℕ) : ℝ) ≤ Real.exp (Real.log (R.J p.1) ^ 2)
  obtain ⟨witness, hIndexJ⟩ := hBounds12
  have hle := (R.mem_coefficient_window_iff hw hIndexJ).2.2.1
  have hJPos : 0 < R.J p.1 := by linarith
  have hn : (0 : ℝ) ≤ R.n := Nat.cast_nonneg _
  have h2 : Real.log 2 ≤ Real.log (R.J p.1) := by
    have := Real.log_two_lt_d9
    nlinarith
  have hpos : 0 < R.J p.1 * (2 * R.J p.1 ^ 10) ^ R.n := by positivity
  have hLogProductLeSq : Real.log (R.J p.1 * (2 * R.J p.1 ^ 10) ^ R.n) ≤ Real.log (R.J p.1) ^ 2 := by
    rw [Real.log_mul hJPos.ne' (by positivity), Real.log_pow,
      Real.log_mul two_ne_zero (by positivity), Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 hn]
  calc R.J p.1 * ((p.2 ^ R.n : ℕ) : ℝ) ≤ R.J p.1 * (2 * R.J p.1 ^ 10) ^ R.n := by
        push_cast
        gcongr
    _ ≤ _ := (Real.log_le_iff_le_exp hpos).1 hLogProductLeSq

theorem eventually_J_mul_le_exp {z : ℕ → ℝ} (hz : R.AdmissibleLogWidth z) {Q : ℕ → ℕ} (h1 : ∀ i, 1 ≤ Q i) (hQ : R.ExpBounded (constantLift Q))
    (h : R.budget (fun i => Real.log (Q i)) < R.budget z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Q i ≤ Real.exp (z i) := by
  have hLogDivTendsto : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_scale_atTop
  have hsum := hLogDivTendsto.add hQ.tendsto_log_div.1
  rw [zero_add] at hsum
  filter_upwards [hsum.eventually_lt hz.tendsto_pairing h, eventually_J_pos] with i hi hIndexJ
  have hQiPos : (0 : ℝ) < Q i := by exact_mod_cast h1 i
  rw [← add_div, div_lt_div_iff_of_pos_right hIndexJ, ← Real.log_mul hIndexJ.ne' hQiPos.ne'] at hi
  exact ((Real.log_lt_iff_lt_exp (mul_pos hIndexJ hQiPos)).1 hi).le

theorem eventually_isUnit_mod {u : IntegerSequence} (hu : R.ExpBounded u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.indexedPrimeFilter, IsUnit (u p.1 : ZMod ((p.2 : ℕ) ^ R.n)) := by
  rw [R.eventually_primesFilter_iff]
  filter_upwards [R.eventually_not_dvd_of_exp_bound u hu h0] with p hp hP
  show IsUnit ((u p.1 : ℤ) : ZMod (p.2 ^ R.n))
  have hpr : Prime ((p.2 : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp hP
  obtain ⟨a, b, hab⟩ := ((Prime.coprime_iff_not_dvd hpr).2 hp).symm.pow_right (n := R.n)
  have e := congrArg (Int.cast : ℤ → ZMod (p.2 ^ R.n)) hab
  have hz : ((p.2 : ZMod (p.2 ^ R.n))) ^ R.n = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  push_cast at e
  rw [hz, mul_zero, add_zero] at e
  exact isUnit_iff_exists_inv.2 ⟨_, (mul_comm _ _).trans e⟩

theorem tags_map_surjective [DecidableEq σ] [DecidableEq τ] {Z : σ → IntegerProcess} {E} (h : R.PrimePowerApproximation Z E) {Z' : τ → IntegerProcess}
    (Φ : ∀ p : ℕ × Nat.Primes, (σ → ZMod ((p.2 : ℕ) ^ R.n)) →+ (τ → ZMod ((p.2 : ℕ) ^ R.n)))
    (hΦ : ∀ᶠ p in R.indexedPrimeFilter, Function.Surjective (Φ p))
    (hDataZ : ∀ p ω, Φ p (fun α => (Z α p.1 ω : ZMod _)) = fun β => (Z' β p.1 ω : ZMod _)) :
    R.PrimePowerApproximation Z' fun p β ω => Φ p (fun α => E p α ω) β := by
  refine ⟨h.1.mp (hΦ.mono fun p hs hU => ?_), ?_⟩
  · classical
    refine ⟨hU.1.comp (Φ p), fun c => ?_⟩
    have hcomp := PrimeCoordinates.Locality.prob_pred_eq_sum hU.1 (fun x => Φ p x = c) (s := Finset.univ)
      fun _ => Finset.mem_univ _
    have hFiberCard : ∀ b, (Finset.univ.filter fun x => Φ p x = b).card =
        (Finset.univ.filter fun x => Φ p x = c).card :=
      fun b => AddMonoidHom.card_fiber_eq_of_mem_range (Φ p) (hs b) (hs c)
    have hFunctionCard : Fintype.card (σ → ZMod ((p.2 : ℕ) ^ R.n)) =
        Fintype.card (τ → ZMod ((p.2 : ℕ) ^ R.n)) *
          (Finset.univ.filter fun x => Φ p x = c).card := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := Φ p) (t := Finset.univ)
        fun _ _ => Finset.mem_univ _]
      simp only [hFiberCard, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hpos : 0 < (Finset.univ.filter fun x => Φ p x = c).card := by
      obtain ⟨x, hx⟩ := hs c
      exact Finset.card_pos.2 ⟨x, by simp [hx]⟩
    refine hcomp.trans ?_
    rw [Finset.sum_congr rfl fun x _ => hU.2 x, Finset.sum_const, nsmul_eq_mul, hFunctionCard]
    push_cast
    field_simp
    congr
  · refine (IsBigO.of_bound' (Eventually.of_forall fun p => ?_)).trans h.2
    rw [Real.norm_of_nonneg (prob_nonneg _), Real.norm_of_nonneg (prob_nonneg _)]
    refine prob_mono fun ω hω => ?_
    obtain ⟨β, hβ⟩ := hω
    by_contra hc
    push_neg at hc
    apply hβ
    rw [← congrFun (hDataZ p ω) β]
    exact congrFun (congrArg (Φ p) (funext hc)) β

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.ModularEquidistribution
