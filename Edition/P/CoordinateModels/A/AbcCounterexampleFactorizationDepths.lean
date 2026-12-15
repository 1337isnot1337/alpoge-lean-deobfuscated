/- Reading edition
From a failure of the abc conjecture, extracts high-quality triples with scale data,
proves coprimality and logarithmic depth bounds, and builds power factorizations with
controlled weighted depth sums.
-/

module
public import P.CoordinateModels.A.AbcExceptionalTripleConstraints
public import P.Auxiliary.A.AdmissiblePathPairAsymptotics
import P.Auxiliary.L.LogOfSumComparison
import P.Auxiliary.U.UltrafilterRatioLimits
import P.CoordinateModels.E.ExponentBlockFactorizationOfIntegers

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.CoordinateModels
open EffectiveMixedShimuraModelForm EffectiveMixedShimuraModelForm.GrowthScale EffectiveMixedShimuraModelForm.RatioLimits PrimeFactorGroups UniqueFactorizationMonoid

private theorem exists_large_ordered_abc_triple {ε : ℝ} (hε : 0 < ε) (h : ∀ K : ℝ, ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧
    a + b = c ∧ Nat.Coprime a b ∧ K * (radical (a * b * c) : ℕ) ^ (1 + ε) < (c : ℝ)) {k : ℕ}
    (hk : 2 ≤ k) :
    ∃ a b c : ℕ, (0 < a ∧ a < b) ∧ a + b = c ∧ Nat.Coprime a b ∧ k < c ∧
      (1 + ε) * Real.log (radical (a * b * c) : ℕ) ≤ Real.log c := by
  obtain ⟨a, b, c, ha, hb, habc, hcop, hlt⟩ := h k
  have h1 : (1 : ℝ) ≤ (radical (a * b * c) : ℕ) := by exact_mod_cast Nat.radical_pos _
  have hRadPowGeOne : (1 : ℝ) ≤ ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) :=
    Real.one_le_rpow h1 (by linarith)
  have hKNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hKLtC : k < c := by exact_mod_cast (show (k : ℝ) < c by nlinarith)
  have hle : ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) ≤
      k * ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) :=
    le_mul_of_one_le_left (by linarith) (by exact_mod_cast (by omega : 1 ≤ k))
  have hLogBound28 : (1 + ε) * Real.log (radical (a * b * c) : ℕ) ≤ Real.log c := by
    rw [← Real.log_rpow (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact ⟨a, b, c, ⟨ha, hab⟩, habc, hcop, hKLtC, hLogBound28⟩
  · rw [Nat.coprime_self] at hcop
    omega
  · exact ⟨b, a, c, ⟨hb, hab⟩, by omega, hcop.symm, hKLtC, by rwa [mul_comm b a]⟩

theorem exists_error_subspace_of_not_abc (h : ¬ AbcWithArbitraryConstant) : ∃ (R : GrowthScale) (δ : ℝ) (a b c : ℕ → ℕ), 0 < δ ∧ errorSubspace R δ a b c := by
  rw [AbcWithArbitraryConstant] at h
  push Not at h
  obtain ⟨ε, hε, hK⟩ := h
  choose a b c hab hAddRelation hcop hk hLogBound28 using fun i : ℕ => exists_large_ordered_abc_triple hε hK (k := i + 2) (by omega)
  refine ⟨⟨hyperfilter ℕ, hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le,
    fun i => 2 * Real.log (c i), ?_, 0⟩, ε / (1 + ε), a, b, c, div_pos hε (by linarith),
    ⟨hab, hAddRelation, hcop, fun i => rfl, fun i => ?_⟩⟩
  · refine (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ?_)).const_mul_atTop
      two_pos
    exact tendsto_atTop_mono (fun i => (by have := hk i; omega : i ≤ c i)) tendsto_id
  · have hc : (1 : ℝ) < c i := by exact_mod_cast (by have := hk i; omega : 1 < c i)
    have hl := hLogBound28 i
    rw [show 1 - ε / (1 + ε) = 1 / (1 + ε) by field_simp; ring, div_mul_eq_mul_div, one_mul,
      le_div_iff₀ (by linarith)]
    linarith

private theorem tendsto_budget_and_mem_Icc {R : GrowthScale} {f : ℕ → ℝ} {lo hi : ℝ}
    (h : ∀ i, f i / R.J i ∈ Set.Icc lo hi) :
    Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 (R.budget f)) ∧ R.budget f ∈ Set.Icc lo hi := by
  obtain ⟨x, hx, hU⟩ := isCompact_Icc.ultrafilter_le_nhds (R.U.map fun i => f i / R.J i)
    (by rw [le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]; exact Filter.univ_mem' h)
  have hT : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 x) := hU
  have e : R.budget f = x := hT.limUnder_eq
  exact ⟨e ▸ hT, e ▸ hx⟩

private theorem sum_pos_subtype_eq_sum {ι : Type} [Fintype ι] {d : ι → ℝ} (hd : ∀ f, 0 ≤ d f) (g : ι → ℝ)
    [Fintype {f // 0 < d f}] : ∑ f : {f // 0 < d f}, d f * g f = ∑ f, d f * g f := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun f => 0 < d f) (by simp) (fun f => d f * g f),
    Finset.sum_filter_of_ne]
  exact fun f _ hf => lt_of_le_of_ne (hd f) fun e => hf (by rw [← e, zero_mul])

namespace errorSubspace
variable {R : GrowthScale} {δ : ℝ} {a b c : ℕ → ℕ} (h : errorSubspace R δ a b c)
include h

private theorem entry_pos_and_le_c (v : Fin 3) (i : ℕ) : 0 < ![a, b, c] v i ∧ ![a, b, c] v i ≤ c i := by
  have := h.pos i
  have := h.add i
  fin_cases v <;> simp <;> omega

private theorem coprime_a_c (i : ℕ) : Nat.Coprime (a i) (c i) := by
  rw [← h.add i]
  exact Nat.coprime_self_add_right.2 (h.wittAdditionPullback i)

private theorem coprime_b_c (i : ℕ) : Nat.Coprime (b i) (c i) := by
  rw [← h.add i]
  exact Nat.coprime_add_self_right.2 (h.wittAdditionPullback i).symm

private theorem abc_pairwise_coprime (i : ℕ) :
    Pairwise fun v v' : Fin 3 => Nat.Coprime (![a, b, c] v i) (![a, b, c] v' i) := by
  have := h.wittAdditionPullback i
  have := coprime_a_c h i
  have := coprime_b_c h i
  intro v v' hWitness
  fin_cases v <;> fin_cases v' <;> simp at hWitness ⊢ <;>
    first | assumption | exact Nat.Coprime.symm (by assumption)

private theorem log_c_eq_half_scale (i : ℕ) : Real.log (c i) = 1 / 2 * R.J i := by
  rw [h.scale]; ring

private theorem j_pos (i : ℕ) : 0 < R.J i := by
  have := h.pos i
  have := h.add i
  rw [h.scale]
  exact mul_pos two_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < c i)))

private theorem constant_lift_c_growth_bound : R.ExpBounded (constantLift c) :=
  ⟨1 / 2, Eventually.of_forall fun i => by
    have := (h.entry_pos_and_le_c 2 i).1
    simp only [Matrix.cons_val] at this
    rw [← h.log_c_eq_half_scale, Real.exp_log (by exact_mod_cast this)]
    simp⟩

private theorem log_div_J_mem_Icc {u : ℕ → ℕ} (hu : ∀ i, 0 < u i ∧ u i ≤ c i) (i : ℕ) :
    Real.log (u i) / R.J i ∈ Set.Icc 0 (1 / 2) := by
  have hIndexJ := h.j_pos i
  have h1 : (1 : ℝ) ≤ u i := by exact_mod_cast (hu i).1
  refine ⟨div_nonneg (Real.log_nonneg h1) hIndexJ.le, (div_le_iff₀ hIndexJ).2 ?_⟩
  calc Real.log (u i) ≤ Real.log (c i) := Real.log_le_log (by linarith) (by exact_mod_cast (hu i).2)
    _ = 1 / 2 * R.J i := h.log_c_eq_half_scale i

theorem depth_bounds_of_le_c {u : ℕ → ℕ} (hu : ∀ i, 0 < u i ∧ u i ≤ c i) : R.ExpBounded (constantLift u) ∧ 0 ≤ (Place2.fin u).depth R ∧
    (Place2.fin u).depth R ≤ 1 / 2 ∧ R.budget (fun i => Real.log (max 1 |(constantLift u i : ℝ)|)) = (Place2.fin u).depth R := by
  obtain ⟨-, h0, h1⟩ := tendsto_budget_and_mem_Icc (h.log_div_J_mem_Icc hu)
  refine ⟨batched_box_rep_constant_lift_mono h.constant_lift_c_growth_bound fun i => (hu i).2, h0, h1, ?_⟩
  refine congrArg R.budget (funext fun i => ?_)
  have : (1 : ℝ) ≤ u i := by exact_mod_cast (hu i).1
  simp [max_eq_right this, Place2.u]

private theorem tendsto_log_b_half : Tendsto (fun i => Real.log (b i) / R.J i) (R.U : Filter ℕ) (𝓝 (1 / 2)) :=
  tendsto_div_of_abs_sub_le (g := fun i => Real.log (c i)) (tendsto_div_of_eq_mul h.log_c_eq_half_scale) (Eventually.of_forall fun i => by
    have := abs_log_sub_log_add_le_log_two (h.pos i).1 (h.pos i).2
    rwa [h.add i] at this)

theorem rank_distance_b_c_bounds_and_depth : (Place2.fin b).withinBounds R ∧ (Place2.fin c).withinBounds R ∧ (Place2.fin b).depth R = 1 / 2 ∧ (Place2.fin c).depth R = 1 / 2 ∧
    (Place2.fin b).IsCoprime2 R (.fin c) := by
  have hb := fun i => h.entry_pos_and_le_c 1 i
  simp only [Matrix.cons_val] at hb
  refine ⟨⟨Eventually.of_forall fun i => ?_, batched_box_rep_constant_lift_mono h.constant_lift_c_growth_bound fun i => (hb i).2,
    fun _ e => by cases e⟩, ⟨Eventually.of_forall fun i => ?_, h.constant_lift_c_growth_bound, fun _ e => by cases e⟩,
    (tendsto_log_b_half h).limUnder_eq, (tendsto_div_of_eq_mul h.log_c_eq_half_scale).limUnder_eq, Eventually.of_forall h.coprime_b_c⟩
  · have := h.pos i
    show 2 ≤ b i
    omega
  · have := h.pos i
    have := h.add i
    show 2 ≤ c i
    omega

private theorem coord_pos_le_c {r : ℕ} (hr : 1 ≤ r) (f : Fin 3 × Fin (r ^ 2 + 1)) (i : ℕ) :
    0 < coordinateSubmodule r (![a, b, c] f.1 i) f.2 ∧ coordinateSubmodule r (![a, b, c] f.1 i) f.2 ≤ c i :=
  ⟨factor_group_pos _,
    (Nat.le_of_dvd (h.entry_pos_and_le_c f.1 i).1 (factor_group_dvd hr (h.entry_pos_and_le_c f.1 i).1.ne' _)).trans (h.entry_pos_and_le_c f.1 i).2⟩

private theorem coords_pairwise_coprime {r : ℕ} (hr : 1 ≤ r) (i : ℕ) :
    Pairwise fun f f' : Fin 3 × Fin (r ^ 2 + 1) =>
    Nat.Coprime (coordinateSubmodule r (![a, b, c] f.1 i) f.2) (coordinateSubmodule r (![a, b, c] f'.1 i) f'.2) := by
  rintro ⟨v, j⟩ ⟨v', j'⟩ hNonzero
  by_cases hWitness : v = v'
  · subst hWitness
    exact factor_groups_coprime fun e => hNonzero (Prod.ext rfl e)
  · exact Nat.Coprime.coprime_dvd_right (factor_group_dvd hr (h.entry_pos_and_le_c v' i).1.ne' j')
      (Nat.Coprime.coprime_dvd_left (factor_group_dvd hr (h.entry_pos_and_le_c v i).1.ne' j) (h.abc_pairwise_coprime i hWitness))

private theorem log_entry_le_log_c (v : Fin 3) (i : ℕ) : Real.log (![a, b, c] v i) ≤ Real.log (c i) :=
  Real.log_le_log (by exact_mod_cast (h.entry_pos_and_le_c v i).1) (by exact_mod_cast (h.entry_pos_and_le_c v i).2)

private theorem weighted_log_sum_le_three_halves_mul_J {r : ℕ} (i : ℕ) : ∑ f : Fin 3 × Fin (r ^ 2 + 1),
    Real.log (coordinateSubmodule r (![a, b, c] f.1 i) f.2) * ex r f.2 ≤ 3 / 2 * R.J i := by
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun v _ => sum_log_groups_mul_ex_le.trans (h.log_entry_le_log_c v i)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h.log_c_eq_half_scale]
  ring

private theorem log_sum_le_weighted_log_sum {r : ℕ} (hr : 1 ≤ r) (i : ℕ) :
    Real.log (a i) + Real.log (b i) + (δ / 2 - 3 / r) * R.J i ≤
      ∑ f : Fin 3 × Fin (r ^ 2 + 1),
        Real.log (coordinateSubmodule r (![a, b, c] f.1 i) f.2) * ((ex r f.2 : ℝ) - 1) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  have la := h.log_entry_le_log_c 0 i
  have lb := h.log_entry_le_log_c 1 i
  simp only [Matrix.cons_val] at la lb ⊢
  have e0 := log_radical_gap_le_weighted_sum (m := a i) hr
  have e1 := log_radical_gap_le_weighted_sum (m := b i) hr
  have e2 := log_radical_gap_le_weighted_sum (m := c i) hr
  have hCoprime := h.log_radical_le i
  rw [log_radical_mul_of_coprime (Nat.coprime_mul_iff_left.2 ⟨h.coprime_a_c i, h.coprime_b_c i⟩),
    log_radical_mul_of_coprime (h.wittAdditionPullback i)] at hCoprime
  have hr0 : (0 : ℝ) ≤ 2 / r := by positivity
  have := mul_le_mul_of_nonneg_left la hr0
  have := mul_le_mul_of_nonneg_left lb hr0
  have hLogExpand : (δ / 2 - 3 / (r : ℝ)) * (2 * Real.log (c i)) =
      δ * Real.log (c i) - 3 * (2 / r * Real.log (c i)) := by ring
  have hLogSplit : (1 - δ) * Real.log (c i) = Real.log (c i) - δ * Real.log (c i) := by ring
  rw [hLogSplit] at hCoprime
  rw [h.scale, hLogExpand]
  linarith

theorem exists_power_factorization {r₀ : ℕ} (hr : 1 ≤ r₀) : ∃ F : PowerFactorization R r₀ a b c,
    ∑ f, (Place2.fin (F.u f)).depth R * F.e f ≤ 3 / 2 ∧
    1 / 2 + (Place2.fin a).depth R + δ / 2 - 3 / r₀ ≤ ∑ f, (Place2.fin (F.u f)).depth R * (F.e f - 1) := by
  classical
  set U : Fin 3 × Fin (r₀ ^ 2 + 1) → ℕ → ℕ := fun f i => coordinateSubmodule r₀ (![a, b, c] f.1 i) f.2
  set d : Fin 3 × Fin (r₀ ^ 2 + 1) → ℝ := fun f => (Place2.fin (U f)).depth R
  have hT f : Tendsto (fun i => Real.log (U f i) / R.J i) (R.U : Filter ℕ) (𝓝 (d f)) :=
    (tendsto_budget_and_mem_Icc (h.log_div_J_mem_Icc (h.coord_pos_le_c hr f))).1
  have hd f : 0 ≤ d f := (h.depth_bounds_of_le_c (h.coord_pos_le_c hr f)).2.1
  let F : PowerFactorization R r₀ a b c :=
    { ι := {f // 0 < d f}
      v := fun f => f.1.1
      e := fun f => ex r₀ f.1.2
      u := fun f => U f.1
      u' := fun f i => ![a, b, c] f.1.1 i / U f.1 i ^ ex r₀ f.1.2
      he := fun f => ex_bounds hr _
      eq := fun f i => (Nat.mul_div_cancel' (factor_group_pow_dvd (h.entry_pos_and_le_c _ i).1.ne' _)).symm
      ok := fun f =>
        ⟨⟨eventually_two_le_of_log_ratio_tendsto_pos f.2 (hT f.1), (h.depth_bounds_of_le_c (h.coord_pos_le_c hr f.1)).1, fun _ e => by cases e⟩, f.2⟩
      hDisjoint7 := fun f f' hNonzero =>
        Eventually.of_forall fun i => h.coords_pairwise_coprime hr i (Subtype.coe_ne_coe.2 hNonzero) }
  refine ⟨F, ?_, ?_⟩
  · show ∑ f : {f // 0 < d f}, d f * (ex r₀ f.1.2 : ℝ) ≤ 3 / 2
    rw [sum_pos_subtype_eq_sum hd (fun f => (ex r₀ f.2 : ℝ))]
    refine le_of_tendsto'
      (tendsto_finsetSum Finset.univ fun f _ => (hT f).mul_const (ex r₀ f.2 : ℝ)) fun i =>
      le_of_eq_of_le ?_ ((div_le_iff₀ (h.j_pos i)).2 (h.weighted_log_sum_le_three_halves_mul_J (r := r₀) i))
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun f _ => by ring
  · show 1 / 2 + R.budget (fun i => Real.log (a i)) + δ / 2 - 3 / r₀ ≤
      ∑ f : {f // 0 < d f}, d f * ((ex r₀ f.1.2 : ℝ) - 1)
    rw [sum_pos_subtype_eq_sum hd (fun f => (ex r₀ f.2 : ℝ) - 1)]
    have ha := (tendsto_budget_and_mem_Icc (h.log_div_J_mem_Icc (u := a) fun i =>
      ⟨(h.pos i).1, by have := h.add i; omega⟩)).1
    have hL := (ha.add (tendsto_log_b_half h)).add_const (δ / 2 - 3 / r₀)
    have hR := tendsto_finsetSum Finset.univ fun f _ => (hT f).mul_const ((ex r₀ f.2 : ℝ) - 1)
    have key := le_of_tendsto_of_tendsto' hL hR fun i => ?_
    · linarith
    have hIndexJ := h.j_pos i
    calc _ = (Real.log (a i) + Real.log (b i) + (δ / 2 - 3 / r₀) * R.J i) / R.J i := by
          rw [add_div, add_div, mul_div_cancel_right₀ _ hIndexJ.ne']
      _ ≤ (∑ f, Real.log (U f i) * ((ex r₀ f.2 : ℝ) - 1)) / R.J i :=
          div_le_div_of_nonneg_right (h.log_sum_le_weighted_log_sum hr i) hIndexJ.le
      _ = _ := by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun f _ => by ring

end errorSubspace

theorem admissible_of_int_coords (R : GrowthScale) {τ : Fin 7 → ℝ≥0} (hτ : ∀ l, 0 < τ l) (y : CoordinateFamily ℤ) : IsAdmissibleExtension R τ fun l => (y l : IntegerSequence) := by
  have hIndexJ : Tendsto R.J (R.U : Filter ℕ) atTop := R.hIndexJ.mono_left R.hU
  intro l
  refine ⟨⟨|(y l : ℝ)|, (hIndexJ.eventually_ge_atTop 1).mono fun i hi => ?_⟩, ?_⟩
  · have h0 : 0 ≤ |(y l : ℝ)| := abs_nonneg _
    have := Real.add_one_le_exp (|(y l : ℝ)| * R.J i)
    simp only [Pi.intCast_apply, Int.cast_id]
    nlinarith
  · have : Tendsto (fun i => Real.log (max 1 |((y l : IntegerSequence) i : ℝ)|) / R.J i)
        (R.U : Filter ℕ) (𝓝 0) := by
      simp only [Pi.intCast_apply, Int.cast_id]
      exact tendsto_const_nhds.div_atTop hIndexJ
    rw [show R.budget _ = 0 from this.limUnder_eq]
    exact_mod_cast hτ l

end AuxiliaryTheory.CoordinateModels
