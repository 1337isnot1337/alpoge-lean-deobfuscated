/- Reading edition
Collects lemmas for sequences with log u / J converging, including batching, eventual
lower bounds, within-bounds depth, product limits, divisor-compatible orders, coprime
block stabilizers, and existence of a nearby fixed bounded point.
-/

module
public import P.Auxiliary.C.ChainStepDistanceEstimates
public import P.Auxiliary.A.AdmissiblePathPairAsymptotics

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.ExpBounds
variable {R : GrowthScale}

theorem exists_multiset_enumeration {ι : Type} [Fintype ι] (B : ι → ℕ) :
    ∃ (m : ℕ) (c : Fin m → ι), ∀ f : ι → ℝ, ∑ b, f (c b) = ∑ k, B k * f k := by
  let e := Fintype.equivFin (Σ k : ι, Fin (B k))
  refine ⟨_, fun b => (e.symm b).1, fun f => ?_⟩
  rw [e.symm.sum_comp (fun x => f x.1), Fintype.sum_sigma]
  simp

theorem exists_nat_mul_lt_le_add {t v : ℝ} (ht : 0 < t) (hWitness : 0 < v) : ∃ B : ℕ, B * v < t ∧ t ≤ B * v + v := by
  have hq : 0 < t / v := div_pos ht hWitness
  have h1 : 1 ≤ ⌈t / v⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hq).ne'
  refine ⟨⌈t / v⌉₊ - 1, ?_, ?_⟩ <;> push_cast [h1]
  · linarith [(lt_div_iff₀ hWitness).1 (show (⌈t / v⌉₊ : ℝ) - 1 < t / v by linarith [Nat.ceil_lt_add_one hq.le])]
  · linarith [(div_le_iff₀ hWitness).1 (Nat.le_ceil (t / v))]

theorem batched_rep_of_log_div_J_tendsto {u : ℕ → ℕ} {w : ℝ}
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : R.ExpBounded (constantLift u) := by
  refine ⟨w + 1, ?_⟩
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_one w)), GrowthScale.tendsto_scale_atTop.eventually_gt_atTop 0] with i hi hIndexJ
  rw [div_lt_iff₀ hIndexJ] at hi
  simpa [constantLift] using (Real.le_exp_log _).trans (Real.exp_le_exp.2 hi.le)

theorem eventually_two_le_of_pos_log_limit {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := by
  filter_upwards [h.eventually (lt_mem_nhds hw)] with i hi
  by_contra hlt
  obtain h' | h' : u i = 0 ∨ u i = 1 := by omega
  all_goals simp [h'] at hi

theorem fin_within_bounds_of_pos_log_limit {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : (Place2.fin u).withinBounds R :=
  ⟨eventually_two_le_of_pos_log_limit hw h, batched_rep_of_log_div_J_tendsto h, fun _ h' => nomatch h'⟩

theorem tendsto_log_prod_pow_div_J {κ : Type} (s : Finset κ) {u : κ → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i) {w : ℝ}
    (h : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) (r : ℕ) :
    Tendsto (fun i => Real.log (∏ b ∈ s, u b i ^ r : ℕ) / R.J i) (R.U : Filter ℕ) (𝓝 (∑ _b ∈ s, r * w)) := by
  refine (tendsto_finsetSum s fun b _ => (h b).const_mul (r : ℝ)).congr fun i => ?_
  push_cast
  rw [Real.log_prod fun b _ => pow_ne_zero _ (Nat.cast_ne_zero.2 (h0 b i).ne'), Finset.sum_div]
  simp [Real.log_pow, mul_div_assoc]

theorem compatible_order_of_eventually_dvd {Q Q' : ℕ → ℕ} {Z Z' : IntegerProcess} (h : R.CompatibleOrder Q Z Z')
    (hd : ∀ᶠ i in (R.U : Filter ℕ), Q' i ∣ Q i) : R.CompatibleOrder Q' Z Z' := by
  refine GrowthScale.IsInverseScaleError.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hd] with i hi
  exact measureReal_mono fun ω hω hc => hω (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 hi) hc)

theorem exists_congruence_stabilizers (d : HeightEstimateModel.Datum3 R) {m : ℕ} (c : Fin m → d.ι) {u : Fin m → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i)
    {w : ℝ} (hw : 0 < w) (hu : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w))
    (hcop : ∀ i, Pairwise fun b b' => Nat.Coprime (u b i) (u b' i)) {r : ℕ} (hr : 0 < r)
    (ht : ∀ k, ∑ b with c b = k, r * w < d.t k) :
    ∃ H : Fin m → Set ProjectiveVarieties2, GrowthScale.DisjointCoordinateStabilizers H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, d.matrixBlock α = c b → R.CompatibleOrder (fun i => u b i ^ r) (d.Z α) (g • d.Z α) := by
  let Q : d.ι → ℕ → ℕ := fun k i => ∏ b with c b = k, u b i ^ r
  have hOneLeQ : ∀ k i, 1 ≤ Q k i := fun k i =>
    Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (h0 b i).ne')
  have hLogTendsto : ∀ k, Tendsto (fun i => Real.log (Q k i : ℕ) / R.J i) (R.U : Filter ℕ)
      (𝓝 (∑ b with c b = k, r * w)) := fun k => tendsto_log_prod_pow_div_J _ h0 hu r
  have hunif : R.UniformResidues d.Z fun α => Q (d.matrixBlock α) :=
    d.exists_uniform_multiplier_of_lifts Q hOneLeQ fun k => ⟨batched_rep_of_log_div_J_tendsto (hLogTendsto k), (GrowthScale.ultralimit_eq_of_tendsto (hLogTendsto k)).trans_lt (ht k)⟩
  have two : ∀ᶠ i in (R.U : Filter ℕ), (∀ b, 2 ≤ u b i ^ r) ∧
      Pairwise fun b b' => Nat.Coprime (u b i ^ r) (u b' i ^ r) := by
    filter_upwards [Filter.eventually_all.2 fun b => eventually_two_le_of_pos_log_limit hw (hu b)] with i hi
    exact ⟨fun b => (hi b).trans (Nat.le_self_pow hr.ne' _), fun b b' hbb' => (hcop i hbb').pow r r⟩
  exact GrowthScale.exists_coprime_block_actions (fun α => ((d.hCoordFamily (d.matrixBlock α)).1 ⟨α, rfl⟩)) d.matrixBlock c
    (fun b i => u b i ^ r) two hunif

theorem exists_fixed_point_approx (W : HeightModel R) {𝔖 : Set (ℕ → ℝ)} {Ps : ℕ → Finset ℕ} (hPsSubset : ∀ i, Ps i ⊆ R.joinShiftedUnit i)
    (hGrowth18 : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → W.Good 𝔖 P)
    (ok : (Place2.fin fun i => ∏ P ∈ Ps i, P).withinBounds R) {σ : Type} [Fintype σ] (hσ : Fintype.card σ ≤ 2)
    {z : σ → ℕ → ℝ} (hz : ∀ α, HeightModel.TowerConstants2 R 𝔖 (z α) ∧ 0 < R.budget (z α)) {Z : σ → IntegerProcess} (h : R.JointBoxLaw Z z)
    {r : ℕ} (hr : 0 < r) (G : Subgroup ProjectiveVarieties2)
    (hG : ∀ g ∈ G, ∀ α, R.CompatibleOrder (fun i => (∏ P ∈ Ps i, P) ^ r) (Z α) (g • Z α)) :
    ∃ p : W.B (.fin fun i => ∏ P ∈ Ps i, P), (∀ g ∈ G, g • p = p) ∧
      dist p (W.ν _ ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2)) ≤ secondErrorBound R.n r * r * √W.topGram := by
  set prodPoly : Place2 := .fin fun i => ∏ P ∈ Ps i, P
  set e := secondErrorBound R.n r * r * √W.topGram
  set y : W.X := (r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2
  have sizes : ∀ α, ∃ z, R.BoxLaw (Z α) z := fun α => ⟨_, h.coordinate2 α⟩
  have prime : ∀ i, ∀ P ∈ Ps i, P.Prime := fun i P hP => (Finset.mem_filter.1 (hPsSubset i hP)).2
  have move : ∀ g : G, dist (g • W.ν prodPoly y) (W.ν prodPoly y) ≤ e := by
    intro g
    have hg := g.2
    rw [Subgroup.smul_def, ← W.actOn _ _ _ ok, W.smul_comm2, W.smul_combination _ _ _ sizes]
    refine W.dist_prod_place_map_le Ps _ _ e prime ok fun P hP => ?_
    rw [dist_comm]
    refine W.scaled_K_dist_le_of_card_le_two (hP.mono fun i hi => hPsSubset i hi) (hGrowth18 P hP) hσ hz h (h.smul g) hr
      fun α => compatible_order_of_eventually_dvd (hG g hg α) ?_
    filter_upwards [hP] with i hi
    exact pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hi) r
  have : IsIsometricSMul G (W.B prodPoly) := ⟨fun g => isometry_smul (W.B prodPoly) (g : ProjectiveVarieties2)⟩
  obtain ⟨p, hfix, hp⟩ := AuxiliaryTheory.CompleteCATZeroSpace.exists_fixedPoint_of_bounded_orbit (G := G) (W.ν prodPoly y) e move
  exact ⟨p, fun g hg => hfix ⟨g, hg⟩, hp⟩

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.ExpBounds
