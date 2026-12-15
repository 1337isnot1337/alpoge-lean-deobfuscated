/- Reading edition
Proves arithmetic box-size estimates, ratio generation under submodule products and
powers, degree bounds from power series orders, and assembles these into an explicit
factorial box bound.
-/

import P.AdditionalResults.T.TaylorExpansionBoxesAndVanishingOrders
import P.AdditionalResults.T.TensorLiftsOfFieldEmbeddings
import P.AdditionalResults.I.IntermediateFieldsAndOrbitDegreeBounds

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.GeneralTypeDescentAndProducts
open IntermediateField Submodule Set Filter Module MvPowerSeries

theorem exists_box_size_of_power_bounds {A I c M q B κ : ℕ} (h : A ^ (q + 1) ≤ c * I) (hB : B + 1 ≤ M * A) (hκ : c * M ^ q ≤ κ) (l : κ < A) (p : 0 < κ) : ∃ N, N * (B + 1) ^ q < I ∧ A ≤ 2 * κ * N := by
  obtain ⟨N, a, b, d⟩ : ∃ N, N * κ ≤ A - 1 ∧ A - 1 < κ * (N + 1) ∧ 0 < N := ⟨(A - 1) / κ, Nat.div_mul_le_self _ _, Nat.lt_mul_div_succ _ p, Nat.div_pos (by omega) p⟩
  refine ⟨N, lt_of_not_ge fun e => h.not_gt ?_, ?_⟩
  · calc c * I ≤ c * (N * (M * A) ^ q) := Nat.mul_le_mul_left _ (e.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB q)))
      _ = N * (c * M ^ q) * A ^ q := by ring
      _ ≤ N * κ * A ^ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hκ)
      _ < A * A ^ q := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
      _ = A ^ (q + 1) := (pow_succ' A q).symm
  · have : κ * (N + 1) ≤ 2 * κ * N := by nlinarith
    omega

variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k K] {U U' : Submodule k K}
theorem exists_transcendenceBasis_fin2 (f : FinitelyGeneratedExtension k K) : ∃ (q : ℕ) (t : Fin q → K), IsTranscendenceBasis k t ∧ Algebra.trdeg k K = q := by
  obtain ⟨σ, _, z, hz⟩ := FieldTensorLift.exists_finite_transcendenceBasis_of_fg f
  have h := (isTranscendenceBasis_equiv (Finite.equivFin σ).symm).2 hz
  exact ⟨_, _, h, h.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin _)⟩
theorem ratios_generate_mul (n : U ≠ ⊥) (g : RatiosGenerate k (U' : Set K)) : RatiosGenerate k ((U * U' :) : Set K) := by
  obtain ⟨u, m, u0⟩ := U.exists_mem_ne_zero_of_ne_bot n
  exact top_unique (g.ge.trans (adjoin.mono _ _ _ fun _ ⟨a, haMem, b, hbMem, e⟩ => ⟨_, Submodule.mul_mem_mul m haMem, _, Submodule.mul_mem_mul m hbMem, e.trans (mul_div_mul_left a b u0).symm⟩))
theorem ratios_generate_pow (n : U ≠ ⊥) (g : RatiosGenerate k (U : Set K)) {j : ℕ} (h : 0 < j) : RatiosGenerate k ((U ^ j :) : Set K) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h.ne'
  rw [_root_.pow_succ]
  exact ratios_generate_mul (pow_ne_zero j n) g
variable [Algebra k F] [Algebra F K] {τ : F →ₐ[k] MvPowerSeries σ F}
omit [Algebra k K] in
theorem filteredWindow_mem_coefficientSpace {ι : Type} [Fintype ι] {S : Set K} {u : ι → K} (h : ∀ i, u i ∈ S) (c : ι → F) : filteredWindow τ u c ∈ filteredSeriesSet τ S :=
  ⟨_, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, range_subset_iff.2 fun _ => h _,
    ((Fintype.equivFin ι).symm.sum_comp fun i => C (u i) * MvPowerSeries.map (algebraMap F K) (τ (c i))).symm⟩
omit [Algebra k K] in
theorem C_mem_coefficientSpace {S : Set K} {u : K} (h : u ∈ S) : C u ∈ filteredSeriesSet τ S := by
  simpa [filteredWindow] using filteredWindow_mem_coefficientSpace (τ := τ) (u := fun _ : Unit => u) (fun _ => h) fun _ => 1
theorem mul_mem_coefficientSpace4 {s s' : MvPowerSeries σ K} (h : s ∈ filteredSeriesSet τ (U : Set K)) (h' : s' ∈ filteredSeriesSet τ (U' : Set K)) : s * s' ∈ filteredSeriesSet τ ((U * U' :) : Set K) := by
  obtain ⟨n, u, c, m, rfl⟩ := h
  obtain ⟨n', u', c', m', rfl⟩ := h'
  have : filteredWindow τ u c * filteredWindow τ u' c' = filteredWindow τ (fun p : Fin n × Fin n' => u p.1 * u' p.2) fun p => c p.1 * c' p.2 := by
    simp only [filteredWindow, Finset.sum_mul_sum, Fintype.sum_prod_type, _root_.map_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  rw [this]
  exact filteredWindow_mem_coefficientSpace (fun p : Fin n × Fin n' => Submodule.mul_mem_mul (m (mem_range_self p.1)) (m' (mem_range_self p.2))) _
theorem pow_mem_coefficientSpace {s : MvPowerSeries σ K} (h : s ∈ filteredSeriesSet τ (U : Set K)) (i : ℕ) : s ^ i ∈ filteredSeriesSet τ ((U ^ i :) : Set K) := by
  induction i with
  | zero =>
    rw [_root_.pow_zero, _root_.pow_zero, ← _root_.map_one C]
    exact C_mem_coefficientSpace (Submodule.one_le.1 le_rfl)
  | succ i ih =>
    rw [_root_.pow_succ, _root_.pow_succ]
    exact mul_mem_coefficientSpace4 ih h
theorem degree_le_of_order_bound [LinearOrder σ] {T j : ℕ} (h : OrderBoundOnPowers τ U T) (hcNe7 : 0 < j) : ∀ γ ∈ leadingExponents τ ((U ^ j :) : Set K), γ.degree ≤ T * j := fun γ ⟨s, m, n, l⟩ => by
  have c := h j hcNe7 s m fun z => n (by rw [z, _root_.map_zero])
  by_contra! g
  exact (ENat.natCast_lt_natCast.2 g).not_ge ((MvPowerSeries.le_order fun d hd => by_contra fun e => hd.not_ge (Nat.cast_le.2 (Finsupp.DegLex.monotone_degree (l d e)))).trans c)
variable [IsScalarTower k F K]
theorem growth_rate_pow_eq_finrank (j : ℕ) : growthRate F ((U ^ j :) : Set K) = finrank F (span F (U : Set K) ^ j :) := by
  rw [growthRate, Submodule.pow_eq_span_pow_set, span_span_of_tower, Submodule.span_pow]

def growthConstant (n : ℕ) : ℕ := n.factorial * (2 * 3 ^ n) * (2 * 2 ^ n * 3 + 1) ^ n
theorem low (polynomialGrowth_proof : PowerDimensionGrowth) (zeta_zeros_proof : ZetaTheory) (vanishing_series_generate_ideal_proof : VanishingSeriesGenerateIdeal) (cn : FilteredOrderCountingBound) [CharZero k] (f : FinitelyGeneratedExtension k K) (interp : FinitenessOverClosure k K) {n₀ n q a : ℕ} {t : Fin (q + 1) → F} {D : _} {τ : F →ₐ[k] MvPowerSeries (Fin (q + 1)) F}
    (ty : IsTaylorExpansion t D τ) (hn : n ≤ n₀) (hq : q + 1 ≤ n₀) (hd : Algebra.trdeg F K ≤ n₀) (fg : U.FG) (ne : U ≠ ⊥) (g : RatiosGenerate k (U : Set K)) (a0 : 0 < a) (is : HighOrderVanishingAlgebraic τ U a) (cp : OrderBoundOnPowers τ U (2 * 2 ^ n * a)) :
    ∃ j > 0, ∃ N, Box k F ((U ^ j :) : Set K) N ∧ a * j ≤ 3 * n₀ * (2 * growthConstant n₀) * N := by
  have := charZero_of_algebra k F
  obtain ⟨j₁, p₁, S, N₁, hS, hX⟩ := vanishing_series_generate_ideal_proof k F K f interp _ t D τ U ty fg a is
  have hSpanNeBot : span F ((U ^ j₁ :) : Set K) ≠ ⊥ := fun z => pow_ne_zero j₁ ne ((Submodule.eq_bot_iff _).2 (span_eq_bot.1 z))
  have hSpanFG : (span F ((U ^ j₁ :) : Set K)).FG := (fg.pow j₁).elim fun T h => ⟨T, by rw [← h, span_span_of_tower]⟩
  obtain ⟨j, h₁, h₂, h₃⟩ := (((polynomialGrowth_proof F K _ n₀ hSpanFG hd).2 hSpanNeBot).and_eventually ((cn k F K f interp _ t D τ _ ty (fg.pow j₁) (pow_ne_zero j₁ ne) (ratios_generate_pow ne g p₁) q.succ_pos (a * j₁) N₁ S hS hX).and
    (eventually_gt_atTop (growthConstant n₀)))).exists
  have hcNe7 : 0 < j := (Nat.zero_le _).trans_lt h₃
  have hApplied := degree_le_of_order_bound cp (j := j₁ * (3 * j)) (by positivity)
  rw [pow_mul] at hApplied
  have h₄ := (h₂ ((Finsupp.finite_of_degree_le _).subset hApplied)).trans (Nat.mul_le_mul_left _ ((growth_rate_pow_eq_finrank _).le.trans h₁))
  have hFinrankPos : 0 < finrank F (span F ((U ^ j₁ :) : Set K) ^ j :) :=
    have := Module.Finite.iff_fg.2 (hSpanFG.pow j)
    Nat.pos_of_ne_zero fun z => pow_ne_zero j hSpanNeBot (Submodule.finrank_eq_zero.1 z)
  rw [growth_rate_pow_eq_finrank, ← mul_assoc, mul_comm] at h₄
  have h₅ := (Nat.pow_succ_le_ascFactorial (a * j₁ * j) (q + 1)).trans ((Nat.ascFactorial_eq_factorial_mul_choose' _ _).le.trans
    (Nat.mul_le_mul (Nat.factorial_le hq) (Nat.le_of_mul_le_mul_right h₄ hFinrankPos)))
  rw [mul_comm _ (2 * 3 ^ n₀), ← mul_assoc] at h₅
  have hProdPos : 0 < a * j₁ := Nat.mul_pos a0 p₁
  obtain ⟨N, h₆, h₇⟩ := exists_box_size_of_power_bounds (M := 2 * 2 ^ n₀ * 3 + 1) (B := 2 * 2 ^ n * a * (j₁ * (3 * j))) (κ := growthConstant n₀) h₅
    (by nlinarith [Nat.mul_le_mul_right (a * j₁ * j) (Nat.pow_le_pow_right two_pos hn), Nat.mul_pos hProdPos hcNe7])
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_succ_le hq))) (h₃.trans_le (Nat.le_mul_of_pos_left _ hProdPos)) (by unfold growthConstant; positivity)
  refine ⟨j₁ * (3 * j) * (q + 1), by positivity, N, ?_, ?_⟩
  · rw [pow_mul, pow_mul]
    exact (zeta_zeros_proof k F K f interp _ t D τ _ ty ((fg.pow j₁).pow _)).2.2 _ N hApplied h₆
  · calc a * (j₁ * (3 * j) * (q + 1)) = 3 * (q + 1) * (a * j₁ * j) := by ring
      _ ≤ 3 * n₀ * (2 * growthConstant n₀ * N) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hq) h₇
      _ = _ := by ring

theorem box_bound_assembly_proof : UniformBounds2.BoxConstructionAssembly := by
  intro hBase hInput polynomialGrowth_proof zeta_zeros_proof ord hHeightGap vanishing_series_generate_ideal_proof cn n₀
  refine ⟨2 ^ n₀ * (3 * n₀ * (2 * growthConstant n₀)), fun k K _ _ _ _ f interp n hn hDegLeSq U B b i fU hBFg hBNeBot hGridBound hbPos i0 hb => ?_⟩
  obtain ⟨n', t, ht, e⟩ := exists_transcendenceBasis_fin2 f
  obtain rfl : n' = n := Nat.cast_injective (e.symm.trans hDegLeSq)
  obtain ⟨D, hD, -⟩ := (hBase k K f _ t ht).1
  obtain ⟨τ, ty⟩ := (hInput.1 k K f _ t D hD).1
  obtain ⟨s, ms, s0, hsProp⟩ := (ord k K interp _ t D τ U ty fU).1 b hb
  obtain ⟨β, hBetaMem, hBetaNeZero⟩ := B.exists_mem_ne_zero_of_ne_bot hBNeBot
  have hUPowNeBot : U ^ i ≠ ⊥ := pow_ne_zero i fun z : U = ⊥ => by
    rw [z, _root_.finrank_bot] at hb
    exact Nat.not_lt_zero _ hb
  have hUPowMulNeBot : U ^ i * B ≠ ⊥ := mul_ne_zero hUPowNeBot hBNeBot
  have hFg := (fU.pow i).mul hBFg
  obtain ⟨j, hcNe7, a, ha, cp, hs⟩ := (ord k K interp _ t D τ _ ty hFg).2.2 (b * i) (Nat.mul_pos hbPos i0) (2 ^ n') (by positivity) ⟨s ^ i * C β, mul_mem_coefficientSpace4 (pow_mem_coefficientSpace ms i) (C_mem_coefficientSpace hBetaMem),
    mul_ne_zero (pow_ne_zero i s0) fun z => hBetaNeZero (by simpa using congrArg constantCoeff z), by
      refine le_trans ?_ (((le_order_pow i).trans le_self_add).trans le_order_mul)
      rw [Nat.cast_mul, mul_comm, ← nsmul_eq_mul]
      exact nsmul_le_nsmul_right hsProp i⟩
  have a0 : 0 < a := Nat.pos_of_mul_pos_left ((Nat.mul_pos (Nat.mul_pos hbPos i0) hcNe7).trans_le ha)
  obtain ⟨F, hFProp, hFSpec, hF⟩ := hHeightGap k K interp _ t D τ _ ty (hFg.pow j) a a0 hs
  have hFinType : FinitelyGeneratedExtension k F := fg_top_iff.2 (essFiniteType_iff.2 (GT.IntermediateFieldTheory.fg_of_le_of_fg le_top f))
  obtain ⟨q, t', ht', e'⟩ := exists_transcendenceBasis_fin2 hFinType
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := q) (by
    rintro rfl
    exact hFProp (bot_unique fun x m => interp x ((ht'.isEmpty_iff_isAlgebraic.1 inferInstance).isAlgebraic (⟨x, m⟩ : F)).algebraMap))
  obtain ⟨D', hD', -⟩ := (hBase k F hFinType _ t' ht').1
  obtain ⟨τ', ty'⟩ := (hInput.1 k F hFinType _ t' D' hD').1
  have ad : Algebra.trdeg k F + Algebra.trdeg F K ≤ n₀ := ((trdeg_add_eq k F).trans hDegLeSq).le.trans (Nat.cast_le.2 hn)
  obtain ⟨j', p', N, hLow, l⟩ := low polynomialGrowth_proof zeta_zeros_proof vanishing_series_generate_ideal_proof cn f interp ty' hn (Nat.cast_le.1 (e'.ge.trans (le_self_add.trans ad))) (le_add_self.trans ad) (hFg.pow j) (pow_ne_zero j hUPowMulNeBot)
    (ratios_generate_pow hUPowMulNeBot (ratios_generate_mul hUPowNeBot hGridBound) hcNe7) a0 (hF _ t' D' τ' ty').1 ((hF _ t' D' τ' ty').2 _ cp)
  refine ⟨F, hFProp, hFSpec, j * j', Nat.mul_pos hcNe7 p', N, by rwa [pow_mul], ?_⟩
  calc b * i * (j * j') = b * i * j * j' := by ring
    _ ≤ 2 ^ n' * a * j' := Nat.mul_le_mul_right _ ha
    _ = 2 ^ n' * (a * j') := by ring
    _ ≤ 2 ^ n₀ * (3 * n₀ * (2 * growthConstant n₀) * N) := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hn) l
    _ = _ := by ring
end UniformBounds2.GeneralTypeDescentAndProducts
