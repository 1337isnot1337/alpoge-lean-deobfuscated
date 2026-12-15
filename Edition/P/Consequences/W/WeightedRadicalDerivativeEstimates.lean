/- Reading edition
Combines analytic continuation, coefficient estimates, level divisibility and period lower
bounds to derive derivative estimates involving the weighted radical of a minimal
Weierstrass curve.
-/

module
public import P.Consequences.C.CorollaryImplicationChains

namespace ArithmeticResults

open Real Filter Topology UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem card_divisors_le_two_sqrt (n : ℕ) :
    (n.divisors.card : ℝ) ≤ 2 * √(n : ℝ) := by
  have hsub : n.divisors ⊆ Finset.Icc 1 n.sqrt ∪ (Finset.Icc 1 n.sqrt).image (n / ·) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨⟨e, he⟩, hn⟩ := hd
    have hdPos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simpa using he))
    have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simpa using he))
    rcases Nat.le_sqrt_of_eq_mul he with h | h
    · exact Finset.mem_union_left _ (Finset.mem_Icc.2 ⟨hdPos, h⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, Finset.mem_Icc.2 ⟨he0, h⟩, ?_⟩)
      rw [he, Nat.mul_div_cancel _ he0]
  have hcard : n.divisors.card ≤ 2 * n.sqrt := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_image_le (s := Finset.Icc 1 n.sqrt) (f := (n / ·))
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at h1 h2
    omega
  calc (n.divisors.card : ℝ) ≤ ((2 * n.sqrt : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ 2 * √(n : ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by norm_num)

private theorem lseries_term_norm_le (a : ℕ → ℤ) (ha : satisfiesDivisorSqrtBound a) {s : ℂ}
    (hs : 4 ≤ s.re) (n : ℕ) :
    ‖LSeries.term (fun n => (a n : ℂ)) s n‖ ≤ 2 / ((n : ℝ) ^ 3) := by
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · subst hn; simp
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    have hnPos : (0 : ℝ) < n := by linarith
    have h1 : ‖(a n : ℂ)‖ ≤ 2 * n := by
      rw [Complex.norm_intCast]
      calc |(a n : ℝ)| ≤ n.divisors.card * √(n : ℝ) := ha n
        _ ≤ 2 * √(n : ℝ) * √(n : ℝ) := by
          gcongr; exact card_divisors_le_two_sqrt   n
        _ = 2 * n := by rw [mul_assoc, Real.mul_self_sqrt hnPos.le]
    have h2 : (n : ℝ) ^ (4 : ℝ) ≤ (n : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le hn1 hs
    have h3 : (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ (4 : ℕ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc ‖(a n : ℂ)‖ * (n : ℝ) ^ 3 ≤ 2 * n * n ^ 3 := by gcongr
      _ = 2 * (n : ℝ) ^ (4 : ℝ) := by rw [h3]; ring
      _ ≤ 2 * (n : ℝ) ^ s.re := by gcongr

private theorem tsum_two_div_cube_le_half : ∑' n : ℕ, 2 / (((n : ℝ) + 2) ^ 3) ≤ 1 / 2 := by
  have key : ∀ N : ℕ, ∑ i ∈ Finset.range N, 2 / (((i : ℝ) + 2) ^ 3) ≤
      1 / 2 - 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hx : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have he : 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) - 1 / (((N : ℝ) + 2) * ((N : ℝ) + 3)) =
          2 / (((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        field_simp; ring
      have hb : 2 / (((N : ℝ) + 2) ^ 3) ≤ 2 / (((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        nlinarith
      have hc : 1 / ((((N + 1 : ℕ) : ℝ) + 1) * (((N + 1 : ℕ) : ℝ) + 2)) =
          1 / (((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        push_cast; ring_nf
      rw [hc]
      linarith
  exact Real.tsum_le_of_sum_range_le (fun n => by positivity)
    fun N => (key N).trans (sub_le_self _ (by positivity))

private theorem lseries_norm_sub_one_le_half (a : ℕ → ℤ) (G : ℂ → ℂ) (h1 : a 1 = 1) (ha : satisfiesDivisorSqrtBound a)
    (hG : IsEntireLSeriesContinuation a G) (s : ℂ) (hs : 4 ≤ s.re) : ‖G s - 1‖ ≤ 1 / 2 := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℂ, T = LSeries.term (fun n => (a n : ℂ)) s := ⟨_, rfl⟩
  have hb : ∀ n : ℕ, ‖T (n + 2)‖ ≤ 2 / (((n : ℝ) + 2) ^ 3) := fun n => by
    have := lseries_term_norm_le a ha hs (n + 2)
    rw [hT]; push_cast at this; exact this
  have hsum : Summable fun n : ℕ => 2 / (((n : ℝ) + 2) ^ 3) := by
    have h := (summable_nat_add_iff 2).2 ((Real.summable_one_div_nat_pow (p := 3)).2 (by norm_num))
    refine (h.mul_left 2).congr fun n => ?_
    push_cast; ring
  have hSummable : Summable fun n => ‖T (n + 2)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hsum
  have hT' : Summable T := (summable_nat_add_iff 2).1 (Summable.of_norm hSummable)
  have hGExpand : G s = 1 + ∑' n, T (n + 2) := by
    rw [hG.2 s (by linarith), LSeries, ← hT, ← hT'.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ, hT, h1]
  rw [hGExpand, add_sub_cancel_left]
  calc ‖∑' n, T (n + 2)‖ ≤ ∑' n, ‖T (n + 2)‖ := norm_tsum_le_tsum_norm hSummable
    _ ≤ ∑' n : ℕ, 2 / (((n : ℝ) + 2) ^ 3) := hSummable.tsum_le_tsum hb hsum
    _ ≤ 1 / 2 := tsum_two_div_cube_le_half

private theorem one_le_curve_weighted_radical (W : WeierstrassCurve ℤ) : 1 ≤ curveWeightedRadical W := by
  unfold curveWeightedRadical weightedRadical
  refine Finset.one_le_prod fun p hp => ?_
  have hp1 := (Nat.prime_of_mem_primeFactors hp).one_lt
  split_ifs
  · exact Nat.one_le_pow _ _ (by omega)
  · omega

private theorem eq_on_half_plane_of_continuation {a : ℕ → ℤ} {G L : ℂ → ℂ} {σ : ℝ} (hG : IsEntireLSeriesContinuation a G)
    (hL : DifferentiableOn ℂ L {s : ℂ | σ < s.re})
    (hLAgree2 : ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries (fun n => (a n : ℂ)) s) (hσ : σ < 1) :
    Set.EqOn L G {s : ℂ | σ < s.re} := by
  have hU : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hLAnalytic : AnalyticOnNhd ℂ L {s : ℂ | σ < s.re} := hL.analyticOnNhd hU
  have hGAnalytic : AnalyticOnNhd ℂ G {s : ℂ | σ < s.re} :=
    (hG.1.differentiableOn).analyticOnNhd hU
  have h3 : (3 : ℂ) ∈ {s : ℂ | σ < s.re} := by
    change σ < (3 : ℂ).re
    norm_num; linarith
  refine hLAnalytic.eqOn_of_preconnected_of_eventuallyEq hGAnalytic (convex_halfSpace_re_gt σ).isPreconnected
    h3 ?_
  have hV : IsOpen {s : ℂ | 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hV.mem_nhds (by norm_num : (2 : ℝ) < (3 : ℂ).re)] with s hs
  have hs' : 2 < s.re := hs
  rw [hLAgree2 s (by linarith), hG.2 s hs']

private theorem log_110592_le_twelve : Real.log 110592 ≤ 12 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have he := Real.exp_one_gt_d9
  calc (110592 : ℝ) ≤ 2.7 ^ 12 := by norm_num
    _ ≤ Real.exp 1 ^ 12 := by gcongr; linarith
    _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num

private theorem one_add_log_le_of_level_bound {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N) (h : M ≤ 110592 * N) :
    1 + Real.log M ≤ 13 + Real.log N := by
  have h1 : Real.log M ≤ Real.log (110592 * N) := Real.log_le_log (by linarith) h
  rw [Real.log_mul (by norm_num) (by linarith)] at h1
  linarith [log_110592_le_twelve]

private theorem fourth_root_le_of_level_bound {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (h : M ≤ 110592 * N) :
    M ^ (1 / 4 : ℝ) ≤ 19 * N ^ (1 / 4 : ℝ) := by
  have hNineteenEq : (19 : ℝ) = ((19 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  calc M ^ (1 / 4 : ℝ) ≤ ((19 : ℝ) ^ (4 : ℝ) * N) ^ (1 / 4 : ℝ) := by
        apply Real.rpow_le_rpow hM _ (by norm_num)
        have : (19 : ℝ) ^ (4 : ℝ) = 130321 := by norm_num
        rw [this]; nlinarith
    _ = 19 * N ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow (by positivity) hN, ← hNineteenEq]

private theorem exp_log_div_le_of_level_bound {M N : ℝ} (hM : 1 ≤ M) (hN : 0 ≤ N) (h : M ≤ 110592 * N) (n : ℕ) :
    Real.exp (Real.log M / (n + 1)) ≤ 110592 * N ^ (1 / (n + 1 : ℝ)) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hn]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [show Real.log M / (n + 1) = Real.log M * (1 / (n + 1 : ℝ)) by ring,
    ← Real.rpow_def_of_pos (by linarith)]
  calc M ^ (1 / (n + 1 : ℝ)) ≤ (110592 * N) ^ (1 / (n + 1 : ℝ)) :=
        Real.rpow_le_rpow (by linarith) h (by positivity)
    _ = (110592 : ℝ) ^ (1 / (n + 1 : ℝ)) * N ^ (1 / (n + 1 : ℝ)) :=
        Real.mul_rpow (by norm_num) hN
    _ ≤ (110592 : ℝ) ^ (1 : ℝ) * N ^ (1 / (n + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hn1)
          (by positivity)
    _ = 110592 * N ^ (1 / (n + 1 : ℝ)) := by rw [Real.rpow_one]

private theorem invariant_size_eq_max_real_invariants2 (W : WeierstrassCurve ℤ) :
    invariantSize (W.map (Int.castRingHom ℂ)) =
      max (|(W.map (Int.castRingHom ℝ)).c₄| ^ 3) ((W.map (Int.castRingHom ℝ)).c₆ ^ 2) := by
  simp only [invariantSize, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, eq_intCast,
    Complex.norm_intCast, sq_abs]

private theorem invariant_size_pos_of_discr_ne_zero4 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    0 < invariantSize (W.map (Int.castRingHom ℂ)) := by
  rw [invariant_size_eq_max_real_invariants2]
  simp only [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, eq_intCast]
  by_contra hle
  rw [not_lt] at hle
  have h4 : |(W.c₄ : ℝ)| ^ 3 ≤ 0 := (le_max_left _ _).trans hle
  have hC6SqLe : (W.c₆ : ℝ) ^ 2 ≤ 0 := (le_max_right _ _).trans hle
  have hC4Zero : (W.c₄ : ℝ) = 0 := by
    have := pow_eq_zero_iff (n := 3) (a := |(W.c₄ : ℝ)|) (by norm_num) |>.1
      (le_antisymm h4 (by positivity))
    exact abs_eq_zero.1 this
  have hC6Zero : (W.c₆ : ℝ) = 0 := by nlinarith [sq_nonneg (W.c₆ : ℝ)]
  have hrel := W.c_relation
  have h0 : (1728 : ℝ) * W.Δ = 0 := by
    have : ((1728 * W.Δ : ℤ) : ℝ) = ((W.c₄ ^ 3 - W.c₆ ^ 2 : ℤ) : ℝ) := by rw [hrel]
    push_cast at this
    rw [this, hC4Zero, hC6Zero]; ring
  exact hΔ (by exact_mod_cast (mul_eq_zero.1 h0).resolve_left (by norm_num))

private theorem one_le_scaled_size_root_mul_period (hSA : AbcToInvariantBound) (hRealPeriod6 : RealPeriodLowerBound)
    (hSP : LatticePeriodLowerBound) {ε K : ℝ} (hε : 0 < ε) (hEpsLt6 : ε < 1 / 5) (hK : 1 ≤ K)
    (hA : StatementData.AbcInequalityAt ε K) {W : WeierstrassCurve ℤ} {Λ : PeriodPair} {Ω : ℝ} (hΔ : W.Δ ≠ 0)
    (hMinimal35 : ImportedIsGloballyMinimal W) (hg₂ : Λ.g₂ = (W.c₄ : ℂ) / 12) (hg₃ : Λ.g₃ = (W.c₆ : ℂ) / 216)
    (hOmegaDef4 : (∃ ω ∈ Λ.lattice, ω ≠ 0 ∧ Ω = ‖ω‖) ∨
      Ω = 2 * ∫ x in {x : ℝ | 0 < 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆},
        (Real.sqrt (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆))⁻¹) :
    1 ≤ 3 * importedSizeRoot ε K (curveWeightedRadical W) * Ω := by
  set S := invariantSize (W.map (Int.castRingHom ℂ)) with hS
  have hS0 : 0 < S := invariant_size_pos_of_discr_ne_zero4 W hΔ
  have hSRootLe : S ^ (1 / 12 : ℝ) ≤ importedSizeRoot ε K (curveWeightedRadical W) := hSA ε K hε hEpsLt6 hK hA W hΔ hMinimal35
  have hinv : S ^ (1 / 12 : ℝ) * S ^ (-(1 / 12 : ℝ)) = 1 := by
    rw [← Real.rpow_add hS0]; norm_num
  have hpos : 0 < S ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos hS0 _
  have hOmegaLower : (1 / 3) * S ^ (-(1 / 12 : ℝ)) ≤ Ω := by
    rcases hOmegaDef4 with ⟨ω, hω, hOmegaSpec, rfl⟩ | hOmegaDef4
    · have hL : IsCompatiblePeriodPair (W.map (Int.castRingHom ℂ)) Λ := by
        refine ⟨?_, ?_⟩
        · rw [hg₂, WeierstrassCurve.map_c₄, eq_intCast]
        · rw [hg₃, WeierstrassCurve.map_c₆, eq_intCast]
      have h1 := hSP _ Λ hL ω hω hOmegaSpec
      have h2 : 0 ≤ S ^ (-(1 / 12 : ℝ)) := (Real.rpow_pos_of_pos hS0 _).le
      linarith
    · have hDiscNe : (W.map (Int.castRingHom ℝ)).Δ ≠ 0 := by
        rw [WeierstrassCurve.map_Δ, eq_intCast]; exact_mod_cast hΔ
      have h1 := hRealPeriod6 _ hDiscNe
      rw [← invariant_size_eq_max_real_invariants2] at h1
      have h2 : realPeriod (W.map (Int.castRingHom ℝ)) = Ω := by
        rw [hOmegaDef4]
        simp only [realPeriod, importedTwoCubic, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
          WeierstrassCurve.map_b₆, eq_intCast]
      rw [h2] at h1
      exact h1
  have hOmegaPos2 : 0 < Ω := lt_of_lt_of_le (by positivity) hOmegaLower
  calc (1 : ℝ) = 3 * S ^ (1 / 12 : ℝ) * ((1 / 3) * S ^ (-(1 / 12 : ℝ))) := by
        rw [show 3 * S ^ (1 / 12 : ℝ) * ((1 / 3) * S ^ (-(1 / 12 : ℝ))) =
          S ^ (1 / 12 : ℝ) * S ^ (-(1 / 12 : ℝ)) by ring, hinv]
    _ ≤ 3 * S ^ (1 / 12 : ℝ) * Ω := by gcongr
    _ ≤ 3 * importedSizeRoot ε K (curveWeightedRadical W) * Ω := by gcongr

private theorem le_mul_of_scaled_period_bound {D X B R Ω : ℝ} (hD : D ≤ X) (hX : 0 ≤ X) (hB : 3 * X ≤ B)
    (h3 : 1 ≤ 3 * R * Ω) : D ≤ B * R * Ω := by
  have hROmegaNonneg : 0 ≤ R * Ω := by nlinarith
  calc D ≤ X := hD
    _ ≤ X * (3 * R * Ω) := le_mul_of_one_le_right hX h3
    _ = (3 * X) * (R * Ω) := by ring
    _ ≤ B * (R * Ω) := mul_le_mul_of_nonneg_right hB hROmegaNonneg
    _ = B * R * Ω := by ring

private theorem absorb_level_factor_into_million {c e T : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T) (he : e ≤ 110592 * T) :
    3 * (c * e) ≤ 10 ^ 6 * c * T := by
  nlinarith [mul_le_mul_of_nonneg_left he hc, mul_nonneg hc hT]

private theorem iterated_deriv_eq_of_half_plane_eq {L G : ℂ → ℂ} {σ : ℝ} (hσ : σ < 1)
    (hLEqG2 : Set.EqOn L G {s : ℂ | σ < s.re}) (r : ℕ) :
    iteratedDeriv r L 1 = iteratedDeriv r G 1 := by
  have hU : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h1 : (1 : ℂ) ∈ {s : ℂ | σ < s.re} := by
    change σ < (1 : ℂ).re
    simpa using hσ
  have hEqNearOne : L =ᶠ[𝓝 1] G := by
    filter_upwards [hU.mem_nhds h1] with s hs using hLEqG2 hs
  exact hEqNearOne.iteratedDeriv_eq r

private theorem exists_continuation_and_level_bound (hMinLevel2 : MinimalLevelOfFrickeEigenform) (hMinLevelDvd3 : MinimalLevelDividesWeightedRadicalMul)
    (hMellin5 : CuspFormMellinContinuation) (hLE : WeierstrassLFunction) (hCB : WeierstrassCoefficientBound)
    {W : WeierstrassCurve ℤ} {M : ℕ} {f : CuspForm (Gamma0 M) 2} {w : ℤ} {σ : ℝ} {L : ℂ → ℂ}
    (hΔ : W.Δ ≠ 0) (hMinimal35 : ImportedIsGloballyMinimal W) (hM : 1 ≤ M)
    (hf : ∀ n : ℕ, (qExpansion 1 f).coeff n = (((W.baseChange ℚ).LFunction n : ℤ) : ℂ))
    (hw : w = 1 ∨ w = -1) (hfr : ∀ τ τ' : UpperHalfPlane, (M : ℂ) * (τ : ℂ) * (τ' : ℂ) = -1 →
      f τ' = (w : ℂ) * (M : ℂ) * (τ : ℂ) ^ 2 * f τ)
    (hσ : σ < 1) (hL : DifferentiableOn ℂ L {s : ℂ | σ < s.re})
    (hLAgree2 : ∀ s : ℂ, 3 / 2 < s.re → L s = (W.baseChange ℚ).LSeries s) :
    ∃ G : ℂ → ℂ, IsEntireLSeriesContinuation (W.baseChange ℚ).LFunction G ∧
      Set.EqOn L G {s : ℂ | σ < s.re} ∧ satisfiesDivisorSqrtBound (W.baseChange ℚ).LFunction ∧
      (W.baseChange ℚ).LFunction 1 = 1 ∧ IsFrickeEigenform f ∧
      (M : ℝ) ≤ 110592 * (curveWeightedRadical W : ℝ) := by
  set a : ℕ → ℤ := ⇑(W.baseChange ℚ).LFunction with ha
  have hE : satisfiesWeierstrassRecurrence W a := hLE W hΔ hMinimal35
  have hR : satisfiesDivisorSqrtBound a := hCB W a hE
  have hFSpec : hasIntegralQCoefficients f a := hf
  have hFricke4 : IsFrickeEigenform f := by
    rcases hw with rfl | rfl
    · exact ⟨1, fun τ τ' h => by simpa using hfr τ τ' h⟩
    · exact ⟨-1, fun τ τ' h => by simpa using hfr τ τ' h⟩
  have hCoeffBound2 : IsMinimalCuspLevel a M := hMinLevel2 M f a hM hFSpec (by rw [hE.2.1]; norm_num) hFricke4
  have hdvd : M ∣ 2 ^ 12 * 3 ^ 3 * curveWeightedRadical W := hMinLevelDvd3 W a M hΔ hE hCoeffBound2
  have hMLe : M ≤ 110592 * curveWeightedRadical W := by
    have hpos : 0 < 2 ^ 12 * 3 ^ 3 * curveWeightedRadical W :=
      Nat.mul_pos (by norm_num) (one_le_curve_weighted_radical W)
    have := Nat.le_of_dvd hpos hdvd
    norm_num at this ⊢; exact this
  obtain ⟨G, hG⟩ := (hMellin5 M f a hM hFSpec).1
  refine ⟨G, hG, eq_on_half_plane_of_continuation hG hL hLAgree2 hσ, hR, hE.2.1, hFricke4, ?_⟩
  exact_mod_cast hMLe

public theorem assemble_radical_derivative_bounds : LDerivativeBoundChain := by
  intro hSetup hAuxBound hPeriod hSA hRealPeriod6 hSP hMinLevel2 hMinLevelDvd3 hMellin5 hLE hCB ε K hε hEpsLt6 hK hA r
  constructor
  · intro W Λ M f w σ L Ω hΔ hMinimal35 hg₂ hg₃ hM hf hw hfr hσ hL hLAgree2 _ hOmegaDef4
    obtain ⟨G, hG, hLEqG2, hR, hLevelEq4, hFricke4, hMN⟩ :=
      exists_continuation_and_level_bound hMinLevel2 hMinLevelDvd3 hMellin5 hLE hCB hΔ hMinimal35 hM hf hw hfr hσ hL hLAgree2
    have h3 := one_le_scaled_size_root_mul_period hSA hRealPeriod6 hSP hε hEpsLt6 hK hA hΔ hMinimal35 hg₂ hg₃ hOmegaDef4
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hN1 : (1 : ℝ) ≤ (curveWeightedRadical W : ℝ) := by exact_mod_cast one_le_curve_weighted_radical W
    have hX := hSetup r M f _ G hM hf hR hG hFricke4
    have hOnePlusLogNonneg : 0 ≤ 1 + Real.log M := by linarith [Real.log_nonneg hM1]
    have hLogCompare := one_add_log_le_of_level_bound hM1 hN1 hMN
    have hq := fourth_root_le_of_level_bound (by positivity) (by positivity) hMN
    have h13 : 0 ≤ 13 + Real.log (curveWeightedRadical W) := by linarith [Real.log_nonneg hN1]
    have e1 : (M : ℝ) ^ (1 / 4 : ℝ) * (1 + Real.log M) ^ (r + 1) ≤
        (19 * (curveWeightedRadical W : ℝ) ^ (1 / 4 : ℝ)) * (13 + Real.log (curveWeightedRadical W)) ^ (r + 1) :=
      mul_le_mul hq (pow_le_pow_left₀ hOnePlusLogNonneg hLogCompare _) (pow_nonneg hOnePlusLogNonneg _) (by positivity)
    have hP : 0 ≤ (r.factorial : ℝ) * 4 ^ r * (13 + Real.log (curveWeightedRadical W)) ^ (r + 1) *
        (curveWeightedRadical W : ℝ) ^ (1 / 4 : ℝ) :=
      mul_nonneg (mul_nonneg (by positivity) (pow_nonneg h13 _)) (by positivity)
    have hB : 3 * ((r.factorial : ℝ) * 10 ^ 4 * 4 ^ r * (M : ℝ) ^ (1 / 4 : ℝ) *
        (1 + Real.log M) ^ (r + 1)) ≤ 10 ^ 6 * r.factorial * 4 ^ r *
          (13 + Real.log (curveWeightedRadical W)) ^ (r + 1) * (curveWeightedRadical W : ℝ) ^ (1 / 4 : ℝ) := by
      calc 3 * ((r.factorial : ℝ) * 10 ^ 4 * 4 ^ r * (M : ℝ) ^ (1 / 4 : ℝ) *
            (1 + Real.log M) ^ (r + 1)) =
            (3 * ((r.factorial : ℝ) * 10 ^ 4 * 4 ^ r)) *
              ((M : ℝ) ^ (1 / 4 : ℝ) * (1 + Real.log M) ^ (r + 1)) := by ring
        _ ≤ (3 * ((r.factorial : ℝ) * 10 ^ 4 * 4 ^ r)) *
              ((19 * (curveWeightedRadical W : ℝ) ^ (1 / 4 : ℝ)) *
                (13 + Real.log (curveWeightedRadical W)) ^ (r + 1)) :=
          mul_le_mul_of_nonneg_left e1 (by positivity)
        _ = 570000 * ((r.factorial : ℝ) * 4 ^ r * (13 + Real.log (curveWeightedRadical W)) ^ (r + 1) *
              (curveWeightedRadical W : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ ≤ 10 ^ 6 * ((r.factorial : ℝ) * 4 ^ r * (13 + Real.log (curveWeightedRadical W)) ^ (r + 1) *
              (curveWeightedRadical W : ℝ) ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) hP
        _ = _ := by ring
    rw [iterated_deriv_eq_of_half_plane_eq hσ hLEqG2 r]
    exact le_mul_of_scaled_period_bound hX (by positivity) hB h3
  · intro n W Λ M f w σ L Ω hΔ hMinimal35 hg₂ hg₃ hM hf hw hfr hσ hL hLAgree2 hOmegaBound hOmegaDef4
    obtain ⟨G, hG, hLEqG2, hR, hLevelEq4, hFricke4, hMN⟩ :=
      exists_continuation_and_level_bound hMinLevel2 hMinLevelDvd3 hMellin5 hLE hCB hΔ hMinimal35 hM hf hw hfr hσ hL hLAgree2
    have h3 := one_le_scaled_size_root_mul_period hSA hRealPeriod6 hSP hε hEpsLt6 hK hA hΔ hMinimal35 hg₂ hg₃ hOmegaDef4
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hGNe : ∀ s : ℂ, 1 < s.re → G s ≠ 0 := fun s hs => by
      rw [← hLEqG2 (show σ < s.re by linarith)]
      exact hOmegaBound s hs
    have hX := hPeriod r n G (Real.log M) (Real.log_nonneg hM1) hG.1 hGNe
      (lseries_norm_sub_one_le_half _ G hLevelEq4 hR hG) (hAuxBound M f _ G hM hf hR hG)
    have hBoundN := exp_log_div_le_of_level_bound hM1 (Nat.cast_nonneg (curveWeightedRadical W)) hMN n
    have hB := absorb_level_factor_into_million (Nat.cast_nonneg (zeroFreeDerivativeConstant r n))
      (by positivity) hBoundN
    rw [iterated_deriv_eq_of_half_plane_eq hσ hLEqG2 r]
    exact le_mul_of_scaled_period_bound hX (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) hB h3

end ArithmeticResults
