/- Reading edition
Collects coefficient facts for power series viewed as Laurent series and derives the
valuation data bound from the logarithmic derivative slope bound via holomorphic quotients
near zero.
-/

import P.Curves.M.MonomialDominanceSlopeBound
import P.GeometricBounds.C.ChainRuleForLaurentAutomorphisms

namespace ArithmeticCore.SmoothCurveData.ShiftChainCondition
open MilnorWood2 Metric IntermediateField
open LaurentSeries (derivative)
open scoped LaurentSeries

private lemma ofPowerSeries_coeff_neg2 (p : PowerSeries ℂ) {n : ℤ} (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ ℂ p).coeff n = 0 := by
  have := PowerSeries.coeff_coe (f := p) n
  rw [ite_eq_left hn] at this
  exact this

private lemma coeff_zero_of_power_series (p : PowerSeries ℂ) :
    (HahnSeries.ofPowerSeries ℤ ℂ p).coeff 0 = PowerSeries.constantCoeff p := by
  have := LaurentSeries.coeff_coe_powerSeries p 0
  simpa using this

private lemma ofPowerSeries_mk_coeff (x : ℂ⸨X⸩) (hx : ∀ n < 0, x.coeff n = 0) :
    HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk fun k => x.coeff k) = x := by
  ext n
  have := PowerSeries.coeff_coe (f := PowerSeries.mk fun k : ℕ => x.coeff k) n
  refine this.trans ?_
  split_ifs with hn
  · exact (hx n hn).symm
  · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.mp hn)]

private lemma single_pow_mul_coeff (k : ℕ) (f : ℂ⸨X⸩) (n : ℤ) :
    (HahnSeries.single (1 : ℤ) (1 : ℂ) ^ k * f).coeff n = f.coeff (n - k) := by
  rw [HahnSeries.single_pow, HahnSeries.coeff_single_mul, one_pow, one_mul, nsmul_one]

private lemma algebraMap_coeff (r : ℂ) (n : ℤ) : (algebraMap ℂ ℂ⸨X⸩ r).coeff n = if n = 0 then r else 0 := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single]
  by_cases hn : n = 0 <;> simp [hn]

private lemma has_sum_single_one (s : ℂ) :
    HasSum (fun n : ℤ => (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff n * s ^ n) s := by
  have h : (fun n : ℤ => (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff n * s ^ n) = fun n => if n = 1 then s else 0 := by
    ext n
    rw [HahnSeries.coeff_single]
    split_ifs with hn <;> simp [hn]
  rw [h]
  exact hasSum_ite_eq 1 s

private lemma exists_holomorphic_quotient_at_zero {B : Subalgebra ℂ ℂ⸨X⸩} {ev : ℂ → B →ₐ[ℂ] ℂ} (hB : IsConvergentLaurentModel B ev) {k : ℕ} (hk : 0 < k)
    {η : ℂ⸨X⸩} (hη : IsRegularAfterClearing B k η) : ∃ (Q H : B) (h : ℂ → ℂ), H.1 = Q.1 * η ∧
      DifferentiableOn ℂ h (Metric.ball 0 (1 / 50)) ∧ h 0 = η.coeff 0 ∧
      ∀ s, 0 < ‖s‖ → ‖s‖ < 1 / 50 → ev s Q ≠ 0 ∧ h s = ev s H / ev s Q := by
  obtain ⟨hneg, y, n, N, c, hy, hc, hEtaEq⟩ := hη
  set xSeries : ℂ⸨X⸩ := HahnSeries.single (1 : ℤ) (1 : ℂ) with hXs
  have hX : xSeries ∈ B := hB.1 _ fun k => by
    show ‖xSeries.coeff k‖ ≤ 1
    rw [hXs, HahnSeries.coeff_single]
    split_ifs <;> simp
  let xElem : B := ⟨xSeries, hX⟩
  let yElem : B := ⟨y, hB.1 y hy.2⟩
  set K := k * n * N with hK
  let denominator : B := xElem ^ K * (∏ i, (yElem - algebraMap ℂ B (c i))) ^ N
  let S : Fin n → ℂ⸨X⸩ := fun i => xSeries ^ k * (y - algebraMap ℂ ℂ⸨X⸩ (c i))
  have hCoeffNeg : ∀ i, ∀ l < 0, (S i).coeff l = 0 := by
    intro i l hl
    simp only [S]
    rw [single_pow_mul_coeff, HahnSeries.coeff_sub, algebraMap_coeff, ite_eq_right (by omega), hy.1.2 _ (by omega),
      sub_zero]
  have hS0 : ∀ i, (S i).coeff 0 = 1 := by
    intro i
    simp only [S]
    rw [single_pow_mul_coeff, HahnSeries.coeff_sub, algebraMap_coeff, ite_eq_right (by omega), zero_sub, hy.1.1, sub_zero]
  let p : Fin n → PowerSeries ℂ := fun i => PowerSeries.mk fun k => (S i).coeff k
  have hp : ∀ i, HahnSeries.ofPowerSeries ℤ ℂ (p i) = S i := fun i => ofPowerSeries_mk_coeff _ (hCoeffNeg i)
  have hp0 : ∀ i, PowerSeries.constantCoeff (p i) = 1 := fun i => by
    rw [← coeff_zero_of_power_series, hp, hS0]
  let etaSeries : PowerSeries ℂ := PowerSeries.mk fun k => η.coeff k
  have hOfPowerSeries : HahnSeries.ofPowerSeries ℤ ℂ etaSeries = η := ofPowerSeries_mk_coeff _ hneg
  have hQ : (denominator : ℂ⸨X⸩) = HahnSeries.ofPowerSeries ℤ ℂ ((∏ i, p i) ^ N) := by
    rw [map_pow, map_prod]
    simp only [hp, S, denominator, xElem, yElem]
    push_cast
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul,
      ← pow_mul, hK, mul_assoc k n N]
  have hDenCoeffZero : (denominator : ℂ⸨X⸩).coeff 0 = 1 := by
    rw [hQ, coeff_zero_of_power_series, map_pow, map_prod]
    simp [hp0]
  let numerator : B := xElem ^ K * ⟨_, hEtaEq⟩
  have hNumEq : (numerator : ℂ⸨X⸩) = (denominator : ℂ⸨X⸩) * η := by
    simp only [numerator, denominator, xElem, yElem]
    push_cast
    ring
  have hNumOfPowerSeries : (numerator : ℂ⸨X⸩) = HahnSeries.ofPowerSeries ℤ ℂ ((∏ i, p i) ^ N * etaSeries) := by
    rw [hNumEq, hQ, map_mul, hOfPowerSeries]
  have hNumCoeffZero : (numerator : ℂ⸨X⸩).coeff 0 = η.coeff 0 := by
    rw [hNumOfPowerSeries, coeff_zero_of_power_series, map_mul, ← coeff_zero_of_power_series, ← coeff_zero_of_power_series, ← hQ,
      hDenCoeffZero, hOfPowerSeries, one_mul]
  have hDenNeZero : ∀ s, 0 < ‖s‖ → ‖s‖ < 1 / 50 → ev s denominator ≠ 0 := by
    intro s h0 hs
    have hEvX : ev s xElem = s := ((hB.2.2 xElem).1 s (mem_punctured_ball_of_small h0 hs)).unique (has_sum_single_one s)
    simp only [denominator, map_mul, map_pow, map_prod, map_sub, AlgHom.commutes, hEvX]
    refine mul_ne_zero (pow_ne_zero _ (norm_pos_iff.mp h0))
      (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr fun h => ?_))
    have h1 := (IsNormalizedPole.size hB (Y := yElem) hy h0 hs).1
    have hNormPowLe : ‖s‖ ^ k ≤ ‖s‖ := pow_le_of_le_one (norm_nonneg _) (by linarith) (by omega)
    rw [h] at h1
    have := mul_le_mul_of_nonneg_left (hc i) (pow_nonneg (norm_nonneg s) k)
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
    linarith
  have hf₁ := (hB.2.2 numerator).2.2.2 (fun k hk => by rw [hNumOfPowerSeries]; exact ofPowerSeries_coeff_neg2 _ hk)
  have hf₂ := (hB.2.2 denominator).2.2.2 (fun k hk => by rw [hQ]; exact ofPowerSeries_coeff_neg2 _ hk)
  let f₁ : ℂ → ℂ := Function.update (ev · numerator) 0 ((numerator : ℂ⸨X⸩).coeff 0)
  let f₂ : ℂ → ℂ := Function.update (ev · denominator) 0 ((denominator : ℂ⸨X⸩).coeff 0)
  have hF2NeZero : ∀ s ∈ Metric.ball (0 : ℂ) (1 / 50), f₂ s ≠ 0 := by
    intro s hs
    by_cases h0 : s = 0
    · subst h0
      simp only [f₂, Function.update_self, hDenCoeffZero]
      exact one_ne_zero
    · simp only [f₂, Function.update_of_ne h0]
      exact hDenNeZero s (norm_pos_iff.mpr h0) (mem_ball_zero_iff.mp hs)
  have hsub : Metric.ball (0 : ℂ) (1 / 50) ⊆ Metric.ball 0 1 := ball_subset_ball (by norm_num)
  refine ⟨denominator, numerator, fun s => f₁ s / f₂ s, hNumEq, (hf₁.mono hsub).div (hf₂.mono hsub) hF2NeZero, ?_, fun s h0 hs =>
    ⟨hDenNeZero s h0 hs, ?_⟩⟩
  · simp only [f₁, f₂, Function.update_self, hDenCoeffZero, hNumCoeffZero, div_one]
  · simp only [f₁, f₂, Function.update_of_ne (norm_pos_iff.mp h0)]

private lemma exists_specialization_off_countable_set {B : Subalgebra ℂ ℂ⸨X⸩} {ev : ℂ → B →ₐ[ℂ] ℂ} (hB : IsConvergentLaurentModel B ev) {L : Type} [Field L]
    [Countable L] (Θ : L →+* ℂ⸨X⸩) (hΘ : ∀ f, ∃ a b : B, b ≠ 0 ∧ b.1 * Θ f = a.1) : ∃ S : Set ℂ, S.Countable ∧
      ∀ s ∈ Metric.ball (0 : ℂ) 1 \ {0}, s ∉ S → ∃ χ : L →+* ℂ, ∀ f (a b : B), b.1 * Θ f = a.1 → ev s b * χ f = ev s a := by
  choose a b hb hab using hΘ
  refine ⟨_, Set.countable_iUnion fun f => (hB.2.2 (b f)).2.2.1 (hb f), fun s hs hS => ?_⟩
  have ne : ∀ f, ev s (b f) ≠ 0 := fun f h => hS (Set.mem_iUnion.mpr ⟨f, hs, h⟩)
  obtain ⟨χ, key⟩ : ∃ χ : L → ℂ, ∀ f (a b : B), b.1 * Θ f = a.1 → ev s b * χ f = ev s a := by
    refine ⟨fun f => ev s (a f) / ev s (b f), fun f a' b' h => ?_⟩
    have e : b' * a f = a' * b f := Subtype.ext (by
      push_cast
      rw [← h, ← hab]
      ring)
    rw [← mul_div_assoc, ← map_mul, e, map_mul, mul_div_cancel_right₀ _ (ne f)]
  refine ⟨⟨⟨⟨χ, by simpa using key 1 1 1 (by simp)⟩, fun f g => ?_⟩, by simpa using key 0 0 1 (by simp), fun f g => ?_⟩,
    key⟩
  · have h := key (f * g) (a f * a g) (b f * b g) (by
      push_cast
      rw [← hab, ← hab, map_mul]
      ring)
    rw [map_mul, map_mul, ← key f _ _ (hab f), ← key g _ _ (hab g)] at h
    exact mul_left_cancel₀ (mul_ne_zero (ne f) (ne g)) (h.trans (by ring))
  · have h := key (f + g) (a f * b g + a g * b f) (b f * b g) (by
      push_cast
      rw [← hab, ← hab, map_add]
      ring)
    rw [map_add, map_mul, map_mul, map_mul, ← key f _ _ (hab f), ← key g _ _ (hab g)] at h
    exact mul_left_cancel₀ (mul_ne_zero (ne f) (ne g)) (h.trans (by ring))

theorem valuation_data_of_slope_bound : ValuationDataStep := by
  classical
  intro slope k D M m N hk
  obtain ⟨c, slope⟩ := slope k D (M + M) hk
  refine ⟨max 1 (N * (c + c) ^ m), le_max_left _ _, ?_⟩
  intro B ev y z η L _ _ Θ Z hB hy hz hΘ hη hLBound hx hχ
  refine le_max_of_le_right ?_
  obtain ⟨Q, H, h, hH, hd, h0, hh⟩ := exists_holomorphic_quotient_at_zero hB hk hη
  choose! p q hpq using fun x (h : x ∈ Z) => (hx x h).2.1
  obtain ⟨r, ⟨hrPos, hr⟩, slope⟩ := slope B ev y z (Z.image p ∪ Z.image q) hB hy hz
    ((Finset.card_union_le _ _).trans (add_le_add (Finset.card_image_le.trans hLBound) (Finset.card_image_le.trans hLBound)))
  lift y to B using hB.1 y hy.2
  lift z to B using hB.1 z hz.2
  obtain ⟨S, hS, hSSpec⟩ := exists_specialization_off_countable_set hB Θ fun f => by
    have sub : Algebra.adjoin ℂ {y.1, z.1} ≤ B := Algebra.adjoin_le (Set.pair_subset y.2 z.2)
    obtain ⟨a, ha, b, hb, e⟩ := mem_adjoin_iff_div.mp (hΘ f)
    by_cases hbZero8 : b = 0
    · exact ⟨0, 1, one_ne_zero, by simp [e, hbZero8]⟩
    · exact ⟨⟨a, sub ha⟩, ⟨b, sub hb⟩, fun h => hbZero8 (congrArg Subtype.val h), by
        rw [e]
        exact mul_div_cancel₀ _ hbZero8⟩
  have good : ∀ s, ‖s‖ = r → s ∉ S → ‖h s‖ ≤ N * (c + c) ^ m := by
    intro s hs hsS
    obtain ⟨hQ, e⟩ := hh s (by linarith) (by linarith)
    obtain ⟨χ, key⟩ := hSSpec s (mem_punctured_ball_of_small (by linarith) (by linarith)) hsS
    obtain ⟨x, hxMem, hle⟩ := hχ χ fun f a hf => by
      simpa using key f (algebraMap ℂ B a) 1 (by rw [hf]; simp)
    obtain ⟨hu, -, hxBound⟩ := hx x hxMem
    obtain ⟨hPairingNeZero, hUAux⟩ := hpq x hxMem
    obtain ⟨P, hP⟩ : ∃ P : B, P.1 = evalBivariateSum2 y.1 z.1 (p x) := ⟨_, coe_sum_monomials_eq y z _⟩
    obtain ⟨A, hA⟩ : ∃ A : B, A.1 = evalBivariateSum2 y.1 z.1 (q x) := ⟨_, coe_sum_monomials_eq y z _⟩
    obtain ⟨P', hP', -⟩ := (hB.2.2 P).2.1
    obtain ⟨A', hA', -⟩ := (hB.2.2 A).2.1
    have hSlopeP := fun h0 => slope (p x) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hxMem)) h0 P P' hP hP' s hs
    have hSlopeQ := fun h0 => slope (q x) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hxMem)) h0 A A' hA hA' s hs
    rw [← hP, ← hA] at hUAux
    have hANeZero : A.1 ≠ 0 := fun h0 => by
      have e₁ : A = 0 := Subtype.ext h0
      have e₂ : P = 0 := Subtype.ext (by rw [← hUAux, h0, mul_zero]; rfl)
      exact hPairingNeZero.elim (fun h => (hSlopeP h).1 (by rw [e₂, map_zero])) fun h => (hSlopeQ h).1 (by rw [e₁, map_zero])
    have P0 : P.1 ≠ 0 := hUAux ▸ mul_ne_zero hu hANeZero
    obtain ⟨hCoordFst, hCoordSnd⟩ := hSlopeP fun h => P0 (by simp [hP, h, evalBivariateSum2])
    obtain ⟨hCoordFstA, hCoordA⟩ := hSlopeQ fun h => hANeZero (by simp [hA, h, evalBivariateSum2])
    have log : derivative ℂ x.1 / x.1 * (P.1 * A.1) = P'.1 * A.1 - P.1 * A'.1 := by
      rw [hP', hA', ← hUAux, Approximation3.AuxiliaryBounds3.LaurentDerivativeCompatibility.derivative_mul4]
      field_simp
      ring
    have rel := key x.2 (H * (P * A) ^ m) (Q * (P' * A - P * A') ^ m) (by
      push_cast
      rw [← log, hH, hxBound, mul_pow]
      ring)
    simp only [map_mul, map_pow, map_sub] at rel
    have val : h s = χ x.2 * (ev s P' / ev s P - ev s A' / ev s A) ^ m := by
      rw [e, div_sub_div _ _ hCoordFst hCoordFstA, div_pow, ← mul_div_assoc,
        div_eq_div_iff hQ (pow_ne_zero _ (mul_ne_zero hCoordFst hCoordFstA)), ← rel]
      ring
    rw [val, norm_mul, norm_pow]
    have hDiffBound : ‖ev s P' / ev s P - ev s A' / ev s A‖ ≤ c + c := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rwa [norm_div, div_le_iff₀ (norm_pos_iff.mpr hCoordFst)]
      · rwa [norm_div, div_le_iff₀ (norm_pos_iff.mpr hCoordFstA)]
    gcongr
  have nm : ∀ θ, ‖circleMap 0 r θ‖ = r := fun θ => by rw [norm_circleMap_zero, abs_of_pos hrPos]
  have cont : Continuous fun θ => ‖h (circleMap 0 r θ)‖ :=
    (hd.continuousOn.comp_continuous (continuous_circleMap 0 r) fun θ => mem_ball_zero_iff.mpr (by rwa [nm])).norm
  have all : ∀ θ, ‖h (circleMap 0 r θ)‖ ≤ N * (c + c) ^ m := fun θ =>
    closure_minimal (fun θ hθ => good _ (nm θ) hθ) (isClosed_le cont continuous_const)
      ((hS.preimage_circleMap 0 hrPos.ne').dense_compl ℝ θ)
  rw [← h0]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hd.diffContOnCl_ball (closedBall_subset_ball hr)) (fun s hs => ?_) (subset_closure (mem_ball_self hrPos))
  rw [frontier_ball _ hrPos.ne', ← abs_of_pos hrPos, ← range_circleMap] at hs
  obtain ⟨θ, rfl⟩ := hs
  exact all θ

end ArithmeticCore.SmoothCurveData.ShiftChainCondition
