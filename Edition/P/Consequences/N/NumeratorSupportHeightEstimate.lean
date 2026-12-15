/- Reading edition
Combines coordinate nonvanishing and growth estimates to bound a sum over finite places by
logarithmic numerator support, projective height and a discriminant term.
-/

module
public import P.Consequences.F.FrameLogJacobianAsTangentMinor
public import P.Consequences.H.HeightsOfNormalizedChartCoordinates
public import P.Consequences.F.FinitePlaceNumeratorSupport
public import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.P.PolynomialCoefficientNormEstimates
import P.Consequences.B.BoundedCotangentDataProperties

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

namespace Vojta
open ArithmeticCore.V.Vojta

variable {r : ℕ} {B : Finset (Fin (r + 1))}

private lemma chart_coordinate_ne_zero {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k] {θ : k}
    {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
    {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
    {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ} (chartData8 : ChartLift G θ ρ μ qs e z o B m₀) :
    z o ≠ 0 := by
  intro h0
  have hNotMem : (ChartVariable.coord2 o : ChartVariable r B) ∉ freeCoordinateVariables o := by
    simp [freeCoordinateVariables, ChartVariable.coord2]
  have h := chartData8.etale.1 _ fun h => hNotMem (chartData8.supportSub h)
  rw [chartData8.keep _ hNotMem] at h
  simp [augmentedEquations, ChartVariable.coord2, chartPoint, augmentedCoordinates2, h0] at h

private lemma frame_value_ne_zero_of_log_jacobian {k : Type} [Field k] [NumberField k] {Z : NormalizedFunctionField k r}
    {w : ChartVariable r B → Z.K} {F : Type} [Field F] {φ : ArithmeticCore.V.RationalPoint2 Z.K F}
    {I : Fin Z.n → ChartVariable r B} (h : specializedLogDerivativeDet Z w φ I ≠ 0) (t : Fin Z.n) :
    φ.val (w (I t)) ≠ 0 := by
  intro h0
  apply h
  unfold specializedLogDerivativeDet
  exact Matrix.det_eq_zero_of_column_eq_zero t fun j => by simp [h0]

private lemma degree_growth_terms_le_iterate {G : ℕ → ℕ} (hG : Good G) (m d : ℕ) :
    d * G^[2] m + (G^[2] m + 1) * d * G^[2] m +
        G^[2] m * (d * (G^[2] m + 1) + (G^[2] m + 1) * d * G^[2] m) ≤ G (G^[12] m + d) := by
  set K := G^[2] m
  set b := G^[12] m + d
  have hKLeIter : K ≤ G^[12] m := hG.iterate_growth_le_tower (by norm_num) le_rfl
  have hK : 1000 ≤ K := hG.thousand_le_iterate m
  have hd : d ≤ b + 2 := by omega
  have hK1 : K + 1 ≤ b + 2 := by omega
  have hK2 : K ≤ b + 2 := by omega
  have h5 : 5 ≤ b + 2 := by omega
  calc d * K + (K + 1) * d * K + K * (d * (K + 1) + (K + 1) * d * K)
        ≤ (b + 2) * (b + 2) + (b + 2) * (b + 2) * (b + 2) +
          (b + 2) * ((b + 2) * (b + 2) + (b + 2) * (b + 2) * (b + 2)) := by gcongr
    _ = (b + 2) ^ 2 + 2 * (b + 2) ^ 3 + (b + 2) ^ 4 := by ring
    _ ≤ (b + 2) ^ 4 + 2 * (b + 2) ^ 4 + (b + 2) ^ 4 :=
        Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_right (by omega) (by norm_num))
          (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by norm_num)))) le_rfl
    _ = 4 * (b + 2) ^ 4 := by ring
    _ ≤ (b + 2) * (b + 2) ^ 4 := Nat.mul_le_mul_right _ (by omega)
    _ = (b + 2) ^ 5 := by ring
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) h5
    _ ≤ G b := hG.2 b

open Classical in
theorem finite_place_sum_le_support_height {G : ℕ → ℕ} (hG : Good G) {g : ℕ} {k : Type} [Field k]
    [NumberField k] {θ : k} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : CotangentGenerators ρ) (hAdmissible70 : DataOfSize2 g θ ρ ω) {qs : MvPolynomial (Option (Fin (r + 1))) ℤ}
    (hq : Bounded2 g qs) {e : ℕ} (hs : (specialise2 θ qs).IsHomogeneous e) {F : Type} [Field F]
    [NumberField F] [Algebra k F] {z : Fin (r + 1) → F} (hEvalNe50 : aeval z (specialise2 θ qs) ≠ 0)
    {o : Fin (r + 1)} (hB : ∀ b, b ∈ B ↔ z b ≠ 0)
    {μ : MvPolynomial Unit ℤ} {m₀ : ℕ} (hm₀ : G g ≤ m₀) (chartData8 : ChartLift G θ ρ μ qs e z o B m₀)
    (hInduct9 : TangentMinorHeightBound G (growthValue G)) (φ : ArithmeticCore.V.RationalPoint2 chartData8.Z.K F)
    (hφ : ∀ i, chartData8.w i ∈ φ.A ∧ φ.val (chartData8.w i) = chartPoint θ qs e z o i)
    (hD : ∀ j i, chartData8.Z.D j (chartData8.w i) ∈ φ.A) (bv : AbsoluteValue F ℝ → Fin (r + 1))
    (hpos : ∀ v : AbsoluteValue F ℝ,
      0 < chartMinorSup chartData8.Z ω (aeval chartData8.Z.ξ (specialise2 θ qs)) e φ v (bv v))
    (placeIndex3 : AbsoluteValue F ℝ → Fin chartData8.Z.n → ChartVariable r B)
    (hI : ∀ v, specializedLogDerivativeDet chartData8.Z chartData8.w φ (placeIndex3 v) ≠ 0 ∧
      chartMinorSup chartData8.Z ω (aeval chartData8.Z.ξ (specialise2 θ qs)) e φ v (bv v) ≤
        (if IsNonarchimedean v then 1 else (G^[2] chartData8.m : ℝ)) *
          max 1 (v (algebraMap k F θ)) ^ (G^[2] chartData8.m) * v (specializedLogDerivativeDet chartData8.Z chartData8.w φ (placeIndex3 v)) ∧
      (∀ t, (∃ (l : Fin (r + 1)) (b' : B), b'.1 = bv v ∧
          (placeIndex3 v t = ChartVariable.differenceQuotient l b' ∨ placeIndex3 v t = ChartVariable.shift l b')) ∨
        ∃ b' : B, b'.1 = bv v ∧ placeIndex3 v t = ChartVariable.sectionRatio b') ∧
      (IsNonarchimedean v → v (algebraMap k F θ) ≤ 1 → ∀ t, v (φ.val (chartData8.w (placeIndex3 v t))) = 1 ∨
        ∃ b' : B, placeIndex3 v t = ChartVariable.sectionRatio b' ∧ v (φ.val (chartData8.w (placeIndex3 v t))) ≤ 1)) :
    ∑ v : InfinitePlace F,
        v.mult * Real.log (chartMinorSup chartData8.Z ω (aeval chartData8.Z.ξ (specialise2 θ qs)) e φ v.1 (bv v.1)) +
        ∑ᶠ w : FinitePlace F,
          Real.log (chartMinorSup chartData8.Z ω (aeval chartData8.Z.ξ (specialise2 θ qs)) e φ w.1 (bv w.1)) ≤
      logCoordinateRadical z (aeval z (specialise2 θ qs)) e +
        ((Fintype.card (ChartVariable r B) * (e + 2) : ℕ) : ℝ) / (tenfoldGrowth G chartData8.m + 1) * logHeight z +
        degreeAdjustedGrowthBound G chartData8.m (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  set d := finrank ℚ F
  set K := G^[2] chartData8.m
  set t := algebraMap k F θ
  set g' := tenfoldGrowth G chartData8.m
  have ho : z o ≠ 0 := chart_coordinate_ne_zero chartData8
  obtain ⟨μ', hMuPrimeNe, hMuSize, hMuPrimeSpec⟩ := hAdmissible70.exists_bounded_int_relation2
  have hH : logHeight₁ t ≤ d * g := logHeight_parameter_le_of_bounded hMuPrimeNe hMuSize hMuPrimeSpec F
  have hgm : g ≤ chartData8.m := ((hG.lowerTail g).le.trans hm₀).trans chartData8.hMZeroLe3
  have hMLeK : chartData8.m ≤ K := hG.le_growth_iterate 2 chartData8.m
  have hK1 : (1 : ℝ) ≤ K := by have := hG.thousand_le_iterate chartData8.m; exact_mod_cast (by omega : 1 ≤ K)
  have hMLeG : chartData8.m ≤ g' := hG.le_growth_iterate 10 chartData8.m
  obtain ⟨σ, ν, _, _, _, _, ρ', x', v', eqv, τ, hcard, hbdd, htan, hx', hNotExceptional, hJac⟩ :=
    exists_frame_log_jacobian_data hG ω hAdmissible70 hm₀ chartData8
  rcases hInduct9 g' σ ν ρ' (hcard.trans hMLeG) (fun i => Bounded2.mono hMLeG (hbdd i)) F x' v' htan
    with hex | hfr
  · refine absurd (Exceptional2.mono ?_ hex) hNotExceptional
    change G (G^[10] chartData8.m) ≤ G^[16] chartData8.m
    rw [← Function.iterate_succ_apply' G 10 chartData8.m]
    exact hG.iterate_growth_le_tower (by norm_num) le_rfl
  set J : AbsoluteValue F ℝ → F := fun v => specializedLogDerivativeDet chartData8.Z chartData8.w φ (placeIndex3 v)
  set Q : AbsoluteValue F ℝ → ℝ :=
    fun v => chartMinorSup chartData8.Z ω (aeval chartData8.Z.ξ (specialise2 θ qs)) e φ v (bv v)
  have hJEq : ∀ v, tangentLogMinor x' v' (fun s => eqv (placeIndex3 v (τ.symm s))) = J v :=
    fun v => (hJac φ hφ hD (placeIndex3 v)).symm
  have hf := hfr (fun v s => eqv (placeIndex3 v.1 (τ.symm s))) (fun w s => eqv (placeIndex3 w.1 (τ.symm s)))
    (fun v => by rw [hJEq]; exact (hI v.1).1) (fun w => by rw [hJEq]; exact (hI w.1).1)
  unfold ArithmeticCore.V.placeLogSum growthValue at hf
  simp only [hJEq] at hf
  set badPlace : FinitePlace F → Prop := fun w => ∃ i : σ, w (x' (eqv (placeIndex3 w.1 (τ.symm i)))) ≠ 1
  set badPlaceWeight : FinitePlace F → ℝ :=
    fun w => if badPlace w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0
  have hInfBound : ∀ v : InfinitePlace F,
      Real.log (Q v.1) ≤ Real.log (v.1 (J v.1)) + (Real.log K + K * Real.posLog (v.1 t)) := by
    intro v
    have hPos63 : 0 < v.1 (J v.1) := v.1.pos (hI v.1).1
    have hK' : (if IsNonarchimedean v.1 then 1 else (K : ℝ)) ≤ K := by
      split_ifs
      · exact hK1
      · exact le_rfl
    have h2 : Q v.1 ≤ K * max 1 (v.1 t) ^ K * v.1 (J v.1) :=
      (hI v.1).2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK'
        (by positivity)) (v.1.nonneg _))
    have hl := Real.log_le_log (hpos v.1) h2
    rw [Real.log_mul (by positivity) hPos63.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow, ← Real.posLog_eq_log_max_one (v.1.nonneg t)] at hl
    linarith
  have hFinBound : ∀ w : FinitePlace F,
      Real.log (Q w.1) ≤ Real.log (w.1 (J w.1)) + K * Real.posLog (w.1 t) := by
    intro w
    have hPos63 : 0 < w.1 (J w.1) := w.1.pos (hI w.1).1
    have h2 : Q w.1 ≤ max 1 (w.1 t) ^ K * w.1 (J w.1) := by
      have := (hI w.1).2.1
      have hna : IsNonarchimedean w.1 := FinitePlace.add_le w
      rwa [ite_eq_left hna, one_mul] at this
    have hl := Real.log_le_log (hpos w.1) h2
    rw [Real.log_mul (by positivity) hPos63.ne', Real.log_pow,
      ← Real.posLog_eq_log_max_one (w.1.nonneg t)] at hl
    linarith
  have hSuppFinite : (Function.support fun w : FinitePlace F => Real.log (Q w.1)).Finite := by
    refine finite_support_diagonal (fun w : FinitePlace F => bv w.1) (fun b w => Real.log
      (⨆ f : chartData8.Z.chartMinors (cotangentRows chartData8.Z ω) (aeval chartData8.Z.ξ (specialise2 θ qs)) e b,
        w (φ.val f))) fun w₀ => ?_
    refine finite_support_log_sup_abs _ _ ?_
    by_contra imported_bound_spec
    simp only [not_exists, not_and, not_not] at imported_bound_spec
    have h0 : Q w₀.1 ≤ 0 := Real.iSup_le (fun f => by simp [imported_bound_spec f f.2]) le_rfl
    exact absurd (hpos w₀.1) (not_lt.mpr h0)
  have hLogJSupportFinite : (Function.support fun w : FinitePlace F => Real.log (w (J w.1))).Finite :=
    finite_support_diagonal (fun w : FinitePlace F => placeIndex3 w.1)
      (fun I w => Real.log (w (specializedLogDerivativeDet chartData8.Z chartData8.w φ I)))
      fun w₀ => FinitePlaceExt.finite_support_log_abs _
  have hBadSupportFinite : (Function.support badPlaceWeight).Finite := by
    refine finite_support_diagonal (fun w : FinitePlace F => placeIndex3 w.1) (fun I w => if ∃ i : σ,
      w (x' (eqv (I (τ.symm i)))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)
      fun w₀ => ?_
    have hXNeZero : ∀ i : σ, x' (eqv (placeIndex3 w₀.1 (τ.symm i))) ≠ 0 := fun i => by
      rw [hx', ← (hφ _).2]
      exact frame_value_ne_zero_of_log_jacobian (hI w₀.1).1 _
    refine (Set.finite_iUnion fun i => FinitePlace.hasFiniteMulSupport (hXNeZero i)).subset
      fun w hw => ?_
    by_contra hout
    simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hout
    exact hw (by simp [hout])
  have hProdFormula := FinitePlaceExt.finite_support_pos_log_abs (F := F) t
  have hDiffSupportFinite :
      (Function.support fun w : FinitePlace F => Real.log (w (J w.1)) - badPlaceWeight w).Finite :=
    (hLogJSupportFinite.union hBadSupportFinite).subset (Function.support_sub _ _)
  have hPosLogSupportFinite : (Function.support fun w : FinitePlace F => (K : ℝ) * Real.posLog (w t)).Finite :=
    hProdFormula.subset fun w hw => right_ne_zero_of_mul hw
  have hFinSumLe : ∑ᶠ w : FinitePlace F, Real.log (Q w.1) ≤
      ∑ᶠ w : FinitePlace F, (Real.log (w (J w.1)) - badPlaceWeight w) +
        ∑ᶠ w : FinitePlace F, badPlaceWeight w + K * ∑ᶠ w : FinitePlace F, Real.posLog (w t) := by
    have hSumSupportFinite2 := (hDiffSupportFinite.union hBadSupportFinite).subset (Function.support_add _ _)
    rw [mul_finsum, ← finsum_add_distrib hDiffSupportFinite hBadSupportFinite, ← finsum_add_distrib hSumSupportFinite2 hPosLogSupportFinite]
    refine finsum_le_finsum hSuppFinite ((hSumSupportFinite2.union hPosLogSupportFinite).subset (Function.support_add _ _))
      fun w => ?_
    have := hFinBound w
    change Real.log (Q w.1) ≤
      Real.log (w.1 (J w.1)) - badPlaceWeight w + badPlaceWeight w + K * Real.posLog (w.1 t)
    linarith
  have hT : ∀ w : FinitePlace F, badPlace w → w t ≤ 1 →
      ∃ b, w (aeval z (specialise2 θ qs)) < w (z b) ^ e := by
    rintro w ⟨i, hi⟩ hwt
    have hXEq : x' (eqv (placeIndex3 w.1 (τ.symm i))) = φ.val (chartData8.w (placeIndex3 w.1 (τ.symm i))) := by
      rw [hx', (hφ _).2]
    rw [hXEq] at hi
    rcases (hI w.1).2.2.2 (FinitePlace.add_le w) hwt (τ.symm i) with h1 | ⟨b', hb', hle⟩
    · exact absurd h1 hi
    · have hlt : w.1 (φ.val (chartData8.w (placeIndex3 w.1 (τ.symm i)))) < 1 := lt_of_le_of_ne hle hi
      have hzb : z b'.1 ≠ 0 := (hB b'.1).mp b'.2
      rw [(hφ _).2, hb', chartPoint_section_eq θ hs ho b' hzb] at hlt
      refine ⟨b'.1, ?_⟩
      have hPowPos : 0 < w (z b'.1) ^ e := pow_pos (FinitePlace.pos_iff.mpr hzb) e
      change w (aeval z (specialise2 θ qs) / z b'.1 ^ e) < 1 at hlt
      rwa [map_div₀, map_pow, div_lt_one hPowPos] at hlt
  have hBadWeightLe : ∑ᶠ w : FinitePlace F, badPlaceWeight w ≤ logCoordinateRadical z (aeval z (specialise2 θ qs)) e +
      ∑ᶠ w : FinitePlace F, Real.posLog (w t) := by
    convert log_norm_sum_le_support_add_pos_log z hEvalNe50 e t badPlace hT
  have hInfSumLe : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Q v.1) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (J v.1)) +
        (d * Real.log K + K * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v t)) := by
    have hMultSum : ∑ v : InfinitePlace F, (v.mult : ℝ) = d := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    calc ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Q v.1)
        ≤ ∑ v : InfinitePlace F, ((v.mult : ℝ) * Real.log (v (J v.1)) +
            ((v.mult : ℝ) * Real.log K + K * ((v.mult : ℝ) * Real.posLog (v t)))) :=
          Finset.sum_le_sum fun v _ => by
            have := mul_le_mul_of_nonneg_left (hInfBound v) (Nat.cast_nonneg (α := ℝ) v.mult)
            change _ ≤ (v.mult : ℝ) *
              (Real.log (v.1 (J v.1)) + (Real.log K + K * Real.posLog (v.1 t))) at this
            change (v.mult : ℝ) * Real.log (Q v.1) ≤ (v.mult : ℝ) * Real.log (v.1 (J v.1)) +
              ((v.mult : ℝ) * Real.log K + K * ((v.mult : ℝ) * Real.posLog (v.1 t)))
            linarith
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hMultSum,
            ← Finset.mul_sum]
  have hhx : ∑ l, logHeight₁ (x' l) ≤ (Fintype.card (ChartVariable r B) : ℝ) *
      ((e + 1) * logHeight z + d * (g + 1) + (g + 1) * logHeight₁ t) := by
    rw [← Fintype.sum_equiv eqv (fun i => logHeight₁ (x' (eqv i))) _ (fun i => rfl)]
    calc ∑ i, logHeight₁ (x' (eqv i)) ≤ ∑ _i : ChartVariable r B,
          ((e + 1) * logHeight z + d * (g + 1) + (g + 1) * logHeight₁ t) :=
          Finset.sum_le_sum fun i _ => by rw [hx']; exact logHeight_chartPoint_le hq hs ho hB i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hf' : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (J v.1)) +
      ∑ᶠ w : FinitePlace F, (Real.log (w (J w.1)) - badPlaceWeight w) ≤
        1 / (g' + 1) * ∑ l, logHeight₁ (x' l) +
          (G (g' + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    convert hf using 4
    simp only [badPlaceWeight, badPlace]
    split_ifs <;> rfl
  have hLogHeightEq : logHeight₁ t = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v t) +
      ∑ᶠ w : FinitePlace F, Real.posLog (w t) := NumberField.logHeight₁_eq t
  have hInfNonneg : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v t) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have hFinNonneg : 0 ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w t) :=
    finsum_nonneg fun w => Real.posLog_nonneg
  have hL := log_abs_discr_nonneg15 F
  have hLogKLe : Real.log K ≤ K := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < K); linarith
  have hN : (Fintype.card (ChartVariable r B) : ℝ) ≤ K := by
    have : Fintype.card (ChartVariable r B) = Fintype.card (σ ⊕ ν) := Fintype.card_congr eqv
    exact_mod_cast (this ▸ hcard).trans hMLeK
  have hGLeK : (g : ℝ) ≤ K := by exact_mod_cast hgm.trans hMLeK
  have hDNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hZHeightNonneg := logHeight_nonneg z
  have hTHeightNonneg := zero_le_logHeight₁ t
  have hGMono : (G (g' + d) : ℝ) ≤ G (G^[12] chartData8.m + d) := by
    exact_mod_cast hG.1 (Nat.add_le_add_right (hG.iterate_growth_le_tower (by norm_num) le_rfl) d)
  have hconst : (d * K + (K + 1) * d * K + K * (d * (K + 1) + (K + 1) * d * K) : ℝ) ≤
      G (G^[12] chartData8.m + d) := by exact_mod_cast degree_growth_terms_le_iterate hG chartData8.m d
  have hGNonneg : (0 : ℝ) ≤ G (G^[12] chartData8.m + d) := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ 1 / (g' + 1) := by positivity
  have hc1 : 1 / ((g' : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg g' : (0 : ℝ) ≤ g')]
  have hX : (0 : ℝ) ≤ d * (g + 1) + (g + 1) * logHeight₁ t := by positivity
  have hsplit : 1 / ((g' : ℝ) + 1) * ((Fintype.card (ChartVariable r B) : ℝ) *
      ((e + 1) * logHeight z + d * (g + 1) + (g + 1) * logHeight₁ t)) =
      (Fintype.card (ChartVariable r B) * (e + 1)) / (g' + 1) * logHeight z +
        1 / ((g' : ℝ) + 1) *
          ((Fintype.card (ChartVariable r B) : ℝ) * (d * (g + 1) + (g + 1) * logHeight₁ t)) := by
    ring
  have hHeightTerm : (Fintype.card (ChartVariable r B) * (e + 1) : ℝ) / (g' + 1) * logHeight z ≤
      ((Fintype.card (ChartVariable r B) * (e + 2) : ℕ) : ℝ) / (g' + 1) * logHeight z := by
    push_cast
    gcongr
    linarith
  have hScaledLe : 1 / ((g' : ℝ) + 1) *
      ((Fintype.card (ChartVariable r B) : ℝ) * (d * (g + 1) + (g + 1) * logHeight₁ t)) ≤
      K * (d * (K + 1) + (K + 1) * d * K) := by
    calc _ ≤ 1 * ((Fintype.card (ChartVariable r B) : ℝ) * (d * (g + 1) + (g + 1) * logHeight₁ t)) :=
          mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ ≤ K * (d * (K + 1) + (K + 1) * (d * K)) := by
          rw [one_mul]
          gcongr
          nlinarith
      _ = _ := by ring
  have hCardNonneg3 : (0 : ℝ) ≤ Fintype.card (ChartVariable r B) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hhx hc0
  have hKHeightLe : (K : ℝ) * logHeight₁ t ≤ (K : ℝ) * (d * K) :=
    mul_le_mul_of_nonneg_left (hH.trans (by gcongr)) (by linarith)
  have hDLogLe : (d : ℝ) * Real.log K ≤ d * K := mul_le_mul_of_nonneg_left hLogKLe hDNonneg
  have hHK : logHeight₁ t ≤ d * K := hH.trans (by gcongr)
  have hDiscrLe : (G (g' + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      G (G^[12] chartData8.m + d) * (1 + Real.log |(discr F : ℝ)|) := by gcongr
  have hLeMulDiscr : (G (G^[12] chartData8.m + d) : ℝ) ≤ G (G^[12] chartData8.m + d) * (1 + Real.log |(discr F : ℝ)|) :=
    le_mul_of_one_le_right hGNonneg (by linarith)
  have hGrowthEq : (degreeAdjustedGrowthBound G chartData8.m d : ℝ) * (1 + Real.log |(discr F : ℝ)|) =
      G (G^[12] chartData8.m + d) * (1 + Real.log |(discr F : ℝ)|) +
        G (G^[12] chartData8.m + d) * (1 + Real.log |(discr F : ℝ)|) := by
    unfold degreeAdjustedGrowthBound; push_cast; ring
  have hRingEq : (K : ℝ) * (d * K) + d * K = (K + 1) * d * K := by ring
  have hKP : (K : ℝ) * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v t) +
      K * ∑ᶠ w : FinitePlace F, Real.posLog (w t) = K * logHeight₁ t := by rw [hLogHeightEq]; ring
  change ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Q v.1) +
    ∑ᶠ w : FinitePlace F, Real.log (Q w.1) ≤ _
  linarith [hInfSumLe, hFinSumLe, hBadWeightLe, hf', hLogHeightEq, hsplit, hmul, hHeightTerm, hScaledLe, hDiscrLe, hLeMulDiscr, hDLogLe, hKHeightLe, hHK,
    hconst, hGrowthEq, hRingEq, hKP]

end Vojta

end ArithmeticResults.GeneratedCotangent2
