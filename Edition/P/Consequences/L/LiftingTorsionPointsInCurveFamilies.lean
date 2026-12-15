/- Reading edition
Studies points of a Weierstrass curve over power series that reduce to given points at X =
0, shows this relation respects addition, doubling and small multiples, and assembles a
torsion-point lifting result for a twisted family.
-/

module
public import P.Consequences.S.SpecialJInvariantTorsionLifts
public import P.Consequences.P.PowerSeriesRootLiftingAndApproximation

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical

private lemma familyCurve_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ)
    (t : R) : (specialJFamily j₀ t).map f = specialJFamily j₀ (f t) := by
  unfold specialJFamily
  split_ifs <;> ext <;> simp [map_ofNat f]

private lemma discriminant_ne_zero_at_zero {K : Type} [Field K] [CharZero K] (j₀ : ℤ) :
    (specialJFamily j₀ (0 : K)).Δ ≠ 0 := by
  unfold specialJFamily
  split_ifs <;> simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private def IsReductionOf {K : Type} [Field K] (A : WeierstrassCurve K⟦X⟧)
    (P : (A.map (HahnSeries.ofPowerSeries ℤ K)).toAffine.Point)
    (Q : (A.map (constantCoeff : K⟦X⟧ →+* K)).toAffine.Point) : Prop :=
  ∃ (ξ η : K⟦X⟧)
    (h : (A.map (HahnSeries.ofPowerSeries ℤ K)).toAffine.Nonsingular
      (HahnSeries.ofPowerSeries ℤ K ξ) (HahnSeries.ofPowerSeries ℤ K η))
    (h₀ : (A.map (constantCoeff : K⟦X⟧ →+* K)).toAffine.Nonsingular (constantCoeff ξ)
      (constantCoeff η)),
    P = .some _ _ h ∧ Q = .some _ _ h₀

private lemma point_some_congr {F : Type} [CommRing F] {W : Affine F} {x y x' y' : F}
    {h : W.Nonsingular x y} (hx : x = x') (hy : y = y') :
    Affine.Point.some x y h = Affine.Point.some x' y' (hx ▸ hy ▸ h) := by
  subst hx hy
  rfl

private lemma ofPowerSeries_inv {K : Type} [Field K] {d : K⟦X⟧} (hd : constantCoeff d ≠ 0) :
    HahnSeries.ofPowerSeries ℤ K d⁻¹ = (HahnSeries.ofPowerSeries ℤ K d)⁻¹ := by
  refine (eq_inv_of_mul_eq_one_right ?_)
  rw [← map_mul, PowerSeries.mul_inv_cancel d hd, map_one]

private lemma constantCoeff_inv2 {K : Type} [Field K] {d : K⟦X⟧} (hd : constantCoeff d ≠ 0) :
    constantCoeff d⁻¹ = (constantCoeff d)⁻¹ := by
  refine (eq_inv_of_mul_eq_one_right ?_)
  rw [← map_mul, PowerSeries.mul_inv_cancel d hd, map_one]

private lemma canTransfer_add {K : Type} [Field K] (A : WeierstrassCurve K⟦X⟧)
    {P P' : (A.map (HahnSeries.ofPowerSeries ℤ K)).toAffine.Point}
    {Q Q' : (A.map (constantCoeff : K⟦X⟧ →+* K)).toAffine.Point} (hP : IsReductionOf A P Q)
    (hP' : IsReductionOf A P' Q') (hx : Q.xRep 0 ≠ Q'.xRep 0) : IsReductionOf A (P + P') (Q + Q') := by
  obtain ⟨ξ, η, h, h₀, rfl, rfl⟩ := hP
  obtain ⟨otherSeries, η', h', h₀', rfl, rfl⟩ := hP'
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx
  set φ := HahnSeries.ofPowerSeries ℤ K
  have hd : constantCoeff (ξ - otherSeries) ≠ 0 := by rwa [map_sub, sub_ne_zero]
  have hPhiImagesNe : φ ξ ≠ φ otherSeries := fun e => hx (by rw [HahnSeries.ofPowerSeries_injective e])
  set ℓ := (η - η') * (ξ - otherSeries)⁻¹
  have e1 : (A.map φ).toAffine.slope (φ ξ) (φ otherSeries) (φ η) (φ η') = φ ℓ := by
    rw [Affine.slope_of_X_ne hPhiImagesNe, div_eq_mul_inv, map_mul, ofPowerSeries_inv hd, map_sub,
      map_sub]
  have e0 : (A.map constantCoeff).toAffine.slope (constantCoeff ξ) (constantCoeff otherSeries)
      (constantCoeff η) (constantCoeff η') = constantCoeff ℓ := by
    rw [Affine.slope_of_X_ne hx, div_eq_mul_inv, map_mul, constantCoeff_inv2 hd, map_sub,
      map_sub]
  rw [Affine.Point.add_of_X_ne hPhiImagesNe, Affine.Point.add_of_X_ne hx]
  exact ⟨_, _, _, _, point_some_congr (by rw [e1, Affine.map_addX])
    (by rw [e1, Affine.map_addY]), point_some_congr (by rw [e0, Affine.map_addX])
    (by rw [e0, Affine.map_addY])⟩

private lemma canTransfer_double {K : Type} [Field K] (A : WeierstrassCurve K⟦X⟧)
    {P : (A.map (HahnSeries.ofPowerSeries ℤ K)).toAffine.Point}
    {Q : (A.map (constantCoeff : K⟦X⟧ →+* K)).toAffine.Point} (hP : IsReductionOf A P Q)
    (hQ : Q ≠ -Q) : IsReductionOf A (P + P) (Q + Q) := by
  obtain ⟨ξ, η, h, h₀, rfl, rfl⟩ := hP
  set φ := HahnSeries.ofPowerSeries ℤ K
  have hy0 : constantCoeff η ≠ (A.map constantCoeff).toAffine.negY (constantCoeff ξ)
      (constantCoeff η) := by
    intro e
    apply hQ
    rw [Affine.Point.neg_some]
    exact point_some_congr rfl e
  have hd : constantCoeff (η - A.toAffine.negY ξ η) ≠ 0 := by
    rwa [map_sub, ← Affine.map_negY, sub_ne_zero]
  have hy : φ η ≠ (A.map φ).toAffine.negY (φ ξ) (φ η) := by
    rw [Affine.map_negY]
    intro e
    apply hy0
    rw [Affine.map_negY]
    exact congrArg _ (HahnSeries.ofPowerSeries_injective e)
  set ℓ := (3 * ξ ^ 2 + 2 * A.a₂ * ξ + A.a₄ - A.a₁ * η) * (η - A.toAffine.negY ξ η)⁻¹
  have hnum : φ (3 * ξ ^ 2 + 2 * A.a₂ * ξ + A.a₄ - A.a₁ * η) = 3 * φ ξ ^ 2 +
      2 * (A.map φ).toAffine.a₂ * φ ξ + (A.map φ).toAffine.a₄ - (A.map φ).toAffine.a₁ * φ η := by
    simp [map_ofNat φ]
  have e1 : (A.map φ).toAffine.slope (φ ξ) (φ ξ) (φ η) (φ η) = φ ℓ := by
    rw [Affine.slope_of_Y_ne rfl hy, div_eq_mul_inv, map_mul, ofPowerSeries_inv hd, hnum,
      map_sub, Affine.map_negY]
  have hDerivativeConstCoeff : constantCoeff (3 * ξ ^ 2 + 2 * A.a₂ * ξ + A.a₄ - A.a₁ * η) =
      3 * constantCoeff ξ ^ 2 + 2 * (A.map constantCoeff).toAffine.a₂ * constantCoeff ξ +
        (A.map constantCoeff).toAffine.a₄ -
          (A.map constantCoeff).toAffine.a₁ * constantCoeff η := by
    simp [map_ofNat (constantCoeff : K⟦X⟧ →+* K)]
  have e0 : (A.map constantCoeff).toAffine.slope (constantCoeff ξ) (constantCoeff ξ)
      (constantCoeff η) (constantCoeff η) = constantCoeff ℓ := by
    rw [Affine.slope_of_Y_ne rfl hy0, div_eq_mul_inv, map_mul, constantCoeff_inv2 hd, hDerivativeConstCoeff,
      map_sub, Affine.map_negY]
  rw [Affine.Point.add_self_of_Y_ne hy, Affine.Point.add_self_of_Y_ne hy0]
  exact ⟨_, _, _, _, point_some_congr (by rw [e1, Affine.map_addX])
    (by rw [e1, Affine.map_addY]), point_some_congr (by rw [e0, Affine.map_addX])
    (by rw [e0, Affine.map_addY])⟩

private lemma canTransfer_nsmul {K : Type} [Field K] (A : WeierstrassCurve K⟦X⟧)
    {T : (A.map (HahnSeries.ofPowerSeries ℤ K)).toAffine.Point}
    {P₀ : (A.map (constantCoeff : K⟦X⟧ →+* K)).toAffine.Point} {p : ℕ}
    (h5 : 5 ≤ p) (hP₀ : addOrderOf P₀ = p) (hT : IsReductionOf A T P₀) :
    ∀ k, 1 ≤ k → k < p → IsReductionOf A (k • T) (k • P₀) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro _; simpa using hT
  | succ k hk ih =>
    intro hkp
    have ih := ih (by omega)
    rw [succ_nsmul, succ_nsmul]
    rcases Nat.lt_or_ge k 2 with hkCase | hkCase
    · obtain rfl : k = 1 := by omega
      rw [one_nsmul, one_nsmul]
      refine canTransfer_double A hT       (fun e => ?_)
      have h2 : (2 : ℕ) • P₀ = 0 := by
        rw [two_nsmul]
        nth_rewrite 2 [e]
        exact add_neg_cancel P₀
      have := Nat.le_of_dvd (by norm_num) (hP₀ ▸ addOrderOf_dvd_of_nsmul_eq_zero h2)
      omega
    · refine canTransfer_add A ih hT (fun e => ?_)
      obtain ⟨ξ, η, h, h₀, -, hQ⟩ := ih
      obtain ⟨otherSeries, η', h', h₀', -, hQ'⟩ := hT
      rw [hQ, hQ'] at e
      simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at e
      rcases Affine.Point.X_eq_iff.mp e with e' | e'
      · rw [← hQ, ← hQ'] at e'
        have h1 : (k - 1) • P₀ = 0 := by
          rw [← add_right_cancel_iff (a := P₀), zero_add, ← succ_nsmul,
            Nat.sub_add_cancel (by omega), e']
        have := Nat.le_of_dvd (by omega) (hP₀ ▸ addOrderOf_dvd_of_nsmul_eq_zero h1)
        omega
      · rw [← hQ, ← hQ'] at e'
        have h1 : (k + 1) • P₀ = 0 := by rw [succ_nsmul, e', neg_add_cancel]
        have := Nat.le_of_dvd (by omega) (hP₀ ▸ addOrderOf_dvd_of_nsmul_eq_zero h1)
        omega

private lemma exists_lift_y {K : Type} [Field K] (A : WeierstrassCurve K⟦X⟧) (ξ : K⟦X⟧)
    {y₀ : K} (h₀ : (A.map (constantCoeff : K⟦X⟧ →+* K)).toAffine.Nonsingular (constantCoeff ξ) y₀)
    (hy : y₀ ≠ (A.map (constantCoeff : K⟦X⟧ →+* K)).toAffine.negY (constantCoeff ξ) y₀) :
    ∃ η : K⟦X⟧, constantCoeff η = y₀ ∧ A.toAffine.Nonsingular ξ η := by
  set g : Polynomial K⟦X⟧ := Polynomial.X ^ 2 + (Polynomial.C (A.a₁ * ξ + A.a₃) * Polynomial.X -
    Polynomial.C (ξ ^ 3 + A.a₂ * ξ ^ 2 + A.a₄ * ξ + A.a₆)) with hg
  have hmonic : g.Monic := Polynomial.monic_X_pow_add (by
    refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by norm_num)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num))
  have heq := (Affine.equation_iff' _ _).mp h₀.1
  have hgm : g.map constantCoeff = Polynomial.X ^ 2 +
      (Polynomial.C (constantCoeff (A.a₁ * ξ + A.a₃)) * Polynomial.X -
        Polynomial.C (constantCoeff (ξ ^ 3 + A.a₂ * ξ ^ 2 + A.a₄ * ξ + A.a₆))) := by
    simp only [hg, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
  have hMappedEval : ∀ z : K, (g.map constantCoeff).eval z = z ^ 2 +
      (constantCoeff A.a₁ * constantCoeff ξ + constantCoeff A.a₃) * z -
      (constantCoeff ξ ^ 3 + constantCoeff A.a₂ * constantCoeff ξ ^ 2 +
        constantCoeff A.a₄ * constantCoeff ξ + constantCoeff A.a₆) := by
    intro z
    rw [hgm]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, map_add, map_mul, map_pow]
    ring
  have hDerivEval7 : ∀ z : K, (g.map constantCoeff).derivative.eval z = 2 * z +
      (constantCoeff A.a₁ * constantCoeff ξ + constantCoeff A.a₃) := by
    intro z
    rw [hgm]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
      Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero, map_add, map_mul]
    push_cast
    ring
  obtain ⟨η, hEtaSpec12, hη⟩ := exists_power_series_root2 g (by rw [hmonic.leadingCoeff]; exact isUnit_one)
    y₀ (by
      rw [hMappedEval]
      simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at heq
      linear_combination heq)
    (by
      rw [hDerivEval7, isUnit_iff_ne_zero]
      intro e
      apply hy
      simp only [Affine.negY, map_a₁, map_a₃]
      linear_combination e)
  refine ⟨η, hEtaSpec12, (Affine.nonsingular_iff' _ _).mpr
    ⟨(Affine.equation_iff' _ _).mpr ?_, Or.inr ?_⟩⟩
  · have := hη
    simp only [hg, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X] at this
    linear_combination this
  · intro e
    have e' := congrArg (constantCoeff : K⟦X⟧ →+* K) e
    simp only [map_add, map_mul, map_ofNat, map_zero, hEtaSpec12] at e'
    apply hy
    simp only [Affine.negY, map_a₁, map_a₃]
    linear_combination e'

private lemma isUnit_of_valuation_eq_one {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (r : (w.valuation K).valuationSubring)
    (hr : w.valuation K (r : K) = 1) : IsUnit r := by
  have hr0 : (r : K) ≠ 0 := fun h => by rw [h, map_zero] at hr; exact zero_ne_one hr
  have hmem : (r : K)⁻¹ ∈ (w.valuation K).valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, map_inv₀, hr, inv_one]
  exact ⟨⟨r, ⟨_, hmem⟩, Subtype.ext (mul_inv_cancel₀ hr0), Subtype.ext (inv_mul_cancel₀ hr0)⟩, rfl⟩

theorem lift_torsion_point_in_family : TorsionSeriesLiftReduction := by
  intro hD hS K _ _ j₀ p P₀ hj hp h5 hP₀
  have := Fact.mk hp
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hPCastNeZero : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hOrderEqP : ∀ k, 0 < k → k < p → addOrderOf (k • P₀) = p ∧ k • P₀ ≠ 0 := by
    intro k hk hkp
    have hkPZeroNeZero : k • P₀ ≠ 0 := fun h => by
      have := Nat.le_of_dvd hk (hP₀ ▸ addOrderOf_dvd_of_nsmul_eq_zero h)
      omega
    refine ⟨addOrderOf_eq_prime ?_ hkPZeroNeZero, hkPZeroNeZero⟩
    rw [smul_smul, mul_comm, ← smul_smul, ← hP₀, addOrderOf_nsmul_eq_zero, smul_zero]
  have hDivPolyRoot : ∀ k, 0 < k → k < p →
      ((specialJFamily j₀ (0 : K)).preΨ p).eval ((k • P₀).xRep 0) = 0 := by
    intro k hk hkp
    refine (hD K _ (k • P₀) p (discriminant_ne_zero_at_zero j₀) hodd hPCastNeZero (hOrderEqP k hk hkp).2).mp ?_
    rw [← addOrderOf_nsmul_eq_zero (k • P₀), (hOrderEqP k hk hkp).1]
  have hFamily20 := fun k (hk : 0 < k) (hkp : k < p) => hS K j₀ p (k • P₀) hj hp h5 (hOrderEqP k hk hkp).1
  obtain ⟨A, hA⟩ : ∃ A : WeierstrassCurve K⟦X⟧, A = specialJFamily j₀ X := ⟨_, rfl⟩
  have hConstCoeffCurve : A.map (constantCoeff : K⟦X⟧ →+* K) = specialJFamily j₀ 0 := by
    rw [hA, familyCurve_map, constantCoeff_X]
  have hHahnCurve : A.map (HahnSeries.ofPowerSeries ℤ K) = specialJFamily j₀ (HahnSeries.single 1 1) := by
    rw [hA, familyCurve_map, HahnSeries.ofPowerSeries_X]
  have hSpecialFamilyAux := discriminant_ne_zero_at_zero (K := K) j₀
  revert P₀
  rw [← hConstCoeffCurve, ← hHahnCurve]
  intro P₀ hP₀ hOrderEqP hDivPolyRoot hFamily20
  set φ := HahnSeries.ofPowerSeries ℤ K with hφ
  have hPhiInjective : Function.Injective φ := HahnSeries.ofPowerSeries_injective
  obtain ⟨x₀, y₀, h₀, hPZeroCoords⟩ : ∃ x₀ y₀ h₀, P₀ = Affine.Point.some x₀ y₀ h₀ := by
    cases P₀ with
    | zero =>
      rw [← Affine.Point.zero_def, addOrderOf_zero] at hP₀
      omega
    | some x y h => exact ⟨x, y, h, rfl⟩
  have hpX : (p : K⟦X⟧) ≠ 0 := fun h => hPCastNeZero (by simpa using congrArg constantCoeff h)
  have hpNotEven : ¬ Even (p : ℤ) := by
    rw [Int.even_coe_nat]
    exact Nat.not_even_iff_odd.mpr hodd
  have hlead : IsUnit (A.preΨ p).leadingCoeff := by
    rw [leadingCoeff_preΨ A (by exact_mod_cast hpX)]
    simp only [hpNotEven, ↓reduceIte]
    rw [isUnit_iff_constantCoeff]
    simpa using hPCastNeZero
  have hPrePsiConstCoeff : (A.preΨ p).map constantCoeff = (A.map constantCoeff).preΨ p := (map_preΨ _ _ _).symm
  have hneg : P₀ ≠ -P₀ := by
    intro e
    have h2 : (2 : ℕ) • P₀ = 0 := by
      rw [two_nsmul]
      nth_rewrite 2 [e]
      exact add_neg_cancel P₀
    have := Nat.le_of_dvd (by norm_num) (hP₀ ▸ addOrderOf_dvd_of_nsmul_eq_zero h2)
    omega
  have hy : y₀ ≠ (A.map constantCoeff).toAffine.negY x₀ y₀ := by
    intro e
    apply hneg
    rw [hPZeroCoords, Affine.Point.neg_some]
    exact point_some_congr rfl e
  obtain ⟨ξ, hXiConstCoeff, hξ⟩ := exists_power_series_root2 (A.preΨ p) hlead x₀
    (by rw [hPrePsiConstCoeff]; simpa [hPZeroCoords] using hDivPolyRoot 1 one_pos (by omega))
    (by rw [hPrePsiConstCoeff, isUnit_iff_ne_zero]; simpa [hPZeroCoords] using (hFamily20 1 one_pos (by omega)).1)
  obtain ⟨η, hEtaSpec12, hns⟩ := exists_lift_y A ξ (y₀ := y₀) (hXiConstCoeff ▸ h₀) (hXiConstCoeff ▸ hy)
  set T : (A.map φ).toAffine.Point :=
    Affine.Point.some (φ ξ) (φ η) ((Affine.map_nonsingular A hPhiInjective ξ η).mpr hns) with hTDef
  have hT : IsReductionOf A T P₀ :=
    ⟨ξ, η, _, hXiConstCoeff ▸ hEtaSpec12 ▸ h₀, rfl, hPZeroCoords.trans (point_some_congr hXiConstCoeff.symm hEtaSpec12.symm)⟩
  have hΔ : (A.map φ).Δ ≠ 0 := by
    rw [map_Δ]
    intro e
    apply hSpecialFamilyAux
    rw [← hConstCoeffCurve, map_Δ, (map_eq_zero_iff φ hPhiInjective).mp e, map_zero]
  have hpL : (p : LaurentSeries K) ≠ 0 := by
    rw [← map_natCast φ]
    exact (map_ne_zero_iff φ hPhiInjective).mpr hpX
  have hpT : p • T = 0 := by
    refine (hD _ (A.map φ) T p hΔ hodd hpL (Affine.Point.some_ne_zero _)).mpr ?_
    simp only [hTDef, Affine.Point.xRep_some, Matrix.cons_val_zero]
    rw [map_preΨ, Polynomial.eval_map_apply, hξ, map_zero]
  have hmul := canTransfer_nsmul A h5 hP₀ hT
  have hx : ∀ k, ∃ xSeries2 : K⟦X⟧, 0 < k → k < p → (k • T).xRep 0 = φ xSeries2 ∧
      constantCoeff xSeries2 = (k • P₀).xRep 0 ∧ (A.preΨ p).eval xSeries2 = 0 := by
    intro k
    by_cases hk : 0 < k ∧ k < p
    · obtain ⟨xSeries2, yCoord, h, h', e1, e2⟩ := hmul k hk.1 hk.2
      refine ⟨xSeries2, fun _ _ => ⟨by rw [e1]; rfl, by rw [e2]; rfl, ?_⟩⟩
      have hz : p • (k • T) = 0 := by rw [smul_smul, mul_comm, ← smul_smul, hpT, smul_zero]
      have hkTNeZero : k • T ≠ 0 := by rw [e1]; exact Affine.Point.some_ne_zero _
      have := (hD _ (A.map φ) (k • T) p hΔ hodd hpL hkTNeZero).mp hz
      rw [e1, map_preΨ] at this
      simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at this
      rw [Polynomial.eval_map_apply] at this
      exact (map_eq_zero_iff φ hPhiInjective).mp this
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose xs hxs using hx
  refine ⟨T, xs, addOrderOf_eq_prime hpT (Affine.Point.some_ne_zero _),
    fun k hk hkp => ⟨(hxs k hk hkp).1, (hxs k hk hkp).2.1, ?_⟩⟩
  intro hValuationAux w hw hint n
  set R := (w.valuation K).valuationSubring with hR
  set ι : R →+* K := R.subtype with hι
  have hle : ∀ m : ℕ, w.valuation K (m : K) ≤ 1 := fun m => by
    simpa using w.valuation_le_one (m : 𝓞 K)
  have hvp : w.valuation K (p : K) = 1 := by
    refine le_antisymm (hle p) ?_
    have hValSixLeOne : w.valuation K (6 : K) ≤ 1 := by simpa using hle 6
    calc (1 : _) = w.valuation K (6 : K) * w.valuation K (p : K) := by rw [← map_mul, hw]
      _ ≤ 1 * w.valuation K (p : K) := by gcongr
      _ = _ := one_mul _
  set B := specialJFamily j₀ (X : R⟦X⟧) with hB
  have hBA : B.map (PowerSeries.map ι) = A := by rw [hB, hA, familyCurve_map, PowerSeries.map_X]
  have hfR : (B.preΨ p).map (PowerSeries.map ι) = A.preΨ p := by rw [← map_preΨ, hBA]
  have hcomp : (constantCoeff : K⟦X⟧ →+* K).comp (PowerSeries.map ι) =
      ι.comp constantCoeff := RingHom.ext fun φ => constantCoeff_map3 ι φ
  have hPrePsiBaseChange : ((B.preΨ p).map constantCoeff).map ι = (A.map constantCoeff).preΨ p := by
    rw [Polynomial.map_map, ← hcomp, ← Polynomial.map_map, hfR, map_preΨ]
  have hint' : ∀ i, 0 < i → i < p → w.valuation K ((i • (k • P₀)).xRep 0) ≤ 1 := by
    intro i hi hip
    rw [smul_smul, ← mod_addOrderOf_nsmul, hP₀]
    refine hint _ (Nat.pos_of_ne_zero fun h => ?_) (Nat.mod_lt _ hp.pos)
    rcases (Nat.Prime.dvd_mul hp).mp (Nat.dvd_of_mod_eq_zero h) with h' | h'
    · have := Nat.le_of_dvd hi h'; omega
    · have := Nat.le_of_dvd hk h'; omega
  have hDerivEval7 := (hFamily20 k hk hkp).2 hValuationAux w hw hint'
  set a : R := ⟨(k • P₀).xRep 0, hint k hk hkp⟩ with ha
  have h₁ : IsUnit (((B.preΨ p).map constantCoeff).derivative.eval a) := by
    refine isUnit_of_valuation_eq_one w _ ?_
    change w.valuation K (ι _) = 1
    rw [← Polynomial.eval_map_apply, ← Polynomial.derivative_map, hPrePsiBaseChange]
    exact hDerivEval7
  have h₀ : ((B.preΨ p).map constantCoeff).eval a = 0 := by
    apply Subtype.val_injective
    change ι _ = ι 0
    rw [map_zero, ← Polynomial.eval_map_apply, hPrePsiBaseChange]
    exact hDivPolyRoot k hk hkp
  have hpUnit : IsUnit ((p : ℕ) : R) := isUnit_of_valuation_eq_one w _ (by simpa using hvp)
  have hLeadingCoeffUnit : IsUnit (B.preΨ p).leadingCoeff := by
    have hpCastNe2 : ((p : ℤ) : R⟦X⟧) ≠ 0 := fun h =>
      hpUnit.ne_zero (by simpa using congrArg constantCoeff h)
    rw [leadingCoeff_preΨ B hpCastNe2]
    simp only [hpNotEven, ↓reduceIte]
    rw [isUnit_iff_constantCoeff]
    simpa using hpUnit
  obtain ⟨rootSeries, hRoot14, hRootConstCoeff⟩ := exists_power_series_root2 (B.preΨ p) hLeadingCoeffUnit a h₀ h₁
  have hRootComparison := map_power_series_root_eq ι (B.preΨ p) a h₁ hRoot14 hRootConstCoeff (ψ := xs k)
    (by rw [(hxs k hk hkp).2.1]; rfl) (by rw [hfR]; exact (hxs k hk hkp).2.2)
  rw [← hRootComparison, coeff_map]
  exact (coeff n rootSeries).2

end ArithmeticResults
