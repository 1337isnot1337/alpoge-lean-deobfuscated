/- Reading edition
Combines valuation transport, divisibility of vanishing orders and maximal prime-power
extraction to establish the stated reduction relating torsion valuations and inertia.
-/

module

public import P.Consequences.I.InertiaAndTorsionCoordinateValuations

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical
open ArithmeticResults.TorsionInertiaValuations


section Main

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma valuation_map_eq_one_of_lies_over {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 L)}
    (hvw : w.asIdeal.LiesOver v.asIdeal) {z : F} (hz : v.valuation F z = 1) :
    w.valuation L (algebraMap F L z) = 1 := by
  have hZero : z ≠ 0 := by rintro rfl; simp at hz
  have h1 := (valuation_bounds_of_liesOver hvw hz.le).1
  have h2 := (valuation_bounds_of_liesOver hvw (z := z⁻¹) (by rw [map_inv₀, hz, inv_one])).1
  rw [map_inv₀, map_inv₀] at h2
  have hNonzero : w.valuation L (algebraMap F L z) ≠ 0 := by simpa using hZero
  exact eq_one_of_mul_eq_one_of_le_one4 h1 h2 (mul_inv_cancel₀ hNonzero)

private lemma valuation_le_one_of_order_nonneg4 {v : HeightOneSpectrum (𝓞 F)} {z : F} (hz : 0 ≤ projectiveVanishingOrder v z) :
    v.valuation F z ≤ 1 := by
  by_cases h0 : z = 0
  · simp [h0]
  have hNonzero : v.valuation F z ≠ 0 := by simpa using h0
  have hz' : projectiveVanishingOrder v z = -WithZero.log (v.valuation F z) := rfl
  rw [← WithZero.exp_log hNonzero, ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

private lemma dvd_order_of_pow_valuation_eq {v : HeightOneSpectrum (𝓞 F)} {a b : F} {n : ℕ}
    (h : v.valuation F (a ^ n) = v.valuation F b) : (n : ℤ) ∣ projectiveVanishingOrder v b := by
  refine ⟨-WithZero.log (v.valuation F a), ?_⟩
  show -WithZero.log (v.valuation F b) = _
  rw [← h, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma exists_exact_power_dvd_int (q : ℕ) (hq : 2 ≤ q) {n : ℤ} (hn : n ≠ 0) :
    ∃ a : ℕ, (q : ℤ) ^ a ∣ n ∧ ¬ (q : ℤ) ^ (a + 1) ∣ n := by
  induction hm : n.natAbs using Nat.strong_induction_on generalizing n with
  | _ m ih =>
    by_cases hBranchBound : (q : ℤ) ∣ n
    · obtain ⟨n', rfl⟩ := hBranchBound
      have hn' : n' ≠ 0 := by rintro rfl; simp at hn
      have hlt : n'.natAbs < m := by
        rw [← hm, Int.natAbs_mul]
        have : 0 < n'.natAbs := Int.natAbs_pos.mpr hn'
        have : (q : ℤ).natAbs = q := Int.natAbs_natCast q
        nlinarith
      obtain ⟨a, ha, hA7⟩ := ih _ hlt hn' rfl
      refine ⟨a + 1, ?_, ?_⟩
      · rw [pow_succ, mul_comm]; exact mul_dvd_mul_left _ ha
      · rw [pow_succ, mul_comm (_ ^ _) (q : ℤ)]
        intro hd
        exact hA7 ((mul_dvd_mul_iff_left (by exact_mod_cast (show q ≠ 0 by omega))).mp hd)
    · exact ⟨0, by simp, by simpa using hBranchBound⟩

end Main

theorem torsion_valuation_inertia_reduction : TorsionValuationInertiaReduction := by
  intro hInt hInj hAdmissible2 F L _ _ _ _ _ _ W p e S v w hΔ hp hFifth he hS hvw hValSixPOne hj hDivEq2
  have hDeltaMapNe : (W.baseChange L).Δ = algebraMap F L W.Δ := map_Δ W (algebraMap F L)
  have hC4Map : (W.baseChange L).c₄ = algebraMap F L W.c₄ := map_c₄ W (algebraMap F L)
  have hC6Map : (W.baseChange L).c₆ = algebraMap F L W.c₆ := map_c₆ W (algebraMap F L)
  have hB2Map : (W.baseChange L).b₂ = algebraMap F L W.b₂ := map_b₂ W (algebraMap F L)
  have hA1Map : (W.baseChange L).a₁ = algebraMap F L W.a₁ := rfl
  have hA3Map : (W.baseChange L).a₃ = algebraMap F L W.a₃ := rfl
  have hBaseDiscNe : (W.baseChange L).Δ ≠ 0 := by rw [hDeltaMapNe]; exact (map_ne_zero _).mpr hΔ
  have hSixP : w.valuation L (6 * p : L) = 1 := by
    have := valuation_map_eq_one_of_lies_over hvw hValSixPOne
    simpa [map_ofNat] using this
  have hD0 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hBaseDiscNe
  have hjNe : v.valuation F (W.c₄ ^ 3 / W.Δ) ≤ 1 := valuation_le_one_of_order_nonneg4 hj
  have h1728 : w.valuation L (1728 : L) = 1 := by
    obtain ⟨h2, h3⟩ := valuation_two_three_of_six_p w hSixP
    rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3]
    simp
  have hrel := c_relation (W.baseChange L)
  have hcases : (w.valuation L ((W.baseChange L).c₆ ^ 2) < w.valuation L (W.baseChange L).Δ ∧
        w.valuation L ((W.baseChange L).c₄ ^ 3) = w.valuation L (W.baseChange L).Δ) ∨
      (w.valuation L ((W.baseChange L).c₄ ^ 3) < w.valuation L (W.baseChange L).Δ ∧
        w.valuation L ((W.baseChange L).c₆ ^ 2) = w.valuation L (W.baseChange L).Δ) := by
    have hstrict : ∀ z : F, v.valuation F z ≤ 1 → v.valuation F z ≠ 1 → ∀ a : F,
        a = z * W.Δ → w.valuation L (algebraMap F L a) < w.valuation L (W.baseChange L).Δ := by
      intro z hLt hzAux12 a ha
      have hlt := (valuation_bounds_of_liesOver hvw hLt).2 (lt_of_le_of_ne hLt hzAux12)
      rw [ha, map_mul, map_mul, ← hDeltaMapNe, mul_comm]
      simpa using mul_lt_mul_left_of_ne_zero5 hD0 hlt
    rcases he with rfl | rfl
    · left
      have hLt : v.valuation F (W.c₆ ^ 2 / W.Δ) ≤ 1 := by
        have e1 : W.c₆ ^ 2 / W.Δ = W.c₄ ^ 3 / W.Δ - 1728 := by
          have := c_relation W
          field_simp
          linear_combination this
        rw [e1]
        refine Valuation.map_sub_le _ hjNe ?_
        have := valuation_nat_cast_le_one17 v 1728
        exact_mod_cast this
      have hzAux12 : v.valuation F (W.c₆ ^ 2 / W.Δ) ≠ 1 := by
        intro h1
        apply hDivEq2
        have : v.valuation F (W.c₆ ^ 2) = v.valuation F W.Δ := by
          have hValDiscNe : v.valuation F W.Δ ≠ 0 := by simpa using hΔ
          rw [map_div₀, div_eq_one_iff_eq hValDiscNe] at h1
          exact h1
        exact_mod_cast dvd_order_of_pow_valuation_eq this
      have h6 := hstrict _ hLt hzAux12 (W.c₆ ^ 2) (by field_simp)
      have hProduct2 : w.valuation L ((W.baseChange L).c₆ ^ 2) < w.valuation L (W.baseChange L).Δ := by
        rw [hC6Map, ← map_pow]; exact h6
      refine ⟨hProduct2, ?_⟩
      have e2 : (W.baseChange L).c₄ ^ 3 = 1728 * (W.baseChange L).Δ + (W.baseChange L).c₆ ^ 2 := by
        linear_combination -hrel
      rw [e2, Valuation.map_add_eq_of_lt_left _ (by rw [map_mul, h1728, one_mul]; exact hProduct2),
        map_mul, h1728,
        one_mul]
    · right
      have hzAux12 : v.valuation F (W.c₄ ^ 3 / W.Δ) ≠ 1 := by
        intro h1
        apply hDivEq2
        have : v.valuation F (W.c₄ ^ 3) = v.valuation F W.Δ := by
          have hValDiscNe : v.valuation F W.Δ ≠ 0 := by simpa using hΔ
          rw [map_div₀, div_eq_one_iff_eq hValDiscNe] at h1
          exact h1
        exact_mod_cast dvd_order_of_pow_valuation_eq this
      have h4 := hstrict _ hjNe hzAux12 (W.c₄ ^ 3) (by field_simp)
      have hFour2 : w.valuation L ((W.baseChange L).c₄ ^ 3) < w.valuation L (W.baseChange L).Δ := by
        rw [hC4Map, ← map_pow]; exact h4
      refine ⟨hFour2, ?_⟩
      have e2 : (W.baseChange L).c₆ ^ 2 =
          -(1728 * (W.baseChange L).Δ - (W.baseChange L).c₄ ^ 3) := by
        linear_combination hrel
      rw [e2, Valuation.map_neg,
        Valuation.map_sub_eq_of_lt_left _ (by rw [map_mul, h1728, one_mul]; exact hFour2),
        map_mul, h1728, one_mul]
  have hValC4CubeLe : w.valuation L ((W.baseChange L).c₄ ^ 3) ≤ w.valuation L (W.baseChange L).Δ := by
    rcases hcases with ⟨-, h⟩ | ⟨h, -⟩
    · exact h.le
    · exact h.le

  have hValEq : ∀ (x y : L) (h : (W.baseChange L).toAffine.Nonsingular x y),
      p • (Affine.Point.some x y h : (W.baseChange L).toAffine.Point) = 0 →
      w.valuation L ((12 * x + (W.baseChange L).b₂) ^ 6) = w.valuation L (W.baseChange L).Δ ∧
        w.valuation L ((2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) ^ 4) =
          w.valuation L (W.baseChange L).Δ :=
    fun x y h hR => ⟨torsion_x_sixth_valuation_eq_disc w hInt hInj _ hBaseDiscNe hp hFifth hSixP hcases h hR,
      torsion_y_fourth_valuation_eq_disc w hInt hInj _ hBaseDiscNe hp hFifth hSixP hValC4CubeLe h hR⟩
  have hpS : p • S = 0 := by rw [← hS]; exact addOrderOf_nsmul_eq_zero S
  obtain ⟨activeSlot, spanLines, hNonsingular3, rfl⟩ : ∃ x y h, S = Affine.Point.some x y h := by
    cases S with
    | zero => rw [← Affine.Point.zero_def, addOrderOf_zero] at hS; omega
    | some x y h => exact ⟨x, y, h, rfl⟩
  set D := w.valuation L (W.baseChange L).Δ with hDDef
  have hPowerSpec : ∀ (t : L) (n : ℕ), n ≠ 0 → w.valuation L (t ^ n) = D → t ≠ 0 ∧
      (n : ℤ) * WithZero.log (w.valuation L t) = WithZero.log D := by
    intro t n hn ht
    refine ⟨fun h0 => ?_, ?_⟩
    · rw [h0, zero_pow hn, map_zero] at ht
      exact hD0 ht.symm
    · rw [← ht, map_pow, WithZero.log_pow, nsmul_eq_mul]
  obtain ⟨hPowSucc, hIntBound2⟩ := hValEq activeSlot spanLines hNonsingular3 hpS
  obtain ⟨-, hLogX2⟩ := hPowerSpec _ 6 (by norm_num) hPowSucc
  obtain ⟨-, hYBound2⟩ := hPowerSpec _ 4 (by norm_num) hIntBound2
  push_cast at hLogX2 hYBound2
  set c : ℤ := -(WithZero.log (w.valuation L (12 * activeSlot + (W.baseChange L).b₂)) / 2) with hcEq
  have hk : WithZero.log D = -12 * c := by omega
  have hD1 : D ≠ 1 := by
    intro hD1
    have hδ : projectiveVanishingOrder v W.Δ ≠ 0 := fun h0 => hDivEq2 (h0 ▸ dvd_zero _)
    have hv1 : v.valuation F W.Δ ≠ 1 := fun h1 => hδ (by
      show -WithZero.log (v.valuation F W.Δ) = 0
      rw [h1]; rfl)
    rcases lt_or_gt_of_ne hv1 with hlt | hgt
    · have := (valuation_bounds_of_liesOver hvw hlt.le).2 hlt
      rw [← hDeltaMapNe] at this
      exact lt_irrefl _ (hD1 ▸ this)
    · have hinv : v.valuation F W.Δ⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
      have := (valuation_bounds_of_liesOver hvw hinv.le).2 hinv
      rw [map_inv₀, map_inv₀, ← hDeltaMapNe] at this
      rw [← hDDef, hD1, inv_one] at this
      exact lt_irrefl _ this
  have hc0 : c ≠ 0 := by
    intro h0
    apply hD1
    rw [← WithZero.exp_log hD0, hk, h0]
    rfl
  obtain ⟨ϖ, hϖ⟩ := w.valuation_exists_uniformizer (K := L)
  have hVarpiPos : ϖ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hϖ
    exact WithZero.zero_ne_coe hϖ
  have hUniformizerOrder2 : projectiveVanishingOrder w ϖ = 1 := by
    show -WithZero.log (w.valuation L ϖ) = 1
    rw [hϖ, WithZero.log_exp]
    rfl
  have hPowBound8 : ∀ (t : L) (m : ℤ), t ≠ 0 → WithZero.log (w.valuation L t) = -m →
      w.valuation L t = w.valuation L ϖ ^ m := by
    intro t m ht hm
    rw [hϖ, ← WithZero.exp_zsmul, ← WithZero.exp_log (show w.valuation L t ≠ 0 by simpa using ht),
      hm]
    congr 1
    simp
  have hXY : ∀ (x y : L) (h : (W.baseChange L).toAffine.Nonsingular x y),
      p • (Affine.Point.some x y h : (W.baseChange L).toAffine.Point) = 0 →
      12 * x + (W.baseChange L).b₂ ≠ 0 ∧
        w.valuation L (12 * x + (W.baseChange L).b₂) = w.valuation L ϖ ^ (2 * c) ∧
        2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃ ≠ 0 ∧
        w.valuation L (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) =
          w.valuation L ϖ ^ (3 * c) := by
    intro x y h hR
    obtain ⟨hX, hY⟩ := hValEq x y h hR
    obtain ⟨hXZero, hXSqBound2⟩ := hPowerSpec _ 6 (by norm_num) hX
    obtain ⟨hYNonneg, hYLower2⟩ := hPowerSpec _ 4 (by norm_num) hY
    push_cast at hXSqBound2 hYLower2
    exact ⟨hXZero, hPowBound8 _ _ hXZero (by omega), hYNonneg, hPowBound8 _ _ hYNonneg (by omega)⟩
  have hESq : 2 ≤ e := by rcases he with rfl | rfl <;> norm_num
  obtain ⟨a, hda, hNotDvd14⟩ := exists_exact_power_dvd_int e hESq (show (12 * c : ℤ) ≠ 0 by omega)
  have hdNonneg : 0 < e ^ a := pow_pos (by omega) a
  have hWeightEq : w.valuation L ((e ^ a : ℕ) : L) = 1 := by
    obtain ⟨h2, h3⟩ := valuation_two_three_of_six_p w hSixP
    push_cast
    rw [map_pow]
    rcases he with rfl | rfl
    · simp [h2]
    · simp [h3]
  have hdk : ((e ^ a : ℕ) : ℤ) ∣ projectiveVanishingOrder w (algebraMap F L W.Δ) := by
    rw [← hDeltaMapNe]
    show ((e ^ a : ℕ) : ℤ) ∣ -WithZero.log D
    rw [hk]
    push_cast
    simpa using hda
  have hcop : IsCoprime ((e ^ a : ℕ) : ℤ) (projectiveVanishingOrder v W.Δ) := by
    push_cast
    apply IsCoprime.pow_left
    rcases he with rfl | rfl
    · exact (Prime.coprime_iff_not_dvd Int.prime_two).mpr (by exact_mod_cast hDivEq2)
    · exact (Prime.coprime_iff_not_dvd Int.prime_three).mpr (by exact_mod_cast hDivEq2)
  obtain ⟨σ, ζ, hσ, hZetaAux10, hprim, hSigmaUniformizer⟩ :=
    hAdmissible2 F L v w (e ^ a) W.Δ ϖ hvw hdNonneg hWeightEq hΔ hdk hcop hUniformizerOrder2
  have hζ := (valuation_zpow_sub_one_of_order w hdNonneg hZetaAux10 hprim 0).1
  have hRoot5 := valuation_zpow_sub_one_of_order w hdNonneg hZetaAux10 hprim

  have hDisjAux : ((e ^ a : ℕ) : ℤ) = (e : ℤ) ^ a := by push_cast; rfl
  refine ⟨σ, hσ, ?_, ?_⟩
  · obtain ⟨hXZero, hXSpec, -, -⟩ := hXY activeSlot spanLines hNonsingular3 hpS
    have key := inertial_pow_leading_term w hσ hVarpiPos hζ hSigmaUniformizer 1 (2 * c) _ hXZero hXSpec
    have hnd : ¬ ((e ^ a : ℕ) : ℤ) ∣ 2 * c := by
      rw [hDisjAux]
      intro hTwoPow3
      apply hNotDvd14
      rcases he with rfl | rfl
      · rw [pow_succ]
        exact dvd_trans (mul_dvd_mul hTwoPow3 (dvd_refl _)) ⟨3, by push_cast; ring⟩
      · rw [pow_succ]
        exact dvd_trans (mul_dvd_mul hTwoPow3 (dvd_refl _)) ⟨2, by push_cast; ring⟩
    have hu := (hRoot5 (2 * c)).2.2 hnd
    obtain ⟨hNonsingular2, hMapEq12⟩ : ∃ hNonsingular2 : (W.baseChange L).toAffine.Nonsingular (σ activeSlot) (σ spanLines),
        Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (Affine.Point.some activeSlot spanLines hNonsingular3) =
          Affine.Point.some (σ activeSlot) (σ spanLines) hNonsingular2 := ⟨_, Affine.Point.map_some _ hNonsingular3⟩
    rw [hMapEq12, Affine.Point.xRep_some, Affine.Point.xRep_some]
    intro heq
    have hx : σ activeSlot = activeSlot := by simpa using congrFun heq 0
    have hSigmaX2 : (σ ^ 1) (12 * activeSlot + (W.baseChange L).b₂) = 12 * activeSlot + (W.baseChange L).b₂ := by
      rw [pow_one, map_add, map_mul, hx, hB2Map, AlgEquiv.commutes, map_ofNat]
    rw [hSigmaX2, Nat.cast_one, one_mul] at key
    have e1 : 12 * activeSlot + (W.baseChange L).b₂ - ζ ^ (2 * c) * (12 * activeSlot + (W.baseChange L).b₂) =
        -(ζ ^ (2 * c) - 1) * (12 * activeSlot + (W.baseChange L).b₂) := by ring
    rw [e1, map_mul, Valuation.map_neg, hu, one_mul] at key
    exact lt_irrefl _ key
  · intro R hR
    cases R with
    | zero => rfl
    | some x y h =>
      obtain ⟨hXZero, hXSpec, hYNonneg, hEigen2⟩ := hXY x y h hR
      have kX := inertial_pow_leading_term w hσ hVarpiPos hζ hSigmaUniformizer e (2 * c) _ hXZero hXSpec
      have kY := inertial_pow_leading_term w hσ hVarpiPos hζ hSigmaUniformizer e (3 * c) _ hYNonneg hEigen2
      obtain ⟨hNonsingular2, hMapEq12⟩ : ∃ hNonsingular2 : (W.baseChange L).toAffine.Nonsingular ((σ ^ e) x) ((σ ^ e) y),
          Affine.Point.map (W' := W) ((σ ^ e : L ≃ₐ[F] L) : L →ₐ[F] L) (Affine.Point.some x y h) =
            Affine.Point.some ((σ ^ e) x) ((σ ^ e) y) hNonsingular2 := ⟨_, Affine.Point.map_some _ h⟩
      have hSigmaTorsion : p • (Affine.Point.some ((σ ^ e) x) ((σ ^ e) y) hNonsingular2 :
          (W.baseChange L).toAffine.Point) = 0 := by
        rw [← hMapEq12, ← map_nsmul, hR, map_zero]
      rw [hMapEq12, Affine.Point.xRep_some, Affine.Point.xRep_some]
      suffices hTauEstimate : (σ ^ e) x = x by rw [hTauEstimate]
      have hMapEval3 : (σ ^ e) (12 * x + (W.baseChange L).b₂) = 12 * (σ ^ e) x + (W.baseChange L).b₂ := by
        rw [map_add, map_mul, hB2Map, AlgEquiv.commutes, map_ofNat]
      have hMapEqSum : (σ ^ e) (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) =
          2 * (σ ^ e) y + (W.baseChange L).a₁ * (σ ^ e) x + (W.baseChange L).a₃ := by
        rw [map_add, map_add, map_mul, map_mul, hA1Map, hA3Map, AlgEquiv.commutes, AlgEquiv.commutes,
          map_ofNat]
      rw [hMapEval3] at kX
      rw [hMapEqSum] at kY
      have hValFirst := (hValEq x y h hR).1
      have hValSecond := (hValEq x y h hR).2
      have hValXNe : w.valuation L (12 * x + (W.baseChange L).b₂) ≠ 0 := by simpa using hXZero
      rcases he with rfl | rfl
      ·
        have hCoprime13 : IsCoprime ((2 : ℤ) ^ a) 3 := IsCoprime.pow_left ⟨-1, 1, by norm_num⟩
        have hThreePowDvd : (2 : ℤ) ^ a ∣ 4 * c * 3 := by
          have : (4 * c * 3 : ℤ) = 12 * c := by ring
          rw [this]; exact_mod_cast hda
        have hBoundAux3 : (2 : ℤ) ^ a ∣ 4 * c := hCoprime13.dvd_of_dvd_mul_right hThreePowDvd
        have hSixAux2 : ¬ (2 : ℤ) ^ a ∣ 6 * c := fun h6 => hNotDvd14 (by
          rw [pow_succ]
          exact dvd_trans (mul_dvd_mul h6 (dvd_refl _)) ⟨1, by push_cast; ring⟩)
        have hX1 : w.valuation L (ζ ^ ((2 : ℕ) * (2 * c) : ℤ) - 1) < 1 :=
          (hRoot5 _).2.1 (by rw [hDisjAux]; push_cast; convert hBoundAux3 using 1; ring)
        have h12 : w.valuation L (ζ ^ (12 * c) - 1) < 1 :=
          (hRoot5 _).2.1 (by rw [hDisjAux]; exact_mod_cast hda)
        have h6 : w.valuation L (ζ ^ (6 * c) - 1) = 1 :=
          (hRoot5 _).2.2 (by rw [hDisjAux]; exact_mod_cast hSixAux2)
        have hYBound : w.valuation L (ζ ^ ((2 : ℕ) * (3 * c) : ℤ) - (-1)) < 1 := by
          have e2 : ζ ^ (12 * c) - 1 =
              (ζ ^ (6 * c) - 1) * (ζ ^ ((2 : ℕ) * (3 * c) : ℤ) - (-1)) := by
            have : ζ ^ (12 * c) = ζ ^ (6 * c) * ζ ^ (6 * c) := by
              rw [← zpow_add₀ (by rintro rfl; simp at hζ)]; ring_nf
            rw [this]; push_cast; ring_nf
          rw [e2, map_mul, h6, one_mul] at h12
          exact h12
        have hBase5 := leading_term_of_congruent_multiplier w hXZero kX hX1
        have hFixedCone := leading_term_of_congruent_multiplier w hYNonneg kY hYBound
        have h' : (W.baseChange L).toAffine.Nonsingular x ((W.baseChange L).toAffine.negY x y) :=
          (Affine.nonsingular_neg x y).mpr h
        have hR' : p • (Affine.Point.some x ((W.baseChange L).toAffine.negY x y) h' :
            (W.baseChange L).toAffine.Point) = 0 := by
          rw [← Affine.Point.neg_some h, smul_neg, hR, neg_zero]
        refine (hInj L (W.baseChange L) w p _ _ _ _ hNonsingular2 h' hBaseDiscNe hp hSixP hValC4CubeLe hSigmaTorsion hR' ?_ ?_).1
        · have e3 : 12 * ((σ ^ 2) x - x) = 12 * (σ ^ 2) x + (W.baseChange L).b₂ -
              1 * (12 * x + (W.baseChange L).b₂) := by ring
          have hlt := pow_lt_pow_of_ne_zero hBase5 6 (by norm_num)
          rw [← map_pow, ← map_pow, hValFirst] at hlt
          rw [e3]
          exact hlt
        · have e3 : 2 * ((σ ^ 2) y - (W.baseChange L).toAffine.negY x y) +
              (W.baseChange L).a₁ * ((σ ^ 2) x - x) =
              2 * (σ ^ 2) y + (W.baseChange L).a₁ * (σ ^ 2) x + (W.baseChange L).a₃ -
                (-1) * (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) := by
            simp only [Affine.negY]; ring
          have hlt := pow_lt_pow_of_ne_zero hFixedCone 4 (by norm_num)
          rw [← map_pow, ← map_pow, hValSecond] at hlt
          rw [e3]
          exact hlt
      ·
        have hThreePowCoprime : IsCoprime ((3 : ℤ) ^ a) 4 := IsCoprime.pow_left ⟨-1, 1, by norm_num⟩
        have hThreePowDvd : (3 : ℤ) ^ a ∣ 3 * c * 4 := by
          have : (3 * c * 4 : ℤ) = 12 * c := by ring
          rw [this]; exact_mod_cast hda
        have hCubeLe2 : (3 : ℤ) ^ a ∣ 3 * c := hThreePowCoprime.dvd_of_dvd_mul_right hThreePowDvd
        have hX1 : w.valuation L (ζ ^ ((3 : ℕ) * (2 * c) : ℤ) - 1) < 1 :=
          (hRoot5 _).2.1 (by rw [hDisjAux]; push_cast; exact dvd_trans hCubeLe2 ⟨2, by ring⟩)
        have hYBound : w.valuation L (ζ ^ ((3 : ℕ) * (3 * c) : ℤ) - 1) < 1 :=
          (hRoot5 _).2.1 (by rw [hDisjAux]; push_cast; exact dvd_trans hCubeLe2 ⟨3, by ring⟩)
        have hBase5 := leading_term_of_congruent_multiplier w hXZero kX hX1
        have hFixedCone := leading_term_of_congruent_multiplier w hYNonneg kY hYBound
        refine (hInj L (W.baseChange L) w p _ _ _ _ hNonsingular2 h hBaseDiscNe hp hSixP hValC4CubeLe hSigmaTorsion hR ?_ ?_).1
        · have e3 : 12 * ((σ ^ 3) x - x) = 12 * (σ ^ 3) x + (W.baseChange L).b₂ -
              1 * (12 * x + (W.baseChange L).b₂) := by ring
          have hlt := pow_lt_pow_of_ne_zero hBase5 6 (by norm_num)
          rw [← map_pow, ← map_pow, hValFirst] at hlt
          rw [e3]
          exact hlt
        · have e3 : 2 * ((σ ^ 3) y - y) + (W.baseChange L).a₁ * ((σ ^ 3) x - x) =
              2 * (σ ^ 3) y + (W.baseChange L).a₁ * (σ ^ 3) x + (W.baseChange L).a₃ -
                1 * (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) := by ring
          have hlt := pow_lt_pow_of_ne_zero hFixedCone 4 (by norm_num)
          rw [← map_pow, ← map_pow, hValSecond] at hlt
          rw [e3]
          exact hlt

end ArithmeticResults
