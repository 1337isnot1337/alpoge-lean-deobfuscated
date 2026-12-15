/- Reading edition
Combines arithmetic and core estimates with a real inequality absorbing error terms
through small parameters to prove a bound in the rational place setting, giving the fixed
field preperiodicity conclusion.
-/

import P.SurfaceInequalities.T.TangentCoordinateStatements

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module ValuedFunctionFields NumberField Coordinates4
open scoped Classical

private theorem bound_with_epsilon_errors {V M baseTerm6 χ L f d coreConst η A' W auxErr errBound5 ε ε₁ ε₂ a H hb : ℝ} (hM : 2 ≤ M) (hf : 0 < f) (hfd : f ≤ d)
    (hL : 0 ≤ L) (hSysNonneg : 0 ≤ coreConst) (hH : 0 ≤ H) (hε : 0 < ε) (h1 : 0 < ε₁) (h2 : 0 < ε₂)
    (hη : η = ε₁ * (hb + 1)) (hW : hb ≤ W) (hWLe20 : W ≤ a * (H + 1)) (hErrLe18 : auxErr ≤ errBound5)
    (e1 : coreConst * ε₁ * a ≤ ε / 3) (e2 : a ≤ M * (ε / 3)) (hEpsMix : ε₂ * (ε₁ + coreConst) * a ≤ ε / 3) (hEpsTwoD : ε₂ * coreConst * d ≤ ε)
    (h : V ≤ M * ((baseTerm6 + χ * L) / f + coreConst * η) + A' + (W + auxErr) + ε₂ * (η + coreConst * (W + L + 1))) :
    V ≤ M * ((baseTerm6 + (χ + ε) * L) / f + ε * H) +
      (M * (coreConst * ε₁ * (a + 1)) + A' + a + errBound5 + ε₂ * (ε₁ + coreConst) * (a + 1)) := by
  have hMNonneg : 0 ≤ M := by linarith
  have hEtaLe : η ≤ ε₁ * (a * (H + 1) + 1) := by
    rw [hη]; exact mul_le_mul_of_nonneg_left (by linarith) h1.le
  have hScaledEta : coreConst * η ≤ ε / 3 * H + coreConst * ε₁ * (a + 1) := by
    have := mul_le_mul_of_nonneg_left hEtaLe hSysNonneg
    have := mul_le_mul_of_nonneg_right e1 hH
    nlinarith
  have hMulScaled : M * (coreConst * η) ≤ M * (ε / 3 * H + coreConst * ε₁ * (a + 1)) := mul_le_mul_of_nonneg_left hScaledEta hMNonneg
  have hWBound : W ≤ M * (ε / 3) * H + a := by
    have := mul_le_mul_of_nonneg_right e2 hH
    linarith
  have hEpsTwoMix : ε₂ * (η + coreConst * (W + 1)) ≤ M * (ε / 3) * H + ε₂ * (ε₁ + coreConst) * (a + 1) := by
    have c1 : coreConst * (W + 1) ≤ coreConst * (a * (H + 1) + 1) := mul_le_mul_of_nonneg_left (by linarith) hSysNonneg
    have c2 : ε₂ * (η + coreConst * (W + 1)) ≤ ε₂ * ((ε₁ + coreConst) * (a * (H + 1) + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) h2.le
    have hMulH := mul_le_mul_of_nonneg_right hEpsMix hH
    have hThirdLeM : ε / 3 * H ≤ M * (ε / 3) * H := by
      have : 0 ≤ (M - 1) * (ε / 3 * H) := mul_nonneg (by linarith) (by positivity)
      linarith
    nlinarith
  have hEpsTwoL : ε₂ * coreConst * L ≤ M * (ε * L / f) := by
    have c1 : ε₂ * coreConst ≤ ε / f := by
      rw [le_div_iff₀ hf]
      exact (mul_le_mul_of_nonneg_left hfd (by positivity)).trans hEpsTwoD
    have c2 : ε₂ * coreConst * L ≤ ε * L / f := by
      have := mul_le_mul_of_nonneg_right c1 hL
      rwa [div_mul_eq_mul_div] at this
    have : 0 ≤ (M - 1) * (ε * L / f) := mul_nonneg (by linarith) (by positivity)
    linarith
  have hSplitDiv : (baseTerm6 + (χ + ε) * L) / f = (baseTerm6 + χ * L) / f + ε * L / f := by ring
  rw [hSplitDiv]
  nlinarith

private theorem small {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : ∃ e > 0, e * x ≤ y :=
  ⟨y / (x + 1), by positivity, by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith⟩

theorem rational_place_bound_holds : FixedFieldPreperiodicBoundReduction := by
  intro pl hEt ch core ar g d n ε hg hε
  obtain ⟨n₀, n₁, N₀, A₀, h₀, h₁, hodd, A, hAEq⟩ := ar g n hg
  obtain ⟨coreConst, hSysNonneg, hCore⟩ := core g d N₀ hg
  obtain ⟨ε₁, p1, e1⟩ := small (x := coreConst * |A₀|) (y := ε / 3) (by positivity) (by positivity)
  obtain ⟨ε₂, p2, e2⟩ := small (x := (ε₁ + coreConst) * |A₀| + coreConst * d) (y := ε / 3) (by positivity) (by positivity)
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (|A₀| / (ε / 3))
  choose P hP using fun s => hEt d s ε₁ p1
  refine ⟨m₀ + 2, fun m hm => ?_⟩
  obtain ⟨A', hc⟩ := hCore m (by omega)
  refine ⟨m ^ 2 / 2 * (coreConst * ε₁ * (|A₀| + 1)) + A' + |A₀| +
    (∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A m s p.1 p.2 ε₂|) + ε₂ * (ε₁ + coreConst) * (|A₀| + 1), ?_⟩
  intro F E K _ _ _ _ _ _ _ _ _ C X R N f γ γ' hFE hd hgen hX hR _ hli hGen hinf hfin hDiscrGood
  have hN : N = dim g m := by
    have := finrank_span_eq_card hli
    rw [hGen, ((ch K X).1 g m hgen hg (by omega)).1] at this
    simpa using this.symm
  subst hN
  obtain ⟨Y, s, b, e, hCurve, hNormBound⟩ := hAEq F K C hgen
  obtain ⟨p, hp, r, u, huProp, hmo⟩ := hP s F hd b ⟨hCurve.branch.inj, hCurve.ne, hCurve.stability_of_bounds⟩
  have hHtNonneg : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hH : 0 ≤ C.H := (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  have key := hc F K n C E X Y n₀ n₁ s r b u e R f γ γ' A₀ _ ε₂ _ hFE hd hgen h₀ h₁ hodd (by have := huProp.1; omega)
    (by positivity) hX hCurve hmo (hNormBound m (by omega) r p.1 p.2 u huProp ε₂ p2) hR hGen ⟨hinf, hfin, hDiscrGood⟩
  have hE : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hmLarge : (m₀ + 2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m₀ := by positivity
  have hErrLe18 : A m s p.1 p.2 ε₂ ≤ ∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A m s p.1 p.2 ε₂| := by
    refine (le_abs_self _).trans ((Finset.single_le_sum (f := fun p => |A m s p.1 p.2 ε₂|)
      (fun _ _ => abs_nonneg _) hp).trans ?_)
    exact Finset.single_le_sum (f := fun s => ∑ p ∈ P s, |A m s p.1 p.2 ε₂|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by have := hCurve.card; omega))
  have hχ : (0 : ℝ) ≤ 2 * g - 2 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hY : 0 ≤ (R.sum (fun l k => k * logAbsNorm l) + (2 * g - 2) * logAbsDiscriminant2 F) / finrank ℚ F + coreConst * (ε₁ * (ht b + 1)) :=
    add_nonneg (div_nonneg (add_nonneg (Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _)
      (Real.log_natCast_nonneg _)) (mul_nonneg hχ (pl.plain F).2.2.2.1)) hF.le) (by positivity)
  replace key := key.trans (add_le_add_left (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_right
    (show (m : ℝ) * (m - 1) / 2 ≤ m ^ 2 / 2 by nlinarith) hY) _) _) _)
  have x1 : 0 ≤ ε₂ * (coreConst * d) := by positivity
  have hProdNonneg : 0 ≤ ε₂ * ((ε₁ + coreConst) * |A₀|) := by positivity
  have fin := bound_with_epsilon_errors (M := m ^ 2 / 2) (d := d) (a := |A₀|) (H := C.H) (ε := ε) (by nlinarith) hF
    (by exact_mod_cast hd) (pl.plain F).2.2.2.1 hSysNonneg hH hε p1 p2 rfl hCurve.height
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)) hErrLe18 (by linarith)
    (by rw [div_le_iff₀ (by positivity)] at hm₀
        exact hm₀.trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)))
    (by linarith) (by linarith) key
  rw [div_le_iff₀' hE] at fin
  exact fin

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
