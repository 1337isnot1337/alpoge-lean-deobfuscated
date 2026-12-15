/- Reading edition
Combines arithmetic, core and charge estimates with an elementary three-step real
inequality and a choice of small parameters to prove the relative volume bound in the
fully relative setting.
-/

import P.SurfaceInequalities.R.RelativeVolumeImplication

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module ValuedFunctionFields NumberField Coordinates4
open scoped Classical

private theorem bound_with_baseline_and_epsilon_errors {V M baseTerm5 χ L f d coreConst η A' W V₀ lowerErr2 upperErr2 ε ε₁ ε₂ a H hb : ℝ} (hM : 1 ≤ M) (hf : 0 < f) (hfd : f ≤ d)
    (hL : 0 ≤ L) (hSysNonneg : 0 ≤ coreConst) (hH : 0 ≤ H) (hε : 0 < ε) (h1 : 0 < ε₁) (h2 : 0 < ε₂)
    (hη : η = ε₁ * (hb + 1)) (hW : hb ≤ W) (hWLe20 : W ≤ a * (H + 1)) (hErrLe18 : lowerErr2 ≤ upperErr2)
    (e1 : coreConst * ε₁ * a ≤ ε / 3) (e2 : ε₂ ≤ ε / 3) (hProdSmall2 : ε₂ * (ε₁ + coreConst) * a ≤ ε / 3) (hEpsBound20 : ε₂ * coreConst * d ≤ ε)
    (h : V ≤ M * ((baseTerm5 + χ * L) / f + coreConst * η) + A' + (V₀ + ε₂ * (H + 1) + lowerErr2) + ε₂ * (η + coreConst * (W + L + 1))) :
    V ≤ V₀ + M * ((baseTerm5 + (χ + ε) * L) / f + ε * H) +
      (M * (coreConst * ε₁ * (a + 1)) + A' + ε₂ + upperErr2 + ε₂ * (ε₁ + coreConst) * (a + 1)) := by
  have hMNonneg : 0 ≤ M := by linarith
  have hEtaLe : η ≤ ε₁ * (a * (H + 1) + 1) := by
    rw [hη]; exact mul_le_mul_of_nonneg_left (by linarith) h1.le
  have hScaledEta : coreConst * η ≤ ε / 3 * H + coreConst * ε₁ * (a + 1) := by
    have := mul_le_mul_of_nonneg_left hEtaLe hSysNonneg
    have := mul_le_mul_of_nonneg_right e1 hH
    nlinarith
  have hMulScaled : M * (coreConst * η) ≤ M * (ε / 3 * H + coreConst * ε₁ * (a + 1)) := mul_le_mul_of_nonneg_left hScaledEta hMNonneg
  have hEpsTwoLe : ε₂ * (H + 1) ≤ M * (ε / 3) * H + ε₂ := by
    have := mul_le_mul_of_nonneg_right e2 hH
    have : 0 ≤ (M - 1) * (ε / 3 * H) := mul_nonneg (by linarith) (by positivity)
    linarith
  have hEpsTwoMix : ε₂ * (η + coreConst * (W + 1)) ≤ M * (ε / 3) * H + ε₂ * (ε₁ + coreConst) * (a + 1) := by
    have c1 : coreConst * (W + 1) ≤ coreConst * (a * (H + 1) + 1) := mul_le_mul_of_nonneg_left (by linarith) hSysNonneg
    have c2 : ε₂ * (η + coreConst * (W + 1)) ≤ ε₂ * ((ε₁ + coreConst) * (a * (H + 1) + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) h2.le
    have hMulH := mul_le_mul_of_nonneg_right hProdSmall2 hH
    have hThirdLeM : ε / 3 * H ≤ M * (ε / 3) * H := by
      have : 0 ≤ (M - 1) * (ε / 3 * H) := mul_nonneg (by linarith) (by positivity)
      linarith
    nlinarith
  have hEpsTwoL : ε₂ * coreConst * L ≤ M * (ε * L / f) := by
    have c1 : ε₂ * coreConst ≤ ε / f := by
      rw [le_div_iff₀ hf]
      exact (mul_le_mul_of_nonneg_left hfd (by positivity)).trans hEpsBound20
    have c2 : ε₂ * coreConst * L ≤ ε * L / f := by
      have := mul_le_mul_of_nonneg_right c1 hL
      rwa [div_mul_eq_mul_div] at this
    have : 0 ≤ (M - 1) * (ε * L / f) := mul_nonneg (by linarith) (by positivity)
    linarith
  have hSplitDiv : (baseTerm5 + (χ + ε) * L) / f = (baseTerm5 + χ * L) / f + ε * L / f := by ring
  rw [hSplitDiv]
  nlinarith

private theorem small {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : ∃ e > 0, e * x ≤ y :=
  ⟨y / (x + 1), by positivity, by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith⟩

theorem relative_volume_bound_holds : RelativeVolumeImplication := by
  intro pl hSmall ch core ar g n hg
  obtain ⟨n₀, n₁, N₀, A₀, h₀, h₁, hodd, A, hAEq⟩ := ar g n hg
  refine ⟨N₀, A₀, fun d m ε hm hε => ?_⟩
  obtain ⟨coreConst, hSysNonneg, hCore⟩ := core g d N₀ hg
  obtain ⟨ε₁, p1, e1⟩ := small (x := coreConst * |A₀|) (y := ε / 3) (by positivity) (by positivity)
  obtain ⟨ε₂, p2, e2⟩ := small (x := (ε₁ + coreConst) * |A₀| + coreConst * d + 1) (y := ε / 3) (by positivity) (by positivity)
  choose P hP using fun s => hSmall d s ε₁ p1
  obtain ⟨A', hc⟩ := hCore m hm
  refine ⟨m * (m - 1) / 2 * (coreConst * ε₁ * (|A₀| + 1)) + A' + ε₂ +
    (∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A m s p.1 p.2 ε₂|) + ε₂ * (ε₁ + coreConst) * (|A₀| + 1), ?_⟩
  intro F K _ _ _ _ _ _ C hd hgen
  obtain ⟨Y, s, b, e, V, hSpecY, hV, hRest⟩ := hAEq F K C hgen
  refine ⟨Y, s, b, V, ⟨hSpecY.branch, ⟨hSpecY.branch.inj, hSpecY.ne, hSpecY.stability_of_bounds⟩, hSpecY.rat.1, hSpecY.card⟩, hSpecY.height, hV, ?_⟩
  intro E _ _ _ X R N f γ γ' hFE hX hR hli hGen hno
  have hN : N = dim g m := by
    have := finrank_span_eq_card hli
    rw [hGen, ((ch K X).1 g m hgen hg hm).1] at this
    simpa using this.symm
  subst hN
  obtain ⟨p, hp, r, u, huProp, hmo⟩ := hP s F hd b ⟨hSpecY.branch.inj, hSpecY.ne, hSpecY.stability_of_bounds⟩
  have hHtNonneg : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hH : 0 ≤ C.H := (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  have key := hc F K n C E X Y n₀ n₁ s r b u e R f γ γ' A₀ _ ε₂ _ hFE hd hgen h₀ h₁ hodd (by have := huProp.1; omega)
    (by positivity) hX hSpecY hmo (hRest m hm r p.1 p.2 u huProp ε₂ p2) hR hGen hno
  have hE : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hmTwoLe : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hErrLe18 : A m s p.1 p.2 ε₂ ≤ ∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A m s p.1 p.2 ε₂| := by
    refine (le_abs_self _).trans ((Finset.single_le_sum (f := fun p => |A m s p.1 p.2 ε₂|)
      (fun _ _ => abs_nonneg _) hp).trans ?_)
    exact Finset.single_le_sum (f := fun s => ∑ p ∈ P s, |A m s p.1 p.2 ε₂|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by have := hSpecY.card; omega))
  have x1 : 0 ≤ ε₂ * (coreConst * d) := by positivity
  have hProdNonneg : 0 ≤ ε₂ * ((ε₁ + coreConst) * |A₀|) := by positivity
  have fin := bound_with_baseline_and_epsilon_errors (M := m * (m - 1) / 2) (d := d) (a := |A₀|) (H := C.H) (ε := ε) (by nlinarith) hF
    (by exact_mod_cast hd) (pl.plain F).2.2.2.1 hSysNonneg hH hε p1 p2 rfl hSpecY.height
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)) hErrLe18 (by linarith) (by linarith)
    (by linarith) (by linarith) key
  rw [div_le_iff₀' hE] at fin
  exact fin

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
