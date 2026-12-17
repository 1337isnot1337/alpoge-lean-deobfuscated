/- Reading edition
Proves the private inequality `error_budget_inequality`, the private existence result `small`, and
`combined_error_bound_holds : PluricanonicalVolumeReduction`. The result `small` chooses parameters
satisfying `ShiftChainCondition` after applying `ofReal2`, with a product bound by one third of a
positive value. The main proof applies `small` twice, combines the assumed `weightedMonomial`,
`core` and `hTail` inputs, and finishes with `error_budget_inequality`. Nothing here is computable
as stated.
-/

import P.SurfaceInequalities.B.BmyEffectiveInputStatements
import P.Vojta.B.BoundedRangeSums

noncomputable section

namespace ArithmeticCore.Vojta

open BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.TangentFrame
open Module ValuedFunctionFields NumberField Coordinates4
open scoped Classical

private theorem error_budget_inequality {V M baseTerm χ L f d coreConst η A' W V₀ heightConst errTerm ε ε₁ ε₂ a H hb : ℝ} (hM : 1 ≤ M) (hf : 0 < f) (hfd : f ≤ d)
    (hL : 0 ≤ L) (hConstNonneg : 0 ≤ coreConst) (hH : 0 ≤ H) (hε : 0 < ε) (h1 : 0 < ε₁) (h2 : 0 < ε₂)
    (hη : η = ε₁ * (hb + 1)) (hW : hb ≤ W) (hWLe : W ≤ a * (H + 1)) (hHeightConstLeErrTerm : heightConst ≤ errTerm)
    (e1 : coreConst * ε₁ * a ≤ ε / 3) (e2 : ε₂ ≤ ε / 3) (hProdBound : ε₂ * (ε₁ + coreConst) * a ≤ ε / 3) (hEpsBound : ε₂ * coreConst * d ≤ ε)
    (h : V ≤ M * ((baseTerm + χ * L) / f + coreConst * η) + A' + (V₀ + ε₂ * (H + 1) + heightConst) + ε₂ * (η + coreConst * (W + L + 1))) :
    V ≤ V₀ + M * ((baseTerm + (χ + ε) * L) / f + ε * H) +
      (M * (coreConst * ε₁ * (a + 1)) + A' + ε₂ + errTerm + ε₂ * (ε₁ + coreConst) * (a + 1)) := by
  have hMNonneg : 0 ≤ M := by linarith
  have hEtaLe : η ≤ ε₁ * (a * (H + 1) + 1) := by
    rw [hη]; exact mul_le_mul_of_nonneg_left (by linarith) h1.le
  have hScaledEta : coreConst * η ≤ ε / 3 * H + coreConst * ε₁ * (a + 1) := by
    have := mul_le_mul_of_nonneg_left hEtaLe hConstNonneg
    have := mul_le_mul_of_nonneg_right e1 hH
    nlinarith
  have hMulScaled : M * (coreConst * η) ≤ M * (ε / 3 * H + coreConst * ε₁ * (a + 1)) := mul_le_mul_of_nonneg_left hScaledEta hMNonneg
  have hEpsTwoLe : ε₂ * (H + 1) ≤ M * (ε / 3) * H + ε₂ := by
    have := mul_le_mul_of_nonneg_right e2 hH
    have : 0 ≤ (M - 1) * (ε / 3 * H) := mul_nonneg (by linarith) (by positivity)
    linarith
  have hEpsTwoMix : ε₂ * (η + coreConst * (W + 1)) ≤ M * (ε / 3) * H + ε₂ * (ε₁ + coreConst) * (a + 1) := by
    have c1 : coreConst * (W + 1) ≤ coreConst * (a * (H + 1) + 1) := mul_le_mul_of_nonneg_left (by linarith) hConstNonneg
    have c2 : ε₂ * (η + coreConst * (W + 1)) ≤ ε₂ * ((ε₁ + coreConst) * (a * (H + 1) + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) h2.le
    have hMulH := mul_le_mul_of_nonneg_right hProdBound hH
    have hThirdLeM : ε / 3 * H ≤ M * (ε / 3) * H := by
      have : 0 ≤ (M - 1) * (ε / 3 * H) := mul_nonneg (by linarith) (by positivity)
      linarith
    nlinarith
  have hEpsTwoL : ε₂ * coreConst * L ≤ M * (ε * L / f) := by
    have c1 : ε₂ * coreConst ≤ ε / f := by
      rw [le_div_iff₀ hf]
      exact (mul_le_mul_of_nonneg_left hfd (by positivity)).trans hEpsBound
    have c2 : ε₂ * coreConst * L ≤ ε * L / f := by
      have := mul_le_mul_of_nonneg_right c1 hL
      rwa [div_mul_eq_mul_div] at this
    have : 0 ≤ (M - 1) * (ε * L / f) := mul_nonneg (by linarith) (by positivity)
    linarith
  have hSplitDiv : (baseTerm + (χ + ε) * L) / f = (baseTerm + χ * L) / f + ε * L / f := by ring
  rw [hSplitDiv]
  nlinarith

private theorem small {α : Type} [HasSize α] {x : α → ℝ} {y : α → RealWithInverse} (hx : ShiftChainCondition x) (hy : ShiftChainCondition y) :
    ∃ e : α → ℝ, ShiftChainCondition (fun a => ofReal2 (e a)) ∧ ∀ a, 0 < (y a).val → 0 < e a ∧ e a * x a ≤ (y a).val / 3 :=
  ⟨fun a => (y a).val / (3 * (|x a| + 1)), hy.bounded_mk_div (by fun_prop) fun a => by linarith [abs_nonneg (x a)],
    fun a h => ⟨by positivity, by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [le_abs_self (x a)]⟩⟩

theorem combined_error_bound_holds : PluricanonicalVolumeReduction := by
  intro pl ch ⟨c₁, t₁, weightedMonomial⟩ ⟨c₂, c₃, t₂, t₃, core⟩ ⟨cN, combinedOffset, A, hTermBinary, hTermSeq, t₄, ar⟩
  obtain ⟨f₁, u₁, v₁⟩ := small (α := ℕ × ℕ × ℕ × ℕ × ℕ × RealWithInverse) (y := fun p => p.2.2.2.2.2)
    (x := fun p => c₂ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1) * |combinedOffset (p.1, p.2.1)|) (by fun_prop) (by fun_prop)
  have w₁ : ShiftChainCondition f₁ := u₁.bounded_val
  obtain ⟨f₂, hfTwo, v₂⟩ := small (α := ℕ × ℕ × ℕ × ℕ × ℕ × RealWithInverse) (y := fun p => p.2.2.2.2.2)
    (x := fun p => (f₁ p + c₂ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1)) * |combinedOffset (p.1, p.2.1)| +
      c₂ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1) * p.2.2.2.1 + 1) (by fun_prop) (by fun_prop)
  have w₂ : ShiftChainCondition f₂ := hfTwo.bounded_val
  have w₃ : ShiftChainCondition fun p : ℕ × ℕ × ℕ × ℕ × ℕ × RealWithInverse => A (p.1, p.2.1, p.2.2.1, p.2.2.2.2.1,
      ∑ s ∈ Finset.range (cN (p.1, p.2.1) + 1), c₁ (p.2.2.2.1, s, ofReal2 (f₁ p)), ofReal2 (f₂ p)) :=
    t₄.comp (.pair2 (by fun_prop) (.pair2 (by fun_prop) (.pair2 (by fun_prop) (.pair2 (by fun_prop) (.pair2
      (BoundedSums.shift_chain_condition_sum_range_nat (f := fun q : (ℕ × ℕ × ℕ × ℕ × ℕ × RealWithInverse) × ℕ => c₁ (q.1.2.2.2.1, q.2, ofReal2 (f₁ q.1)))
        (t₁.comp (.pair2 (by fun_prop) (.pair2 (by fun_prop) (u₁.comp (by fun_prop))))) (by fun_prop)) hfTwo)))))
  refine ⟨cN, combinedOffset, fun p => p.2.2.2.2.1 * (p.2.2.2.2.1 - 1) / 2 *
      (c₂ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1) * f₁ p * (|combinedOffset (p.1, p.2.1)| + 1)) +
      c₃ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1, p.2.2.2.2.1) + f₂ p + A (p.1, p.2.1, p.2.2.1, p.2.2.2.2.1,
      ∑ s ∈ Finset.range (cN (p.1, p.2.1) + 1), c₁ (p.2.2.2.1, s, ofReal2 (f₁ p)), ofReal2 (f₂ p)) +
      f₂ p * (f₁ p + c₂ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1)) * (|combinedOffset (p.1, p.2.1)| + 1), hTermBinary, hTermSeq,
    .real_add (.real_add (by fun_prop) w₃) (by fun_prop), fun g n hg => ?_⟩
  obtain ⟨n₀, n₁, N₀, A₀, hArith, eA, h₀, h₁, hodd, hTail⟩ := ar g n hg
  refine ⟨N₀, A₀, hArith, eA, fun J d m ε hm hε => ⟨_, rfl, ?_⟩⟩
  obtain ⟨coreConst, hCoreConstEq, hConstNonneg, hKey⟩ := core g d N₀ J hg
  obtain ⟨A', hAPrime, hc⟩ := hKey m hm
  obtain ⟨p1, e1⟩ := v₁ (g, n, J, d, m, ofReal2 ε) hε
  obtain ⟨p2, e2⟩ := v₂ (g, n, J, d, m, ofReal2 ε) hε
  dsimp only at e1 e2 ⊢
  rw [← hArith, ← eA, ← hCoreConstEq] at e1 e2 ⊢
  rw [← hAPrime]
  generalize f₁ (g, n, J, d, m, ofReal2 ε) = ε₁ at p1 e1 e2 ⊢
  generalize f₂ (g, n, J, d, m, ofReal2 ε) = ε₂ at p2 e2 ⊢
  obtain ⟨a, haDef⟩ : ∃ a, a = ∑ s ∈ Finset.range (N₀ + 1), c₁ (d, s, ofReal2 ε₁) := ⟨_, rfl⟩
  rw [← haDef]
  choose P hDataZ hP using fun s => weightedMonomial d s ε₁ p1
  clear hArith eA hCoreConstEq hAPrime v₁ v₂ w₃ core ar
  intro F K _ _ _ _ _ _ C hd hgen
  obtain ⟨Y, s, b, e, V, hSpecY, hV, hRest⟩ := hTail F K C hgen
  refine ⟨Y, s, b, V, ⟨hSpecY.branch, ⟨hSpecY.branch.inj, hSpecY.ne, hSpecY.stability_of_bounds⟩, hSpecY.rat.1, hSpecY.card⟩, hSpecY.height, hV, ?_⟩
  intro E _ _ _ R N f γ γ' hFE hR hli hSpanHyp hno
  have hN : N = dim g m := by
    have := finrank_span_eq_card hli
    rw [hSpanHyp, ((ch K Y).1 g m hgen hg hm).1] at this
    simpa using this.symm
  subst hN
  obtain ⟨p, hp, r, u, huProp, hmo⟩ := hP s F hd b ⟨hSpecY.branch.inj, hSpecY.ne, hSpecY.stability_of_bounds⟩
  have ha : ∀ j, polynomialSize3 (p.2 j) ≤ a := fun j => (hDataZ s p hp j).trans (haDef ▸ Finset.single_le_sum
    (f := fun s => c₁ (d, s, ofReal2 ε₁)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by have := hSpecY.card; omega)))
  have hHtNonneg : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hH : 0 ≤ C.H := (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  have key := hc F K n C E Y n₀ n₁ s r b u e R f γ γ' A₀ _ ε₂ _ hFE hd hgen h₀ h₁ hodd (by have := huProp.1; omega)
    (by positivity) hSpecY hmo (hRest J m hm r p.1 a p.2 u ha huProp ε₂ p2) hR hSpanHyp hno
  have hE : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hmTwo : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have x1 : 0 ≤ ε₂ * (coreConst * d) := by positivity
  have hProdNonneg : 0 ≤ ε₂ * ((ε₁ + coreConst) * |A₀|) := by positivity
  have fin := error_budget_inequality (M := m * (m - 1) / 2) (d := d) (a := |A₀|) (H := C.H) (ε := ε) (by nlinarith) hF
    (by exact_mod_cast hd) (pl.plain F).2.2.2.1 hConstNonneg hH hε p1 p2 rfl hSpecY.height
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)) le_rfl (by linarith) (by linarith)
    (by linarith) (by linarith) key
  rw [div_le_iff₀' hE] at fin
  exact fin

end ArithmeticCore.Vojta
