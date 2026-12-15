/- Reading edition
Extends a discrete valuation to a real nonarchimedean absolute value on an algebraic
extension, normalizing a uniformizer to exp(−w) by rational rank arguments.
-/

import P.Varieties.I.ImportedAssumptionsAndReductions
import P.Hypersurfaces.V.ValuationExtensionsAndConjugateProducts
set_option autoImplicit false

open UniformBounds2
namespace ProjectiveVarieties2.K

namespace AbsoluteValueExt
variable {E L Γ : Type} [Field E] [Field L] [Algebra E L] [LinearOrderedCommGroupWithZero Γ]

theorem exists_pow_valuation_eq_of_algebraic2 (V : Valuation L Γ) {x : L} (x0 : x ≠ 0) (h : IsAlgebraic E x) : ∃ n : ℕ, 0 < n ∧ ∃ a : E, a ≠ 0 ∧ V x ^ n = V (algebraMap E L a) := by
  classical
  obtain ⟨P, p, e⟩ := h
  have two : ∀ i ∈ P.support, ∀ j ∈ P.support, i < j → V (algebraMap E L (P.coeff i) * x ^ i) = V (algebraMap E L (P.coeff j) * x ^ j) →
      ∃ n : ℕ, 0 < n ∧ ∃ a : E, a ≠ 0 ∧ V x ^ n = V (algebraMap E L a) := fun i m768693 j hMemErase4 l o => by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt l
    have z := Polynomial.mem_support_iff.1 hMemErase4
    rw [map_mul, map_mul, map_pow, map_pow, add_assoc i, add_comm i, pow_add, ← mul_assoc] at o
    rw [add_assoc i, add_comm i] at z
    exact ⟨t + 1, t.succ_pos, _, div_ne_zero (Polynomial.mem_support_iff.1 m768693) z, by
      rw [map_div₀, map_div₀, mul_right_cancel₀ (pow_ne_zero i ((map_ne_zero V).2 x0)) o, mul_div_cancel_left₀ _ (by simpa using z)]⟩
  obtain ⟨i, m768693, hi⟩ := P.support.exists_max_image (fun i => V (algebraMap E L (P.coeff i) * x ^ i)) (Polynomial.support_nonempty.2 p)
  by_contra c
  have z : V (algebraMap E L (P.coeff i) * x ^ i) ≠ 0 := by simpa [x0] using Polynomial.mem_support_iff.1 m768693
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, ← Finset.add_sum_erase _ _ m768693] at e
  refine z ((V.map_add_eq_of_lt_left (V.map_sum_lt z fun j hMemErase4 => ?_)).symm.trans ((congrArg V e).trans V.map_zero))
  obtain ⟨n, hMemErase4⟩ := Finset.mem_erase.1 hMemErase4
  exact (hi j hMemErase4).lt_of_ne fun o => c (n.lt_or_gt.elim (fun l => two j hMemErase4 i m768693 l o) fun l => two i m768693 j hMemErase4 l o.symm)

theorem exists_absoluteValue_of_rank_one (V : Valuation L Γ) {t : L} (t0 : t ≠ 0) (t1 : V t < 1) (h : ∀ x, x ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∃ z : ℤ, V x ^ n = V t ^ z) {w : ℝ} (hWeightPos9 : 0 < w) :
    ∃ v : AbsoluteValue L ℝ, IsNonarchimedean v ∧ v t = Real.exp (-w) ∧ ∀ a b, v a ≤ v b ↔ V a ≤ V b := by
  classical
  have p0 := V.pos_iff.2 t0
  have le : ∀ {g g' : Γ} {n n' : ℕ} {z z' : ℤ}, 0 < n → 0 < n' → g ^ n = V t ^ z → g' ^ n' = V t ^ z' → (g ≤ g' ↔ (z' / n' : ℝ) ≤ z / n) := by
    intro g g' n n' z z' a b e e'
    rw [← pow_le_pow_iff_left₀ zero_le zero_le (Nat.mul_pos a b).ne', pow_mul, pow_mul', e, e', ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
      zpow_le_zpow_iff_right_of_lt_one₀ p0 t1, div_le_div_iff₀ (Nat.cast_pos.2 b) (Nat.cast_pos.2 a)]
    norm_cast
  choose! n n0 z e using h
  have eq : ∀ {x} {m : ℕ} {y : ℤ}, x ≠ 0 → 0 < m → V x ^ m = V t ^ y → (z x / n x : ℝ) = y / m := fun {x _ _} a b c =>
    le_antisymm ((le b (n0 x a) c (e x a)).1 le_rfl) ((le (n0 x a) b (e x a) c).1 le_rfl)
  obtain ⟨f, hF0, f1⟩ : ∃ f : L → ℝ, f 0 = 0 ∧ ∀ x, x ≠ 0 → f x = Real.exp (-w * (z x / n x)) :=
    ⟨fun x => if x = 0 then 0 else _, if_pos rfl, fun x h => if_neg h⟩
  have hFPos : ∀ x, x ≠ 0 → 0 < f x := fun x a => (Real.exp_pos _).trans_eq (f1 x a).symm
  have nn : ∀ x, 0 ≤ f x := fun x => (eq_or_ne x 0).elim (fun a => by rw [a, hF0]) fun a => (hFPos x a).le
  have iff : ∀ a b, f a ≤ f b ↔ V a ≤ V b := fun a b => by
    rcases eq_or_ne a 0 with rfl | p
    · exact iff_of_true (hF0.trans_le (nn b)) (V.map_zero.trans_le zero_le)
    rcases eq_or_ne b 0 with rfl | q
    · exact iff_of_false (hF0.trans_lt (hFPos a p)).not_ge (V.map_zero.trans_lt (V.pos_iff.2 p)).not_ge
    rw [f1 a p, f1 b q, Real.exp_le_exp, le (n0 a p) (n0 b q) (e a p) (e b q), neg_mul, neg_mul, neg_le_neg_iff, mul_le_mul_iff_right₀ hWeightPos9]
  have hNonarch3 : IsNonarchimedean f := fun a b => le_max_iff.2 ((le_max_iff.1 (V.map_add a b)).imp (iff _ _).2 (iff _ _).2)
  refine ⟨{ toFun := f, map_mul' := fun a b => ?_, nonneg' := nn, eq_zero' := fun x => ⟨fun a => by_contra fun c => (hFPos x c).ne' a, fun a => a ▸ hF0⟩
            add_le' := fun a b => (hNonarch3 a b).trans (max_le_add_of_nonneg (nn a) (nn b)) }, hNonarch3, ?_, iff⟩
  · rcases eq_or_ne a 0 with rfl | p
    · rw [zero_mul, hF0, zero_mul]
    rcases eq_or_ne b 0 with rfl | q
    · rw [mul_zero, hF0, mul_zero]
    have a0 : (n a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (n0 a p).ne'
    have hNbNeZero : (n b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (n0 b q).ne'
    rw [f1 _ (mul_ne_zero p q), f1 a p, f1 b q, ← Real.exp_add, ← mul_add, eq (y := z a * n b + z b * n a) (mul_ne_zero p q) (Nat.mul_pos (n0 a p) (n0 b q)) (by
      rw [map_mul, mul_pow, pow_mul, pow_mul', e a p, e b q, zpow_add₀ p0.ne', zpow_mul, zpow_mul, zpow_natCast, zpow_natCast])]
    push_cast
    field_simp
  · exact (f1 t t0).trans (by rw [eq (y := 1) t0 one_pos (by simp)]; simp)

end AbsoluteValueExt

open AbsoluteValueExt in
theorem absolute_value_extension_of_assumptions : ImportedAssumptions → AbsoluteValueExtension := by
  intro _ E L _ _ _ _ O π w d u hWeightPos9
  obtain ⟨V, rfl⟩ := SmoothHypersurfaces2.ValuationExtensionsAndNorms.ext (L := L) O
  have q : (V.comap (algebraMap E L)).valuation.IsEquiv (V.valuation.comap (algebraMap E L)) := (Valuation.isEquiv_iff_val_le_one).2 fun {x} => by
    rw [ValuationSubring.valuation_le_one_iff, Valuation.comap_apply, ValuationSubring.valuation_le_one_iff]; rfl
  generalize V.comap (algebraMap E L) = O at d u q
  have i : Irreducible (⟨π, (O.valuation_le_one_iff π).1 u.2.1.le⟩ : O) :=
    IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _ (fun z => u.1 (congrArg Subtype.val z)) (le_antisymm (fun a m => by
      obtain ⟨c, e⟩ := (O.valuation_le_iff _ _).1 (u.2.2 a ((O.valuation_lt_one_iff a).1 m))
      exact Ideal.mem_span_singleton'.2 ⟨c, Subtype.ext e⟩) ((Ideal.span_singleton_le_iff_mem _).2 ((O.valuation_lt_one_iff _).2 u.2.1)))
  obtain ⟨v, hNonarch3, e, h⟩ := exists_absoluteValue_of_rank_one V.valuation ((map_ne_zero (algebraMap E L)).2 u.1) (q.lt_one_iff_lt_one.1 u.2.1) (fun x x0 => by
    obtain ⟨n, n0, a, a0, e⟩ := exists_pow_valuation_eq_of_algebraic2 V.valuation x0 (Algebra.IsAlgebraic.isAlgebraic (R := E) x)
    obtain ⟨z, c, rfl⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible i a0
    refine ⟨n, n0, z, e.trans ?_⟩
    rw [← map_zpow₀ V.valuation, ← map_zpow₀ (algebraMap E L)]
    refine q.eq_iff.1 ?_
    rw [Units.smul_def, Algebra.smul_def, map_mul]
    exact (congrArg (· * _) (O.valuation_unit c)).trans (one_mul _)) hWeightPos9
  exact ⟨v, hNonarch3, e, fun a b => (h _ _).trans (q a b).symm⟩

end ProjectiveVarieties2.K
