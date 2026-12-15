/- Reading edition
Proves relative-rank inequalities under integer matrix congruences, scaling by tensor
powers and nested chains of saturated submodules, giving a telescoping lower bound in
terms of growth rates.
-/

module
public import P.Auxiliary.H.HeightFunctionsOnClosedSystems
public import P.Auxiliary.S.ShiftedUnitAndGrowthRates
public import P.Auxiliary.P.PowersOfSubspacesRelativeDimension

@[expose] public section

open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.EvaluationDefects
open SubmoduleModel SubmoduleModel.Sub Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {I I' Y Y' : T.Sub ι} {q : ℝ}

theorem map_add_le_sup {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} (t t' : Matrix κ ι R) (S : M.Sub ι) :
    S.map (t + t') ≤ S.map t ⊔ S.map t' := by
  change S.1.map (act2 M.W (t + t')) ≤ (S.map t).1 ⊔ (S.map t').1
  rintro _ ⟨x, hx, rfl⟩
  rw [arithmeticAction_add_apply]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩

theorem map_le_sup_of_entrywise_dvd_sub {ℓ : ℕ} (hT : T.isPadicScaling ℓ) {c : ℤ} (hc : c ≠ 0) {t t' : Matrix κ ι ℤ}
    (h : ∀ k i, c ∣ t k i - t' k i) (hY : Y ≤ T.o.pow ι) :
    Y.map t ≤ Y.map t' ⊔ T.scale2 (padicValInt ℓ c) (T.o.pow κ) := by
  classical
  choose s hs using h
  have ht : t = t' + (c • (1 : Matrix κ κ ℤ)) * Matrix.of s := by
    ext k i
    rw [Matrix.smul_mul, Matrix.one_mul]
    simp [← hs]
  have hO : (T.o.pow ι).map (Matrix.of s) ∈ T.C κ := T.mapMem _ _ base_pow_mem_closed
  rw [ht]
  refine (map_add_le_sup _ _ Y).trans (sup_le_sup_left ?_ _)
  calc Y.map ((c • (1 : Matrix κ κ ℤ)) * Matrix.of s)
      ≤ ((T.o.pow ι).map (Matrix.of s)).map (c • (1 : Matrix κ κ ℤ)) := by
        rw [map_map2]; exact map_mono2 _ hY
    _ = T.scale2 (padicValInt ℓ c) ((T.o.pow ι).map (Matrix.of s)) := hT _ hO c hc
    _ ≤ T.scale2 (padicValInt ℓ c) (T.o.pow κ) := (shift_le_shift_iff _ hO base_pow_mem_closed).2 (map_pow_le _ T.o)

theorem rel_add_rel_eq_mul_growth_rate (hI : T.isIntegralSaturated I) (hY : Y ≤ I) (hq : 0 ≤ q) :
    T.rel I (Y ⊔ T.scale2 q I) + T.rel Y (T.scale2 q (T.o.pow ι)) = ENNReal.ofReal (q * T.growthRate I) := by
  have hRelTensorEq : T.rel Y (T.scale2 q (T.o.pow ι)) = T.rel (Y ⊔ T.scale2 q I) (T.scale2 q I) := by
    rw [MeasuredSystem.rel_sup_left]
    refine MeasuredSystem.rel_eq_of_inf_eq _ ?_
    rw [← hI.2.2 q hq, ← inf_assoc, inf_eq_left.2 hY]
  rw [hRelTensorEq, ← T.rel_add le_sup_right (sup_le hY (T.pow_le_pow_of_le q hq I hI.1)), SubmoduleGrowthTheory.rel_self_shift_eq_mul_growthRate hI hq]

theorem rel_eq_of_sup_scaled_eq (hI : T.isIntegralSaturated I) (hI' : T.isIntegralSaturated I') (hr : T.growthRate I = T.growthRate I') (hY : Y ≤ I) (hY' : Y' ≤ I')
    (hq : 0 ≤ q) (h : Y ⊔ T.scale2 q (T.o.pow ι) = Y' ⊔ T.scale2 q (T.o.pow ι)) :
    T.rel I (Y ⊔ T.scale2 q I) = T.rel I' (Y' ⊔ T.scale2 q I') := by
  have e := rel_add_rel_eq_mul_growth_rate hI hY hq
  have e' := rel_add_rel_eq_mul_growth_rate hI' hY' hq
  rw [← MeasuredSystem.rel_sup_left _ Y, h, MeasuredSystem.rel_sup_left, hr, ← e'] at e
  exact (ENNReal.add_left_inj (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (e' ▸ le_add_self))).1 e

theorem rel_scaled_nat_mul_le (hI : I ∈ T.C ι) (hY : Y ∈ T.C ι) (hq : 0 ≤ q) (n : ℕ) :
    T.rel I (Y ⊔ T.scale2 (n * q) I) ≤ n * T.rel I (Y ⊔ T.scale2 q I) := by
  induction n with
  | zero => simp [shift_zero hI, T.rel_eq_zero_of_le le_sup_right]
  | succ n ih =>
    have hTensorMem : T.scale2 q I ∈ T.C ι := T.tensorPow_mem q I hI
    have hRelTensorStepLe : T.rel (Y ⊔ T.scale2 (n * q) I) (Y ⊔ T.scale2 ((n + 1 : ℕ) * q) I) ≤
        T.rel I (Y ⊔ T.scale2 q I) := by
      rw [MeasuredSystem.rel_sup_eq_right_of_le _ le_sup_left,
        ← rel_tensor_self ((n : ℝ) * q) hI ((T.C ι).supClosed hY hTensorMem),
        shift_sup _ hY hTensorMem, show T.scale2 ((n + 1 : ℕ) * q) I = T.scale2 (n * q) (T.scale2 q I) by
          rw [← shift_add5 _ _ hI]; push_cast; ring_nf]
      exact MeasuredSystem.rel_anti_right _ _ (sup_le_sup_right (T.pow_le_pow_of_le _ (by positivity) Y hY) _)
    refine (MeasuredSystem.rel_triangle _ _ _ _).trans ((add_le_add ih hRelTensorStepLe).trans_eq ?_)
    push_cast; ring

theorem rel_chain_le_growth_increment {H : ℕ → T.Sub ι} (pure : ∀ i, T.isIntegralSaturated (H i)) (mono : ∀ i, H i ≤ H (i + 1))
    {Z : T.Sub ι} (h₀ : H 0 ≤ Z) (hq : 0 ≤ q) (step : ∀ i, T.scale2 q (H (i + 1)) ≤ H i ⊔ Z) (n : ℕ) :
    T.rel (H n) Z + ENNReal.ofReal (q * T.growthRate (H 0)) ≤ ENNReal.ofReal (q * T.growthRate (H n)) := by
  induction n with
  | zero => rw [T.rel_eq_zero_of_le h₀, zero_add]
  | succ n ih =>
    have hB : T.rel (H n) (T.scale2 q (T.o.pow ι)) = ENNReal.ofReal (q * T.growthRate (H n)) := by
      rw [← T.rel_refl, (pure n).2.2 q hq, SubmoduleGrowthTheory.rel_self_shift_eq_mul_growthRate (pure n) hq]
    have e := rel_add_rel_eq_mul_growth_rate (pure (n + 1)) (mono n) hq
    rw [hB] at e
    refine (add_le_add (MeasuredSystem.rel_triangle _ _ (H n ⊔ Z) _) le_rfl).trans (le_of_le_of_eq ?_ e)
    rw [MeasuredSystem.rel_sup_left, add_assoc]
    exact add_le_add (MeasuredSystem.rel_anti_right _ _ (sup_le le_sup_left (step n))) ih

end AuxiliaryTheory.EvaluationDefects
