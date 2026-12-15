/- Reading edition
Relates congruent matrix images modulo p-adic scaling and bounds relative dimensions for
repeated scaling and increasing chains of integral saturated submodules.
-/

module

public import P.Auxiliary.A.AsymptoticHeightOfClosedSubsystems
public import P.Auxiliary.S.ShiftedUnitsAndSaturatedGrowth
public import P.Auxiliary.M.MeasuredSubmodulePowersAndRelativeBounds

@[expose] public section

open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.EvaluationDefects
open SubmoduleModel SubmoduleModel.Sub Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {I I' Y Y' : T.Sub ι} {q : ℝ}

theorem map_add_le_sup {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} (t t' : Matrix κ ι R) (S : M.Sub ι) :
    S.map (t + t') ≤ S.map t ⊔ S.map t' := by
  rintro _ ⟨x, hx, rfl⟩
  exact mem_sup2.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, (arithmeticAction_add_apply t t' x).symm⟩

theorem map_le_sup_of_entrywise_dvd_sub {ℓ : ℕ} (hT : T.isPadicScaling ℓ) {c : ℤ} (hc : c ≠ 0) {t t' : Matrix κ ι ℤ}
    (h : ∀ k i, c ∣ t k i - t' k i) (hY : Y ≤ T.o.pow ι) :
    Y.map t ≤ Y.map t' ⊔ T.scale2 (padicValInt ℓ c) (T.o.pow κ) := by
  classical
  choose s hs using h
  have e : t = t' + (c • (1 : Matrix κ κ ℤ)) * Matrix.of s := by
    rw [Matrix.smul_mul, Matrix.one_mul]
    ext k i
    simp [← hs k i]
  rw [← hT _ base_pow_mem_closed c hc, e]
  refine (map_add_le_sup _ _ _).trans (sup_le_sup_left ?_ _)
  rw [← map_map2]
  exact map_mono2 _ ((map_mono2 _ hY).trans (map_pow_le _ _))

theorem rel_add_rel_eq_mul_growth_rate (hI : T.isIntegralSaturated I) (hY : Y ≤ I) (hq : 0 ≤ q) :
    T.rel I (Y ⊔ T.scale2 q I) + T.rel Y (T.scale2 q (T.o.pow ι)) = ENNReal.ofReal (q * T.growthRate I) := by
  have e : T.rel Y (T.scale2 q (T.o.pow ι)) = T.rel Y (T.scale2 q I) :=
    T.rel_eq_of_inf_eq (by rw [← hI.2.2 q hq, ← inf_assoc, inf_eq_left.2 hY])
  rw [e, ← T.rel_sup_left Y, ← T.rel_add le_sup_right (sup_le hY (SubmoduleGrowthTheory.tensor_pow_le_self_of_nonneg hI hq)),
    SubmoduleGrowthTheory.rel_self_shift_eq_mul_growthRate hI hq]

theorem rel_eq_of_sup_scaled_eq (hI : T.isIntegralSaturated I) (hI' : T.isIntegralSaturated I') (hr : T.growthRate I = T.growthRate I') (hY : Y ≤ I) (hY' : Y' ≤ I')
    (hq : 0 ≤ q) (h : Y ⊔ T.scale2 q (T.o.pow ι) = Y' ⊔ T.scale2 q (T.o.pow ι)) :
    T.rel I (Y ⊔ T.scale2 q I) = T.rel I' (Y' ⊔ T.scale2 q I') := by
  have e := rel_add_rel_eq_mul_growth_rate hI hY hq
  have e' := rel_add_rel_eq_mul_growth_rate hI' hY' hq
  have fin : T.rel Y' (T.scale2 q (T.o.pow ι)) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans e'.le)
  rw [← T.rel_sup_left Y (T.scale2 q (T.o.pow ι)), h, T.rel_sup_left, hr, ← e'] at e
  exact (ENNReal.add_left_inj fin).1 e

theorem rel_scaled_nat_mul_le (hI : I ∈ T.C ι) (hY : Y ∈ T.C ι) (hq : 0 ≤ q) (n : ℕ) :
    T.rel I (Y ⊔ T.scale2 (n * q) I) ≤ n * T.rel I (Y ⊔ T.scale2 q I) := by
  induction n with
  | zero => simp [T.rel_eq_zero_of_le, shift_zero hI]
  | succ n ih =>
    have tensorPowBinomTerm : T.rel (Y ⊔ T.scale2 (n * q) I) (Y ⊔ T.scale2 ((n + 1 : ℕ) * q) I) ≤ T.rel I (Y ⊔ T.scale2 q I) := by
      have hC : Y ⊔ T.scale2 q I ∈ T.C ι := (T.C ι).sup_mem hY (T.tensorPow_mem _ _ hI)
      rw [T.rel_sup_eq_right_of_le le_sup_left, ← rel_tensor_self (n * q) hI hC, shift_sup _ hY (T.tensorPow_mem _ _ hI), ← shift_add5 _ _ hI,
        Nat.cast_succ, add_one_mul]
      exact T.rel_anti_right _ (sup_le_sup_right (T.pow_le_pow_of_le _ (by positivity) Y hY) _)
    refine (T.rel_triangle _ (Y ⊔ T.scale2 (n * q) I) _).trans ?_
    rw [Nat.cast_succ (R := ℝ≥0∞), add_one_mul]
    exact add_le_add ih tensorPowBinomTerm

theorem rel_chain_le_growth_increment {H : ℕ → T.Sub ι} (pure : ∀ i, T.isIntegralSaturated (H i)) (mono : ∀ i, H i ≤ H (i + 1))
    {Z : T.Sub ι} (h₀ : H 0 ≤ Z) (hq : 0 ≤ q) (step : ∀ i, T.scale2 q (H (i + 1)) ≤ H i ⊔ Z) (n : ℕ) :
    T.rel (H n) Z + ENNReal.ofReal (q * T.growthRate (H 0)) ≤ ENNReal.ofReal (q * T.growthRate (H n)) := by
  induction n with
  | zero => rw [T.rel_eq_zero_of_le h₀, zero_add]
  | succ n ih =>
    have tensorPowBinomTerm := rel_add_rel_eq_mul_growth_rate (pure (n + 1)) (mono n) hq
    rw [SubmoduleGrowthTheory.rel_shifted_unit_eq_mul_growth_rate (pure n) hq] at tensorPowBinomTerm
    have h₁ : T.rel (H (n + 1)) (H n ⊔ Z) ≤ T.rel (H (n + 1)) (H n ⊔ T.scale2 q (H (n + 1))) :=
      T.rel_anti_right _ (sup_le le_sup_left (step n))
    have h₂ := T.rel_triangle (H (n + 1)) (H n ⊔ Z) Z
    rw [T.rel_sup_left] at h₂
    calc _ ≤ T.rel (H (n + 1)) (H n ⊔ Z) + T.rel (H n) Z + _ := add_le_add h₂ le_rfl
      _ = T.rel (H (n + 1)) (H n ⊔ Z) + (T.rel (H n) Z + _) := add_assoc _ _ _
      _ ≤ _ := (add_le_add h₁ ih).trans tensorPowBinomTerm.le

end AuxiliaryTheory.EvaluationDefects
