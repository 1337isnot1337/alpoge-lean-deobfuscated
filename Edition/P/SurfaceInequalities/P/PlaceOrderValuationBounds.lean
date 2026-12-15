/- Reading edition
Proves that order lower bounds at a place survive scalar multiples, differences and finite
sums, and computes residue values. Uses a nonarchimedean sum bound to assemble a valuation
estimate.
-/

import P.SurfaceInequalities.C.CoreBoundStatements

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module ValuedFunctionFields NumberField Coordinates4
open scoped Classical

namespace valuation_bound_assembly_holds

variable {K : Type} [Field K] [Algebra Qbar K] [IsCurveFunctionField Qbar K]

theorem upperTail_const_mul (hC : FunctionFieldInputs) (Q : Place5 Qbar K) {n : ℤ} (c : Qbar) {a : K} (h : Q.OrderAtLeast3 n a) :
    Q.OrderAtLeast3 n (algebraMap Qbar K c * a) := by
  by_cases hc : c = 0
  · left; simp [hc]
  by_cases ha : a = 0
  · left; simp [ha]
  rcases h with h | h
  · exact absurd h ha
  right
  have hc' : algebraMap Qbar K c ≠ 0 := (map_ne_zero _).mpr hc
  rw [hC.existence3 Qbar K Q _ _ hc' ha, hC.valZero Qbar K Q c hc, zero_add]
  exact h

theorem bounded_sub8 (hC : FunctionFieldInputs) (Q : Place5 Qbar K) {n : ℤ} {a b : K} (ha : Q.OrderAtLeast3 n a)
    (hb : Q.OrderAtLeast3 n b) : Q.OrderAtLeast3 n (a - b) := by
  have hb' : Q.OrderAtLeast3 n (-b) := by simpa using upperTail_const_mul hC Q (-1) hb
  rw [sub_eq_add_neg]
  exact hC.dualSpan Qbar K Q n a (-b) ha hb'

theorem bounded_sum27 (hC : FunctionFieldInputs) (Q : Place5 Qbar K) {n : ℤ} {ι : Type} (s : Finset ι) (g : ι → K)
    (h : ∀ i ∈ s, Q.OrderAtLeast3 n (g i)) : Q.OrderAtLeast3 n (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => left; simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact hC.dualSpan Qbar K Q n _ _ (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem val_eq_measure (hC : FunctionFieldInputs) (Q : Place5 Qbar K) {a : K} {c : Qbar}
    (h : Q.OrderAtLeast3 1 (a - algebraMap Qbar K c)) : Q.val a = c := by
  have hex : ∃ c : Qbar, Q.OrderAtLeast3 1 (a - algebraMap Qbar K c) := ⟨c, h⟩
  have hspec := Classical.choose_spec hex
  have hWitness : Q.val a = Classical.choose hex := by
    unfold Place5.val
    rw [dite_eq_left_of_eq_true (eq_true hex)]
  rw [hWitness]
  by_contra hNonzero
  have hcd : c - Classical.choose hex ≠ 0 := sub_ne_zero.mpr (Ne.symm hNonzero)
  have h2 : Q.OrderAtLeast3 1 (algebraMap Qbar K (c - Classical.choose hex)) := by
    have h3 := bounded_sub8 hC Q hspec h
    rwa [show a - algebraMap Qbar K (Classical.choose hex) - (a - algebraMap Qbar K c) =
      algebraMap Qbar K (c - Classical.choose hex) by rw [map_sub]; ring] at h3
  rcases h2 with h2 | h2
  · exact hcd ((map_eq_zero _).mp h2)
  · rw [hC.valZero Qbar K Q _ hcd] at h2
    norm_num at h2

theorem val_sum_smul (hC : FunctionFieldInputs) (Q : Place5 Qbar K) {r : ℕ} (f : Fin r → K) (a : Fin r → Qbar)
    (hf : ∀ k, Q.OrderAtLeast3 0 (f k)) : Q.val (∑ k, a k • f k) = ∑ k, a k * Q.val (f k) := by
  apply val_eq_measure hC
  have e : ∑ k, a k • f k - algebraMap Qbar K (∑ k, a k * Q.val (f k)) =
      ∑ k, algebraMap Qbar K (a k) * (f k - algebraMap Qbar K (Q.val (f k))) := by
    simp only [Algebra.smul_def, map_sum, map_mul, mul_sub, Finset.sum_sub_distrib]
  rw [e]
  exact bounded_sum27 hC Q _ _ fun k _ => upperTail_const_mul hC Q _ (hC.valMul Qbar K Q _ (hf k))

theorem nonarch_sum_le_of_forall_le (v : AbsoluteValue Qbar ℝ) (hWitness : IsNonarchimedean v) {ι : Type} (s : Finset ι)
    (g : ι → Qbar) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, v (g i) ≤ B) : v (∑ i ∈ s, g i) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hWitness _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

end valuation_bound_assembly_holds

theorem valuation_bound_assembly_holds : DeterminantBoundReduction := by
  intro hC hAux K _ _ _ X s b hb v m r f γ A hm hA hf hbound Q hQ
  have hInfNonneg : ∀ j, 0 ≤ ⨅ l, v ((Q j).val X.x - b l) :=
    fun j => Real.iInf_nonneg fun l => v.nonneg _
  have hInfLe : ∀ j l, (⨅ l, v ((Q j).val X.x - b l)) ≤ v ((Q j).val X.x - b l) :=
    fun j l => ciInf_le (Set.finite_range _).bddBelow l
  have hfac : (0 : ℝ) ≤ r.factorial * A ^ r := by positivity
  by_cases hpos : ∀ j, 0 < ⨅ l, v ((Q j).val X.x - b l)
  swap
  · push Not at hpos
    obtain ⟨j, hj⟩ := hpos
    have hj0 : (⨅ l, v ((Q j).val X.x - b l)) = 0 := le_antisymm hj (hInfNonneg j)
    have hz : weightedEvaluationDet v X b m f Q = 0 := by
      unfold weightedEvaluationDet
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj0]; exact zero_pow hm.ne'), mul_zero]
    rw [hz, mul_zero]
    exact ⟨hfac, fun _ => by positivity⟩
  have hVanish : ∀ j k, (Q j).OrderAtLeast3 0 (f k) := by
    intro j k
    have hnot : (Q j).val X.x ∉ Set.range b := by
      rintro ⟨l, hl⟩
      have h1 := (hpos j).trans_le (hInfLe j l)
      rw [hl, sub_self, map_zero] at h1
      exact lt_irrefl _ h1
    exact (hAux K X s b hb m (f k) (hf k) (Q j) (hQ j) hnot).1
  set ρ : Fin r → ℝ := fun j => ⨅ l, v ((Q j).val X.x - b l) with hρ
  set N : Matrix (Fin r) (Fin r) Qbar := Matrix.of fun i j => (Q j).val (∑ k, γ i k • f k) with hN
  have hmul : γ * Matrix.of (fun i j => (Q j).val (f i)) = N := by
    ext i j
    rw [Matrix.mul_apply, hN, Matrix.of_apply, valuation_bound_assembly_holds.val_sum_smul hC (Q j) f (γ i) (fun k => hVanish j k)]
    simp
  have hP : 0 < ∏ j, ρ j ^ m := Finset.prod_pos fun j _ => pow_pos (hpos j) m
  have heq : v γ.det * weightedEvaluationDet v X b m f Q = v N.det * ∏ j, ρ j ^ m := by
    unfold weightedEvaluationDet
    rw [← mul_assoc, ← map_mul, ← Matrix.det_mul, hmul]
  have hPermTermLe : ∀ σ : Equiv.Perm (Fin r),
      v (((Equiv.Perm.sign σ : ℤ) : Qbar) * ∏ i, N (σ i) i) * ∏ j, ρ j ^ m ≤ A ^ r := by
    intro σ
    have hs : v (((Equiv.Perm.sign σ : ℤ) : Qbar) * ∏ i, N (σ i) i) = v (∏ i, N (σ i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, map_prod, ← Finset.prod_mul_distrib]
    calc ∏ i, v (N (σ i) i) * ρ i ^ m ≤ ∏ _i : Fin r, A :=
          Finset.prod_le_prod₀ (fun i _ => mul_nonneg (v.nonneg _) (pow_nonneg (hInfNonneg i) m))
            fun i _ => hbound (σ i) (Q i) (hQ i) (ρ i) (hpos i) (hInfLe i)
      _ = A ^ r := by simp
  rw [heq, Matrix.det_apply']
  refine ⟨?_, fun hWitness => ?_⟩
  · calc v (∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : Qbar) * ∏ i, N (σ i) i) *
          ∏ j, ρ j ^ m
        ≤ (∑ σ : Equiv.Perm (Fin r), v (((Equiv.Perm.sign σ : ℤ) : Qbar) * ∏ i, N (σ i) i)) *
          ∏ j, ρ j ^ m := mul_le_mul_of_nonneg_right (v.sum_le _ _) hP.le
      _ = ∑ σ : Equiv.Perm (Fin r), v (((Equiv.Perm.sign σ : ℤ) : Qbar) * ∏ i, N (σ i) i) *
          ∏ j, ρ j ^ m := Finset.sum_mul _ _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin r), A ^ r := Finset.sum_le_sum fun σ _ => hPermTermLe σ
      _ = r.factorial * A ^ r := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  · rw [← le_div_iff₀ hP]
    exact valuation_bound_assembly_holds.nonarch_sum_le_of_forall_le v hWitness _ _ _ (div_nonneg (by positivity) hP.le)
      fun σ _ => (le_div_iff₀ hP).mpr (hPermTermLe σ)

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
