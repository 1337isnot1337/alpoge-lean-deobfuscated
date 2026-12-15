/- Reading edition
Defines a minimal diagonal-size functional for asymptotic restriction, proves monotonicity
properties, and uses a separation argument to characterize asymptotic restriction by
asymptotically monotone tensor valuations.
-/

module

public import P.Auxiliary.A.AsymptoticRestrictionTensorSums
public import P.Auxiliary.B.BasicPropertiesOfTensorValuations
import P.Auxiliary.D.DiagonalRestrictionAsymptotics

@[expose] public section


open Finset

namespace AuxiliaryTheory.OrderDual

open TensorRestrictions (Cone FiniteTensor ofFunction AsympRestriction SubFamily card_cone_asymp_restriction)

theorem exists_cone_func_mul_le {M : Type*} [Mul M] [One M] {c : M → ℝ} {C : Set (M → ℝ)}
    (hC : Cone c C) (S T : M) {l : ℝ}
    (hl : 0 ≤ l) (p : ℕ → M → ℝ) (hp : ∀ m, p m ∈ C) (h1 : ∀ m, 1 ≤ p (m + 1) 1)
    (step : ∀ m W, l * p (m + 1) (T * W) ≤ p m (S * W)) :
    ∃ f ∈ C, f 1 = 1 ∧ ∀ W, l * f (T * W) ≤ f (S * W) := by
  obtain ⟨f, hf, f1, hR⟩ := hC.ultralimitFiltration (Set.range fun W => (l, T * W, 1, S * W))
    (fun r => r.1 * p 0 r.2.1) fun ε hε => by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      have hpos : ∀ m U, 0 ≤ p m U := fun m U => (hC.rowSchedule _ (hp m) U).1
      have hf1 : (N : ℝ) ≤ (∑ m ∈ range (N + 1), p m) 1 := by
        have := sum_le_sum fun i (_ : i ∈ range N) => h1 i
        simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
        rw [Finset.sum_apply, sum_range_succ']
        linarith [hpos 0 1]
      rw [div_lt_iff₀ hε] at hN
      have hOneLeEpsilonMulSum : 1 ≤ ε * (∑ m ∈ range (N + 1), p m) 1 := by nlinarith
      refine ⟨_, hC.sum2 p hp _, by nlinarith, ?_⟩
      rintro _ ⟨W, rfl⟩
      have hs := sum_le_sum fun m (_ : m ∈ range (N + 1)) => step m W
      rw [← mul_sum, sum_range_succ] at hs
      simp only [Finset.sum_apply, sum_range_succ' _ N] at *
      nlinarith [mul_le_mul_of_nonneg_left hOneLeEpsilonMulSum (mul_nonneg hl (hpos 0 (T * W))),
        mul_nonneg hl (hpos (N + 1) (T * W))]
  exact ⟨f, hf, f1, fun W => by simpa using hR _ ⟨W, rfl⟩⟩

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {O : GrowthClass}

noncomputable def ν (O : GrowthClass) (B : (∀ v, Y v) → ℚ) (U : FiniteTensor ℚ V) : ℝ :=
  (sInf {J : ℕ | AsympRestricts O U.f (tensor2 (diagonalIndicator (A := Fin J) univ) B)} : ℕ)

variable [Inhabited V] {B : (∀ v, Y v) → ℚ}

omit [Inhabited V] in
theorem nu_le_of_asympRestricts {U : FiniteTensor ℚ V} {J : ℕ} (h : AsympRestricts O U.f (tensor2 (diagonalIndicator (A := Fin J) univ) B)) :
    ν O B U ≤ J :=
  Nat.cast_le.mpr (Nat.sInf_le h)

theorem exists_nu_eq_nat (hB : Integral B) (h0 : B ≠ 0) (U : FiniteTensor ℚ V) :
    ∃ J : ℕ, ν O B U = J ∧ AsympRestricts O U.f (tensor2 (diagonalIndicator (A := Fin J) univ) B) :=
  ⟨_, rfl, Nat.sInf_mem (s := {J : ℕ | AsympRestricts O U.f (tensor2 (diagonalIndicator (A := Fin J) univ) B)})
    ⟨_, AsympRestricts.of_ratRestricts ((integral_diagonal _).tensor2 hB) (FirstMomentExtension.RestrictsWithDiagonal.card U.f h0)⟩⟩

theorem asympRestriction_nu (hB : Integral B) (h0 : B ≠ 0) : AsympRestriction (ν O B) where
  mono S T h := by
    obtain ⟨J, hIndexJ, h'⟩ := exists_nu_eq_nat (O := O) hB h0 T
    rw [hIndexJ]
    exact nu_le_of_asympRestricts (AsympRestricts.ratRestricts_trans ((integral_diagonal _).tensor2 hB) h h')
  add X _ F G := by
    obtain ⟨J, hIndexJ, h⟩ := exists_nu_eq_nat (O := O) hB h0 (ofFunction F)
    obtain ⟨J', hJ', h'⟩ := exists_nu_eq_nat (O := O) hB h0 (ofFunction G)
    have := nu_le_of_asympRestricts (U := ofFunction (F + G)) (asymp_restricts_add hB h0 h h')
    push_cast at this
    linarith
  zero X _ := le_antisymm
    (by simpa using nu_le_of_asympRestricts (U := ofFunction 0) (J := 0)
          (AsympRestricts.of_ratRestricts ((integral_diagonal _).tensor2 hB) (intRestricts_zero _).upper_companion))
    (by unfold ν; positivity)

theorem asympRestricts_tensor_left_trans {X' : V → Type} [∀ v, Fintype (X' v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, X' v) → ℚ} {U : (∀ v, Z v) → ℚ} (hB : Integral B) (h : AsympRestricts O S T)
    (h' : AsympRestricts O (tensor2 T U) B) : AsympRestricts O (tensor2 S U) B := by
  obtain ⟨q, hq, hSmulU⟩ := exists_integral_scaling U
  have hU := RatRestricts.smul (q : ℚ)⁻¹ ((q : ℚ) • U)
  rw [inv_smul_smul₀ (Nat.cast_pos.mpr hq).ne'] at hU
  exact AsympRestricts.ratRestricts_trans hB ((RatRestricts.refl2 S).tensor2 hU)
    ((h.tensor2 _ hSmulU).trans hB (AsympRestricts.ratRestricts_trans hB ((RatRestricts.refl2 T).tensor2 (RatRestricts.smul _ U)) h'))

def asympRestrictsRelations (O : GrowthClass) (V : Type) [Fintype V] [DecidableEq V] :
    Set (ℝ × FiniteTensor ℚ V × ℝ × FiniteTensor ℚ V) :=
  {r | ∃ S T : FiniteTensor ℚ V, AsympRestricts O S.f T.f ∧ r = (1, S, 1, T)}

theorem nu_respects_relations (hB : Integral B) (h0 : B ≠ 0) :
    ∀ r ∈ asympRestrictsRelations O V, ∀ U, r.1 * ν O B (r.2.1 * U) ≤ r.2.2.1 * ν O B (r.2.2.2 * U) := by
  rintro _ ⟨S, T, h, rfl⟩ U
  obtain ⟨J, hIndexJ, h'⟩ := exists_nu_eq_nat (O := O) hB h0 (T * U)
  rw [one_mul, one_mul, hIndexJ]
  exact nu_le_of_asympRestricts (U := S * U) (asympRestricts_tensor_left_trans ((integral_diagonal _).tensor2 hB) h h')

theorem nu_tensorPow_step_le {A A' : Type} [Fintype A] [Fintype A'] (S : (V → A) → ℚ) {T : (V → A') → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) (m : ℕ) (W : FiniteTensor ℚ V) :
    ν O (scale2 (m + 1) T) (ofFunction (scale2 (m + 1) S) * (ofFunction T * W)) ≤
      ν O (scale2 m T) (ofFunction (scale2 m S) * (ofFunction S * W)) := by
  obtain ⟨J, hIndexJ, h⟩ := exists_nu_eq_nat (O := O) (hT.scale2 m) (tensorPow_ne_zero h0 m) (ofFunction (scale2 m S) * (ofFunction S * W))
  rw [hIndexJ]
  refine nu_le_of_asympRestricts (AsympRestricts.ratRestricts_trans ((integral_diagonal _).tensor2 (hT.scale2 _))
    (RatRestricts.sub' (S := tensor2 (scale2 (m + 1) S) (tensor2 T W.f)) (T := tensor2 (tensor2 (scale2 m S) (tensor2 S W.f)) T)
      (fun v x => ((Fin.tail x.1, x.1 0, x.2.2), x.2.1)) fun x => ?_)
    (AsympRestricts.trans_ratRestricts ((integral_diagonal _).tensor2 (hT.scale2 _)) (h.tensor2 T hT)
      (RatRestricts.sub' (fun v x => (x.1.1, Fin.cons x.2 x.1.2)) fun x => ?_)))
  · simp only [tensor2, scale2, Fin.prod_univ_succ, Fin.tail]
    ring
  · dsimp [tensor2, scale2]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring

theorem exists_separating_functional {A A' : Type} [Fintype A] [Fintype A'] {S : (V → A) → ℚ} {T : (V → A') → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) (h : ¬AsympRestricts O S T) :
    ∃ φ : FiniteTensor ℚ V → ℝ, SubFamily φ ∧ φ (ofFunction T) < φ (ofFunction S) ∧
      ∀ S' T' : FiniteTensor ℚ V, AsympRestricts O S'.f T'.f → φ S' ≤ φ T' := by
  have := mt (AsympRestricts.of_amortized_power_diagonal hT h0) h
  push_neg at this
  obtain ⟨η, hη, hno⟩ := this
  have hC := (card_cone_asymp_restriction (K := ℚ) (V := V)).cut2 (asympRestrictsRelations O V)
  have hν := fun m => And.intro (asympRestriction_nu (O := O) (hT.scale2 m) (tensorPow_ne_zero h0 m))
    (nu_respects_relations (O := O) (hT.scale2 m) (tensorPow_ne_zero h0 m))
  obtain ⟨f, hf, f1, hFBound⟩ := exists_cone_func_mul_le hC (ofFunction S) (ofFunction T) (Real.exp_pos η).le
    (fun m => Real.exp (-(η * m)) • fun W => ν O (scale2 m T) (ofFunction (scale2 m S) * W))
    (fun m => hC.smul _ (hC.tr _ (hν m) _) _ (Real.exp_pos _).le) (fun m => by
      obtain ⟨J, hIndexJ, hJBound⟩ := exists_nu_eq_nat (O := O) (hT.scale2 (m + 1)) (tensorPow_ne_zero h0 (m + 1))
        (ofFunction (scale2 (m + 1) S))
      have hlt := lt_of_not_ge fun hle => hno (m + 1) J m.succ_pos hle hJBound
      simp only [Pi.smul_apply, smul_eq_mul, hC.one _ (hν (m + 1)), hIndexJ, Real.exp_neg]
      rw [inv_mul_eq_div, one_le_div (Real.exp_pos _)]
      exact hlt.le) fun m W => by
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Real.exp_add]
      rw [show η + -(η * ↑(m + 1)) = -(η * m) by push_cast; ring]
      exact mul_le_mul_of_nonneg_left (nu_tensorPow_step_le S hT h0 m W) (Real.exp_pos _).le
  obtain ⟨φ, hφ, hR⟩ := AsympRestriction.toFamily2 hf.1 f1 (insert (Real.exp η, ofFunction T, 1, ofFunction S) (asympRestrictsRelations O V)) (by
    rintro r (rfl | hr) U
    · simpa using hFBound U
    · exact hf.2 r hr U)
  obtain ⟨t, ht⟩ := Function.ne_iff.mp h0
  have h1 := hR _ (Set.mem_insert _ _)
  have h2 := hφ.one_le_height T t ht
  refine ⟨φ, hφ, ?_, fun S' T' h => by
    simpa using hR (1, S', 1, T') (Set.mem_insert_of_mem _ ⟨S', T', h, rfl⟩)⟩
  dsimp only at h1
  nlinarith [Real.add_one_lt_exp hη.ne']

theorem exists_tensorValuation_of_point {φ : FiniteTensor ℚ V → ℝ} (hφ : SubFamily φ)
    (hMonotone3 : ∀ S T : FiniteTensor ℚ V, AsympRestricts O S.f T.f → φ S ≤ φ T) :
    ∃ F : TensorValuation V, F.AsympMonotone O ∧ ∀ x : LabeledTensor V, F.val x = Real.log (φ (ofFunction (push x.y x.T))) := by
  obtain ⟨F, hF⟩ := TensorValuation.exists_of_log_valuation hφ
  refine ⟨F, fun {W} X' Y' _ _ _ _ S T y _ _ hS0 _ h => ?_, hF⟩
  rcases isEmpty_or_nonempty W with _ | _
  · exact (F.preservesRelation2 S y isEmptyElim).trans_le (F.preservesRelation2 T y isEmptyElim).ge
  rw [hF, hF]
  obtain ⟨t, ht⟩ := Function.ne_iff.mp (push_ne_zero hS0 y)
  exact Real.log_le_log (by linarith [hφ.one_le_height _ t ht]) (hMonotone3 _ _ (h.push y))

theorem asympRestricts_of_forall_val_le {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ F : TensorValuation V, F.AsympMonotone O → F.val (mkLabeled S id) ≤ F.val (mkLabeled T id)) : AsympRestricts O S T := by
  by_contra hST
  obtain ⟨φ, hφ, hlt, hMonotone3⟩ := exists_separating_functional (hT.push id) (push_ne_zero h0 id) fun h' =>
    hST (AsympRestricts.ratRestricts_trans hT (FirstMomentExtension.restricts_push_id S) (AsympRestricts.trans_ratRestricts hT h' (FirstMomentExtension.push_id_restricts T)))
  obtain ⟨F, hF, hFProperty⟩ := exists_tensorValuation_of_point hφ hMonotone3
  have := h F hF
  rw [hFProperty, hFProperty] at this
  obtain ⟨t, ht⟩ := Function.ne_iff.mp (push_ne_zero h0 id)
  exact absurd this (not_le.mpr (Real.log_lt_log (by linarith [hφ.one_le_height _ t ht]) hlt))

end AuxiliaryTheory.OrderDual
