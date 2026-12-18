/- Reading edition
Shows that zero-step lower bounds are preserved under scaling and filtration addition, and
uses integer floor discretization to approximate represented filtrations while retaining
common zero-step lower bounds.
-/

import P.ExplicitBounds.C.ChainIndexWeightsAndShears
import P.ExplicitBounds.W.WeightedRepresentationEstimates
import P.Filtrations.U.UltralimitCenteredSubspaceIndicators

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.PrimeFrameApproximation
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone ArithmeticCore
open ArithmeticCore.G (WittCoordinateIndex PairedCoordinateIndex)

private theorem le_smul_step_zero {L : Type*} [CompleteValuedLattice L] (c : ℝ≥0) (x : Filtration2 L) {S : L}
    (h : S ≤ x.step 0) : S ≤ (c • x).step 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [MetricCone.zero_smul2, Filtration2.zero_step]
  · rwa [Filtration2.smul_step_of_ne_zero hc, zero_div]

private theorem le_add_step_zero {L : Type*} [CompleteValuedLattice L] (x y : Filtration2 L) {S : L}
    (hx : S ≤ x.step 0) (hy : S ≤ y.step 0) : S ≤ (x ⊞₂ y).step 0 := by
  simpa using (le_inf hx hy).trans (Filtration2.inf_steps_le_add_step x y 0 0)

private theorem sum_ite_eq_nat_one_le_one (n c : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = c then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have h : (Finset.univ.filter fun j : Fin n => (j : ℕ) = c).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi j hj =>
      Fin.ext ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  exact_mod_cast h

variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type}

private theorem wt_indicator_insert [DecidableEq ι] {dep : ι → ℕ} (r : WittCoordinateIndex dep → ℝ≥0) (c : WittCoordinateIndex dep)
    (s : Finset (WittCoordinateIndex dep)) (hc : c ∉ s) :
    G.wt (n := n) dep 0 (fun b => if b ∈ insert c s then r b else 0) =
      r c • G.wt (n := n) dep 0 (Pi.single c 1) +
        G.wt (n := n) dep 0 (fun b => if b ∈ s then r b else 0) := by
  funext ⟨⟨β, flag⟩, j⟩
  by_cases hβ : β = c
  · subst hβ
    simp only [G.wt, Finset.mem_insert, true_or, ite_true, hc, ite_false, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.zero_apply]
    split_ifs <;> simp
  · simp only [G.wt, Finset.mem_insert, hβ, false_or, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, ite_false, Pi.zero_apply]
    split_ifs <;> simp

private theorem exists_finset_approx_step_zero [DecidableEq ι] {K : ScaleParameters d n}
    {dep : ι → ℕ} [Fintype (WittCoordinateIndex dep)] (h : K.ScaleInequalities) (Z : PairedCoordinateIndex dep → IntRandomVariable) (x : WittCoordinateIndex dep →
        A.M.F)
    (r : WittCoordinateIndex dep → ℕ) (N : ℕ) {e : ℝ} (he : 0 ≤ e)
    (hx : ∀ b, K.representsWeights Z (G.wt dep 0 (Pi.single b 1)) (x b) e 100 1)
    (hr : ∀ b, r b ≤ N) (s : Finset (WittCoordinateIndex dep)) (hc : s.card * (N + 2) ≤ K.Q ^ 60) :
    ∃ y : A.M.F, K.representsWeights Z (G.wt dep 0 fun b => if b ∈ s then (r b : ℝ≥0) else 0) y
        (s.card * (N * e + 1)) 100 (s.card * (N + 2)) ∧
      ∀ S : A.M.Sub Unit, (∀ b ∈ s, S ≤ (x b).step 0) → S ≤ y.step 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun S _ => by simp [Filtration2.zero_step]⟩
    have hw : (G.wt (n := n) dep 0 fun _ => (0 : ℝ≥0)) = 0 := by
      funext q
      simp [G.wt]
    simpa [hw] using ScaleParameters.represents_zero h Z 100
  | @insert c s hcs ih =>
    rw [Finset.card_insert_of_notMem hcs] at hc
    obtain ⟨y, hy, hS⟩ := ih (by nlinarith)
    have h₁ : K.representsWeights Z ((r c : ℝ≥0) • G.wt dep 0 (Pi.single c 1)) ((r c : ℝ≥0) • x c)
        (N * e) 100 (N + 1) :=
      ((hx c).shift_nsmul h (r c)).mono h (by gcongr; exact_mod_cast hr c) le_rfl (by simpa using hr c)
    have hle : N + 1 + s.card * (N + 2) ≤ K.Q ^ 60 := by nlinarith
    refine ⟨(r c : ℝ≥0) • x c ⊞₂ y, ?_, fun S hS' => ?_⟩
    · rw [wt_indicator_insert (fun b => (r b : ℝ≥0)) c s hcs, Finset.card_insert_of_notMem hcs]
      refine (h₁.boxSum h hy hle).mono h (le_of_eq ?_) le_rfl (le_of_eq ?_)
      · push_cast
        ring
      · ring
    · exact le_add_step_zero _ _ (le_smul_step_zero _ _ (hS' c (Finset.mem_insert_self c s)))
        (hS S fun b hb => hS' b (Finset.mem_insert_of_mem hb))

private theorem sum_abs_scaled_wt_sub_floor_le_one {dep : ι → ℕ} (N : ℕ) (t : WittCoordinateIndex dep → ℝ≥0)
    (α : PairedCoordinateIndex dep) :
    ∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
      (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)| ≤ 1 := by
  refine (Finset.sum_le_sum fun j _ => ?_).trans (sum_ite_eq_nat_one_le_one n (G.WittCoordinateIndex.digitDepth α.1))
  obtain ⟨β, flag⟩ := α
  simp only [G.wt, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  split_ifs
  · have h₁ := Nat.floor_le (by positivity : (0 : ℝ) ≤ N * t β)
    have h₂ := Nat.lt_floor_add_one ((N : ℝ) * t β)
    push_cast
    rw [abs_le]
    constructor <;> linarith
  all_goals simp

namespace PrimeFrame.StageRepresentatives
variable [Fintype ι] [DecidableEq ι] {K : ScaleParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : PrimeFrame K dep τ} (V : a.StageRepresentatives)

theorem exists_rep_approx_step_zero (h : K.ScaleInequalities) (hs : DepthWeightBounds K dep τ) (t : WittCoordinateIndex dep → ℝ≥0)
    (ht : ∀ β, t β ≤ 1) :
    ∃ x' : A.M.F, dist (V.rep 0 t) x' ≤ K.levelLambdaDivPow 10 ∧
      ∀ S : A.M.Sub Unit, (∀ β, S ≤ V.stageSubobject ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0 := by
  have hQ := h.Q_lower_bound
  have hWeightCardBound : Fintype.card (PairedCoordinateIndex dep) ≤ K.Q ^ 15 := (card_indexTypes_le_pow h hs).2.2
  have hExpansionCardBound : Fintype.card (WittCoordinateIndex dep) ≤ K.Q ^ 15 := by
    rw [Fintype.card_prod, Fintype.card_bool] at hWeightCardBound
    omega
  set N : ℕ := K.Q ^ 20 with hN
  have hN1 : 1 ≤ N := h.one_le_q_pow_nat 20
  have hNCastPos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hc : (Fintype.card (WittCoordinateIndex dep) + 1) * (N + 2) ≤ K.Q ^ 59 := by
    have hPowFifteenBound := h.hundred_mul_q_pow_le_nat (i := 15) (j := 16) (by norm_num)
    have h21 := h.hundred_mul_q_pow_le_nat (i := 20) (j := 21) (by norm_num)
    have hOneLeQ15 := h.one_le_q_pow_nat 15
    calc _ ≤ K.Q ^ 16 * K.Q ^ 21 := Nat.mul_le_mul (by omega) (by omega)
      _ = K.Q ^ 37 := by rw [← pow_add]
      _ ≤ K.Q ^ 59 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hUnivCardMulBound : (Finset.univ : Finset (WittCoordinateIndex dep)).card * (N + 2) ≤ K.Q ^ 60 := by
    have := Nat.pow_le_pow_right (n := K.Q) (by omega) (show 59 ≤ 60 by norm_num)
    rw [Finset.card_univ]
    nlinarith
  let r : WittCoordinateIndex dep → ℕ := fun b => ⌊(N : ℝ) * t b⌋₊
  have hr : ∀ b, r b ≤ N := fun b =>
    Nat.floor_le_of_le (mul_le_of_le_one_right hNCastPos.le (by exact_mod_cast ht b))
  have hx : ∀ b, K.representsWeights a.frame (G.wt dep 0 (Pi.single b 1)) (V.rep 0 (Pi.single b 1))
      (K.levelLambdaDivPow 60) 100 1 := fun b =>
    (V.rep_spec 0 _ fun β => ⟨by simp, by rw [Pi.single_apply]; split_ifs <;> simp⟩).2.1
  obtain ⟨y, hy, hYSpec⟩ := exists_finset_approx_step_zero h a.frame
    (fun b => V.rep 0 (Pi.single b 1)) r N (h.scaled_lambda_pos 60).le hx hr Finset.univ hUnivCardMulBound
  simp only [Finset.mem_univ, ite_true, Finset.card_univ] at hy
  refine ⟨(N : ℝ≥0)⁻¹ • y, ?_, fun S hS => le_smul_step_zero _ _ (hYSpec S fun b _ => ?_)⟩
  ·
    have hRepBound := (V.rep_spec 0 t fun β => ⟨by simp, ht β⟩).2.1.shift_nsmul h N
    have hFrameBound :=
      (ScaleParameters.frame_conditions_of_size_bounds (Z' := a.frame) h 1 a.hCoordFamily (fun α => (a.size α).2) hWeightCardBound).2.1
    have hd := (abs_sub_le_iff.1 (hRepBound.distance_gram_and_norm_bounds h hFrameBound hy (by norm_num) (by norm_num)
      (by nlinarith)).1).1
    set u := K.levelLambdaDivPow 10
    have hLambdaScaleEq : K.lambdaScale = (K.Q : ℝ) ^ 10 * u := by
      rw [h.q_pow_mul_scaled_lambda (a := 10) (i := 0) rfl, ScaleParameters.scaled_lambda_zero]
    have hsum : ∑ α : PairedCoordinateIndex dep, (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
        (G.wt dep 0 (fun b => (r b : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤ (K.Q : ℝ) ^ 15 := by
      refine (Finset.sum_le_sum fun α _ => pow_le_one₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (sum_abs_scaled_wt_sub_floor_le_one N t α)).trans ?_
      simpa using (show (Fintype.card (PairedCoordinateIndex dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 by exact_mod_cast hWeightCardBound)
    have hgd : TowerApproximation2.coefficientDistance K.level ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0
        fun b => (r b : ℝ≥0)) ≤
        (K.Q : ℝ) ^ 18 * u := by
      refine (abs_le_of_sq_le_sq' ((TowerApproximation2.general_approximation_statements.2.2.2.2.2.2.1 K.level _
          _).trans ?_)
        (mul_pos (h.q_pow_pos 18) (h.scaled_lambda_pos 10)).le).2
      refine (mul_le_mul h.n_mul_kappa_le hsum (by positivity) (by positivity)).trans ?_
      rw [hLambdaScaleEq]
      nlinarith [h.q_pow_pos 36, sq_nonneg u]
    have hNMulScaledLambda : (N : ℝ) * K.levelLambdaDivPow 60 = K.levelLambdaDivPow 40 := by
      rw [hN, Nat.cast_pow]
      exact h.q_pow_mul_scaled_lambda rfl
    have hQPowMulScaledLambda : (K.Q : ℝ) ^ 15 * K.levelLambdaDivPow 40 = K.levelLambdaDivPow 25 := h.q_pow_mul_scaled_lambda rfl
    have hcard : (Fintype.card (WittCoordinateIndex dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hExpansionCardBound
    have hErrorFortyLeU : K.levelLambdaDivPow 40 ≤ u := h.scaled_lambda_antitone (by norm_num)
    have hU25 : K.levelLambdaDivPow 25 ≤ u := h.scaled_lambda_antitone (by norm_num)
    have hu1 : 1 ≤ u := h.one_le_scaled_lambda (by norm_num)
    have hPowBoundMulU := mul_le_mul_of_nonneg_right
      (h.hundred_mul_q_pow_le_real (i := 18) (j := 20) (by norm_num)) (by linarith : 0 ≤ u)
    have hHundredQ15MulU := mul_le_mul_of_nonneg_right
      (h.hundred_mul_q_pow_le_real (i := 15) (j := 20) (by norm_num)) (by linarith : 0 ≤ u)
    have hQPowLeMulU : (K.Q : ℝ) ^ 15 ≤ (K.Q : ℝ) ^ 15 * u :=
      le_mul_of_one_le_right (h.q_pow_pos 15).le hu1
    have hULeQPowMul : u ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_left (by linarith) (h.one_le_q_pow_real 15)
    have hCardMulErrorBound := mul_le_mul_of_nonneg_right hcard
      (by linarith [h.scaled_lambda_pos 40] : (0 : ℝ) ≤ K.levelLambdaDivPow 40 + 1)
    have hNCastEq : (N : ℝ) = (K.Q : ℝ) ^ 20 := by rw [hN, Nat.cast_pow]
    have hdist : dist ((N : ℝ≥0) • V.rep 0 t) y ≤ (K.Q : ℝ) ^ 20 * u := by
      rw [hNMulScaledLambda] at hd
      linarith
    have hx0 : V.rep 0 t = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • V.rep 0 t) := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [hx0, MetricCone.dist_smul_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hNCastPos, hNCastEq]
    exact hdist
  ·
    have hStageSubobjectEq : V.stageSubobject ⟨0, 0, Pi.single b 1, 0⟩ =
        (V.rep 0 (Pi.single b 1)).step (V.level 0 (Pi.single b 1) 0) := by
      change (A.act.hom (a.move 0)).app Unit _ = _
      rw [a.move_zero]
      exact A.act.one Unit _
    have hl : (0 : ℝ) ≤ V.level 0 (Pi.single b 1) 0 := by
      simpa using (V.levelBounds 0 (Pi.single b 1) 0).1
    exact (hStageSubobjectEq ▸ hS b).trans ((V.rep 0 (Pi.single b 1)).anti hl)

end PrimeFrame.StageRepresentatives

end ArithBounds.PrimeFrameApproximation
