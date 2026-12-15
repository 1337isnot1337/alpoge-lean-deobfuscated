/- Reading edition
Combines a bounded solution of interpolation equations with normalized coefficient
identities and denominator clearing to parametrize a large subset using bounded integer
parameters.
-/

module
public import P.Consequences.R.RationalParametrizationIntegerPoints

@[expose] public section

noncomputable section
namespace ArithmeticResults.IntegralPointCounting
open Polynomial Real Height ArithmeticCore.V.Vojta ParametrizedPointCount

namespace ParametrizedPlaneDichotomy

theorem exists_small_interpolation_solution {G : ℕ → ℕ} (zero : BoundedNumberFieldZero G) {n d d' N : ℕ} {J : ℝ} (hIndexJ : 1 ≤ J)
    (hd : d ≤ n) (hd' : d' ≤ n) (hN : N = 2 * n ^ 2 + 1) (w : Fin N → Fin 2 → ℤ)
    (hwBound8 : ∀ i k, |(w i k : ℝ)| ≤ exp J) {i₀ i₁ : Fin N} {pr qShift2 : ℚ[X]} (hpr : pr.natDegree ≤ d)
    (hqr : qShift2.natDegree ≤ d') (τ : Fin N → ℚ) (hp : ∀ i, pr.eval (τ i) = w i 0)
    (hq : ∀ i, qShift2.eval (τ i) = w i 1) (h0 : τ i₀ = 0) (h1 : τ i₁ = 1) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (u : ParamVars d d' N → F), IsCommonZero (interpolationSystem d d' N w i₀ i₁) u ∧
      ∀ v, logHeight₁ (u v) ≤ G (2 * n ^ 2 + 2 * n + 3) * (1 + (J + log (n + 2))) := by
  have hHNonneg2 : 0 ≤ J + log (n + 2) := by
    have : 0 ≤ log ((n : ℝ) + 2) := log_nonneg (by linarith)
    linarith
  have hExpAddLog : exp (J + log (n + 2)) = exp J * (n + 2) := by rw [exp_add, exp_log (by positivity)]
  set u₀ : ParamVars d d' N → ℚ := Sum.elim (fun j => pr.coeff j) (Sum.elim (fun j => qShift2.coeff j) τ) with hUPos
  have hJacVanish : IsCommonZero (interpolationSystem d d' N w i₀ i₁) (fun v => algebraMap ℚ (AlgebraicClosure ℚ) (u₀ v)) := by
    rw [solves_interpSystem_iff]
    refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
    · have h2 := hp i
      rw [eval_eq_sum_range' (n := d + 1) (by omega)] at h2
      simp only [hUPos, Sum.elim_inl, Sum.elim_inr, ← map_pow, ← map_mul, ← map_sum]
      rw [Fin.sum_univ_eq_sum_range (fun j => pr.coeff j * τ i ^ j), h2]
      simp
    · have h2 := hq i
      rw [eval_eq_sum_range' (n := d' + 1) (by omega)] at h2
      simp only [hUPos, Sum.elim_inl, Sum.elim_inr, ← map_pow, ← map_mul, ← map_sum]
      rw [Fin.sum_univ_eq_sum_range (fun j => qShift2.coeff j * τ i ^ j), h2]
      simp
    · simp [hUPos, h0]
    · simp [hUPos, h1]
  have hCardIndex : Fintype.card (ParamVars d d' N) ≤ 2 * n ^ 2 + 2 * n + 3 := by
    simp only [ParamVars, Fintype.card_sum, Fintype.card_fin]
    omega
  have hHeightJac : ∀ f ∈ interpolationSystem d d' N w i₀ i₁, Sized2 (2 * n ^ 2 + 2 * n + 3) (J + log (n + 2)) f := by
    refine interpSystem_sized (by omega) (fun i k => ?_) ?_
    · have hmax : ((max d d' + 1 : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : max d d' + 1 ≤ n + 1)
      have hJBound2 : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
      rw [hExpAddLog]
      push_cast at hmax ⊢
      nlinarith [hwBound8 i k]
    · have hJBound2 : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
      rw [hExpAddLog]
      nlinarith
  obtain ⟨F, hFNeZero5, hFAux11, u, -, hInterp10, hSpec104⟩ := zero _ _ _ _ hCardIndex hHNonneg2 hHeightJac ⟨_, hJacVanish⟩
  exact ⟨F, hFNeZero5, hFAux11, u, hInterp10, hSpec104⟩

theorem solution_coeff_eq_normalized_coeff {F : Type} [Field F] [CharZero F] {n N : ℕ} {P A : ℚ[X][X]} {B p q : ℚ[X]}
    (hPdeg : ArithmeticResults.Curves2.DegreeLe2 P n)
    (hParamSpec8 : ∀ (Ω : Type) [Field Ω] [CharZero Ω] (x y : Ω), aevalAeval x y P = 0 → aeval x B ≠ 0 →
      aeval (aevalAeval x y A / aeval x B) p = x ∧ aeval (aevalAeval x y A / aeval x B) q = y)
    (hp0 : 0 < p.natDegree) (hpn : p.natDegree ≤ n) (hqDeg3 : q.natDegree ≤ n) (hN : 2 * n ^ 2 < N)
    (w : Fin N → Fin 2 → ℤ) (hwInj : Function.Injective w) (hw0 : ∀ i, P.evalEval (w i 0 : ℚ) (w i 1 : ℚ) = 0)
    (hwB : ∀ i, B.eval (w i 0 : ℚ) ≠ 0) (i₀ i₁ : Fin N) (u : ParamVars p.natDegree q.natDegree N → F)
    (hz : IsCommonZero (interpolationSystem p.natDegree q.natDegree N w i₀ i₁) u) (j : Fin (p.natDegree + 1)) :
    u (Sum.inl j) = algebraMap ℚ F ((p.comp (C (paramValue A B (w i₁) - paramValue A B (w i₀)) * X +
      C (paramValue A B (w i₀)))).coeff j) := by
  rw [solves_interpSystem_iff] at hz
  obtain ⟨hxF, hPointCount, hPhiBase, hHouseOne⟩ := hz
  set s : Fin N → ℚ := fun i => paramValue A B (w i) with hs
  set σ : Fin N → F := fun i => u (Sum.inr (Sum.inr i)) with hσ
  set pt : F[X] := ∑ j : Fin (p.natDegree + 1), C (u (Sum.inl j)) * X ^ (j : ℕ) with hPoint4
  set qPoly : F[X] := ∑ j : Fin (q.natDegree + 1), C (u (Sum.inr (Sum.inl j))) * X ^ (j : ℕ) with hqt
  have hIntCastMap : ∀ m : ℤ, (m : F) = algebraMap ℚ F (m : ℚ) := fun m => by simp
  have hPtEval : ∀ i, pt.eval (σ i) = algebraMap ℚ F (w i 0 : ℚ) := fun i => by
    rw [← hIntCastMap, ← hxF i]; simp [hPoint4, eval_finsetSum, hσ]
  have hQtEval : ∀ i, qPoly.eval (σ i) = algebraMap ℚ F (w i 1 : ℚ) := fun i => by
    rw [← hIntCastMap, ← hPointCount i]; simp [hqt, eval_finsetSum, hσ]
  have hSigmaInj : Function.Injective σ := by
    intro i j hij
    apply hwInj
    funext k
    fin_cases k
    · have h1 := (hPtEval i).symm.trans ((congrArg pt.eval hij).trans (hPtEval j))
      exact_mod_cast (algebraMap ℚ F).injective h1
    · have h1 := (hQtEval i).symm.trans ((congrArg qPoly.eval hij).trans (hQtEval j))
      exact_mod_cast (algebraMap ℚ F).injective h1
  have hPtDegreeLe : pt.natDegree ≤ p.natDegree :=
    natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hQtDegreeLe : qPoly.natDegree ≤ q.natDegree :=
    natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hEvalComm : ∀ (r : F) (R : ℚ[X][X]), (aevalAeval pt qPoly R).eval r = aevalAeval (pt.eval r) (qPoly.eval r) R :=
    fun r R => by simpa [coe_aeval_eq_eval] using algHom_aevalAeval ((Polynomial.aeval r).restrictScalars ℚ) pt qPoly R
  have hEvalAeval3 : ∀ (r : F) (R : ℚ[X]), (aeval pt R).eval r = aeval (pt.eval r) R := fun r R => by
    simpa [coe_aeval_eq_eval] using (aeval_algHom_apply ((Polynomial.aeval r).restrictScalars ℚ) pt R).symm
  have hcast : ∀ (x y : ℚ) (R : ℚ[X][X]),
      aevalAeval (algebraMap ℚ F x) (algebraMap ℚ F y) R = algebraMap ℚ F (R.evalEval x y) := fun x y R => by
    rw [← coe_aevalAeval_eq_evalEval]
    exact (algHom_aevalAeval (Algebra.ofId ℚ F) x y R).symm
  have hPEvalZero : aevalAeval pt qPoly P = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hSigmaInj (fun i => ?_) ?_
    · rw [hEvalComm, hPtEval, hQtEval, hcast, hw0 i, map_zero]
    · refine (natDegree_aevalAeval_le pt qPoly hPdeg).trans_lt ?_
      have h1 := Nat.mul_le_mul_left n (hPtDegreeLe.trans hpn)
      have h2 := Nat.mul_le_mul_left n (hQtDegreeLe.trans hqDeg3)
      simp only [Fintype.card_fin]
      nlinarith
  have hBEvalNe : aeval pt B ≠ 0 := by
    intro h0
    have h1 := congrArg (eval (σ i₀)) h0
    rw [hEvalAeval3, hPtEval, aeval_algebraMap_apply, eval_zero, coe_aeval_eq_eval] at h1
    exact hwB i₀ ((algebraMap ℚ F).injective (h1.trans (map_zero _).symm))
  obtain ⟨t, htDeg, htp, -, htA⟩ := exists_linear_preimage_poly hParamSpec8 hp0 hPtDegreeLe hPEvalZero hBEvalNe
  have htEval2 : ∀ i, t.eval (σ i) = algebraMap ℚ F (s i) := by
    intro i
    have h1 := congrArg (eval (σ i)) htA
    rw [eval_mul, hEvalAeval3, hEvalComm, hPtEval, hQtEval, hcast, aeval_algebraMap_apply, coe_aeval_eq_eval] at h1
    rw [hs]
    simp only [paramValue, map_div₀]
    exact eq_div_of_mul_eq (by simpa using hwB i) h1
  have hCoeffZero : t.coeff 0 = algebraMap ℚ F (s i₀) := by
    have h1 := htEval2 i₀
    rw [eq_X_add_C_of_natDegree_le_one htDeg] at h1
    simpa [hσ, hPhiBase] using h1
  have hCoeffOne : t.coeff 1 = algebraMap ℚ F (s i₁ - s i₀) := by
    have h1 := htEval2 i₁
    rw [eq_X_add_C_of_natDegree_le_one htDeg] at h1
    simp only [hσ, hHouseOne, eval_add, eval_mul, eval_C, eval_X, mul_one] at h1
    rw [map_sub, ← h1, hCoeffZero]
    ring
  have htMapEq : t = (C (s i₁ - s i₀) * X + C (s i₀)).map (algebraMap ℚ F) := by
    rw [eq_X_add_C_of_natDegree_le_one htDeg, hCoeffZero, hCoeffOne]
    simp [Polynomial.map_add, Polynomial.map_mul]
  have hPtMapEq : pt = (p.comp (C (s i₁ - s i₀) * X + C (s i₀))).map (algebraMap ℚ F) := by
    rw [← htp, htMapEq, Polynomial.map_comp, ← aeval_poly_eq_map_comp]
  have hc : pt.coeff j = u (Sum.inl j) := by
    rw [hPoint4, finsetSum_coeff, Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      rw [coeff_C_mul_X_pow]
      split_ifs with h'
      · exact absurd (Fin.ext h'.symm) hb
      · rfl
    · simp
  rw [← hc, hPtMapEq, coeff_map]

theorem scaled_parameter_abs_le_exp {n : ℕ} {d J Γ G' H x : ℝ} {k : ℤ} (hH : H = Γ * (1 + (J + log (n + 2)))) (hIndexJ : 1 ≤ J)
    (hd : d ≤ n) (hΓ : 1 ≤ Γ) (hG : (n + 5) ^ 2 * Γ ≤ G') (hx : |x| ≤ exp J)
    (hk : |(k : ℝ)| ≤ exp ((d + 4) * H) * (d + 1 + |x|)) : |(k : ℝ)| ≤ exp (G' * J) := by
  have hJBound2 : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
  have hsum : d + 1 + |x| ≤ exp (J + log (n + 2)) := by
    rw [exp_add, exp_log (by positivity)]
    have hnz : (0 : ℝ) ≤ n := by positivity
    nlinarith
  calc |(k : ℝ)| ≤ exp ((d + 4) * H) * (d + 1 + |x|) := hk
    _ ≤ exp ((d + 4) * H) * exp (J + log (n + 2)) := mul_le_mul_of_nonneg_left hsum (exp_pos _).le
    _ = exp ((d + 4) * H + (J + log (n + 2))) := (exp_add _ _).symm
    _ ≤ exp (G' * J) := exp_le_exp.2 (by rw [hH]; exact height_bound_le_mul hIndexJ hd hΓ hG)

theorem reparametrize_with_bounded_integers {G' : ℕ → ℕ} {n : ℕ} {J : ℝ} {T T₀ : Finset (Fin 2 → ℤ)} (hT₀ : T₀ ⊆ T)
    (hcard : T.card ≤ G' n * T₀.card) {pr qShift2 : ℚ[X]} (hpr : pr.natDegree ≤ G' n) (hqr : qShift2.natDegree ≤ G' n)
    (τ : (Fin 2 → ℤ) → ℚ) (hτ : ∀ z ∈ T₀, pr.eval (τ z) = z 0 ∧ qShift2.eval (τ z) = z 1) {a : ℤ} (ha : a ≠ 0)
    (hk : ∀ z ∈ T₀, ∃ k : ℤ, (k : ℚ) = a * τ z ∧ |(k : ℝ)| ≤ exp (G' n * J)) :
    ∃ (p : Fin 2 → ℚ[X]) (T' : Finset (Fin 2 → ℤ)), T' ⊆ T ∧ T.card ≤ G' n * T'.card ∧
      (∀ i, (p i).natDegree ≤ G' n) ∧ ∀ x ∈ T', ∃ s : ℤ, |(s : ℝ)| ≤ exp (G' n * J) ∧ ∀ i, (p i).eval (s : ℚ) = x i := by
  have hLinDeg : (C ((a : ℚ)⁻¹) * X).natDegree ≤ 1 := by simpa using natDegree_C_mul_X_pow_le ((a : ℚ)⁻¹) 1
  refine ⟨![pr.comp (C ((a : ℚ)⁻¹) * X), qShift2.comp (C ((a : ℚ)⁻¹) * X)], T₀, hT₀, hcard, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact natDegree_comp_le.trans ((Nat.mul_le_mul hpr hLinDeg).trans (by simp))
    · exact natDegree_comp_le.trans ((Nat.mul_le_mul hqr hLinDeg).trans (by simp))
  · intro z hz
    obtain ⟨k, hkLe27, hkEval⟩ := hk z hz
    refine ⟨k, hkEval, ?_⟩
    have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
    have hka : (a : ℚ)⁻¹ * k = τ z := by rw [hkLe27, ← mul_assoc, inv_mul_cancel₀ ha', one_mul]
    intro i
    fin_cases i
    · simp [eval_comp, hka, (hτ z hz).1]
    · simp [eval_comp, hka, (hτ z hz).2]

end ParametrizedPlaneDichotomy

open ParametrizedPlaneDichotomy in
theorem bounded_parametrization_of_small_zero (G G' : ℕ → ℕ) (hG : ArithmeticCore.V.Vojta.Lift G G') (zero : BoundedNumberFieldZero G) : ParametrizedPlaneDichotomy G' := by
  intro n J P T hIndexJ hPNe hPdeg hTPoints hParamData2
  obtain ⟨A, B, p, q, hB0, hB, hp0, hpn, hqDeg3, hParamSpec8⟩ := hParamData2
  classical
  obtain ⟨hGGrowth, hGAux⟩ := growth_bound_le_lift hG n
  have hLiftBoundCast : ((n + 5) ^ 2 * G (2 * n ^ 2 + 2 * n + 3) : ℝ) ≤ G' n := by exact_mod_cast hGAux
  have hGOneCast : (1 : ℝ) ≤ G (2 * n ^ 2 + 2 * n + 3) := by exact_mod_cast hGGrowth
  have hn : 1 ≤ n := hp0.trans_le hpn
  have hLeG : 2 * n ^ 2 + 2 * n + 3 ≤ G (2 * n ^ 2 + 2 * n + 3) :=
    le_trans ((Nat.lt_pow_self (by omega : 1 < 2 * n ^ 2 + 2 * n + 3 + 2)).le.trans' (by omega)) (hG.1.2 _)
  have hProdLe : (n + 5) ^ 2 * (2 * n ^ 2 + 2 * n + 3) ≤ G' n := le_trans (Nat.mul_le_mul_left _ hLeG) hGAux
  have hNSqLeG : n * n + 1 ≤ G' n := by nlinarith
  have hTRoots : ∀ z ∈ T, P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 := fun z hz => (hTPoints z hz).2
  set T₀ := T.filter (fun z => B.eval (z 0 : ℚ) ≠ 0) with hT₀
  have hcard : T.card ≤ T₀.card + n * n := by
    have h2 := card_denominator_zeros_le hPNe hPdeg.1 hB0 hB T hTRoots
    have h1 : T ⊆ T₀ ∪ T.filter (fun z => B.eval (z 0 : ℚ) = 0) := by
      intro z hz
      by_cases h : B.eval (z 0 : ℚ) = 0 <;> simp [hT₀, hz, h]
    exact (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans (by omega))
  by_cases hCardLe75 : T₀.card ≤ 2 * n ^ 2
  · left
    have h1 : T.card ≤ G' n := by nlinarith
    have h2 : (1 : ℝ) ≤ exp (J / (n + 1)) := one_le_exp (by positivity)
    have h3 : (T.card : ℝ) ≤ G' n := by exact_mod_cast h1
    have h4 : (0 : ℝ) ≤ G' n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 h4]
  right
  set N := 2 * n ^ 2 + 1 with hN
  obtain ⟨S, hST, hSCard⟩ := Finset.exists_subset_card_eq (show N ≤ T₀.card by omega)
  let e : S ≃ Fin N := S.equivFin.trans (finCongr hSCard)
  set w : Fin N → Fin 2 → ℤ := fun i => (e.symm i : Fin 2 → ℤ) with hw
  have hwMem : ∀ i, w i ∈ T₀ := fun i => hST (e.symm i).2
  have hwInj : Function.Injective w := fun i j h => e.symm.injective (Subtype.ext h)
  have hw0 : ∀ i, P.evalEval (w i 0 : ℚ) (w i 1 : ℚ) = 0 := fun i => hTRoots _ (Finset.mem_filter.1 (hwMem i)).1
  have hwB : ∀ i, B.eval (w i 0 : ℚ) ≠ 0 := fun i => (Finset.mem_filter.1 (hwMem i)).2
  have hThreeLe : 3 ≤ N := by nlinarith
  set i₀ : Fin N := ⟨0, by omega⟩
  set i₁ : Fin N := ⟨1, by omega⟩
  set s : Fin N → ℚ := fun i => paramValue A B (w i) with hs
  have hParamEval2 : ∀ i, p.eval (s i) = w i 0 ∧ q.eval (s i) = w i 1 := fun i => eval_param_at_point hParamSpec8 (hw0 i) (hwB i)
  have hsInj : Function.Injective s := by
    intro i j h
    apply hwInj
    funext k
    fin_cases k
    · exact_mod_cast (hParamEval2 i).1.symm.trans ((congrArg p.eval h).trans (hParamEval2 j).1)
    · exact_mod_cast (hParamEval2 i).2.symm.trans ((congrArg q.eval h).trans (hParamEval2 j).2)
  have hsDiffNe : s i₁ - s i₀ ≠ 0 := sub_ne_zero.2 (hsInj.ne (by simp [i₀, i₁, Fin.ext_iff]))
  set tr : ℚ[X] := C (s i₁ - s i₀) * X + C (s i₀) with hStepError
  have hTrDegree : tr.natDegree = 1 := natDegree_linear hsDiffNe
  set pr := p.comp tr with hpr
  set qShift2 := q.comp tr with hqr
  have hPrDegree : pr.natDegree = p.natDegree := by rw [hpr, natDegree_comp, hTrDegree, mul_one]
  have hQrDegree : qShift2.natDegree = q.natDegree := by rw [hqr, natDegree_comp, hTrDegree, mul_one]
  set τ : (Fin 2 → ℤ) → ℚ := fun z => (paramValue A B z - s i₀) / (s i₁ - s i₀) with hτ
  have hParamEval : ∀ z ∈ T₀, pr.eval (τ z) = z 0 ∧ qShift2.eval (τ z) = z 1 := by
    intro z hz
    have hz' := Finset.mem_filter.1 hz
    have h := eval_param_at_point hParamSpec8 (hTRoots z hz'.1) hz'.2
    have hTrEval : tr.eval (τ z) = paramValue A B z := by
      simp only [hStepError, hτ, eval_add, eval_mul, eval_C, eval_X]
      field_simp
      ring
    simp only [hpr, hqr, eval_comp, hTrEval]
    exact h
  have hTauZero : τ (w i₀) = 0 := by simp [hτ, s]
  have hτ1 : τ (w i₁) = 1 := by simp only [hτ]; exact div_self hsDiffNe
  obtain ⟨F, hFNeZero5, hFAux11, u, hInterp10, hSpec104⟩ := exists_small_interpolation_solution zero hIndexJ hpn hqDeg3 hN w
    (fun i k => (hTPoints (w i) (Finset.mem_filter.1 (hwMem i)).1).1 k) hPrDegree.le hQrDegree.le (fun i => τ (w i))
    (fun i => (hParamEval _ (hwMem i)).1) (fun i => (hParamEval _ (hwMem i)).2) hTauZero hτ1
  set H : ℝ := G (2 * n ^ 2 + 2 * n + 3) * (1 + (J + log (n + 2))) with hH
  have hHNonneg : 0 ≤ H := by
    have : 0 ≤ log ((n : ℝ) + 2) := log_nonneg (by linarith)
    positivity
  have hPrCoeffHeight : ∀ j, logHeight₁ (pr.coeff j) ≤ H := by
    intro j
    by_cases hj : j ≤ p.natDegree
    · calc logHeight₁ (pr.coeff j) ≤ logHeight₁ (algebraMap ℚ F (pr.coeff j)) := logHeight_rat_le_algebraMap _
        _ = logHeight₁ (u (Sum.inl ⟨j, by omega⟩)) := by
          rw [solution_coeff_eq_normalized_coeff hPdeg hParamSpec8 hp0 hpn hqDeg3 (by omega) w hwInj hw0 hwB i₀ i₁ u hInterp10]
        _ ≤ H := hSpec104 _
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), logHeight₁_zero]
      exact hHNonneg
  obtain ⟨a, ha, hk⟩ := exists_scaled_integer_preimage pr (by omega) hHNonneg hPrCoeffHeight
  have h1 : 1 ≤ T₀.card := by omega
  refine reparametrize_with_bounded_integers (Finset.filter_subset _ _) (by nlinarith) (hPrDegree.le.trans (by nlinarith))
    (hQrDegree.le.trans (by nlinarith)) τ hParamEval ha (fun z hz => ?_)
  obtain ⟨k, hkLe27, hkEval⟩ := hk (τ z) (z 0) (hParamEval z hz).1
  rw [hPrDegree] at hkEval
  exact ⟨k, hkLe27, scaled_parameter_abs_le_exp hH hIndexJ (by exact_mod_cast hpn) hGOneCast hLiftBoundCast ((hTPoints z (Finset.mem_filter.1 hz).1).1 0) hkEval⟩

end ArithmeticResults.IntegralPointCounting
