/- Reading edition
Shows that evaluating a homogenized polynomial over chart coordinates equals a power of
the denominator times the original polynomial at the ratios, then uses this in a covering
argument.
-/

module
public import P.AbelianHeights.C.ContinuousAlgebraicFunctionsRational

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {d : ℕ}

private lemma nested_eval_eq_eval_map_coeffs (r : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : nestedEval r s y = Polynomial.eval₂ (MvPolynomial.eval s) y r := by
  unfold nestedEval
  rw [Polynomial.eval_map]

private lemma continuous_nested_eval (r : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => nestedEval r p.1 p.2 := by
  have h : ∀ p : (Fin d → ℂ) × ℂ, nestedEval r p.1 p.2 =
      ∑ i ∈ Finset.range (r.natDegree + 1), eval p.1 (r.coeff i) * p.2 ^ i := by
    intro p
    rw [nested_eval_eq_eval_map_coeffs, Polynomial.eval₂_eq_sum_range]
  simp_rw [h]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private lemma eval_aeval_eq_eval_comp8 {ι : Type} (t : Fin d → MvPolynomial ι ℂ) (x : ι → ℂ)
    (R : MvPolynomial (Fin d) ℂ) : eval x (aeval t R) = eval (fun j => eval x (t j)) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, hp, aeval_X, eval_X]

private lemma eval_polynomial_eval_eq_nested_eval {ι : Type} (t : Fin d → MvPolynomial ι ℂ) (l : MvPolynomial ι ℂ)
    (x : ι → ℂ) (A : Polynomial (MvPolynomial (Fin d) ℂ)) :
    eval x (Polynomial.eval₂ (aeval t).toRingHom l A) =
      nestedEval A (fun j => eval x (t j)) (eval x l) := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval₂_add, map_add, hp, hq, nested_eval_eq_eval_map_coeffs]
  | monomial n a =>
    simp only [Polynomial.eval₂_monomial, nested_eval_eq_eval_map_coeffs, map_mul, map_pow,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, eval_aeval_eq_eval_comp8]

private def clearDenominatorsSubstitution {ι : Type} [Fintype ι] (D : MvPolynomial (Fin d) ℂ)
    (G : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : ℕ) (r : MvPolynomial ι ℂ) :
    Polynomial (MvPolynomial (Fin d) ℂ) :=
  ∑ m ∈ r.support, Polynomial.C (MvPolynomial.C (r.coeff m) * D ^ (N - ∑ i, m i)) *
    ∏ i, G i ^ m i

private lemma chartPairEval_homogenize {ι : Type} [Fintype ι] (D : MvPolynomial (Fin d) ℂ)
    (G : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : ℕ) (r : MvPolynomial ι ℂ)
    (hr : r.totalDegree ≤ N) (s : Fin d → ℂ) (y : ℂ) (hD : eval s D ≠ 0) :
    nestedEval (clearDenominatorsSubstitution D G N r) s y =
      eval s D ^ N * eval (fun i => nestedEval (G i) s y / eval s D) r := by
  rw [nested_eval_eq_eval_map_coeffs, MvPolynomial.eval_eq' _ r, Finset.mul_sum]
  simp only [clearDenominatorsSubstitution, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_finsetProd, Polynomial.eval₂_pow, ← nested_eval_eq_eval_map_coeffs]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hSumExponentsLe : (∑ i, m i) ≤ N := by
    have := (le_totalDegree hm).trans hr
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hSumExponentsLe
  rw [hj, Nat.add_sub_cancel_left]
  simp only [map_mul, MvPolynomial.eval_C, map_pow, div_pow, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum, pow_add]
  field_simp

theorem chart_cover_root_result : branchToRationalRootImplication := by
  intro hcov ι _ P h d 𝒢 hP hpres q w hq hW hcont
  obtain ⟨hPresentation, hFi, hD0, hind, -, hFAux, hnum, hsurj, hsep⟩ := hpres
  set jInvariantFromQR : (Fin d → ℂ) × ℂ → ι → ℂ :=
    fun p i => nestedEval (𝒢.polys i) p.1 p.2 / eval p.1 𝒢.additional_joint_input_proof with hSimpEq
  have hlift : ∀ p : (Fin d → ℂ) × ℂ, eval p.1 𝒢.additional_joint_input_proof ≠ 0 → nestedEval 𝒢.eqn p.1 p.2 = 0 →
      jInvariantFromQR p ∈ zeroLocus ℂ P ∧ 𝒢.coordProjection2 (jInvariantFromQR p) = p.1 := by
    intro p hD hF
    obtain ⟨x, hx, hxs, hxy⟩ := hsurj p.1 p.2 hD hF
    have hxe : jInvariantFromQR p = x := by
      funext i
      have := (hnum x hx (by rw [hxs]; exact hD)).2 i
      rw [hxs, hxy] at this
      simp only [hSimpEq]
      rw [← this]
      field_simp
    exact hxe ▸ ⟨hx, hxs⟩
  have hZeroLocusEval : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ≠ 0 →
      jInvariantFromQR (𝒢.coordProjection2 x, eval x 𝒢.sep) = x := by
    intro x hx hD
    funext i
    simp only [hSimpEq]
    rw [← (hnum x hx hD).2 i]
    field_simp
  have hmaps : Set.MapsTo jInvariantFromQR {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.additional_joint_input_proof ≠ 0 ∧
      nestedEval 𝒢.eqn p.1 p.2 = 0} {x | x ∈ zeroLocus ℂ P ∧ eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ≠ 0} :=
    fun p hp => by
      obtain ⟨h1, h2⟩ := hlift p hp.1 hp.2
      exact ⟨h1, by rw [h2]; exact hp.1⟩
  have hContOnG : ContinuousOn jInvariantFromQR {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.additional_joint_input_proof ≠ 0 ∧
      nestedEval 𝒢.eqn p.1 p.2 = 0} := by
    refine continuousOn_pi.2 fun i => ?_
    exact (continuous_nested_eval _).continuousOn.div
      ((MvPolynomial.continuous_eval _).comp continuous_fst).continuousOn fun p hp => hp.1
  set n := q.natDegree
  set N := (Finset.range n).sup fun k => (q.coeff k).totalDegree
  set a : ℕ → Polynomial (MvPolynomial (Fin d) ℂ) := fun k =>
    Polynomial.C 𝒢.additional_joint_input_proof ^ (N * (n - 1 - k)) * clearDenominatorsSubstitution 𝒢.additional_joint_input_proof 𝒢.polys N (q.coeff k) with ha
  set Q : Polynomial (Polynomial (MvPolynomial (Fin d) ℂ)) :=
    Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (a k) * Polynomial.X ^ k with hQ
  have hQMonic : Q.Monic := by
    refine Polynomial.monic_X_pow_add ?_
    refine (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun k hk => ?_)
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
      (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hk))
  set v : (Fin d → ℂ) × ℂ → ℂ := fun p => eval p.1 𝒢.additional_joint_input_proof ^ N * w (jInvariantFromQR p) with hWitness
  have hVContinuousOn : ContinuousOn v {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.additional_joint_input_proof ≠ 0 ∧
      nestedEval 𝒢.eqn p.1 p.2 = 0} :=
    (((MvPolynomial.continuous_eval _).comp continuous_fst).pow N).continuousOn.mul
      (hcont.comp hContOnG hmaps)
  have hEqnRootEval : ∀ p : (Fin d → ℂ) × ℂ, eval p.1 𝒢.additional_joint_input_proof ≠ 0 → nestedEval 𝒢.eqn p.1 p.2 = 0 →
      (Q.map (Polynomial.eval₂RingHom (MvPolynomial.eval p.1) p.2)).eval (v p) = 0 := by
    intro p hD hF
    have hr := hW (jInvariantFromQR p) (hmaps ⟨hD, hF⟩).1 (hmaps ⟨hD, hF⟩).2
    rw [hq.as_sum] at hr
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C] at hr
    simp only [hQ, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    have hEvalMulPow : ∀ k ∈ Finset.range n,
        Polynomial.eval₂RingHom (MvPolynomial.eval p.1) p.2 (a k) * v p ^ k =
          eval p.1 𝒢.additional_joint_input_proof ^ (N * n) * (eval (jInvariantFromQR p) (q.coeff k) * w (jInvariantFromQR p) ^ k) := by
      intro k hk
      have hKLtN := Finset.mem_range.1 hk
      have hCoeffDegreeLe : (q.coeff k).totalDegree ≤ N :=
        Finset.le_sup (f := fun k => (q.coeff k).totalDegree) hk
      simp only [ha, hWitness, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        ← nested_eval_eq_eval_map_coeffs]
      rw [chartPairEval_homogenize _ _ _ _ hCoeffDegreeLe _ _ hD]
      have hMulNDecomp : N * n = N * (n - 1 - k) + N + N * k := by
        have : n = (n - 1 - k) + 1 + k := by omega
        conv_lhs => rw [this]
        ring
      rw [hMulNDecomp, pow_add, pow_add, mul_pow, ← pow_mul]
      simp only [hSimpEq]
      ring
    rw [Finset.sum_congr rfl hEvalMulPow, ← Finset.mul_sum]
    have hlead : v p ^ n = eval p.1 𝒢.additional_joint_input_proof ^ (N * n) * w (jInvariantFromQR p) ^ n := by
      simp only [hWitness, mul_pow, ← pow_mul]
    rw [hlead, ← mul_add]
    exact mul_eq_zero_of_right _ hr
  obtain ⟨B, A, hB, hBA⟩ := hcov d 𝒢.eqn 𝒢.additional_joint_input_proof hPresentation hFi hD0 hsep Q v hQMonic hEqnRootEval hVContinuousOn
  refine ⟨Polynomial.eval₂ (aeval 𝒢.coord).toRingHom 𝒢.sep A, aeval 𝒢.coord (B * 𝒢.additional_joint_input_proof ^ N),
    hind _ (mul_ne_zero hB (pow_ne_zero _ hD0)), fun x hx hD => ?_⟩
  have hF : nestedEval 𝒢.eqn (𝒢.coordProjection2 x) (eval x 𝒢.sep) = 0 := hFAux x hx
  have := hBA (𝒢.coordProjection2 x, eval x 𝒢.sep) hD hF
  simp only [hWitness, hZeroLocusEval x hx hD] at this
  rw [eval_aeval_eq_eval_comp8, eval_polynomial_eval_eq_nested_eval, map_mul, map_pow]
  change eval (𝒢.coordProjection2 x) B * eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ^ N * w x = _
  rw [mul_assoc, this]
  rfl

end ArithmeticCore.AbelianHeights2
