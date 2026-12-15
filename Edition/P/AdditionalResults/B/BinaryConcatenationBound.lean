/- Reading edition
Derives the strict bound for binary concatenation from an auxiliary existence assumption
under the stated compatibility, closure, and finiteness hypotheses.
-/

import P.Heights.P.ProjectiveClosureAndHeightDescent
import P.Heights.N.NonarchimedeanMonomialSpanTools
set_option autoImplicit false

open CanonicalHeights2.NonarchValuation in
theorem CanonicalHeights2.P.padic_separation_defect_of_log_ratio_bound (ex : CanonicalHeights2.DiagonalProductLogRatioBound) : CanonicalHeights2.PadicSeparationDefectBound := by
  intro ι Z _ y S p v r k a t g z z' P P' ϖ I hSetup hGenNeZero hS d d' sp hP h0 h1 cl fr
  have hSetupPart := hSetup.2.1
  obtain ⟨θ, hThetaSpec, ξ, hXiSpec, h⟩ := hLim2 hSetupPart (monomialSpan2 t y) P P' hP (exists_monomial_ne_zero hGenNeZero t) (Sum.elim z z') h0 h1
  have q := fun i => h (.inl i) _ _ rfl rfl
  have q' := fun i => h (.inr i) _ _ rfl rfl
  simp only [Sum.elim_inl, Sum.elim_inr] at q q'
  have u : ∀ i, z i ∈ S ∧ (θ ^ a) (z i) ≠ 0 := fun i => ⟨(hS i).1, pow_ne_zero a (q i).1⟩
  have u' : ∀ i, z' i ∈ S ∧ (θ ^ a) (z' i) ≠ 0 := fun i => ⟨(hS i).2, pow_ne_zero a (q' i).1⟩
  obtain ⟨M, T, inj, e⟩ := exists_diagonal_twisted_factorization hGenNeZero u d sp (pow_mem_monomial_span2 hThetaSpec a) (pow_mem_monomial_span2 hXiSpec a)
  have w : ∀ x, v ((ξ ^ a) x / (θ ^ a) x) = v (ξ x / θ x) ^ a := fun x => by
    rw [Pi.pow_apply, Pi.pow_apply, ← div_pow, map_pow]
  have p0 := v.pos h0
  have hPowPos := pow_pos p0 a
  have lo : ∀ i, v ϖ ^ a ≤ v ((ξ ^ a) (z i) / (θ ^ a) (z i)) := fun i => by
    rw [w]
    exact pow_le_pow_left₀ p0.le (q i).2.1 a
  have f := ex v r (CanonicalHeights2.spanRank2 k y S) _ _ M T _ _ ((v ϖ ^ a) ^ (r - I.card)) ((v ϖ ^ a) ^ CanonicalHeights2.spanRank2 k y S) d d' inj
    (fun i => v.pos_iff.1 (hPowPos.trans_le (lo i))) (e z u) (e z' u') (pow_pos hPowPos _) fun J hJMem =>
      ⟨pairing5 hPowPos.le (pow_le_one₀ p0.le h1.le) lo (fun i m => by
        have hProdPos := mul_pos (valuation_sup_pos_of_ne_zero (v := v) (fr i m).1) (valuation_sup_pos_of_ne_zero (v := v) (fr i m).2.1)
        rw [w]
        exact one_le_pow₀ ((q i).2.2.2 hProdPos (le_valuation_det_of_not_forall_lt hProdPos (fr i m).2.2))) J, by
        rw [← hJMem, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun i _ => by
          rw [w]
          exact pow_le_pow_left₀ (v.nonneg _) ((q' i).2.2.1 (cl i)) a⟩
  have c : I.card ≤ r := I.card_le_univ.trans_eq (Fintype.card_fin r)
  rw [CanonicalHeights2.wt, if_pos hSetupPart, Real.log_one] at f
  simp only [Real.log_pow, Nat.cast_sub c] at f
  linarith
