/- Reading edition
Derives an explicit entrywise bound on structure constants conjugated by a reduction
matrix, using the uniform trace comparison input to control the absolute values.
-/

import P.PureShimura.I.IntegralReductionOfQuadraticForms
import P.PureShimura.A.ArithmeticActionsOnLieDomains
set_option autoImplicit false

noncomputable section
namespace PureShimura2.R
open Matrix PureShimura2.L
open Siegel2 (intMatrixToReal2 LaurentPoly)
open scoped Kronecker
variable {n : ℕ} {L : LieLattice2 n} {y z : Vec2 n ℝ}

theorem conjugated_structure_bound (hFrame7 : Siegel2.TraceBoundedConjugatesInSet) : QuadraticProjectionBound := fun D P c hc => by
  obtain ⟨C, H⟩ := haStep hFrame7 (Fin D.n) hc
  refine ⟨∑ i, ∑ j, ∑ l, ∑ k, |(P.1 i k : ℝ)| * (|C| * (D.n + 1)) * |(P⁻¹.1 l j : ℝ)|, fun U y N ⟨hy, χ, w⟩ o d => ?_⟩
  choose b b1 b2 using fun i => d.2 (Pi.single i 1)
  let v : SquareMatrix D.n ℤ := (of b)ᵀ
  have e1 : ∀ a, matrixCentralizer (v *ᵥ a) = ∑ i, (a i : ℚ) • matrixCentralizer (b i) := fun a => by ext; simp [v, matrixCentralizer, mulVec, dotProduct, mul_comm]
  have e2 : ∀ a : Vec2 D.n ℤ, matrixCentralizer a = ∑ i, (a i : ℚ) • matrixCentralizer (Pi.single i 1) := fun a => by ext; simp [matrixCentralizer, Pi.single_apply]
  have r1 : ∀ x, intMatrixToReal2 v *ᵥ x ∈ project2 U := fun x => by
    rw [show intMatrixToReal2 v *ᵥ x = ∑ i, x i • countable_algebraicClosure_rat (matrixCentralizer (b i)) by ext; simp [v, countable_algebraicClosure_rat, matrixCentralizer, intMatrixToReal2, mulVec, dotProduct, mul_comm]]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (PrimeFiltrationFamily.mem_real_span_iff_rho_add_central (b1 i))
  have r2 : ∀ x ∈ project2 U, (((N : ℝ) • 1 - intMatrixToReal2 v)ᵀ * killingMatrix2 D.L ℝ) *ᵥ x = 0 := fun x hx =>
    PrimeFiltrationFamily.map_real_span_mem (mulVecLin _) ⊥ (fun a ha => funext fun i => by
      have := PrimeFiltrationFamily.killing_pairing_rat_cast_real ((N : ℚ) • matrixCentralizer (Pi.single i 1) - matrixCentralizer (b i)) a
      rw [b2 i a ha, Rat.cast_zero] at this
      rw [mulVecLin_apply, ← mulVec_mulVec]
      refine Eq.trans (congrArg (· ⬝ᵥ _) (funext fun k => ?_)) this
      by_cases h : k = i <;> simp [v, countable_algebraicClosure_rat, matrixCentralizer, intMatrixToReal2, h]) hx
  have hKillingZero : ((N : ℝ) • 1 - intMatrixToReal2 v)ᵀ * D.twistedKillingForm y * intMatrixToReal2 v = 0 := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    have := r2 _ (PrimeFiltrationFamily.involution_mulVec_mem_real_span o (r1 (Pi.single i 1)))
    rw [mulVec_mulVec, mulVec_mulVec, mul_assoc _ (killingMatrix2 D.L ℝ)] at this
    rw [zero_mulVec, show D.twistedKillingForm y = -(killingMatrix2 D.L ℝ * twistMatrix D.L y) from rfl, mul_neg, neg_mul, neg_mulVec, this, neg_zero]
  have hNPos : (0 : ℝ) < N := Nat.cast_pos.2 d.1
  have hTwistedKillingSymm : (D.twistedKillingForm y)ᵀ = D.twistedKillingForm y := (PrimeFiltrationFamily.twisted_killing_posDef hy).1
  have u := (PrimeFiltrationFamily.twisted_killing_posDef hy).det_pos.ne'
  rw [transpose_sub, transpose_smul, transpose_one, sub_mul, sub_mul, sub_eq_zero, smul_mul_assoc, one_mul,
    smul_mul_assoc] at hKillingZero
  have s : (intMatrixToReal2 v)ᵀ * D.twistedKillingForm y = D.twistedKillingForm y * intMatrixToReal2 v := smul_right_injective _ hNPos.ne' (by
    have := congrArg transpose hKillingZero
    simp only [transpose_smul, transpose_mul, hTwistedKillingSymm, transpose_transpose, ← mul_assoc] at this
    exact this.trans hKillingZero.symm)
  have q : intMatrixToReal2 v * intMatrixToReal2 v = (N : ℝ) • intMatrixToReal2 v := by
    rw [← nonsing_inv_mul_cancel_left _ (intMatrixToReal2 v * intMatrixToReal2 v) u.isUnit, ← mul_assoc (D.twistedKillingForm y), ← s, ← hKillingZero, mul_smul_comm,
      nonsing_inv_mul_cancel_left _ _ u.isUnit]
  obtain ⟨k, adjointPairs, hkAddTwo⟩ := trace_idempotent_eq_nat_le_card (e := (N : ℝ)⁻¹ • intMatrixToReal2 v) (by rw [smul_mul_assoc, mul_smul_comm, q, inv_smul_smul₀ hNPos.ne'])
  have B := H _ v P.1 P⁻¹.1 χ ((D.n + 1) * N ^ 2) P.mul_inv w u s (by positivity) (by
    rw [trace_smul, inv_smul_eq_iff₀ hNPos.ne'] at hkAddTwo
    have : (k : ℝ) ≤ D.n := by exact_mod_cast adjointPairs.trans_eq (Fintype.card_fin _)
    rw [q, trace_smul, hkAddTwo, smul_eq_mul, smul_eq_mul]; nlinarith [mul_pos hNPos hNPos])
  refine ⟨v, fun i j => ?_, fun a => ⟨e1 a ▸ U.sum_mem fun i _ => U.smul_mem _ (b1 i), fun x hx => ?_⟩⟩
  · have e : v = P.1 * (P⁻¹.1 * v * P.1) * P⁻¹.1 := by
      simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]
    generalize P⁻¹.1 * v * P.1 = v' at B e
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ∑ l, ∑ k, |(P.1 i k : ℝ)| * (|C| * (D.n + 1)) * |(P⁻¹.1 l j : ℝ)|)
        (fun _ _ => by positivity) (Finset.mem_univ i))) (sq_nonneg _))
    simp only [e, mul_apply, Finset.sum_mul, Int.cast_sum, Int.cast_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ => ?_))
    rw [abs_mul, abs_mul, mul_right_comm _ _ ((N : ℝ) ^ 2), mul_assoc _ _ ((N : ℝ) ^ 2), mul_assoc |C|]
    gcongr
    exact (B k l).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  · rw [e1, e2 a, Finset.smul_sum, ← Finset.sum_sub_distrib, sum_dotProduct]
    exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, ← smul_sub, smul_dotProduct, b2 i x hx, smul_zero]

end PureShimura2.R
