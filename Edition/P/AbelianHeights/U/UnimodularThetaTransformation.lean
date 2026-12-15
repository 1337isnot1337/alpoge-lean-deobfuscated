/- Reading edition
Shows how theta series and their first derivatives transform under replacing τ by UᵀτU for
a unimodular integer matrix U, by reindexing the lattice sum through a bijection.
-/

module
public import P.AbelianHeights.T.ThetaSeriesSummability

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private theorem cast_mulVec_real (U : Matrix (Fin g) (Fin g) ℤ) (u : Fin g → ℝ) :
    (fun j => ((U.map ((↑) : ℤ → ℝ) *ᵥ u) j : ℂ)) = U.map ((↑) : ℤ → ℂ) *ᵥ fun j => (u j : ℂ) := by
  funext j
  simp [mulVec, dotProduct]

private theorem map_mul_eq_one2 {U V : Matrix (Fin g) (Fin g) ℤ} (h : U * V = 1) (R : Type*) [Ring R] :
    U.map ((↑) : ℤ → R) * V.map ((↑) : ℤ → R) = 1 := by
  have := congrArg (fun M => M.map (Int.castRingHom R)) h
  simp only [Matrix.map_mul] at this
  simpa using this

private theorem thetaTerm_unimodular_transform {U V : Matrix (Fin g) (Fin g) ℤ} (hVU : V * U = 1)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (u : Fin g → ℝ) :
    thetaExpTerm ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) z u =
      thetaExpTerm τ ((V.map ((↑) : ℤ → ℂ))ᵀ *ᵥ z) (U.map ((↑) : ℤ → ℝ) *ᵥ u) := by
  have hV := map_mul_eq_one2 hVU ℂ
  simp only [thetaExpTerm, cast_mulVec_real]
  set w : Fin g → ℂ := fun j => (u j : ℂ)
  have hq : w ⬝ᵥ ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) *ᵥ w =
      (U.map ((↑) : ℤ → ℂ) *ᵥ w) ⬝ᵥ τ *ᵥ (U.map ((↑) : ℤ → ℂ) *ᵥ w) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hl : w ⬝ᵥ z = (U.map ((↑) : ℤ → ℂ) *ᵥ w) ⬝ᵥ (V.map ((↑) : ℤ → ℂ))ᵀ *ᵥ z := by
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hV, one_mulVec]
  rw [hq, hl]

private def unimodularLatticeEquiv {U V : Matrix (Fin g) (Fin g) ℤ} (hUV : U * V = 1) (hVU : V * U = 1) :
    (Fin g → ℤ) ≃ (Fin g → ℤ) where
  toFun n := U *ᵥ n
  invFun m := V *ᵥ m
  left_inv n := by simp [mulVec_mulVec, hVU]
  right_inv m := by simp [mulVec_mulVec, hUV]

private theorem mulVec_add_cast (U : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) (a : Fin g → ℝ) :
    (fun j => ((U *ᵥ n) j : ℝ) + (U.map ((↑) : ℤ → ℝ) *ᵥ a) j) =
      U.map ((↑) : ℤ → ℝ) *ᵥ fun j => (n j : ℝ) + a j := by
  funext j
  simp [mulVec, dotProduct, mul_add, Finset.sum_add_distrib]

theorem theta_unimodular_transform {U V : Matrix (Fin g) (Fin g) ℤ} (hUV : U * V = 1) (hVU : V * U = 1)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) (a : Fin g → ℝ) (z : Fin g → ℂ) :
    weightedShiftedThetaSum 0 ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) a z =
      weightedShiftedThetaSum 0 τ (U.map ((↑) : ℤ → ℝ) *ᵥ a) ((V.map ((↑) : ℤ → ℂ))ᵀ *ᵥ z) := by
  simp only [weightedShiftedThetaSum]
  conv_rhs => rw [← (unimodularLatticeEquiv hUV hVU).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [unimodularLatticeEquiv, Equiv.coe_fn_mk, multisetMonomial, Multiset.map_zero, Multiset.prod_zero, one_mul]
  rw [mulVec_add_cast, thetaTerm_unimodular_transform hVU]

theorem theta_derivative_unimodular_transform {U V : Matrix (Fin g) (Fin g) ℤ} (hUV : U * V = 1) (hVU : V * U = 1)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) (a : Fin g → ℝ) (z : Fin g → ℂ) (j : Fin g) :
    weightedShiftedThetaSum {j} ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) a z =
      ∑ k, (V j k : ℂ) * weightedShiftedThetaSum {k} τ (U.map ((↑) : ℤ → ℝ) *ᵥ a) ((V.map ((↑) : ℤ → ℂ))ᵀ *ᵥ z) := by
  have hs : ∀ k ∈ Finset.univ, Summable fun m : Fin g → ℤ => (V j k : ℂ) *
      (multisetMonomial {k} (fun i => m i + (U.map ((↑) : ℤ → ℝ) *ᵥ a) i) *
        thetaExpTerm τ ((V.map ((↑) : ℤ → ℂ))ᵀ *ᵥ z) fun i => m i + (U.map ((↑) : ℤ → ℝ) *ᵥ a) i) :=
    fun k _ => ((summable_norm_weighted_term {k} hτ _ _).of_norm).mul_left _
  simp only [weightedShiftedThetaSum]
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs]
  conv_rhs => rw [← (unimodularLatticeEquiv hUV hVU).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [unimodularLatticeEquiv, Equiv.coe_fn_mk]
  rw [mulVec_add_cast, thetaTerm_unimodular_transform hVU]
  set u : Fin g → ℝ := fun i => (n i : ℝ) + a i
  have hu : u j = ∑ k, (V j k : ℝ) * (U.map ((↑) : ℤ → ℝ) *ᵥ u) k := by
    have h := congrFun (mulVec_mulVec u (V.map ((↑) : ℤ → ℝ)) (U.map ((↑) : ℤ → ℝ))) j
    rw [map_mul_eq_one2 hVU ℝ, one_mulVec] at h
    rw [← h]
    simp [mulVec, dotProduct]
  simp only [multisetMonomial, Multiset.map_singleton, Multiset.prod_singleton, ← mul_assoc, ← Finset.sum_mul]
  rw [hu]
  push_cast
  rfl

end ArithmeticCore.AbelianHeights2
