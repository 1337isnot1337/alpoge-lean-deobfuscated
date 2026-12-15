/- Reading edition
Constructs tensor power actions of matrices, computing them on conjugated diagonal
matrices, and uses these with a Killing-form rank identity to build representations
attached to cube-idempotent weights.
-/

import P.PureShimura.A.AdjointCubeOrbitChains
import P.PureShimura.T.TensorPowerMatrixMinors

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura2.HasPairedFlagTransfer.K
open Matrix Polynomial PureShimura2.L
open Lie (monoElt isAutomorphismMatrix)
open NormedSpace (exp)
open PureShimura2.EntrywiseAnalyticAt.G Function
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {P P' : Matrix ι ι ℂ}
def tensorSlotEmbed (l : κ) : Matrix ι ι ℂ →ₐ[ℂ] Matrix (κ → ι) (κ → ι) ℂ := .ofLinearMap
  ⟨⟨fun x => tau2 (update (fun _ => 1) l x), fun x y => by ext; simp only [tensor_update_apply, Matrix.add_apply, mul_add]⟩, fun c x => by
    ext; simp only [tensor_update_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]⟩
  ((congrArg tau2 (update_eq_self l _)).trans rho_one) fun x y => .symm ((tau_mul_tau _ _).trans (congrArg tau2 (funext fun j => by
    by_cases h : j = l <;> simp [h])))
theorem commute_tensorSlotEmbed_of_ne {l l' : κ} (h : l ≠ l') (x y : Matrix ι ι ℂ) : Commute (tensorSlotEmbed l x) (tensorSlotEmbed l' y) :=
  (tau_mul_tau _ _).trans (.trans (congrArg tau2 (funext fun j => by by_cases a : j = l <;> simp [a, h])) (tau_mul_tau _ _).symm)
theorem tensorSum_commutator (x y : Matrix ι ι ℂ) : tensorDerivation κ (x * y - y * x) = tensorDerivation κ x * tensorDerivation κ y - tensorDerivation κ y * tensorDerivation κ x := by
  change ∑ l, tensorSlotEmbed l _ = (∑ l, tensorSlotEmbed l x) * (∑ l, tensorSlotEmbed l y) - (∑ l, tensorSlotEmbed l y) * ∑ l, tensorSlotEmbed l x
  rw [Finset.sum_mul, Finset.mul_sum _ _ (∑ l, tensorSlotEmbed l y), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Fintype.sum_eq_single l fun j h => sub_eq_zero.2 (commute_tensorSlotEmbed_of_ne h.symm x y),
    map_sub, map_mul, map_mul]
theorem exp_tensorSum_eq_tensorPower_exp (x : Matrix ι ι ℂ) : exp (tensorDerivation κ x) = rho2 κ (exp x) := by
  have : ∀ s : Finset κ, exp (∑ l ∈ s, tensorSlotEmbed l x) = tau2 fun l => if l ∈ s then exp x else 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, NormedSpace.exp_zero, Finset.notMem_empty, if_false]; exact rho_one.symm
    | insert l s m i =>
      open scoped Matrix.Norms.Operator in
      rw [Finset.sum_insert m, Matrix.exp_add_of_commute _ _ (.sum_right _ _ _ fun j h => commute_tensorSlotEmbed_of_ne (ne_of_mem_of_not_mem h m).symm x x), i,
        show exp (tensorSlotEmbed l x) = tensorSlotEmbed l (exp x) from (NormedSpace.map_exp (tensorSlotEmbed (ι := ι) l) (tensorSlotEmbed l).toLinearMap.continuous_of_finiteDimensional x).symm]
      exact (tau_mul_tau _ _).trans (congrArg tau2 (funext fun j => by by_cases a : j = l <;> simp [a, m]))
  exact (this .univ).trans (congrArg tau2 (funext fun l => if_pos (Finset.mem_univ l)))
theorem tensorProduct_diagonal (a : κ → ι → ℂ) : (tau2 fun l => diagonal (a l)) = diagonal fun I => ∏ l, a l (I l) := by
  ext I J
  simp only [tau2, of_apply, diagonal_apply, Finset.prod_ite_zero, Finset.mem_univ, forall_true_left, funext_iff]
theorem tensorPower_conj_diagonal (a : ι → ℂ) : rho2 κ (P * diagonal a * P') = rho2 κ P * diagonal (fun I => ∏ l, a (I l)) * rho2 κ P' := by
  rw [tensorPow_mul2, tensorPow_mul2, ← tensorProduct_diagonal fun _ => a]; rfl
variable (u : P' * P = 1)
include u
theorem tensorPower_inverse_mul : rho2 κ P' * rho2 κ P = 1 := by rw [← tensorPow_mul2, u, rho_one]
theorem tensorSum_conj_diagonal (a : ι → ℂ) : tensorDerivation κ (P * diagonal a * P') = rho2 κ P * diagonal (fun I => ∑ l, a (I l)) * rho2 κ P' := by
  rw [← mul_one (tensorDerivation κ _), ← tensorPower_inverse_mul (mul_eq_one_comm.1 u), ← mul_assoc, ← tensorPow_mul_derivation_comm (x := diagonal a) (by rw [mul_assoc, u, mul_one])]
  congr 2
  refine (Finset.sum_congr rfl fun l _ => (congrArg tau2 (funext fun j => ?_)).trans (tensorProduct_diagonal (update 1 l a))).trans
    ((map_sum (diagonalAddMonoidHom _ ℂ) _ _).symm.trans (congrArg diagonal (funext fun I => ?_)))
  · by_cases h : j = l <;> simp [h]
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ => (Fintype.prod_eq_single l fun j h => by simp [h]).trans (by simp)
end

variable {D : Datum2} {x : Vec2 D.n ℂ}
theorem rank_projection_eq_half_trace_sq (a : ValuationFieldModels D.L x) : ((bracket2 (ad D.L ℂ x)).rank : ℂ) = 2⁻¹ * (ad D.L ℂ x ^ 2).trace := by
  have u := (killing_det_ne_zero (R := ℂ) D.mem).isUnit
  have := congrArg (fun M => (M * (killingMatrix2 D.L ℂ)⁻¹).trace) (ad_transpose_killing (L := D.L) x)
  simp only [mul_nonsing_inv_cancel_right _ _ u, neg_mul, trace_neg, trace_transpose, trace_mul_cycle (killingMatrix2 D.L ℂ), nonsing_inv_mul _ u,
    one_mul, self_eq_neg] at this
  rw [← trace_eq_rank_of_idempotent5 (digitLinearCombo_mul_self a), bracket2, trace_smul, trace_add, this, add_zero, smul_eq_mul]

theorem rep : boundedFrameRescaling := fun D μ a => by
  obtain ⟨G₀, S₀, f1, f2⟩ := branchSelector (digitLinearCombo_mul_self a)
  generalize hk : (bracket2 (ad D.L ℂ μ)).rank = k at G₀ S₀ f1 f2
  obtain ⟨d, B, B', hBasis, hRank, hCard⟩ := right_independent_of_basis_change (Submodule.span ℂ {w | ∃ x, ∃ G : Matrix (Fin k) (Fin D.n) ℂ, HasBoundedDuplicationModel (monoElt D.L ℂ) μ x ∧
    G * ad D.L ℂ x = G ∧ w = minorDet2 G})
  have st : ∀ g ∈ expAdSubmonoid D.L, B * rho2 (Fin k) g * B' * B = B * rho2 (Fin k) g := fun g m => ext_iff_vecMul.2 fun w => by
    obtain ⟨-, ⟨g', m', e⟩, -⟩ := inner_frame_apply_eq_matrix_sum m
    rw [Matrix.mul_assoc, ← vecMul_vecMul w, ← vecMul_vecMul w]
    refine hCard _ ((Submodule.mem_comap (f := (rho2 (Fin k) g).vecMulLinear)).1 (Submodule.span_le.2 ?_ (hRank w)))
    rintro _ ⟨x, G, c, f, rfl⟩
    exact Submodule.subset_span ⟨_, G * g, c.trans ((inner_frame_apply_eq_matrix_sum m').2.2 x (chainRelated_preserves_cube_and_trace c a).1), by
      rw [(inner_frame_apply_eq_matrix_sum m').1.ad_mulVec_eq_conj (mul_eq_one_comm.1 e), ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc G, e, Matrix.mul_one, f],
      minors_vecMul_tensorPow G g⟩
  have sd : ∀ y, B * tensorDerivation (Fin k) (ad D.L ℂ y) * B' * B = B * tensorDerivation (Fin k) (ad D.L ℂ y) := fun y => by
    have := mul_mul_eq_zero_of_exp_family (G := B) (A := tensorDerivation (Fin k) (ad D.L ℂ y)) (B := B' * B - 1) fun t => by
      rw [← map_smul, exp_tensorSum_eq_tensorPower_exp, ← ad_smul, Matrix.mul_sub, ← Matrix.mul_assoc, st _ (exp_ad_mem_expMonoid _), Matrix.mul_one, sub_self]
    rwa [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_zero] at this
  have cn : ∀ {M : SquareMatrix d ℂ} {M' : Matrix (Fin k → Fin D.n) (Fin k → Fin D.n) ℂ}, M * B = B * M' → M = B * M' * B' :=
    fun e => by rw [← e, Matrix.mul_assoc, hBasis, mul_one]
  obtain ⟨R, r⟩ : ∃ R : SquareMatrix d (AdicBranch.ArithmeticCompatibleForms D.n ℂ), ∀ g, R.map (evalEntries · g) = B * rho2 (Fin k) g * B' :=
    ⟨B.map (MvPolynomial.C (σ := Fin D.n × Fin D.n)) * rho2 (Fin k) (of fun i j => .X (i, j) : SquareMatrix D.n (AdicBranch.ArithmeticCompatibleForms D.n ℂ)) *
      B'.map (MvPolynomial.C (σ := Fin D.n × Fin D.n)), fun g => by
      refine (Matrix.map_mul (f := MvPolynomial.eval _)).trans ?_
      rw [Matrix.map_mul, map_rho2]
      congr 3 <;> ext <;> simp⟩
  obtain ⟨adjMap, r'⟩ : ∃ adjMap : Vec2 D.n ℂ →ₗ[ℂ] SquareMatrix d ℂ, ∀ y, adjMap y = B * tensorDerivation (Fin k) (ad D.L ℂ y) * B' :=
    ⟨⟨⟨fun y => B * tensorDerivation (Fin k) (ad D.L ℂ y) * B', fun y z => by rw [ad_add, map_add, Matrix.mul_add, Matrix.add_mul]⟩, fun c y => by
      simp only [ad_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl⟩, fun _ => rfl⟩
  refine ⟨k, d, R, adjMap, fun g m h => ?_, fun y z => ?_, fun y => ?_, fun P P' b c q h u m e w => ?_, spec.2 ?_, fun y c t s => ?_⟩
  · simp only [r, ← Matrix.mul_assoc, st g m, tensorPow_mul2]
  · simp only [r', ← Matrix.mul_assoc, sd, monoElt, ad_bracket_eq_commutator, tensorSum_commutator, Matrix.mul_sub, Matrix.sub_mul]
  · rw [r, r', cn (exp_mul_of_intertwine (sd y)), exp_tensorSum_eq_tensorPower_exp]
  · rw [r, r', cn (aeval_mul_intertwine3 (st _ m) q), e, tensorPower_conj_diagonal, aeval_conj_diagonal (tensorPower_inverse_mul u), tensorSum_conj_diagonal u, funext w]
  · have g : G₀ * bracket2 (ad D.L ℂ μ) = G₀ := by rw [← f2, ← Matrix.mul_assoc, f1, Matrix.one_mul]
    have e : G₀ * ad D.L ℂ μ = (1 : SquareMatrix k ℂ) * G₀ := by rw [Matrix.one_mul, ← g, Matrix.mul_assoc, posProj_mul_self_of_cube a]
    have m := hCard (minorDet2 G₀) (Submodule.subset_span ⟨μ, G₀, .refl, e.trans G₀.one_mul, rfl⟩)
    refine ⟨minorDet2 G₀ ᵥ* B', fun z => ?_, ?_⟩
    · have := minors_vecMul_tensor G₀ (fun _ => S₀) id
      rw [← m, ← vecMul_vecMul, z, zero_vecMul,    zero_vecMul, f1] at this
      exact zero_ne_one (this.trans det_one)
    rw [r', ← vecMul_vecMul, ← vecMul_vecMul,      vecMul_vecMul _ B', m, minors_vecMul_derivation e, smul_vecMul, trace_one, Fintype.card_fin]
  obtain ⟨w, hWPos, hWEq⟩ := spec.1 s
  obtain ⟨P, P', v, u, e, v1⟩ := exists_signed_diagonalization_of_cube c
  obtain ⟨I, i⟩ := ne_iff.1 (show w ᵥ* B ᵥ* rho2 (Fin k) P ≠ 0 from fun z => hWPos (by
    rw [← vecMul_one w, ← hBasis, ← Matrix.mul_one B, ← tensorPower_inverse_mul (mul_eq_one_comm.1 u), ← vecMul_vecMul, ← vecMul_vecMul, ← vecMul_vecMul, z,
      zero_vecMul, zero_vecMul]))
  have hRowEq := congrFun (congrArg (· ᵥ* B ᵥ* rho2 (Fin k) P) hWEq) I
  have hDiagEval : ∀ (z f : _ → ℂ), (z ᵥ* (rho2 (Fin k) P * diagonal f * rho2 (Fin k) P') ᵥ* rho2 (Fin k) P) I = (z ᵥ* rho2 (Fin k) P) I * f I := fun z f => by
    rw [vecMul_vecMul, mul_assoc, tensorPower_inverse_mul u, mul_one, ← vecMul_vecMul, vecMul_diagonal]
  beta_reduce at hRowEq
  rw [vecMul_vecMul w, r', sd, e, tensorSum_conj_diagonal u, ← vecMul_vecMul w, hDiagEval, smul_vecMul, smul_vecMul, Pi.smul_apply, smul_eq_mul, mul_comm,
    mul_left_inj' i] at hRowEq
  have hSumEq := (Finset.sum_eq_sum_iff_of_le (s := .univ) (f := fun l => v (I l)) (g := fun _ => 1) fun l _ => by have := v1 (I l); omega).1
    (Int.cast_injective (α := ℂ) (by simpa using hRowEq))
  obtain ⟨_, ⟨x, G, c', f, rfl⟩, z⟩ := Set.not_subset.1 (mt (Submodule.span_le (p := LinearMap.ker
    (rho2 (Fin k) (bracket2 (ad D.L ℂ y))).vecMulLinear)).2 fun l => i (by
      have := hDiagEval (w ᵥ* B) fun J => ∏ l, ((2 : ℂ)⁻¹ • ((fun i => (v i : ℂ)) ^ 2 + fun i => (v i : ℂ))) (J l)
      rw [← tensorPower_conj_diagonal, show P * _ * P' = bracket2 (ad D.L ℂ y) from (map_smul (degree4 u) _ _).trans (by rw [map_add, map_pow, e]; rfl),
        show _ ᵥ* _ ᵥ* _ = 0 from l (hRank w), Finset.prod_eq_one fun l m => by norm_num [show v (I l) = 1 from hSumEq l m],
        mul_one, zero_vecMul] at this
      exact this.symm))
  obtain ⟨J, j⟩ := ne_iff.1 (mt (minors_vecMul_tensorPow G _).trans z)
  obtain ⟨S, s⟩ := growthRate (A := bracket2 (ad D.L ℂ x)) (B := bracket2 (ad D.L ℂ y)) (by
    have := posProj_mul_intertwine (G.one_mul.trans f.symm)
    rw [bracket2, one_pow, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero, Matrix.one_mul] at this
    rw [Nat.cast_injective ((rank_projection_eq_half_trace_sq c).trans (t ▸ (rank_projection_eq_half_trace_sq a).symm)), hk, ← Fintype.card_fin k,
      ← rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 j.isUnit), this, Matrix.mul_assoc]
    generalize bracket2 (ad D.L ℂ x) * bracket2 (ad D.L ℂ y) = X
    rw [show (G * X).submatrix id J = G * (X * (1 : SquareMatrix D.n ℂ).submatrix id J) from Matrix.ext fun _ _ => by
      simp [Matrix.mul_apply, one_apply]]
    exact (rank_mul_le_right _ _).trans (rank_mul_le_left _ _))
  exact c'.trans (hasBoundedDuplicationModel_of_trace_eq (chainRelated_preserves_cube_and_trace c' a).1 c ((chainRelated_preserves_cube_and_trace c' a).2.trans t.symm) s)

open MvPolynomial in
theorem weightLevelSet : SchemeClassFromZeroBound := fun D d R x x' l h => trace_exp_eq_of_trace_pow_eq fun j => by
  let Y : SquareMatrix d (MvPolynomial (Fin D.n) ℂ) := of fun a b => ∑ i, R (Pi.single i 1) a b • .X i
  have r : ∀ y a b, ∑ i, R (Pi.single i 1) a b * y i = R y a b := fun y a b => by
    rw [← congrArg (R · a b) (Finset.univ_sum_single y), map_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_one (y i), ← smul_eq_mul (y i), Pi.single_smul', map_smul]; simp [mul_comm]
  have e : ∀ y, (MvPolynomial.eval y).mapMatrix Y = R y := fun y => Matrix.ext fun a b => by simp [Y, r]
  obtain ⟨τ, β, s, Q, i, f⟩ := exists_scaled_trace_projection ℚ (Y ^ j).trace
  have t : ∀ y, (R y ^ j).trace = ∑ b ∈ s, β b * MvPolynomial.aeval y (Q b) := fun y => by
    rw [← e, ← map_pow, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace, f]
    simp [MvPolynomial.aeval_def]
  rw [t, t]
  refine Finset.sum_congr rfl fun b m => congrArg _ (h _ fun a => MvPolynomial.ext _ _ fun ν => ?_)
  let v := (ad D.L ℚ a).map MvPolynomial.C *ᵥ (MvPolynomial.X : _ → MvPolynomial _ ℚ)
  let δ := ∑ i, (v i).map (algebraMap ℚ ℂ) • pderiv (R := ℂ) i
  have k : ∀ p, δ p = ∑ i, (v i).map (algebraMap ℚ ℂ) * pderiv i p := fun p =>
    (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℂ) (A := MvPolynomial _ ℂ) (M := MvPolynomial _ ℂ)) _ _) p).trans (Finset.sum_apply _ _ _)
  have := derivation_trace_pow_eq_zero δ (Y := Y) (Z := (R fun i => a i).map MvPolynomial.C) (Matrix.ext fun p q => MvPolynomial.funext fun y => by
    refine .trans ?_ (congrFun₂ (show R (monoElt D.L ℂ (fun i => a i) y) = (MvPolynomial.eval y).mapMatrix _ by
      rw [l, map_sub, map_mul, map_mul, e]; congr 2 <;> ext <;> simp) p q)
    rw [← r, map_apply, show Y p q = _ from of_apply _ _ _, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.map_smul, k, Fintype.sum_eq_single i fun _ h => by rw [pderiv_X_of_ne h.symm, mul_zero], pderiv_X_self, mul_one,
      MvPolynomial.smul_eval]
    exact congrArg _ (by simp [v, monoElt, mulVec, dotProduct, ad, Matrix.sum_apply])) j
  rw [f, map_sum] at this
  refine linearIndependent_iff'.1 i s (fun b => (∑ i, pderiv i (Q b) * v i).coeff ν) (.trans (Finset.sum_congr rfl fun b _ => ?_)
    ((MvPolynomial.coeff_sum s _ ν).symm.trans (congrArg (·.coeff ν) this))) b m
  rw [Derivation.map_smul, k, MvPolynomial.coeff_smul, Algebra.smul_def, mul_comm, ← MvPolynomial.coeff_map, map_sum]
  exact congrArg (fun P : MvPolynomial _ ℂ => β b * P.coeff ν) (Finset.sum_congr rfl fun i _ => by rw [map_mul, pderiv_map, mul_comm])

end PureShimura2.HasPairedFlagTransfer.K
