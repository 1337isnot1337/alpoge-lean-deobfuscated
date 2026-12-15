/- Reading edition
Constructs local power-series inverses of shifted cofactor powers and uses them to place
mapped saturated basis pieces and rational lift images inside the summed node space.
-/

module

public import P.Zeta.N.NodePolynomialDivisionLifts
public import P.Zeta.T.TruncatedInterpolationLift
public import P.ZeroEstimates.S.SaturatedFamiliesAndTruncatedJets

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.BlockChain

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

theorem eval_ne_zero2 (v : Fin k) : F.nodePolyExceptEval v ≠ 0 := by
  unfold UniformNodeData.nodePolyExceptEval UniformNodeData.nodePolyExcept2
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem exists_local_inverse_series (i : ℕ) (v : Fin k) : ∃ q : ℚ[X], ∀ j < i,
    (q * ((F.nodePolyExcept2 v).map (Int.castRingHom ℚ)).comp
      (Polynomial.X + Polynomial.C (F.node v : ℚ)) ^ i).coeff j = if j = 0 then 1 else 0 := by
  set p : ℚ[X] := ((F.nodePolyExcept2 v).map (Int.castRingHom ℚ)).comp
    (Polynomial.X + Polynomial.C (F.node v : ℚ)) ^ i with hp
  have hp0 : p.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hp, Polynomial.eval_pow, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add,
      Polynomial.eval_intCast_map]
    exact pow_ne_zero _ (by simpa [UniformNodeData.nodePolyExceptEval] using eval_ne_zero2 F v)
  have hcop : IsCoprime (Polynomial.X ^ i) p :=
    ((Polynomial.irreducible_X.coprime_iff_not_dvd).2
      (by rwa [Polynomial.X_dvd_iff])).pow_left
  obtain ⟨a, c, h⟩ := hcop
  refine ⟨c, fun j hj => ?_⟩
  have e : c * p = 1 - a * Polynomial.X ^ i := by rw [← h]; ring
  rw [e, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_mul_X_pow', if_neg (not_le.2 hj),
    sub_zero]

theorem map_basis_le_sumSpace {b : ℕ} (B : ℕ → SaturatedFamily A.M) {i : ℕ} (hi : i ∈ sampledJetOrders F.radius8 b) (q : Fin k → ℚ[X])
    (e : ℕ) : ((B i).b e).map (LiftInverse.inverseLiftMatrix F q i e) ≤ F.stackedSampledJets b B := by
  rw [SubmoduleModel.Sub.le_iff_pointwise]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hy
  rw [UniformNodeData.stackedSampledJets, SubmoduleModel.Sub.mem_pi2]
  intro v
  have hg : (F.E.g v).det ≠ 0 := by
    rw [F.E.cast v, F.mappedLift_eq v]
    simp [shear6, Matrix.det_fin_two]
  have hMappedPolynomial : ((B i).b e).map (multMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.radius8 - i)) i (2 * F.radius8) *
      multMatrix (q v) i i * truncInvSymPow (F.E.g v) i e) ≤ F.nodeJetSubspace b B v := by
    rw [← SubmoduleModel.Sub.map_map2, ← SubmoduleModel.Sub.map_map2]
    refine le_trans (SubmoduleModel.Sub.map_mono2 _ (le_trans (SubmoduleModel.Sub.map_mono2 _
      (ZeroEstimates.map_truncInvSymPow_le_jets (B i) hg i e)) ((B i).map_poly_jets_le hg (q v) i))) ?_
    unfold UniformNodeData.nodeJetSubspace sampledJetSpace
    exact le_iSup₂_of_le (f := fun i (_ : i ∈ sampledJetOrders F.radius8 b) =>
      ((B i).jets (F.E.g v) i).map (multMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.radius8 - i)) i (2 * F.radius8))) i hi le_rfl
  exact SubmoduleModel.Sub.le_iff_pointwise.1 hMappedPolynomial (SubmoduleModel.Sub.mem_map2.2 ⟨x, hx, by funext j; rfl⟩)

theorem map_lift_le_map_projector {b : ℕ} (hb : 1 ≤ b) (hBDvd : b ∣ 2 * F.radius8) (B : ℕ → SaturatedFamily A.M) {i : ℕ}
    (hi : i ∈ sampledJetOrders F.radius8 b) (e : ℕ) :
    ((B i).b e).map (intMatrixCast ℚ (lift F (2 * F.radius8 - i) e)) ≤ (F.stackedSampledJets b B).map (intMatrixCast ℚ F.nodeInterpolationMatrix) := by
  have hILeTwiceR : i ≤ 2 * F.radius8 := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hi
    rw [Finset.mem_Icc] at ht
    calc t * b ≤ 2 * F.radius8 / b * b := Nat.mul_le_mul_right b ht.2
      _ = 2 * F.radius8 := Nat.div_mul_cancel hBDvd
  choose q hq using fun v => exists_local_inverse_series F i v
  rw [LiftInverse.lift_cast_eq_projector_mul F hILeTwiceR q hq e, ← SubmoduleModel.Sub.map_map2]
  exact SubmoduleModel.Sub.map_mono2 _ (map_basis_le_sumSpace F B hi q e)

end ZetaTheory.Probabilistic.BlockChain
