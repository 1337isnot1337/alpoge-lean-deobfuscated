/- Reading edition
Shows the Frobenius family score of a tensor power of a generated submodule is unchanged
when mapped by a square control matrix whose regular representation acts injectively.
-/

module
public import P.AuxiliaryBounds.V.VertexSymmetricPowerSubobjects
public import P.AuxiliaryBounds.F.FrobeniusScoreUnderIntegerMatrixMap
public import P.Auxiliary.G.GradedFamilySaturationByLinearProducts

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates
namespace IntegralControl
open ExpansionMatrix
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {k : ℕ}

theorem frobenius_score_map_injective {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (hc : Fintype.card κ = Fintype.card κ') (coeffMatrix6 : Matrix κ' κ (𝓞 L))
    (hinj : Function.Injective (reg2 h.ω coeffMatrix6).mulVec) {U : h.W.M.Sub Unit} (hU : h.W.Generated U) :
    h.normalizedDegreeScore ((SubmoduleModel.Sub.pow κ U).map (toF coeffMatrix6)) = h.normalizedDegreeScore (SubmoduleModel.Sub.pow κ U) := by
  classical
  have hO : Function.Injective coeffMatrix6.mulVec := by
    have key : ∀ (x : κ × h.D → ℤ) (p : κ' × h.D),
        (reg2 h.ω coeffMatrix6).mulVec x p = h.ω.repr (coeffMatrix6.mulVec (fun i => ∑ c, x (i, c) • h.ω c) p.1) p.2 := by
      intro x p
      simp only [Matrix.mulVec, dotProduct, reg2, Fintype.sum_prod_type]
      rw [map_sum, Finsupp.finset_sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, map_sum, Finsupp.finset_sum_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    have hsum : ∀ y : κ → 𝓞 L, (fun i => ∑ c, (fun q : κ × h.D => h.ω.repr (y q.1) q.2) (i, c) • h.ω c) = y := by
      intro y
      funext i
      exact h.ω.sum_repr (y i)
    intro y z hyz
    have hWitness : (reg2 h.ω coeffMatrix6).mulVec (fun q : κ × h.D => h.ω.repr (y q.1) q.2) =
        (reg2 h.ω coeffMatrix6).mulVec (fun q : κ × h.D => h.ω.repr (z q.1) q.2) := by
      funext p
      rw [key, key, hsum, hsum, hyz]
    have hv' := hinj hWitness
    funext i
    refine h.ω.repr.injective (Finsupp.ext fun c => ?_)
    exact congrFun hv' (i, c)
  let e : κ ≃ κ' := Fintype.equivOfCardEq hc
  let G' : Matrix κ' κ' (𝓞 L) := coeffMatrix6.submatrix id e.symm
  have hG' : Function.Injective G'.mulVec := by
    intro y z hyz
    have h1 : ∀ w : κ' → 𝓞 L, G'.mulVec w = coeffMatrix6.mulVec (fun i => w (e i)) := by
      intro w
      funext p
      simp only [G', Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id]
      exact (Fintype.sum_equiv e.symm _ _ fun j => by simp)
    rw [h1, h1] at hyz
    have := hO hyz
    funext j
    simpa using congrFun this (e.symm j)
  have hDetNeZero : G'.det ≠ 0 := by
    intro h0
    obtain ⟨v, hVNeZero, hWitness⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    exact hVNeZero (hG' (by rw [hWitness, Matrix.mulVec_zero]))
  have hToFDetNeZero : (toF (𝔽 := L) G').det ≠ 0 := by
    have hm := (algebraMap (𝓞 L) L).map_det G'
    rw [show toF (𝔽 := L) G' = (algebraMap (𝓞 L) L).mapMatrix G' from rfl, ← hm]
    exact fun h0 => hDetNeZero (FaithfulSMul.algebraMap_injective (𝓞 L) L (by rw [h0, map_zero]))
  have hunit : IsUnit (toF (𝔽 := L) G').det := isUnit_iff_ne_zero.2 hToFDetNeZero
  have hToFSubmatrix : toF (𝔽 := L) coeffMatrix6 = (toF (𝔽 := L) G').submatrix id e := by
    ext p i
    simp [G', toF]
  have hright : toF (𝔽 := L) coeffMatrix6 * ((toF (𝔽 := L) G')⁻¹).submatrix e id = 1 := by
    rw [hToFSubmatrix, Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv _ hunit, Matrix.submatrix_id_id]
  have hMapPowEq : (SubmoduleModel.Sub.pow κ U).map (toF coeffMatrix6) = SubmoduleModel.Sub.pow κ' U := SubmoduleModel.Sub.map_pow_of_mul_eq_one hright U
  rw [hMapPowEq, ← LocalModels.LinearProducts.productSub_const, ← LocalModels.LinearProducts.productSub_const,
    h.toExt.score_sigmaTensor_eq_sum _ fun _ => hU, h.toExt.score_sigmaTensor_eq_sum _ fun _ => hU]
  simp [Finset.sum_const, Finset.card_univ, hc]

end IntegralControl
end ZeroEstimates.Field
