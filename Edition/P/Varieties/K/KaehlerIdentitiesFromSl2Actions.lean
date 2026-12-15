/- Reading edition
Transfers sl2 triple relations, weight polynomials, sign operators and adjoint relations
from continuous operators to linear endomorphisms, then derives the Kähler identities from
spectral projector facts and low weight vanishing.
-/

import P.Varieties.H.HodgePackageHarmonicTheory
import P.Varieties.S.Sl2SplittingAndAdjointPairs

set_option autoImplicit false
noncomputable section
open Complex Polynomial
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel

namespace ProjectiveVarieties2.OperatorModel
namespace kaehlerIds

def clmToEndAlgHom (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] : (S →L[ℂ] S) →ₐ[ℂ] Module.End ℂ S :=
  AlgHom.mk' ContinuousLinearMap.toLinearMapRingHom fun _ _ => rfl

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

theorem sign_matrix_toEnd_comm (n : ℕ) (T : S →L[ℂ] S) : alternatingProjectorSum n (toEnd3 T) = toEnd3 (alternatingProjectorSum n T) := by
  show alternatingProjectorSum n (clmToEndAlgHom S T) = clmToEndAlgHom S (alternatingProjectorSum n T)
  simp only [alternatingProjectorSum, prob, map_sum, map_smul, aeval_algHom_apply]
theorem has_sl2_weights_toEnd {n : ℕ} {T : S →L[ℂ] S} (h : HasSl2Weights n T) : HasSl2Weights n (toEnd3 T) :=
  (aeval_algHom_apply (clmToEndAlgHom S) T _).trans ((congrArg (clmToEndAlgHom S) h).trans (map_zero _))
theorem bracket_eigen_toEnd {T X : S →L[ℂ] S} {c : ℂ} (h : IsAdEigenvector T X c) : IsAdEigenvector (toEnd3 T) (toEnd3 X) c := by
  have a : clmToEndAlgHom S (T * X - X * T) = clmToEndAlgHom S (c • X) := congrArg (clmToEndAlgHom S) h
  rw [map_sub, map_mul, map_mul, map_smul] at a
  exact a
theorem is_sl2_triple_toEnd {L Λ h : S →L[ℂ] S} (s : IsSl2Triple2 L Λ h) : IsSl2Triple2 (toEnd3 L) (toEnd3 Λ) (toEnd3 h) := by
  have a := congrArg (clmToEndAlgHom S) s.hBracket2
  rw [map_sub, map_mul, map_mul] at a
  exact ⟨a, bracket_eigen_toEnd s.hL, bracket_eigen_toEnd s.hΛ, s.nil.map (clmToEndAlgHom S)⟩
theorem hodge_T_toEnd_eq (P : HodgePackage S) : toEnd3 P.T = toEnd3 P.N + I • (toEnd3 P.L - toEnd3 P.Λ) := by
  show clmToEndAlgHom S (P.N + I • (P.L - P.Λ)) = clmToEndAlgHom S P.N + I • (clmToEndAlgHom S P.L - clmToEndAlgHom S P.Λ)
  rw [map_add, map_smul, map_sub]
theorem map_add_mul {x x' y y' : S →L[ℂ] S} (a : IsAdjointPair2 (toEnd3 x) (toEnd3 x')) (b : IsAdjointPair2 (toEnd3 y) (toEnd3 y')) :
    IsAdjointPair2 (toEnd3 (x + y)) (toEnd3 (x' + y')) := fun u v => adjoint_add a b u v
theorem hIntegralMul {x x' y y' : S →L[ℂ] S} (a : IsAdjointPair2 (toEnd3 x) (toEnd3 x')) (b : IsAdjointPair2 (toEnd3 y) (toEnd3 y')) :
    IsAdjointPair2 (toEnd3 (x * y)) (toEnd3 (y' * x')) := fun u v => isAdjoint_mul_reverse a b u v

end kaehlerIds

open kaehlerIds in
theorem kaehler_identities_of_sl2_facts : SpectralProjectorFacts → Sl2LowWeightVanishing → KaehlerIdentities := by
  intro A1 A2 S _ _ P h
  have hNMem : P.N ∈ P.lefschetzSubalgebra := Algebra.subset_adjoin (by simp)
  have hLMem : P.L ∈ P.lefschetzSubalgebra := Algebra.subset_adjoin (by simp)
  have hLamMem : P.Λ ∈ P.lefschetzSubalgebra := Algebra.subset_adjoin (by simp)
  have hTMem : P.T ∈ P.lefschetzSubalgebra := add_mem hNMem (P.lefschetzSubalgebra.smul_mem (sub_mem hLMem hLamMem) I)
  have hHMem : P.h ∈ P.lefschetzSubalgebra := h.sl.hBracket2 ▸ sub_mem (mul_mem hLMem hLamMem) (mul_mem hLamMem hLMem)
  have hAdjT : IsAdjointPair2 (toEnd3 P.T) (toEnd3 P.T) := by
    rw [hodge_T_toEnd_eq]; exact shifted_number_selfadjoint h.hAdjN h.hAdjL
  obtain ⟨hSigmaMem, -, hSigmaAdj⟩ := ((A1 (S →L[ℂ] S) P.n P.T).2.1 (fun x x' => x ∈ P.lefschetzSubalgebra ∧ x' ∈ P.lefschetzSubalgebra ∧ IsAdjointPair2 (toEnd3 x) (toEnd3 x')) P.T
    ⟨one_mem _, one_mem _, fun _ _ => rfl⟩ ⟨hTMem, hTMem, hAdjT⟩
    (fun x x' y y' a b => ⟨⟨add_mem a.1 b.1, add_mem a.2.1 b.2.1, map_add_mul a.2.2 b.2.2⟩,
      ⟨mul_mem a.1 b.1, mul_mem b.2.1 a.2.1, hIntegralMul a.2.2 b.2.2⟩⟩)
    fun c x x' a => ⟨P.lefschetzSubalgebra.smul_mem a.1 _, P.lefschetzSubalgebra.smul_mem a.2.1 _, fun u v => adjoint_real_smul c a.2.2 u v⟩).2
  have hSigmaSq : P.σ * P.σ = 1 := ((A1 (S →L[ℂ] S) P.n P.T).2.2.1 h.hasSl2Weights_sumNumberOp).2.2.2.2.1
  obtain ⟨hEndFirst, -, E2, -⟩ := A1 (Module.End ℂ S) P.n (toEnd3 P.T)
  obtain ⟨-, -, -, -, s, -, s2, s1, -⟩ := E2 (has_sl2_weights_toEnd h.hasSl2Weights_sumNumberOp)
  have s0 := fun X c => (hEndFirst (toEnd3 P.T) X c).2
  have hDualEq : alternatingProjectorSum P.n (toEnd3 P.T) = toEnd3 P.σ := sign_matrix_toEnd_comm _ _
  rw [hDualEq] at s s2 s1 s0
  have sl := is_sl2_triple_toEnd h.sl
  obtain ⟨⟨r1, r2, hImageEq⟩, ⟨hWidthBound, hDistLe, ternaryWeights, hScaleLe, hAddBound, liftedWeight⟩, evalFour, hRAux, hGrowth⟩ := kahler_norm_identities (c := P.det_map_star_eq) (p := P.delPart) (q := P.halfDifferentialMinusCommutator) (d' := P.d')
    (p' := P.dMinusAdjoint) (q' := P.dPlusAdjoint) sl.hBracket2 sl.hΛ (h.hCommNL.map (clmToEndAlgHom S)) (h.hNLam.map (clmToEndAlgHom S)) h.sq h.hCommLd h.hd rfl h.hDerivBracket rfl rfl (hodge_T_toEnd_eq P)
    rfl rfl rfl (fun Z c w => A2 _ _ _ _ Z 2 sl c (w.trans (congrArg (fun t : ℂ => t • Z) (by norm_num)))) s s0
    (fun X w => (s1 X w).2.2) (fun X w => (s2 X w).2.2) h.hAdjN h.dSkewAdj
  refine ⟨r1, r2, hImageEq, hSigmaAdj, hSigmaSq, hSigmaMem, hHMem, hWidthBound, hDistLe, ternaryWeights, hScaleLe, hAddBound, liftedWeight, evalFour, hRAux, fun y hy => ?_, hGrowth⟩
  refine Algebra.adjoin_induction (p := fun y _ => ∃ y' ∈ P.lefschetzSubalgebra, IsAdjointPair2 (toEnd3 y) (toEnd3 y')) (fun x hx => ?_) (fun r => ?_)
    (fun x y _ _ a b => ?_) (fun x y _ _ a b => ?_) hy
  · rcases hx with rfl | rfl | rfl
    exacts [⟨_, hNMem, h.hAdjN⟩, ⟨_, hLamMem, h.hAdjL⟩, ⟨_, hLMem, h.hAdjL.symm⟩]
  · rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨(starRingEnd ℂ r) • 1, P.lefschetzSubalgebra.smul_mem (one_mem _) _, fun u v => adjoint_smul r integralAdjoints_one u v⟩
  · obtain ⟨x', m, a⟩ := a
    obtain ⟨y', m', b⟩ := b
    exact ⟨x' + y', add_mem m m', map_add_mul a b⟩
  · obtain ⟨x', m, a⟩ := a
    obtain ⟨y', m', b⟩ := b
    exact ⟨y' * x', mul_mem m' m, hIntegralMul a b⟩

end ProjectiveVarieties2.OperatorModel
