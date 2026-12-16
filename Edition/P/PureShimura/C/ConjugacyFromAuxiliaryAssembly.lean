/- Reading edition
Combines auxiliary lattice and triangularisation inputs to establish the conjugacy
statement for the group, unpacking constants and witnesses from each supplied hypothesis.
-/

import P.PureShimura.F.FrobeniusPowerTorusMembership
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.G.GoodRingConstantBound
import P.PureShimura.V.ValuedFieldConjugationStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal
open Matrix PureShimura2.L SecondAuxIndex IsLocalRing
open Transfer4 (WeightedLieData)
open LatticeModel (AdmissibleSubspaceSequence)
variable {n l : ℕ} {H : WeightedLieData n l} {Λ : AuxVar2 l} {p ε : ℕ} {K F : Type} [Field K] [Field F] {ϱ rhoInv t : SquareMatrix n F}
variable (E : AdmissibleSubspaceSequence p ε K F)
theorem exists_algebraic_conjugator_of_diag : LatticeModel.ConjugacyFromAuxiliary := fun la ta n l H σ => by
  obtain ⟨c0, p0, h0⟩ := σ.exists_good_ring_bound
  obtain ⟨c1, -, h1⟩ := la n l H σ
  obtain ⟨c2, -, h2⟩ := ta n l H σ
  refine ⟨c0 + c1 + c2, by omega, fun Λ p ε K F _ _ E μ b ϱ hp c hb bs h d a => ?_⟩
  have pr := E.basics2.2.2.2.2.1
  have u : ∀ c < p, IsUnit (c.factorial : E.W.toSubring) := fun c f => wittAdditionPullback E (pr.coprime_iff_not_dvd.2 fun z =>
    (pr.dvd_factorial.1 z).not_gt f).symm
  have γ : degreeFactor3 H E.W.toSubring := ⟨(h0 c0 le_rfl _ (u _ (by omega))).1, (h0 c0 le_rfl _ (u _ (by omega))).2⟩
  have hLeftData := (degreeFactor_restrict E γ).d.toTaggedIndex
  have hRightData := (degreeFactor_extension E γ).d.toTaggedIndex
  have hRightData2 := mem_ring E γ
  obtain ⟨r1, r2, hRightRel⟩ := inv_mem_and_mul_inv_eq_one hRightData h
  obtain ⟨w, m, hw, m1, hRhoInvMul, hSecondBound, ⟨s, s1, w', s2, hThreeIterates⟩, g, hRegular, ν, hν, ⟨k, hAdjointPairs, r⟩, y, hOneLeY, y2, hCubeAux⟩ := exists_fixed_lift E γ
    (langSurjectivity_of_complete E γ (u c2 (by omega)) (wittAdditionPullback E (Nat.coprime_of_lt_prime E.basics2.2.2.2.2.2.ne' (by omega) pr).symm) h2)
    (langSolvable_of_complete_local E γ (u c1 (by omega)) h1) (by omega) c hb bs h r2 d (a _ (.inl rfl)) (a _ (.inr rfl))
  obtain ⟨g1, g2, hgRel⟩ := inv_mem_and_mul_inv_eq_one hLeftData hRegular
  obtain ⟨hkAddTwo, hLower, hWeightedLe⟩ := inv_mem_and_mul_inv_eq_one hRightData hAdjointPairs
  have hMap := mul_inv_pair (tensorPow_mul_neg (H := H) ν E.v) hLower
  have r' : ϱ⁻¹ = k⁻¹ * H.scale2 (-ν) E.v * g⁻¹.map E.ι := inv_eq_right_inv (r ▸ mul_inv_pair (map_mul_eq_one_of_mul_eq_one E.ι g2) hMap)
  obtain ⟨t, t1, t2, k₀, hAdSumZero, hNextBound, z, hTraceBound, topGram, hRatioBound⟩ := exists_torus_lift_decomposition E hMap (w := w) (by
    rwa [r', r, Matrix.map_mul, map_tau_map_iota, mul_assoc, mul_mul_cancel_left (map_mul_eq_one_of_mul_eq_one E.ι hgRel)] at hw) γ hν hAdjointPairs rfl m1 hRhoInvMul hSecondBound (fun i f => f.2) (by omega)
  replace hAdSumZero := G_mono inf_le_left hAdSumZero
  obtain ⟨hPredsDefinable, hScalarsFormula, hEvalAdNeg⟩ := inv_mem_and_mul_inv_eq_one hLeftData (mul_mem hAdSumZero s1)
  have sg : ∀ {M}, M ∈ G H Λ E.W.toSubring → M.map E.σ ∈ G H Λ E.W.toSubring := G_map (E.σ : K →+* K) hLeftData.two (sigma_mem E)
  have pl : ∀ j ∈ G H Λ (⊤ : Subring K), ApproximableFamily E.O.toSubring E.v (ϱ⁻¹ * j.map E.ι * ϱ) 1 →
      (g * (k₀ * s))⁻¹ * j * (g * (k₀ * s)) ∈ G H Λ E.W.toSubring := fun j a b => by
    have := mul_mem (mul_mem hPredsDefinable (mem_of_approx_one E γ hν (mul_mem (mul_mem g1 a) hRegular) (by
      have := b.powAct (G_mem_entrywise hRightData2 hAdjointPairs) (G_mem_entrywise hRightData2 hkAddTwo)
      rw [mul_one, hLower, r', r] at this
      simpa only [slotDegree_eq_head_add, Matrix.map_mul, mul_assoc, mul_mul_cancel_left hLower, hLower, mul_one] using this))) (mul_mem hAdSumZero s1)
    rw [Matrix.mul_inv_rev g]
    simpa only [mul_assoc] using this
  have h1 := mul_mem hRegular (mem_G_of_le le_top (mul_mem hAdSumZero s1))
  have f : b * g = y * g * t := map_injective E.ι.injective ((IsUnit.of_mul_eq_one _ hRightRel).mul_left_cancel
    ((IsUnit.of_mul_eq_one _ hMap).mul_right_cancel (show ϱ⁻¹ * Matrix.map _ _ * _ = ϱ⁻¹ * Matrix.map _ _ * _ by
      rw [Matrix.map_mul, ← mul_assoc ϱ⁻¹, mul_assoc _ (g.map _), ← r, ← hCubeAux, Matrix.map_mul, Matrix.map_mul, t2, mul_assoc ϱ⁻¹ _ (_ * k),
        mul_assoc _ _ (_ * k), mul_assoc _ _ (_ * k), mul_eq_one_comm.1 hMap, mul_one, ← mul_assoc (_ * g.map _), mul_assoc _ (g.map _), ← r]
      simp only [mul_assoc])))
  obtain ⟨hFrame, hScale, hDominates⟩ := inv_mem_and_mul_inv_eq_one hRightData (map_mem_G_integral E γ s1)
  have hMapZero : WittMultiIndex H w' (s.map E.ι) := fun i j f => (congrArg E.ι (s2 i j f)).trans E.ι.map_zero
  refine ⟨_, h1, ⟨_, mul_mem (mul_mem hPredsDefinable hOneLeY) (sg (mul_mem (G_mono inf_le_left hNextBound) s1)), ?_⟩, mem_entrywise_iff (A := E.O.toSubring)
    (M := (p : F) • _).1 ?_, fun j a b => pl j a (decay_iff_approx_one.1 b), sigma_pow_twist_mem_integral E γ h h1 (a _ (.inl rfl)) bs ?_ y2 hCubeAux pl rfl, s.map E.ι,
    ⟨mem_G_of_le le_top (map_mem_G_integral E γ s1), fun j f => (hMapZero.ex hRightData (map_mem_G_integral E γ s1) j).imp fun i e => hMapZero.mapVector f e.1⟩, _,
    mul_mem (mul_mem (map_mem_G_integral E γ hPredsDefinable) (G_mono inf_le_left hTraceBound)) (map_mem_G_integral E γ s1), decay_iff_approx_one.2 ?_, ?_⟩
  · rw [← map_sigma_tensorPow E μ, Matrix.mul_inv_rev g, ← bs]
    simp only [mul_assoc, ← Matrix.map_mul, s2.scale2 hThreeIterates, mul_mul_cancel_left (tensorPow_neg_mul _ _)]
    rw [← mul_assoc b, f, mul_assoc, mul_assoc]
  · rw [r', Matrix.map_mul, mul_assoc, mul_mul_cancel_left (map_mul_eq_one_of_mul_eq_one E.ι hgRel), ← smul_mul_assoc, ← mul_smul_comm]
    refine mul_mem (mul_mem (G_mem_entrywise hRightData2 hkAddTwo) (mem_entrywise_iff.2 fun i j => ?_)) (G_mem_entrywise hRightData2 (map_mem_G_integral E γ (mul_mem hAdSumZero s1)))
    rw [WeightedLieData.scale2, Matrix.smul_apply, diagonal_apply]
    split_ifs
    · rw [smul_eq_mul, ← E.basics2.2.2.2.1, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← _root_.zpow_add]
      exact ((isUniformizer_of_dvr E.basics2.2.1).pow _).2 (by rw [dotProduct_neg]; have := abs_le.1 (hν i); omega)
    · simp
  · rw [Matrix.mul_inv_rev g]
    simpa only [Matrix.map_mul, mul_assoc] using mul_mem (mul_mem hPredsDefinable hOneLeY) (sg (mul_mem hAdSumZero s1))
  · have := topGram.powAct (G_mem_entrywise hRightData2 (map_mem_G_integral E γ hPredsDefinable)) (G_mem_entrywise hRightData2 (map_mem_G_integral E γ s1))
    rwa [mul_assoc _ (k₀.map _), ← Matrix.map_mul, map_mul_eq_one_of_mul_eq_one E.ι hEvalAdNeg] at this
  · convert isWeightTriangular_conj hMapZero hScale hRatioBound hThreeIterates using 1
    rw [Matrix.mul_inv_rev ϱ, r', Matrix.map_mul]
    generalize k₀ * s = x at hScalarsFormula
    simp only [mul_assoc, mul_mul_cancel_left (map_mul_eq_one_of_mul_eq_one E.ι hgRel), mul_mul_cancel_left (map_mul_eq_one_of_mul_eq_one E.ι hScalarsFormula)]
end PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal
