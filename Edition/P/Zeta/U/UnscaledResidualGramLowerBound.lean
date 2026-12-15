/- Reading edition
Establishes nondegeneracy of the X′ family and paired residual and U coordinates, then
bounds the Gram pairing of u0 and the normalized residual sum below by −1/Zᵏ.
-/

module

public import P.Zeta.R.ResidualSumNormalization
public import P.Zeta.D.DiscretizationPartitionSums
public import P.Zeta.F.FinsetBoxSumBasics
public import P.Zeta.G.GatheredProfileGeometry
public import P.Zeta.N.NegativeLiftNondegeneracyAndCarryError
public import P.Zeta.A.AdjacentStepProfileDifferenceBounds
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DiscretizationSteps.ResidualGramBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem nondegenerate_digit_family2 {E : ZeroDensityData2 L} (F : E.DescentStepData) : Uniform2 fun ω (j : Fin F.S.r) => F.X.X' j ω :=
  Uniform2.toPaired (F.X.nondegenerate_prefix_suffix F.S.r le_rfl)

theorem nondegenerate_residual_u_family2 {E : ZeroDensityData2 L} (F : E.DescentStepData) :
    Uniform2 fun ω (j : Fin F.S.r) => (residualDigit F j ω, F.X.U ω j) := by
  have h := F.X.nondegenerate_prefix_suffix F.S.r le_rfl
  let e : ((i : Fin F.S.r) → ResidueVector E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → ResidueVector E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → ResidueVector E.w.D F.S.sizeBound3) ≃
      ((j : Fin F.S.r) → ResidueVector E.w.D (F.S.N j) × ResidueVector E.w.D F.S.sizeBound3) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → ResidueVector E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => (fun j => (p.1 j - Local2.ModularCascade.castMod (F.S.N j) (p.2.2 j), p.2.2 j), p.2.1)
      invFun := fun q => (fun j => (q.1 j).1 + Local2.ModularCascade.castMod (F.S.N j) (q.1 j).2, q.2,
        fun j => (q.1 j).2)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨a, b⟩ := q
        refine Prod.ext (funext fun j => ?_) rfl
        simp }
  have h2 : Uniform2 (pair2 (fun ω (j : Fin F.S.r) => (residualDigit F j ω, F.X.U ω j))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    Locality.nondegenerate_comp_equiv h e
  exact Uniform2.toPaired h2

theorem scaled_adjoint_product_nonneg (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.DescentStepData,
    -(E.Z ^ k)⁻¹ ≤ pairing2 (u₀ F) (normalizedDifferencePartitionSum F) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := ZetaTheory.ZeroDensityData2.ProfileTranslationEstimates.PerturbationTransfer.error_mul_T_sq_le_inv_pow (L := L) (k + 2)
  refine ⟨max c₀ 3, fun E hE F => ?_⟩
  have hEReg : E.withinBounds c₀ := hE.mono (le_max_left _ _)
  have hcR : 3 ≤ E.depth6 := (le_max_right _ _).trans hE.1
  have hc1 : 1 ≤ E.depth6 := le_trans (by norm_num) hcR
  have hr := F.r_eq
  have hZLower := E.hundred_le
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) hZLower
  have hZPos : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hOneLeZ
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := by linarith [E.sc.hundred_le_T]
  have hBetaPos : 0 < E.g.β := E.g.betaPos
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [ZeroDensityData2.A, Real.coe_toNNReal _ (mul_nonneg hBetaPos.le hZPos.le)]
  have hACastPos : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hm1 : 1 ≤ F.m' := F.hOneLeM6.trans F.mLeN
  have hShiftChainEach : ∀ j, ShiftChainCondition E.w E.sc E.depth6 E.B F.m' (F.e j) :=
    fun j => ⟨hm1, F.hMPrimeLeN, E.g, E.width_params_exist, E.hAdmit, Auxiliary28.AdjacentStep.profile_on_grid F j⟩
  have hAdmissibleEach : ∀ i : Fin F.S.r, IsAdmissibleExtension E.w E.sc F.m' (F.S.N i) := fun i => F.adm i (by have := i.isLt; omega)
  have hUX' : ∀ i : Fin F.S.r, Uniform2 (F.X.X' i) := fun i => (nondegenerate_family_iff.1 (nondegenerate_digit_family2 F)).1 i
  have hPairNondegenerateEach : ∀ j : Fin F.S.r, Uniform2 (residualDigit F j) := fun j => Uniform2.toPaired ((nondegenerate_family_iff.1 (nondegenerate_residual_u_family2 F)).1 j)
  have hHeightLeTSq : ∀ j : Fin F.S.r, H (residualDigit F j) ≤ E.sc.T ^ 2 := by
    intro j
    rw [(hPairNondegenerateEach j).H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have h1 := (hAdmissibleEach j).2
    have h2 : E.sc.T ≤ E.sc.T ^ 2 := le_self_pow₀ hOneLeT (by norm_num)
    linarith
  have he0 : 0 < E.sc.e := E.sc.tPowInvPos
  have hEMulTSqNonneg : 0 ≤ E.sc.e * E.sc.T ^ 2 := by positivity
  have hPairwiseLowerBound : ∀ i j : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) ≤
      pairing2 (E.ℛ.evalOrZero (F.e i) (F.S.N i) (F.X.X' i)) (partitionValue E.w.W (residualDigit F j)) := fun i j =>
    ZetaTheory.RealizationSystem.gram_partition_lower_bound E.ℛ hc1 (hShiftChainEach i) (hAdmissibleEach i) (hUX' i) (hPairNondegenerateEach j).1 (hHeightLeTSq j)
  have hGramLowerBound : ∀ j : Fin F.S.r, -((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ pairing2 (u₀ F) (partitionValue E.w.W (residualDigit F j)) := by
    intro j
    unfold u₀ ZeroDensityData2.combinedOutput
    rw [AuxiliaryTheory.MetricCone.inner_comm]
    refine le_trans ?_ (ZetaTheory.ZeroDensityData2.HasVanishingBaseTail.sum_gram_le_gram_total Finset.univ _ _)
    calc -((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2)) = ∑ _i : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => by rw [AuxiliaryTheory.MetricCone.inner_comm]; exact hPairwiseLowerBound i j
  have hRMulEMulTSqNonneg : 0 ≤ (F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2) := by positivity
  have hTotalLowerBound : -((F.S.r : ℝ) * (E.g.β * E.Z * ((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2)))) ≤
      pairing2 (u₀ F) (differencePartitionSum F) := by
    unfold differencePartitionSum
    refine le_trans ?_ (ZetaTheory.ZeroDensityData2.HasVanishingBaseTail.sum_gram_le_gram_total Finset.univ _ _)
    simp only [AuxiliaryTheory.MetricCone.inner_smul_right2]
    have hEachLowerBound : ∀ j : Fin F.S.r, -(E.g.β * E.Z * ((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2))) ≤
        ((F.σ j).toNNReal : ℝ) * pairing2 (u₀ F) (partitionValue E.w.W (residualDigit F j)) := by
      intro j
      have hs0 : (0 : ℝ) ≤ (F.σ j).toNNReal := NNReal.coe_nonneg _
      have hs1 : ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := by
        rw [Real.coe_toNNReal']
        exact max_le (F.sigma_le j) (by positivity)
      have p1 := mul_le_mul_of_nonneg_left (hGramLowerBound j) hs0
      have p2 := mul_le_mul_of_nonneg_right hs1 hRMulEMulTSqNonneg
      linarith
    calc _ = ∑ _j : Fin F.S.r, -(E.g.β * E.Z * ((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun j _ => hEachLowerBound j
  have hRLeZ : (F.S.r : ℝ) ≤ E.Z := by
    rw [hr]; exact le_trans (by exact_mod_cast F.r_le) F.hMPrimeLeZ
  have hETSqLe : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := hc₀ E hEReg
  unfold normalizedDifferencePartitionSum
  rw [AuxiliaryTheory.MetricCone.inner_smul_right2, NNReal.coe_inv]
  have h1 := mul_le_mul_of_nonneg_left hTotalLowerBound (inv_nonneg.mpr hACastPos.le)
  have hBetaMulZNeZero : E.g.β * E.Z ≠ 0 := by positivity
  have e1 : (E.A : ℝ)⁻¹ * -((F.S.r : ℝ) * (E.g.β * E.Z * ((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2)))) =
      -((F.S.r : ℝ) ^ 2 * (E.sc.e * E.sc.T ^ 2)) := by
    rw [hA]; field_simp
  have hRSqLeZSq : (F.S.r : ℝ) ^ 2 ≤ E.Z ^ 2 := pow_le_pow_left₀ (by positivity) hRLeZ 2
  have h2 : (F.S.r : ℝ) ^ 2 * (E.sc.e * E.sc.T ^ 2) ≤ E.Z ^ 2 * (E.Z ^ (k + 2))⁻¹ :=
    mul_le_mul hRSqLeZSq hETSqLe hEMulTSqNonneg (by positivity)
  have e2 : E.Z ^ 2 * (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ := by
    rw [pow_add]; field_simp
  linarith

end ZetaTheory.ZeroDensityData2.DiscretizationSteps.ResidualGramBounds

end
