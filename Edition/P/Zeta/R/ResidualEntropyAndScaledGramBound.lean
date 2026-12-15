/- Reading edition
Establishes joint nondegeneracy of residuals and U coordinates, bounds each residual’s
entropy by T², and derives a lower bound of −β/Zᵏ for the scaled Gram pairing.
-/

module

public import P.Zeta.R.ResidualSumNormalization
public import P.Zeta.F.FinsetBoxSumBasics
public import P.Zeta.G.GatheredProfileGeometry
public import P.Zeta.N.NegativeLiftNondegeneracyAndCarryError
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DiscretizationSteps.ResidualEntropy
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : ZeroDensityData2 L}

theorem nondegenerate_residual_u_family (F : E.DescentStepData) : Uniform2 fun ω (j : Fin F.S.r) => (residualDigit F j ω, F.X.U ω j) := by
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

theorem residual_nondegenerate_entropy_le (F : E.DescentStepData) (j : Fin F.S.r) : Uniform2 (residualDigit F j) ∧ H (residualDigit F j) ≤ E.sc.T ^ 2 := by
  have hNondeg : Uniform2 (residualDigit F j) := by
    let g : ((i : Fin F.S.r) → ResidueVector E.w.D (F.S.N i) × ResidueVector E.w.D F.S.sizeBound3) →+ ResidueVector E.w.D (F.S.N j) :=
      (AddMonoidHom.fst _ _).comp
        (Pi.evalAddMonoidHom (fun i : Fin F.S.r => ResidueVector E.w.D (F.S.N i) × ResidueVector E.w.D F.S.sizeBound3) j)
    have hg : Function.Surjective g := fun y =>
      ⟨Pi.single (M := fun i : Fin F.S.r => ResidueVector E.w.D (F.S.N i) × ResidueVector E.w.D F.S.sizeBound3) j (y, 0), by
        show (Pi.single (M := fun i : Fin F.S.r => ResidueVector E.w.D (F.S.N i) × ResidueVector E.w.D F.S.sizeBound3) j (y, 0) j).1 = y
        rw [Pi.single_eq_same]⟩
    exact Uniform2.comp (nondegenerate_residual_u_family F) (uniform_fibers_surjective_add_hom g hg)
  refine ⟨hNondeg, ?_⟩
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hAdmJ : IsAdmissibleExtension E.w E.sc F.m' (F.S.N j) := F.adm j (by have h1 := j.isLt; have h2 := F.r_eq; omega)
  rw [Uniform2.H hNondeg]
  have hcard : Real.log (Fintype.card (ResidueVector E.w.D (F.S.N j))) =
      (Fintype.card E.w.D : ℝ) * Real.log (F.S.N j) := by
    have : (Fintype.card (ResidueVector E.w.D (F.S.N j)) : ℝ) = ((F.S.N j : ℕ) : ℝ) ^ Fintype.card E.w.D := by
      simp [ResidueVector, Fintype.card_pi, ZMod.card]
    rw [this, Real.log_pow]
  rw [hcard]
  exact hAdmJ.2.trans (le_self_pow₀ hOneLeT (by norm_num))

end ZetaTheory.ZeroDensityData2.DiscretizationSteps.ResidualEntropy

namespace ZetaTheory.ZeroDensityData2.DiscretizationSteps.ResidualGramBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem residueRatio (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.DescentStepData,
    -(E.g.β * (E.Z ^ k)⁻¹) ≤ (E.A : ℝ) * pairing2 F.B (normalizedDifferencePartitionSum F) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := ZetaTheory.ZeroDensityData2.ProfileTranslationEstimates.PerturbationTransfer.error_mul_T_sq_le_inv_pow (L := L) (k + 2)
  refine ⟨max c₀ 3, fun E hE F => ?_⟩
  have hEReg : E.withinBounds c₀ := hE.mono (le_max_left _ _)
  have hcR : 3 ≤ E.depth6 := (le_max_right _ _).trans hE.1
  have hZLower := E.hundred_le
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) hZLower
  have hZPos : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hOneLeZ
  have hBetaPos : 0 < E.g.β := E.g.betaPos
  have hNondegX : Uniform2 (F.X.X 0) := by
    have h := F.X.nondegenerate_prefix_suffix 0 (Nat.zero_le _)
    let g : ((i : Fin 0) → ResidueVector E.w.D (F.S.N i)) ×
        ((i : Fin (F.S.r + 1 - 0)) → ResidueVector E.w.D (F.S.N (0 + (i : ℕ)))) × (Fin F.S.r → ResidueVector E.w.D F.S.sizeBound3) →+
        ResidueVector E.w.D (F.S.N 0) :=
      (Pi.evalAddMonoidHom (fun i : Fin (F.S.r + 1 - 0) => ResidueVector E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩).comp
        ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
    have hg : Function.Surjective g := fun y =>
      ⟨(0, Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => ResidueVector E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y, 0),
        by
          show Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => ResidueVector E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y ⟨0, by omega⟩ = y
          exact Pi.single_eq_same _ _⟩
    exact Uniform2.comp h (uniform_fibers_surjective_add_hom g hg)
  have hc1 : 1 ≤ E.depth6 := le_trans (by omega) hcR
  have hZeroSpec : ZetaTheory.ShiftChainCondition E.w E.sc E.depth6 E.B F.m (E.weight3 F.v) :=
    ⟨F.initialSizeParams.1, F.initialSizeParams.2.1, E.g, E.width_params_exist, E.hAdmit, F.initialSizeParams.2.2.2.1⟩
  have hip : ∀ j : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) ≤ pairing2 F.B (partitionValue E.w.W (DiscretizationSteps.residualDigit F j)) := fun j =>
    ZetaTheory.RealizationSystem.gram_partition_lower_bound E.ℛ hc1 hZeroSpec F.initialSizeParams.2.2.2.2 hNondegX (ResidualEntropy.residual_nondegenerate_entropy_le F j).1.1
      (ResidualEntropy.residual_nondegenerate_entropy_le F j).2
  have hETSqLe : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := hc₀ E hEReg
  have hy0 : (0 : ℝ) ≤ (E.Z ^ (k + 2))⁻¹ := by positivity
  have hLowerAll : ∀ j : Fin F.S.r, -(E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) ≤
      ((F.σ j).toNNReal : ℝ) * pairing2 F.B (partitionValue E.w.W (DiscretizationSteps.residualDigit F j)) := by
    intro j
    have hs0 : (0 : ℝ) ≤ (F.σ j).toNNReal := NNReal.coe_nonneg _
    have hs1 : ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := by
      rw [Real.coe_toNNReal']
      exact max_le (F.sigma_le j) (by positivity)
    have hi := hip j
    have p1 := mul_nonneg hs0
      (by linarith : (0 : ℝ) ≤ pairing2 F.B (partitionValue E.w.W (DiscretizationSteps.residualDigit F j)) + E.sc.e * E.sc.T ^ 2)
    have p2 := mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ (E.Z ^ (k + 2))⁻¹ - E.sc.e * E.sc.T ^ 2)
    have hProdNonneg := mul_nonneg (by linarith : (0 : ℝ) ≤ E.g.β * E.Z - (F.σ j).toNNReal) hy0
    nlinarith
  have hsum : -(E.g.β * (E.Z ^ k)⁻¹) ≤ pairing2 F.B (DiscretizationSteps.differencePartitionSum F) := by
    unfold ZetaTheory.ZeroDensityData2.DiscretizationSteps.differencePartitionSum
    refine le_trans ?_ (ZetaTheory.ZeroDensityData2.HasVanishingBaseTail.sum_gram_le_gram_total Finset.univ _ F.B)
    simp only [AuxiliaryTheory.MetricCone.inner_smul_right2]
    have hr : (F.S.r : ℝ) ≤ E.Z := by
      rw [F.r_eq]
      exact le_trans (by exact_mod_cast F.r_le) F.hMPrimeLeZ
    have hq : 0 ≤ E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ := by positivity
    have e1 : E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ * E.Z = E.g.β * (E.Z ^ k)⁻¹ := by
      rw [pow_add]
      field_simp
      try ring
    have hqr := mul_le_mul_of_nonneg_left hr hq
    calc -(E.g.β * (E.Z ^ k)⁻¹) ≤ ∑ _j : Fin F.S.r, -(E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg, neg_le_neg_iff]
          calc (F.S.r : ℝ) * (E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹)
              = E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ * F.S.r := mul_comm _ _
            _ ≤ E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ * E.Z := hqr
            _ = E.g.β * (E.Z ^ k)⁻¹ := e1
      _ ≤ _ := Finset.sum_le_sum fun j _ => hLowerAll j
  have hANeZero : (E.A : ℝ) ≠ 0 := by exact_mod_cast scale_ne_zero4 E
  rw [normalizedDifferencePartitionSum]
  simp only [AuxiliaryTheory.MetricCone.inner_smul_right2, NNReal.coe_inv]
  rw [← mul_assoc, mul_inv_cancel₀ hANeZero, one_mul]
  exact hsum

end ZetaTheory.ZeroDensityData2.DiscretizationSteps.ResidualGramBounds

end
