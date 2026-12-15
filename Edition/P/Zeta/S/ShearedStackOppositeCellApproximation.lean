/- Reading edition
Uses band approximants to control the approximation error between a sheared stack and its
opposite cell by a multiple of the square root of the coordinate count.
-/

module

public import P.Zeta.P.PairedResidueBoxTransformations
public import P.Zeta.S.ShearedBoxFamilies
public import P.Zeta.L.LevelInductionHypotheses
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.O.OppositeCellStability
public import P.Zeta.C.CarryBitsAndShearAdditivity

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ShearedStackApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

theorem sheared_stack_approx_opposite_cell (hS : BandApproximantExists) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype Rest] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      IsAdmissibleZeta.LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) (ζ : ∀ α, CellStableFamily w sc (N α) (st α)), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
    ∀ {v : ℤ} {Hn J₀ ϖ : ℝ}, 0 ≤ v → (v : ℝ) ≤ Hn → Hn ≤ H → 4 ≤ J₀ →
      (∀ π, Hn * J₀ * N (e.lo π) ≤ N (e.up π)) → ϖ ^ 2 = 10 * Real.log J₀ / J₀ → 0 ≤ ϖ →
      ControlledApprox (e.transformedFamily2 v (StructuralData.stack fun α => (ζ α).toStructuralData)) (IsAdmissibleZeta.gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) v N)
        (9 * ϖ * Real.sqrt (Fintype.card σ) + 20 * Real.sqrt (Fintype.card σ) / sc.T) := by
  obtain ⟨c₀, hc₀⟩ := IsAdmissibleZeta.oppositeCell_controlled_by_shear hS
  refine ⟨c₀, ?_⟩
  intro c hc w sc g hR hG σ Pl Rest _ _ _ _ _ e st m l L q₀ N Q _ _ H hLevelSet J ζ _ v Hn J₀ ϖ hv hInitial hH hJ₀ hGapLe hϖ hVarpiPos
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have habs : ((|v| : ℤ) : ℝ) = (v : ℝ) := by rw [abs_of_nonneg hv]
  have hLevelEstimate := hc₀ c hc w sc g hR hG e st m l L q₀ N Q H hLevelSet J v
    (by simp only [Int.cast_abs] at habs ⊢; rw [habs]; linarith) ζ J₀ (by linarith) (by
      intro π
      have h1 := hGapLe π
      have hN : (0 : ℝ) ≤ (N (e.lo π) : ℝ) := Nat.cast_nonneg _
      simp only [Int.cast_abs] at habs ⊢
      rw [habs, mul_one]
      have : (v : ℝ) * J₀ * N (e.lo π) ≤ Hn * J₀ * N (e.lo π) := by
        apply mul_le_mul_of_nonneg_right _ hN
        exact mul_le_mul_of_nonneg_right hInitial (by linarith)
      linarith)
  have hSqrtEqVarpi : √(10 * Real.log J₀ / J₀) = ϖ := by
    rw [← hϖ, Real.sqrt_sq hVarpiPos]
  rw [hSqrtEqVarpi] at hLevelEstimate
  have hcard : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    rw [← h]
    push_cast
    linarith [(Nat.cast_nonneg (Fintype.card Rest) : (0 : ℝ) ≤ _),
      (Nat.cast_nonneg (Fintype.card Pl) : (0 : ℝ) ≤ _)]
  intro X hX
  have hw := hLevelEstimate X hX
  have hEntropyBound : AuxiliaryTheory.PrimeCoordinates.H (fun o => e.shearCarryIndicator v (X o)) ≤ Fintype.card Pl * (10 * Real.log J₀ / J₀) :=
    PairDecomposition.entropy_carryBits_le e hv hInitial (by linarith) X hX hGapLe
  have hloc : Loc (fun o => e.shearCarryIndicator v (X o)) := hX.1.comp fun x => e.shearCarryIndicator v x
  have hNormSqBound : norm2 (partitionValue w.A.toEquivariantModel fun o => e.shearCarryIndicator v (X o)) ^ 2 ≤ (ϖ * √(Fintype.card σ)) ^ 2 := by
    rw [normFromZero_partitionElement_sq hloc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hϖ, mul_comm]
    exact hEntropyBound.trans (mul_le_mul_of_nonneg_right hcard (by rw [← hϖ]; positivity))
  have hNormBound2 : norm2 (partitionValue w.A.toEquivariantModel fun o => e.shearCarryIndicator v (X o)) ≤ ϖ * √(Fintype.card σ) :=
    (pow_le_pow_iff_left₀ (normOf_nonneg _) (by positivity) two_ne_zero).1 hNormSqBound
  have hDistBound : dist ((e.transformedFamily2 v (StructuralData.stack fun α => (ζ α).toStructuralData)).Y X)
      ((IsAdmissibleZeta.shearedFamily e (fun α => (ζ α).toStructuralData) v).Y X) ≤ ϖ * √(Fintype.card σ) := by
    change dist ((IsAdmissibleZeta.shearedFamily e (fun α => (ζ α).toStructuralData) v).Y X ⊞₂
      (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel fun o => e.shearCarryIndicator v (X o)) _ ≤ _
    rw [dist_comm, AuxiliaryTheory.MetricCone.dist_self_box, AuxiliaryTheory.MetricCone.normOf_smul, NNReal.coe_one, one_mul]
    exact hNormBound2
  have hs : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  have hTenDivLeTwentyDiv : 10 / sc.T ≤ 20 / sc.T := by
    apply div_le_div_of_nonneg_right (by norm_num) (by linarith)
  calc dist ((e.transformedFamily2 v (StructuralData.stack fun α => (ζ α).toStructuralData)).Y X)
        ((IsAdmissibleZeta.gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) v N).Y X)
      ≤ dist ((e.transformedFamily2 v (StructuralData.stack fun α => (ζ α).toStructuralData)).Y X)
          ((IsAdmissibleZeta.shearedFamily e (fun α => (ζ α).toStructuralData) v).Y X) +
        dist ((IsAdmissibleZeta.shearedFamily e (fun α => (ζ α).toStructuralData) v).Y X)
          ((IsAdmissibleZeta.gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) v N).Y X) := dist_triangle _ _ _
    _ ≤ ϖ * √(Fintype.card σ) + √(Fintype.card σ) * (5 * ϖ + 10 / sc.T) := by
        rw [dist_comm ((IsAdmissibleZeta.shearedFamily e _ v).Y X)]
        exact add_le_add hDistBound hw
    _ ≤ 9 * ϖ * Real.sqrt (Fintype.card σ) + 20 * Real.sqrt (Fintype.card σ) / sc.T := by
        have h1 : √(Fintype.card σ : ℝ) * (10 / sc.T) ≤ √(Fintype.card σ : ℝ) * (20 / sc.T) :=
          mul_le_mul_of_nonneg_left hTenDivLeTwentyDiv hs
        have h2 : 0 ≤ ϖ * √(Fintype.card σ : ℝ) := mul_nonneg hVarpiPos hs
        have e1 : 20 * Real.sqrt (Fintype.card σ) / sc.T = √(Fintype.card σ : ℝ) * (20 / sc.T) := by ring
        rw [e1]
        nlinarith

end ZetaTheory.WeightedStepFiberCompatibility.ShearedStackApproximation
