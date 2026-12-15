/- Reading edition
Shows that the defect of the object attached to any stage structure is at most three times
the square root of (m+1) times the index cardinality.
-/

module

public import P.Zeta.P.ParameterRegimeForProfileStage
public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.P.PositiveScaleStackEnergyBounds
public import P.Zeta.G.GridProfileCapAndExcess

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.StageAssembly

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.DefectVanishesOn

open Classical

theorem defect_le_three_sqrt_card : ∀ (ce c : ℕ)  (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (n m r : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (N' eq eq₂ q₃ : ℕ) [NeZero q₃] (k₀ : ℤ) (a b : σ → WeightSystem) (D R o e U δ δ₁ Condition const2 em : ℝ) (ν : ℝ),
    satisfiesStageHypotheses ce c Θ B x sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ Condition const2 em →
    ∀ s : SplitProfileComparisonData w sc h η σ (2 ^ eq) (2 ^ eq₂) q₃ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ Condition
      const2 em, familyNorm s.y ≤ 3 * Real.sqrt ((m + 1) * Fintype.card σ) := by
  intro ce c Θ B x w sc h η n m r σ _ _ N' eq eq₂ q₃ _ k₀ a b D R o e U δ δ₁ Condition const2 em ν H s
  have hOneLeT : 1 ≤ sc.T := (one_le_pow₀ (by linarith [H.step.ge] : (1 : ℝ) ≤ Θ)).trans H.step.pow_le
  have hh : 0 < h := lt_of_lt_of_le (pow_pos (by linarith) c) H.scale9.hPowLeH
  have hmn : m ≤ sc.n := by
    have hm := H.mLeN
    rw [← H.n_eq] at hm
    exact_mod_cast hm
  have hEtaLe : η ≤ 1 / 50 := H.etaLe.trans (by norm_num)
  have hpos : (0 : ℝ) ≤ 3 * Real.sqrt ((m + 1) * Fintype.card σ) := by positivity
  unfold familyNorm
  split_ifs with hX
  · set X := hX.choose with hXDef5
    have hXNondeg : Uniform2 X := hX.choose_spec
    obtain ⟨lowerFamily, upperFamily, hgm, hgr, hApproxDist⟩ := s.controlled_approx_of_same_point
    have hd := hApproxDist X hXNondeg
    have h1 : Uniform2 fun o => (X o).1 :=
      Locality.nondegenerate_fst_of_pair (E := fun o => (X o).1) (E' := fun o => (X o).2) hXNondeg
    have h2 : Uniform2 fun o => (X o).2 :=
      Locality.nondegenerate_snd_of_pair (E := fun o => (X o).1) (E' := fun o => (X o).2) hXNondeg
    have nm := PositiveScaleEnergy.positive_scale_stack_norm_sq_le hOneLeT hh H.etaPos hEtaLe hmn
      (fun α => ZetaTheory.DefectVanishesOn.HalfThresholdStage.FifthWeights.cap_withinBounds (H.hAWithin α) _) lowerFamily hgm _ h1
    have hBound := PositiveScaleEnergy.positive_scale_stack_norm_sq_le hOneLeT hh H.etaPos hEtaLe hmn
      (fun α => ZetaTheory.DefectVanishesOn.HalfThresholdStage.FifthWeights.excess_withinBounds (H.hAWithin α) _) upperFamily hgr _ h2
    have hBoxNormLe : norm2 ((StructuralData.box (StructuralData.stack fun α => (lowerFamily α).toStructuralData) (StructuralData.stack fun α => (upperFamily α).toStructuralData)).Y X) ≤
        Real.sqrt ((m + 1) * Fintype.card σ) + Real.sqrt ((m + 1) * Fintype.card σ) := by
      have hb := MetricCone.dist_box_eq_of_compatible ((StructuralData.stack fun α => (lowerFamily α).toStructuralData).Y fun o => (X o).1)
        ((StructuralData.stack fun α => (upperFamily α).toStructuralData).Y fun o => (X o).2) 0 0
      rw [MetricCone.box_zero] at hb
      exact hb.trans (add_le_add ((le_abs_self _).trans (Real.abs_le_sqrt nm))
        ((le_abs_self _).trans (Real.abs_le_sqrt hBound)))
    have hsq : Real.sqrt (Fintype.card σ) ≤ Real.sqrt ((m + 1) * Fintype.card σ) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]))
    have he : e * Real.sqrt (Fintype.card σ) ≤ Real.sqrt ((m + 1) * Fintype.card σ) := by
      have h0 := H.power_bound
      have hErr := H.eNonneg2
      calc e * Real.sqrt (Fintype.card σ) ≤ 1 * Real.sqrt (Fintype.card σ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hsq
    have hTriangle := dist_triangle (s.y.Y X)
      ((StructuralData.box (StructuralData.stack fun α => (lowerFamily α).toStructuralData) (StructuralData.stack fun α => (upperFamily α).toStructuralData)).Y X) 0
    change norm2 (s.y.Y X) ≤ _
    have hn : norm2 (s.y.Y X) = dist (s.y.Y X) 0 := rfl
    have hn' : norm2 ((StructuralData.box (StructuralData.stack fun α => (lowerFamily α).toStructuralData) (StructuralData.stack fun α => (upperFamily α).toStructuralData)).Y X) =
        dist ((StructuralData.box (StructuralData.stack fun α => (lowerFamily α).toStructuralData) (StructuralData.stack fun α => (upperFamily α).toStructuralData)).Y X) 0 := rfl
    linarith
  · exact hpos

end ZetaTheory.DefectVanishesOn.StageAssembly
