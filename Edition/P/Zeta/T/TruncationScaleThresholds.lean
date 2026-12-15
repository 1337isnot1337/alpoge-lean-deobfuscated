/- Reading edition
Establishes a common exponent threshold ensuring the required truncation radius, inverse
power tolerances and numerical bounds under harmonic balance.
-/

module

public import P.Zeta.S.ScaledTruncationErrorBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.ScaledTruncationBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

theorem exists_truncation_scale_bounds (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, c₁ + 200 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g →
    (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R →
    ∀ (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N), Uniform2 (pair2 B' Z) →
      (∀ u : ℤ, (|u| : ℝ) ≤ H →
        dist ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y (fun o => liftAdd (B' o) (Z o)) ⊞₂
            partitionValue w.A.toEquivariantModel B')
          ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z ⊞₂ partitionValue w.A.toEquivariantModel B') ≤
            (sc.T ^ (c₁ + 3))⁻¹ ∧
        norm2 ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z) ≤ sc.T ∧
        norm2 ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z) ≤ 2 * (√(Fintype.card σ : ℝ) * Θ) ∧
        dist (LocalModels.normalizeTrunc R (σ' • (GradedFamilies2.reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y (pair2 B' Z)))
          (σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z ⊞₂ σ' • partitionValue w.A.toEquivariantModel B') ≤
            1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) ∧
      √(Fintype.card σ : ℝ) * Θ ≤ Fintype.card σ * Θ ^ 2 ∧
      √(Fintype.card σ : ℝ) * Θ ≤ √(Fintype.card σ : ℝ) * Θ ^ 2 ∧
      0 ≤ (Fintype.card σ : ℝ) * Θ ^ 2 ∧ 0 ≤ √(Fintype.card σ : ℝ) * Θ ^ 2 ∧
      norm2 (partitionValue w.A.toEquivariantModel B') ≤ sc.T ∧
      (∀ {Γ : Type} (f : Box N → Γ), norm2 (partitionValue w.A.toEquivariantModel fun o => f (Z o)) ≤ sc.T) ∧
      (∀ {Γ : Type} (f : Box Q → Γ), norm2 (partitionValue w.A.toEquivariantModel fun o => f (B' o)) ≤ sc.T) ∧
      3 * sc.T ^ 2 * (sc.T ^ (c₁ + 3))⁻¹ ≤ (sc.T ^ c₁)⁻¹ ∧
      2 * (20 * sc.T * (1 + Real.log (sc.T / (sc.T ^ (c₁ + 3))⁻¹))) ≤ sc.G ∧
      (200 : ℝ) ≤ c ∧ (100 : ℝ) ≤ sc.T ∧ 0 < (sc.T ^ (c₁ + 3))⁻¹ ∧ (sc.T ^ (c₁ + 3))⁻¹ ≤ 1 := by
  obtain ⟨ca, hca⟩ := oppositeCell_stable_under_modulus_change hS (c₁ + 3)
  obtain ⟨cb, hcb⟩ := ReweightedFamilyShift.reweighted_family_shifted_of_large_rad hS (c₁ + 3)
  refine ⟨ca + cb + c₁ + 200, by omega, ?_⟩
  intro c hc w sc g hGCond hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi Θ hMLeTheta hThetaCond J σ' hσ1 hSigmaLeLo
    R hR B' Z hNondegPair11
  have hCaLeC : ca ≤ c := by omega
  have hCbLeC : cb ≤ c := by omega
  have hc1 : 1 ≤ c := by omega
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hOneLeSigma : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hOneLeLo : (1 : ℝ) ≤ lo := hOneLeSigma.trans hSigmaLeLo
  set ε : ℝ := (sc.T ^ (c₁ + 3))⁻¹ with hDeltaDef4
  have hε0 : 0 < ε := by positivity
  have hEpsLeOne : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hB : Uniform2 B' := Uniform2.comp hNondegPair11 (TransferCertificate.fst_isBalanced (Γ := Box Q) (Φ := Box N))
  have hZNondeg : Uniform2 Z := Uniform2.comp hNondegPair11 (TransferCertificate.snd_isBalanced (Φ := Box Q) (Γ := Box N))
  obtain ⟨hsq, -, -, hLast⟩ := EnergyBounds.level_data_energy_bounds hc1 hC hst hOneLeLo hhi
  have hCardLeT : (Fintype.card σ : ℝ) ≤ sc.T := by
    have h1 := hC.card_le
    have h2 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_one] at h2
    linarith
  have hLogNBound : ∀ α, Real.log (N α) ≤ sc.T / 100 := fun α => by
    have hNPos : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
    have hOneLeTPowC : 1 ≤ sc.T ^ c := one_le_pow₀ (by linarith)
    have h1 := hC.alphaProductBound α
    exact (Real.log_le_log hNPos ((le_mul_of_one_le_right hNPos.le hOneLeTPowC).trans h1)).trans (hC.hLogQLe6 α)
  have hNormZLeT : ∀ {Γ : Type} (f : Box N → Γ), norm2 (partitionValue w.A.toEquivariantModel fun o => f (Z o)) ≤ sc.T := fun f =>
    OppositeCellBounds.partition_norm_le_of_log_card_box w hZNondeg f hTPos.le (log_card_box_le hTPos.le hCardLeT hLogNBound)
  have hNormBLeT : ∀ {Γ : Type} (f : Box Q → Γ), norm2 (partitionValue w.A.toEquivariantModel fun o => f (B' o)) ≤ sc.T := fun f =>
    OppositeCellBounds.partition_norm_le_of_log_card_box w hB f hTPos.le (log_card_box_le hTPos.le hCardLeT hC.hLogQLe6)
  have hF : norm2 (partitionValue w.A.toEquivariantModel B') ≤ sc.T := hNormBLeT (fun x => x)
  have hCardSigmaNonneg : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hSqrtCardNonneg : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  have hSqrtCardSq : √(Fintype.card σ : ℝ) ^ 2 = Fintype.card σ := Real.sq_sqrt hCardSigmaNonneg
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hThetaNonneg : 0 ≤ Θ := hm0.trans hMLeTheta
  have hCardZeroOrBounds : Fintype.card σ = 0 ∨ (1 ≤ Θ ∧ (m : ℝ) ≤ sc.T / 2 ∧ (1 : ℝ) ≤ Fintype.card σ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | hpos
    · exact Or.inl h0
    · right
      obtain ⟨α⟩ : Nonempty σ := Fintype.card_pos_iff.1 hpos
      have h1 := hLast α
      have h2 := hThetaCond α
      have h3 := hC.hLogQLe6 α
      have hLogTwoGt := Real.log_two_gt_d9
      have h4 : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg hm0 (Real.log_nonneg one_le_two)
      have h5 : (m : ℝ) * 0.6931471803 ≤ m * Real.log 2 := mul_le_mul_of_nonneg_left hLogTwoGt.le hm0
      refine ⟨by linarith, by linarith, by exact_mod_cast hpos⟩
  have hA : √(Fintype.card σ : ℝ) * Θ ≤ Fintype.card σ * Θ ^ 2 ∧
      √(Fintype.card σ : ℝ) * Θ ≤ √(Fintype.card σ : ℝ) * Θ ^ 2 := by
    rcases hCardZeroOrBounds with h0 | ⟨hOneLeTheta5, -, hM1⟩
    · simp [h0]
    · have hOneLeSqrtCard : 1 ≤ √(Fintype.card σ : ℝ) := Real.one_le_sqrt.2 hM1
      have hs1 : √(Fintype.card σ : ℝ) ≤ Fintype.card σ :=
        (le_mul_of_one_le_right hSqrtCardNonneg hOneLeSqrtCard).trans (Real.mul_self_sqrt hCardSigmaNonneg).le
      have hThetaLeSq2 : Θ ≤ Θ ^ 2 := (le_mul_of_one_le_right hThetaNonneg hOneLeTheta5).trans (pow_two Θ).symm.le
      exact ⟨mul_le_mul hs1 hThetaLeSq2 hThetaNonneg hCardSigmaNonneg, mul_le_mul_of_nonneg_left hThetaLeSq2 hSqrtCardNonneg⟩
  have hcell : ∀ u : ℤ, (|u| : ℝ) ≤ H →
      norm2 ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z) ≤ sc.T ∧
      norm2 ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z) ≤ 2 * (√(Fintype.card σ : ℝ) * Θ) := by
    intro u hu
    rcases hCardZeroOrBounds with h0 | ⟨hOneLeTheta5, hMLeHalf, hM1⟩
    · haveI : IsEmpty σ := Fintype.card_eq_zero_iff.1 h0
      rw [OppositeCellBounds.opposite_cell_zero_of_is_empty e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u Z]
      simp [norm2, h0]
      linarith
    · have h2 := (hca c hCaLeC w sc g hGCond hG e st m l L q₀ N Q H hC J u hu).2.1 Z hZNondeg
      have h3 := (abs_le.mp h2).2
      have hCardMLeCardTheta : (Fintype.card σ : ℝ) * m ≤ Fintype.card σ * Θ := mul_le_mul_of_nonneg_left hMLeTheta hCardSigmaNonneg
      have hn2 : norm2 ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z) ^ 2 ≤
          (Fintype.card σ : ℝ) * m + 1 := by linarith
      refine ⟨(pow_le_pow_iff_left₀ (normOf_nonneg _) hTPos.le two_ne_zero).1 ?_,
        (pow_le_pow_iff_left₀ (normOf_nonneg _) (by positivity) two_ne_zero).1 ?_⟩
      · have hCardMLeHalfTSq : (Fintype.card σ : ℝ) * m ≤ sc.T * (sc.T / 2) := mul_le_mul hCardLeT hMLeHalf hm0 hTPos.le
        have hTs : 100 * sc.T ≤ sc.T ^ 2 := (mul_le_mul_of_nonneg_right hT hTPos.le).trans (pow_two sc.T).symm.le
        linarith
      · have e1 : (2 * (√(Fintype.card σ : ℝ) * Θ)) ^ 2 = 4 * ((Fintype.card σ : ℝ) * Θ ^ 2) := by
          rw [mul_pow, mul_pow, hSqrtCardSq]; ring
        rw [e1]
        have hThetaLeSq2 : Θ ≤ Θ ^ 2 := (le_mul_of_one_le_right hThetaNonneg hOneLeTheta5).trans (pow_two Θ).symm.le
        have e2 : (Fintype.card σ : ℝ) * Θ ≤ Fintype.card σ * Θ ^ 2 := mul_le_mul_of_nonneg_left hThetaLeSq2 hCardSigmaNonneg
        have hExpEqPow2 : (1 : ℝ) ≤ Fintype.card σ * Θ ^ 2 := one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ hOneLeTheta5)
        linarith
  have hThreeTSqEpsLe : 3 * sc.T ^ 2 * ε ≤ (sc.T ^ c₁)⁻¹ := by
    have hTPowCOnePos : 0 < sc.T ^ c₁ := by positivity
    calc 3 * sc.T ^ 2 * ε = (3 / sc.T) * (sc.T ^ c₁)⁻¹ := by
          rw [hDeltaDef4]; field_simp; ring
      _ ≤ 1 * (sc.T ^ c₁)⁻¹ := by
          gcongr
          rw [div_le_one hTPos]; linarith
      _ = (sc.T ^ c₁)⁻¹ := one_mul _
  have hTLogBoundLeG : 2 * (20 * sc.T * (1 + Real.log (sc.T / ε))) ≤ sc.G := by
    have e1 : sc.T / ε = sc.T ^ (c₁ + 4) := by rw [hDeltaDef4, div_inv_eq_mul]; ring
    have e2 : Real.log (sc.T / ε) ≤ (c₁ + 4) * sc.T := by
      rw [e1, Real.log_pow]
      push_cast
      have := Real.log_le_sub_one_of_pos hTPos
      have h0 : (0 : ℝ) ≤ c₁ + 4 := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith) h0
    have hExpEqPow2 : ((c₁ : ℝ) + 5) ≤ sc.T ^ (c₁ + 5) := by
      have h1 : ((c₁ + 5 : ℕ) : ℝ) < 2 ^ (c₁ + 5) := by exact_mod_cast Nat.lt_two_pow_self
      have h2 : (2 : ℝ) ^ (c₁ + 5) ≤ sc.T ^ (c₁ + 5) := pow_le_pow_left₀ (by norm_num) (by linarith) _
      push_cast at h1
      linarith
    have hTPowSplit : sc.T ^ (c₁ + 9) = sc.T ^ 2 * sc.T ^ 2 * sc.T ^ (c₁ + 5) := by ring
    have hTPowLeTPowC : sc.T ^ (c₁ + 9) ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) (by omega)
    have hβ : sc.T ^ c ≤ g.β := hGCond.2.2.2.1
    have hOneLeBeta : 1 ≤ g.β := (one_le_pow₀ (by linarith)).trans hβ
    have hTPowCLeBetaTPowC : sc.T ^ c ≤ (g.β * sc.T) ^ c := pow_le_pow_left₀ hTPos.le (le_mul_of_one_le_left hTPos.le hOneLeBeta) _
    have hTs : 100 * sc.T ≤ sc.T ^ 2 := (mul_le_mul_of_nonneg_right hT hTPos.le).trans (pow_two sc.T).symm.le
    have hFortyLeTSq : (40 : ℝ) ≤ sc.T ^ 2 := by linarith
    have hTSqNonneg : 0 ≤ sc.T ^ 2 := by positivity
    have hFortyTSqLeTPow : 40 * ((c₁ : ℝ) + 5) * sc.T ^ 2 ≤ sc.T ^ (c₁ + 9) := by
      have h1 : 40 * ((c₁ : ℝ) + 5) ≤ sc.T ^ 2 * sc.T ^ (c₁ + 5) := mul_le_mul hFortyLeTSq hExpEqPow2 (by positivity) hTSqNonneg
      rw [hTPowSplit]
      calc 40 * ((c₁ : ℝ) + 5) * sc.T ^ 2 ≤ sc.T ^ 2 * sc.T ^ (c₁ + 5) * sc.T ^ 2 :=
            mul_le_mul_of_nonneg_right h1 hTSqNonneg
        _ = sc.T ^ 2 * sc.T ^ 2 * sc.T ^ (c₁ + 5) := by ring
    have hFortyTLogLe : 40 * sc.T * (1 + Real.log (sc.T / ε)) ≤ 40 * sc.T * (1 + (c₁ + 4) * sc.T) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hTLeTSq : sc.T ≤ sc.T ^ 2 := by linarith
    have hFortyTLinLeQuad : 40 * sc.T * (1 + (c₁ + 4) * sc.T) ≤ 40 * ((c₁ : ℝ) + 5) * sc.T ^ 2 := by linarith
    linarith
  refine ⟨fun u hu => ?_, hA.1, hA.2, mul_nonneg hCardSigmaNonneg (sq_nonneg Θ), mul_nonneg hSqrtCardNonneg (sq_nonneg Θ), hF, hNormZLeT, hNormBLeT,
    hThreeTSqEpsLe, hTLogBoundLeG, by exact_mod_cast (show 200 ≤ c by omega), hT, hε0, hEpsLeOne⟩
  have hd := (hca c hCaLeC w sc g hGCond hG e st m l L q₀ N Q H hC J u hu).1 B' Z hNondegPair11
  refine ⟨hd, (hcell u hu).1, (hcell u hu).2, ?_⟩
  have hSigmaPos : (0 : ℝ) < σ' := by linarith
  have hρ : sc.G ^ 5 ≤ (R : ℝ) / σ' := by
    rw [le_div_iff₀ hSigmaPos]; linarith
  have hIn := hcb c hCbLeC w sc g hGCond hG e st m l L q₀ N Q H hC J u hu _ hρ
  have h1 := dist_smul_family_normalize_trunc_le _ hσ1 hIn (pair2 B' Z) hNondegPair11
  have h2 : dist (σ' • (GradedFamilies2.reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y (pair2 B' Z))
      (σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z ⊞₂ σ' • partitionValue w.A.toEquivariantModel B') ≤ σ' * ε := by
    rw [NormEstimates.paired_family_eq_shift_add_partition, ← MetricCone.smul_box, MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left hd σ'.2
  rw [dist_comm] at h1
  linarith [dist_triangle (LocalModels.normalizeTrunc R (σ' • (GradedFamilies2.reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y (pair2 B' Z)))
    (σ' • (GradedFamilies2.reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y (pair2 B' Z))
    (σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z ⊞₂ σ' • partitionValue w.A.toEquivariantModel B')]

end ZetaTheory.IsAdmissibleZeta.ScaledTruncationBounds
