/- Reading edition
Proves that the squared norm of the opposite cell output on any nondegenerate input lies
within T^(−c1) of the total self energy of the weight profiles.
-/

module

public import P.Zeta.S.ShearedBoxFamilies
public import P.Zeta.C.CellStableGradedFamily
public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.L.LevelInductionHypotheses
public import P.Zeta.S.ShearedFamilyNumericBound
public import P.Zeta.T.TwistedStackNormApprox
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.ShearedCellApprox

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

theorem opposite_cell_norm_sq_near_energy (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ Z : SampleDomain → Box N, Uniform2 Z →
        |norm2 ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z) ^ 2 - totalSelfEnergy sc.n st| ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨cBase, hb⟩ := opposite_cell_gram_lower hS (c₁ + 2)
  refine ⟨max cBase (c₁ + 4), ?_⟩
  intro c hc w sc g hR hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu Z hZ
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have he0 : 0 < sc.e := sc.tPowInvPos
  set t : ℝ := (sc.T ^ c₁)⁻¹ with ht
  have htPos : 0 < t := by positivity
  have hee : sc.e * sc.T ^ 4 ≤ t := by
    have h1 : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
    have h2 : sc.T ^ (c₁ + 4) ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) (by omega)
    have h3 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ (c₁ + 4))⁻¹ := inv_anti₀ (by positivity) h2
    have h5 : (sc.T ^ (c₁ + 4))⁻¹ * sc.T ^ 4 = t := by rw [ht, pow_add]; field_simp
    calc sc.e * sc.T ^ 4 ≤ (sc.T ^ (c₁ + 4))⁻¹ * sc.T ^ 4 :=
          mul_le_mul_of_nonneg_right (h1.trans h3) (by positivity)
      _ = t := h5
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hCardSigmaLeT : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hC.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  obtain ⟨B', hB', hBoxSpec⟩ := exists_nondegenerate_indep (Box Q) hZ.1
  have hP : Uniform2 (pair2 B' Z) := nondegenerate_pair_iff.2 ⟨hB', hZ, hBoxSpec⟩
  have hd := hb c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hC J u hu B' Z hP
  set h := (shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y (fun o => liftAdd (B' o) (Z o)) with hh
  set cc := (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z with hcc
  set F := partitionValue w.A.toEquivariantModel B' with hF
  have hV : Uniform2 (fun o => liftAdd (B' o) (Z o)) :=
    TransferCertificate.nondegenerate_comp_balanced shiftAdd_isBalanced (pair2 B' Z) hP
  have hFix := TwistedStackNormApprox.twistedStack_norm_sq_approx_energy e J u _ hV
  have hcF : pairing2 cc F = 0 := (gram_pair_of_indep_fixed hBoxSpec.symm ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).fix Z hZ)).2
  have hNormSqAdd : norm2 (cc ⊞₂ F) ^ 2 = norm2 cc ^ 2 + norm2 F ^ 2 := by rw [normOf_box_sq, hcF]; ring
  have hNormSqExpand : norm2 (h ⊞₂ F) ^ 2 = norm2 h ^ 2 + norm2 F ^ 2 + 2 * pairing2 h F := normOf_box_sq h F
  have hPairEq : pairing2 F (cc ⊞₂ F) = norm2 F ^ 2 := by
    have h1 := dist_sq_eq_norm_sq_sub_inner F (cc ⊞₂ F)
    have h2 : dist F (cc ⊞₂ F) = norm2 cc := by rw [box_comm]; exact dist_self_box F cc
    rw [h2, hNormSqAdd] at h1; linarith
  have hGramBoxEq2 : pairing2 F (h ⊞₂ F) = norm2 F ^ 2 + pairing2 h F := by
    have h1 := dist_sq_eq_norm_sq_sub_inner F (h ⊞₂ F)
    have h2 : dist F (h ⊞₂ F) = norm2 h := by rw [box_comm]; exact dist_self_box F h
    rw [h2, hNormSqExpand] at h1; linarith
  have hNormFSqLe : norm2 F ^ 2 ≤ sc.T ^ 2 := by
    rw [hF, normFromZero_partitionElement_sq hB'.1, Uniform2.H hB', Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.hLogQLe6 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ sc.T * (sc.T / 100) := by gcongr
      _ ≤ sc.T ^ 2 := by nlinarith
  have hNormFNonneg : 0 ≤ norm2 F := normOf_nonneg F
  have hNormFLeT : norm2 F ≤ sc.T := by nlinarith
  have hDiagLe : ∀ α, crossEnergy sc.n (st α) (st α) ≤ 5 * sc.T := by
    intro α
    obtain ⟨E, hE, -⟩ := exists_nondegenerate_indep (ZMod (Q α)) hZ.1
    have h1 := (J α).normSq_sub_crossEnergy_le w hE
    have h2 := (J α).norm_le_of_boundedBy w hE
    have h3 : norm2 ((J α).Y E) ^ 2 ≤ 4 * sc.T := by
      have h5 := pow_le_pow_left₀ (normOf_nonneg _) h2 2
      rw [mul_pow, Real.sq_sqrt hTPos.le] at h5
      linarith
    have h4 : 100 * sc.e * sc.T ≤ sc.T := by
      have : sc.e * sc.T ^ 4 ≤ 1 := hee.trans (by rw [ht]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT))
      have hHundredLeT4 : 100 ≤ sc.T ^ 4 := le_trans hT (le_self_pow₀ hOneLeT (by norm_num))
      have hHundredELeOne : 100 * sc.e ≤ 1 := by nlinarith
      nlinarith
    have := (abs_le.1 h1).1
    linarith
  have hS : totalSelfEnergy sc.n st ≤ 5 * sc.T ^ 2 := by
    unfold totalSelfEnergy
    calc ∑ α, crossEnergy sc.n (st α) (st α) ≤ ∑ _α : σ, 5 * sc.T := Finset.sum_le_sum fun α _ => hDiagLe α
      _ = Fintype.card σ * (5 * sc.T) := by simp
      _ ≤ sc.T * (5 * sc.T) := by gcongr
      _ = 5 * sc.T ^ 2 := by ring
  have hCardELe : (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) ≤ t / 100 := by
    have h1 : (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) ≤ sc.T * (100 * sc.e * sc.T) := by gcongr
    have h2 : sc.T * (100 * sc.e * sc.T) * sc.T ^ 2 ≤ 100 * t := by
      have : sc.T * (100 * sc.e * sc.T) * sc.T ^ 2 = 100 * (sc.e * sc.T ^ 4) := by ring
      rw [this]; linarith
    have h3 : 100 * 100 ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul hT hT (by norm_num) (by linarith)
    have h0 : 0 ≤ sc.T * (100 * sc.e * sc.T) := by positivity
    have h4 := mul_le_mul_of_nonneg_left h3 h0
    linarith
  set o : ℝ := (sc.T ^ (c₁ + 2))⁻¹ with ho
  have hOTSqEq : o * sc.T ^ 2 = t := by
    rw [ho, ht, pow_add]; field_simp
  have hoNonneg : 0 ≤ o := by positivity
  have hip : |pairing2 h F| ≤ norm2 F * o := by
    have h1 := abs_inner_sub_le_norm_mul_dist F (h ⊞₂ F) (cc ⊞₂ F)
    rw [hGramBoxEq2, hPairEq] at h1
    have h2 : norm2 F * dist (h ⊞₂ F) (cc ⊞₂ F) ≤ norm2 F * o := mul_le_mul_of_nonneg_left hd hNormFNonneg
    simp only [add_sub_cancel_left] at h1
    exact h1.trans h2
  have hab : |norm2 (h ⊞₂ F) - norm2 (cc ⊞₂ F)| ≤ o :=
    (abs_dist_sub_le (h ⊞₂ F) (cc ⊞₂ F) 0).trans hd
  have hy := abs_le.1 hFix
  have hIpBounds := abs_le.1 hip
  have hNormSumNonneg : 0 ≤ norm2 (h ⊞₂ F) := normOf_nonneg _
  have ha0 : 0 ≤ norm2 (cc ⊞₂ F) := normOf_nonneg _
  have hoLeOne : o ≤ 1 := by rw [ho]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT)
  have hNormHFLe : norm2 (h ⊞₂ F) ≤ 3 * sc.T := by
    have htLeOne : t ≤ 1 := by rw [ht]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT)
    have hpo : norm2 F * o ≤ sc.T := by
      have := mul_le_mul hNormFLeT hoLeOne hoNonneg (by linarith)
      linarith
    have hTLeTSq : sc.T ≤ sc.T ^ 2 := le_self_pow₀ hOneLeT (by norm_num)
    have : norm2 (h ⊞₂ F) ^ 2 ≤ (3 * sc.T) ^ 2 := by
      rw [hNormSqExpand]
      have : (3 * sc.T) ^ 2 = 9 * sc.T ^ 2 := by ring
      rw [this]
      linarith [hy.2, hIpBounds.2]
    exact (sq_le_sq₀ hNormSumNonneg (by positivity)).1 this
  have hAbBounds := abs_le.1 hab
  have hsq : |norm2 (cc ⊞₂ F) ^ 2 - norm2 (h ⊞₂ F) ^ 2| ≤ o * (7 * sc.T) := by
    rw [show norm2 (cc ⊞₂ F) ^ 2 - norm2 (h ⊞₂ F) ^ 2 =
      (norm2 (cc ⊞₂ F) - norm2 (h ⊞₂ F)) * (norm2 (cc ⊞₂ F) + norm2 (h ⊞₂ F)) by ring, abs_mul]
    have h1 : |norm2 (cc ⊞₂ F) - norm2 (h ⊞₂ F)| ≤ o := by rw [abs_sub_comm]; exact hab
    have h2 : |norm2 (cc ⊞₂ F) + norm2 (h ⊞₂ F)| ≤ 7 * sc.T := by
      rw [abs_of_nonneg (by positivity)]; linarith [hAbBounds.2, hNormHFLe, hoLeOne]
    exact mul_le_mul h1 h2 (abs_nonneg _) hoNonneg
  have hSqBounds := abs_le.1 hsq
  have hDiffDecomp : norm2 cc ^ 2 - totalSelfEnergy sc.n st =
      (norm2 (cc ⊞₂ F) ^ 2 - norm2 (h ⊞₂ F) ^ 2) + 2 * pairing2 h F + (norm2 h ^ 2 - totalSelfEnergy sc.n st) := by
    rw [hNormSqAdd, hNormSqExpand]; ring
  have hONineTLe : o * (9 * sc.T) ≤ t * 9 / 100 := by
    have h1 : o * sc.T * 100 ≤ o * sc.T * sc.T := mul_le_mul_of_nonneg_left hT (by positivity)
    have h2 : o * sc.T * sc.T = t := by rw [← hOTSqEq]; ring
    have h3 : o * (9 * sc.T) = 9 * (o * sc.T) := by ring
    linarith
  have hpo : norm2 F * o ≤ sc.T * o := mul_le_mul_of_nonneg_right hNormFLeT hoNonneg
  rw [abs_le, hDiffDecomp]
  constructor <;> linarith [hSqBounds.1, hSqBounds.2, hIpBounds.1, hIpBounds.2, hy.1, hy.2]

end ZetaTheory.IsAdmissibleZeta.ShearedCellApprox
