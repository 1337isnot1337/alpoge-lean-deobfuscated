/- Reading edition
Proves an elementary square-root error bound. Then bounds the controlled approximation
error between graded families at two scales by half of T^{−c1}, under the stated scale,
modulus, and gap conditions.
-/

module
public import P.Zeta.L.LevelInductionHypotheses
public import P.Zeta.S.ShiftedFamilyApproximationBounds
public import P.Zeta.S.ShearedOrthogonality
public import P.Zeta.G.GramLowerBoundAssembly
public import P.Zeta.P.ProjectedPartitionSumApproximation
public import P.Zeta.G.GradedFamilyProjection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility

theorem sqrt_error_combine_le {t h e o : ℝ} (c₁ : ℕ) (ht : 100 ≤ t) (hhNonneg : 0 ≤ h) (hh : h ≤ t ^ 2)
    (he : e ≤ (t ^ (2 * c₁ + 3))⁻¹) (ho : o ≤ (t ^ (2 * c₁ + 3))⁻¹) :
    e + √(2 * o + 2 * e * √h) ≤ (t ^ c₁)⁻¹ / 2 := by
  have htPos : 0 < t := by linarith
  have hOneLeT : 1 ≤ t := by linarith
  have hx0 : 0 < (t ^ c₁)⁻¹ := by positivity
  have hx1 : (t ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT)
  have hs0 : 0 < t⁻¹ := by positivity
  have hs1 : t⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) ht
  have hst : t⁻¹ * t = 1 := inv_mul_cancel₀ htPos.ne'
  have hε : (t ^ (2 * c₁ + 3))⁻¹ = (t ^ c₁)⁻¹ ^ 2 * t⁻¹ ^ 3 := by
    rw [show 2 * c₁ + 3 = c₁ * 2 + 3 by ring, pow_add, pow_mul, mul_inv, inv_pow, inv_pow]
  rw [hε] at he ho
  set x := (t ^ c₁)⁻¹ with hx
  set s := t⁻¹ with hs
  have hsq : √h ≤ t := by
    calc √h ≤ √(t ^ 2) := Real.sqrt_le_sqrt hh
      _ = t := Real.sqrt_sq htPos.le
  have hSqrtHNonneg := Real.sqrt_nonneg h
  have hε0 : 0 ≤ x ^ 2 * s ^ 3 := by positivity
  have hRadicandLeSquare : 2 * o + 2 * e * √h ≤ (2 * x * s) ^ 2 := by
    have h1 : e * √h ≤ x ^ 2 * s ^ 3 * t := by
      calc e * √h ≤ x ^ 2 * s ^ 3 * √h := mul_le_mul_of_nonneg_right he hSqrtHNonneg
        _ ≤ x ^ 2 * s ^ 3 * t := mul_le_mul_of_nonneg_left hsq hε0
    have h2 : x ^ 2 * s ^ 3 * t = x ^ 2 * s ^ 2 := by
      calc x ^ 2 * s ^ 3 * t = x ^ 2 * s ^ 2 * (s * t) := by ring
        _ = x ^ 2 * s ^ 2 := by rw [hst, mul_one]
    have h3 : x ^ 2 * s ^ 3 ≤ x ^ 2 * s ^ 2 := by
      have : s ^ 3 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
      exact mul_le_mul_of_nonneg_left this (sq_nonneg x)
    nlinarith
  have hSqrtLeTwoXS : √(2 * o + 2 * e * √h) ≤ 2 * x * s := by
    calc √(2 * o + 2 * e * √h) ≤ √((2 * x * s) ^ 2) := Real.sqrt_le_sqrt hRadicandLeSquare
      _ = 2 * x * s := Real.sqrt_sq (by positivity)
  have h4 : x ^ 2 * s ^ 3 ≤ x * s := by
    have hxs : 0 ≤ x * s := by positivity
    have : x * s ^ 2 ≤ 1 := by nlinarith
    calc x ^ 2 * s ^ 3 = (x * s) * (x * s ^ 2) := by ring
      _ ≤ (x * s) * 1 := mul_le_mul_of_nonneg_left this hxs
      _ = x * s := mul_one _
  have h5 : x * s ≤ x / 100 := by
    calc x * s ≤ x * (1 / 100) := mul_le_mul_of_nonneg_left hs1 hx0.le
      _ = x / 100 := by ring
  linarith

theorem oppositeCell_scale_change_controlled (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (sc₂ : InfiniteDepthScaling) (Q₂ : σ → ℕ) [∀ α, NeZero (Q₂ α)] (J₂ : ∀ α, w.VanishingWeights sc₂ (Q₂ α) (st α)),
      sc₂.ω = sc.ω → sc₂.n = sc.n → sc₂.lo = sc.lo → sc₂.Y = sc.Y → sc.T ≤ sc₂.T → sc.e ≤ sc₂.e →
      sc₂.G = sc.G → sc₂.τ = sc.τ → ScaleConditions2 c₀ sc₂ g →
      (∀ α, (Q α : ℝ) * sc.T ^ c ≤ Q₂ α) → (∀ α, Real.log (Q₂ α) ≤ 2 * sc.T) →
      scaleGap e Q₂ (H * (g.β * sc.T) ^ c) 1 →
      TransferCertificate.ControlledApprox (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N)
        (gradedComponent e (fun α => (J₂ α).toRationalApproximantFamily.toStructuralData) u N) ((sc.T ^ c₁)⁻¹ / 2) := by
  obtain ⟨exponentBound, hcu⟩ := ShearedOrthogonality.shifted_family_dist_le_inv_pow hS (2 * c₁ + 3)
  obtain ⟨cf, hcf⟩ := ShearedOrthogonality.sheared_family_partition_gram_le hS (2 * c₁ + 3)
  refine ⟨max exponentBound cf, ?_⟩
  intro c hc w sc g hR hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hLevelData J u hu sc₂ Q₂ _ J₂ hω hn hlo hY hT he
    hG₂ hτ hR₂ hQ₂ hLogQTwoLe2 hScaleGap Z hDataZ
  have hLeftExponentLe : exponentBound ≤ c := le_trans (le_max_left _ _) hc
  have hCfLe : cf ≤ c := le_trans (le_max_right _ _) hc
  obtain ⟨B', hB', hBPrimeIndepZ⟩ := exists_nondegenerate_indep (Box Q) hDataZ.1
  have hPairNondeg : Uniform2 (pair2 B' Z) := nondegenerate_pair_iff.2 ⟨hB', hDataZ, hBPrimeIndepZ⟩
  obtain ⟨D, hD, hDIndepPair⟩ := exists_nondegenerate_indep (Box Q₂) hPairNondeg.1
  have hNestedPairNondeg : Uniform2 (pair2 D (pair2 B' Z)) := nondegenerate_pair_iff.2 ⟨hD, hPairNondeg, hDIndepPair⟩
  have hU : Uniform2 fun o => (B' o, Z o, D o) :=
    Uniform2.comp hNestedPairNondeg (f := fun p : Box Q₂ × (Box Q × Box N) => (p.2.1, p.2.2, p.1))
      (uniform_fibers_equiv
        { toFun := fun p => (p.2.1, p.2.2, p.1), invFun := fun p => (p.2.2, p.1, p.2.1),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
  let ι : Box Q → Box Q₂ := fun b α => ((b α).val : ZMod (Q₂ α))
  have hShiftPairNondeg : Uniform2 (pair2 (fun o => D o + ι (B' o)) Z) := by
    obtain ⟨hShiftNondeg, -, hind⟩ := nondegenerate_pair_iff.1 (Uniform2.pair_add_function_of_snd hNestedPairNondeg (fun p => ι p.1))
    exact nondegenerate_pair_iff.2 ⟨hShiftNondeg, hDataZ, hind.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.snd h)⟩
  have hFamilyYEq : (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z =
      stabilizerProj Z ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y (fun o => liftAdd (B' o) (Z o)) ⊞₂
        partitionValue w.A.toEquivariantModel B') := by
    rw [gradedComponent, StructuralData.proj_Y_eq _ B' Z hPairNondeg]
    show stabilizerProj Z ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y (fun o => liftAdd (B' o) (Z o)) ⊞₂
      (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel fun o => B' o) = _
    rw [one_smul]
  have hSecondFamilyYEq : (gradedComponent e (fun α => (J₂ α).toRationalApproximantFamily.toStructuralData) u N).Y Z =
      stabilizerProj Z ((shearedFamily e (fun α => (J₂ α).toRationalApproximantFamily.toStructuralData) u).Y (fun o => liftAdd (D o + ι (B' o)) (Z o)) ⊞₂
        partitionValue w.A.toEquivariantModel (fun o => D o + ι (B' o))) := by
    rw [gradedComponent, StructuralData.proj_Y_eq _ _ Z hShiftPairNondeg]
    show stabilizerProj Z ((shearedFamily e (fun α => (J₂ α).toRationalApproximantFamily.toStructuralData) u).Y (fun o => liftAdd (D o + ι (B' o)) (Z o)) ⊞₂
      (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel fun o => D o + ι (B' o)) = _
    rw [one_smul]
  have hX₁ : Uniform2 fun o => liftAdd (B' o) (Z o) := Uniform2.comp hPairNondeg shiftAdd_isBalanced
  have hX₂ : Uniform2 fun o => liftAdd (D o + ι (B' o)) (Z o) := Uniform2.comp hShiftPairNondeg shiftAdd_isBalanced
  have hFixedByStabilizer := Invariant2.mono ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).fix _ hX₁)
    (Z' := pair2 B' Z) (fun _ _ h => by rw [show B' _ = B' _ from congrArg Prod.fst h,
      show Z _ = Z _ from congrArg Prod.snd h])
  have hFixedByStabilizerTwo := Invariant2.mono ((shearedFamily e (fun α => (J₂ α).toRationalApproximantFamily.toStructuralData) u).fix _ hX₂)
    (Z' := pair2 (fun o => D o + ι (B' o)) Z) (fun _ _ h => by
      rw [show D _ + ι (B' _) = D _ + ι (B' _) from congrArg Prod.fst h, show Z _ = Z _ from congrArg Prod.snd h])
  have hd := hcu c hLeftExponentLe w sc g hR hG e st m l L q₀ N Q H hLevelData J u hu sc₂ Q₂ J₂ hω hn hlo hY hT he hG₂ hτ
    (max exponentBound cf) (le_max_left _ _) hR₂ hQ₂ hLogQTwoLe2 hScaleGap B' Z D hU
  have hip := hcf c hCfLe w sc g hR hG e st m l L q₀ N Q H hLevelData J u hu B' Z hPairNondeg
  have hs := ZetaTheory.SelectedCoordinatePairs.dist_projected_partition_sum_le w.A hU ι ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).mean _ hX₁) hFixedByStabilizer
    ((shearedFamily e (fun α => (J₂ α).toRationalApproximantFamily.toStructuralData) u).mean _ hX₂) hFixedByStabilizerTwo hd hip
  have hZEntropyEq := GramLowerAssembly.entropy_box_eq_sum_log hDataZ
  have hBPrimeEntropyEq := GramLowerAssembly.entropy_box_eq_sum_log hB'
  have hPairEstimate := GramLowerAssembly.entropy_add_le_T_sq hLevelData hDataZ hB'
  have hSumLogNNonneg : 0 ≤ ∑ α, Real.log (N α) := Finset.sum_nonneg fun α _ => Real.log_natCast_nonneg _
  have hSumLogQNonneg : 0 ≤ ∑ α, Real.log (Q α) := Finset.sum_nonneg fun α _ => Real.log_natCast_nonneg _
  rw [hFamilyYEq, hSecondFamilyYEq]
  refine hs.2.1.trans (sqrt_error_combine_le c₁ sc.hundred_le_T ?_ ?_ le_rfl le_rfl)
  · rw [hBPrimeEntropyEq]; exact hSumLogQNonneg
  · rw [hZEntropyEq] at hPairEstimate; linarith

end ZetaTheory.IsAdmissibleZeta
