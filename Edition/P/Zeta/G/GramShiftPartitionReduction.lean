/- Reading edition
Proves gram_le_shifted_gather_partition: for every κ and k there is a threshold c such
that, under size and admissibility bounds on the families b and c and joint Uniform2
uniformity of X, D and H, the pairing2 of the reduced combined outputs of b and c is at
most the pairing2 of the reduction of the digit-subtracted b output (X with the values
of D subtracted) combined with partitionValue of D, against the reduced c output, plus
(E.Z ^ k)⁻¹.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.N.NormBoundsForGatheredProfiles
public import P.Zeta.G.GatheredSumPartitionGramBound
public import P.Zeta.D.DigitSubtractionStability
public import P.Zeta.R.ReductionAndDisjointSupportEstimates
public import P.ZeroEstimates.P.PolarAndStabilizerCoverEstimates
public import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DigitDecoupling
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gram_le_shifted_gather_partition : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → GaloisWeightFamily L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (D : ∀ i, SampleDomain → ResidueVector E.w.D (E.P ^ r))
      (H : ∀ i, SampleDomain → ResidueVector E.w.D (E.complementModulus r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.SizeParams m (b i) (q i)) → (∀ i, E.SizeParams m (c i) (q i)) →
      (∀ i, E.AdmissibleModulus m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      Uniform2 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      pairing2 (E.S.reduce2 (E.combinedOutput b q X)) (E.S.reduce2 (E.combinedOutput c q X)) ≤
        pairing2 (E.S.reduce2 (E.combinedOutput b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ partitionValue E.w.W (fun ω (i : ι) => D i ω))) (E.S.reduce2 (E.combinedOutput c q X)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := PartitionGramBound.gram_gathered_sum_partition_le (L := L) κ (2 * k + 2 * κ + 4)
  obtain ⟨c₂, h₂⟩ := DigitSubtraction.dist_pair_sub_digits_le (L := L) κ (k + κ + 2)
  obtain ⟨c₃, h₃⟩ := ZetaTheory.ZeroDensityData2.norm_sum_gather_le (L := L) κ
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro E hE ι _ _ m r b c q _ X D H hι hr hb hc hq htop hU
  have e₁ := h₁ E (hE.mono (le_max_left _ _)) m r b q X D H hι hr hb hq htop hU
  have e₂ := h₂ E (hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))) m r b q X D H hι hr hb hq htop hU
  have hXUniform2 : Uniform2 (fun ω (i : ι) => X i ω) :=
    (show Uniform2 (pair2 (fun ω (i : ι) => X i ω) (pair2 (fun ω (i : ι) => D i ω) (fun ω (i : ι) => H i ω)))
      from hU).toPaired
  have hEachXUniform2 : ∀ i, Uniform2 (X i) := fun i => ((AuxiliaryTheory.PrimeCoordinates.nondegenerate_family_iff (E := X)).1 hXUniform2).1 i
  have e₃ := h₃ E (hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))) m c q X hι hc hEachXUniform2
  have hShiftChainOfSpec : ∀ {a : GaloisWeightFamily L} {qq : ℕ}, E.SizeParams m a qq → ShiftChainCondition E.w E.sc E.depth6 E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.width_params_exist, E.hAdmit, hf.2.2.2.1⟩
  haveI := E.w.toExt.isDense
  have hIndepXD : AuxiliaryTheory.PrimeCoordinates.Indep (fun ω (i : ι) => X i ω) (fun ω (i : ι) => D i ω) :=
    (AuxiliaryTheory.PrimeCoordinates.Uniform2.linear_independent_of_cover hU).mono (AuxiliaryTheory.PrimeCoordinates.Locality.factors_through_self _)
      (AuxiliaryTheory.PrimeCoordinates.Locality.fst_factors_through_pair _ _)
  have hfy : AuxiliaryTheory.PrimeCoordinates.Invariant2 (fun ω (i : ι) => X i ω) (E.combinedOutput b q X) :=
    ZeroEstimates.Field.Quantitative2.LowerBound.PolarMembership.fixedByStabilizer_finsetBoxSum2 E.w _ fun i _ =>
      (E.ℛ.fix (X i) (hShiftChainOfSpec (hb i)) (hb i).2.2.2.2 (hEachXUniform2 i)).mono (fun o o' h => congrFun h i)
  have hfx : AuxiliaryTheory.PrimeCoordinates.Invariant2 (fun ω (i : ι) => X i ω) (E.combinedOutput c q X) :=
    ZeroEstimates.Field.Quantitative2.LowerBound.PolarMembership.fixedByStabilizer_finsetBoxSum2 E.w _ fun i _ =>
      (E.ℛ.fix (X i) (hShiftChainOfSpec (hc i)) (hc i).2.2.2.2 (hEachXUniform2 i)).mono (fun o o' h => congrFun h i)
  have hy0 : pairing2 (E.combinedOutput b q X) (partitionValue E.w.W (fun ω (i : ι) => D i ω)) = 0 := (gram_pair_of_indep_fixed hIndepXD hfy).2
  have hx0 : pairing2 (E.combinedOutput c q X) (partitionValue E.w.W (fun ω (i : ι) => D i ω)) = 0 := (gram_pair_of_indep_fixed hIndepXD hfx).2
  set y := E.combinedOutput b q X with hyDef2
  set x := E.combinedOutput c q X with hxDef
  set F := partitionValue E.w.W (fun ω (i : ι) => D i ω) with hFEq
  have hPairYF := ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.dist_sq_reduce_box_le_gram_gap E.S y F
  have hPairFX := ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.dist_sq_reduce_box_le_gram_gap E.S F x
  rw [hy0] at hPairYF
  rw [inner_comm F x, hx0] at hPairFX
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have hZne : E.Z ≠ 0 := hZPos.ne'
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (E.Z ^ (k + κ + 2))⁻¹ := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; positivity
  have hInvPowEqESq : (E.Z ^ (2 * k + 2 * κ + 4))⁻¹ = e ^ 2 := by
    rw [he, show 2 * k + 2 * κ + 4 = (k + κ + 2) * 2 by ring, pow_mul, inv_pow]
  rw [hInvPowEqESq] at e₁
  rw [← he] at e₂
  have hd : dist (E.S.reduce2 (y ⊞₂ F)) (E.S.reduce2 y ⊞₂ E.S.reduce2 F) ≤ 2 * e := by
    have h0 : 0 ≤ dist (E.S.reduce2 (y ⊞₂ F)) (E.S.reduce2 y ⊞₂ E.S.reduce2 F) := dist_nonneg
    nlinarith
  have hF0 : 0 ≤ pairing2 (E.S.reduce2 F) (E.S.reduce2 x) := by
    nlinarith [sq_nonneg (dist (E.S.reduce2 (F ⊞₂ x)) (E.S.reduce2 F ⊞₂ E.S.reduce2 x))]
  have hDistLeE : dist (E.S.reduce2 (y ⊞₂ F))
      (E.S.reduce2 (E.combinedOutput b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ F)) ≤ e :=
    (ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.dist_reduce_le E.S _ _).trans e₂
  have hw : norm2 (E.S.reduce2 x) ≤ E.Z ^ (κ + 1) := by rw [ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict]; exact e₃
  have hw0 : 0 ≤ norm2 (E.S.reduce2 x) := dist_nonneg
  have hPairingAdd := inner_box_left_of_compatible (E.S.reduce2 x) (E.S.reduce2 y) (E.S.reduce2 F)
  have hInnerSubAddLe := (abs_le.1 (abs_inner_sub_le_norm_mul_dist (E.S.reduce2 x) (E.S.reduce2 y ⊞₂ E.S.reduce2 F) (E.S.reduce2 (y ⊞₂ F)))).2
  have hInnerSubApproxLe := (abs_le.1 (abs_inner_sub_le_norm_mul_dist (E.S.reduce2 x) (E.S.reduce2 (y ⊞₂ F))
    (E.S.reduce2 (E.combinedOutput b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ F)))).2
  rw [dist_comm] at hInnerSubAddLe
  rw [inner_comm (E.S.reduce2 x), inner_comm (E.S.reduce2 x), inner_comm (E.S.reduce2 x)] at hPairingAdd
  rw [inner_comm (E.S.reduce2 x), inner_comm (E.S.reduce2 x)] at hInnerSubAddLe hInnerSubApproxLe
  have hm1 : norm2 (E.S.reduce2 x) * dist (E.S.reduce2 (y ⊞₂ F)) (E.S.reduce2 y ⊞₂ E.S.reduce2 F) ≤ E.Z ^ (κ + 1) * (2 * e) :=
    mul_le_mul hw hd dist_nonneg (by positivity)
  have hNormMulDistBound : norm2 (E.S.reduce2 x) * dist (E.S.reduce2 (y ⊞₂ F))
      (E.S.reduce2 (E.combinedOutput b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ F)) ≤
      E.Z ^ (κ + 1) * e := mul_le_mul hw hDistLeE dist_nonneg (by positivity)
  have hPowMulEEq : E.Z ^ (κ + 1) * e = (E.Z ^ (k + 1))⁻¹ := by
    rw [he, show k + κ + 2 = (κ + 1) + (k + 1) by ring, pow_add E.Z (κ + 1) (k + 1)]
    have : E.Z ^ (κ + 1) ≠ 0 := pow_ne_zero _ hZne
    field_simp
  have hInvZPowPos : (0 : ℝ) < (E.Z ^ k)⁻¹ := inv_pos.2 (pow_pos hZPos k)
  have hInvZLeQuarter : E.Z⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h3 : 3 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    nlinarith
  nlinarith

end ZetaTheory.ZeroDensityData2.DigitDecoupling

end
