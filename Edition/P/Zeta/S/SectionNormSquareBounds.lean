/- Reading edition
Bounds squared norms of stacked sections and partitions by C·T^(1/1000) times card, using
unselected factor scaling, nonnegativity, stack bounds and nonnegativity of cross
energies.
-/

module

public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.P.PushedFamilyProperties
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.ZeroEstimates.M.MixedRowsBoxSumSplitting
public import P.ZeroEstimates.G.GramLowerBoundForApproximateAddition
public import P.Zeta.G.GramBoxEstimates
public import P.ZeroEstimates.S.ShiftedPairIndependenceTools
public import P.Zeta.W.WeightedPushedFamilyValuation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ShearedNodeEstimates.NestedShiftDistance

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams

def sectionNormSqBounds : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U radius3 US zc : ℝ} {weightAut Q₂ Q q₁ smallModulus : ℕ} [NeZero weightAut] [NeZero Q₂] [NeZero Q] [NeZero q₁] [NeZero smallModulus],
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * Q₂ ≤ weightAut → radius3 ≤ Real.log weightAut → Real.log weightAut + 10 * Real.log sc.T ≤ US →
    Real.log Q ≤ US → zc ≤ Real.log q₁ → Real.log q₁ ≤ z →
    ∀ J₂ : ∀ x : GridParameters Φ β r, w.VanishingWeights sc weightAut ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η),
      ∀ ζ : ∀ x : GridParameters Φ β r, CellStableFamily w sc q₁ ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η), (∀ x, PrimePowerApproximation.CellApproximationBounds (ζ x)) →
        ∀ (v : Fin 3) (A : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q₂) (B' : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q)
          (Z : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => smallModulus), Uniform2 (fun o => (A o, (B' o, Z o))) →
          norm2 ((coordinateSetoid (some (threePoints v)) Q₂ (StructuralData.stack fun x => (J₂ x).toRationalApproximantFamily.toStructuralData)).Y A) ^ 2 ≤ C * sc.T ^ (1 / 1000 : ℝ) * (Fintype.card (GridParameters Φ β r) : ℝ) ∧
            norm2 ((coordinateSetoid (some (threePoints v)) smallModulus (StructuralData.stack fun x => (ζ x).toStructuralData)).Y Z) ^ 2 ≤ C * sc.T ^ (1 / 1000 : ℝ) * (Fintype.card (GridParameters Φ β r) : ℝ) ∧
            norm2 (partitionValue w.A.toEquivariantModel B') ^ 2 ≤ C * sc.T ^ (1 / 1000 : ℝ) * (Fintype.card (GridParameters Φ β r) : ℝ)

namespace SectionNormBounds

theorem liftSections_of_regime {c : ℕ} {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {k₀ : ℤ} {Θ z lo U radius3 US zc : ℝ} {modulus7 : ℕ} [NeZero modulus7]
    (hR : ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0)
    (J : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus7 ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η)) :
    (∑ x : GridParameters Φ β r, crossEnergy sc.n ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η) ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η)) ≤
      Θ * (Fintype.card (GridParameters Φ β r) : ℝ) := by
  obtain ⟨X, Y, hXY, -⟩ := ZeroEstimates.SamplePolynomial.exists_nondegenerate_loc_pair modulus7 modulus7
  have hX : Uniform2 X := AuxiliaryTheory.PrimeCoordinates.Uniform2.toPaired hXY
  calc (∑ x : GridParameters Φ β r, crossEnergy sc.n ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η) ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η))
        ≤ ∑ _x : GridParameters Φ β r, Θ :=
        Finset.sum_le_sum fun x _ => (ZetaTheory.PrimePowerApproximation.GramBoxEstimates.crossEnergy_self_le (J x) hX).trans hR.env.secondUpperBound
    _ = Θ * (Fintype.card (GridParameters Φ β r) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl


theorem unselectedFactor_smul {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] (c : ℝ≥0) (y : StructuralData w Γ) :
    familyNorm (StructuralData.smul c y) = c * familyNorm y := by
  unfold familyNorm
  split_ifs with h
  · exact normOf_smul _ _
  · simp

theorem unselectedFactor_nonneg {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] (y : StructuralData w Γ) : 0 ≤ familyNorm y := by
  unfold familyNorm
  split_ifs
  · exact normOf_nonneg _
  · exact le_refl _

theorem coordinate_family_norm_bound {w : ZeroEstimates.Setup2} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {q smallModulus : ℕ} [NeZero q]
    [NeZero smallModulus] (v : Fin 3) (P : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => q)) :
    familyNorm (coordinateSetoid (β := β) (some (threePoints v)) smallModulus P) ≤ familyNorm P := by
  unfold coordinateSetoid
  rw [unselectedFactor_smul]
  have h1 := GradedFlag.unselectedFactor_pushed_le (q' := fun _ : GridParameters Φ β r => smallModulus) (some (threePoints v)) (2 * r : ℝ≥0)
    (StructuralData.smul (shiftedLevelCount β r : ℝ≥0) P)
  rw [unselectedFactor_smul] at h1
  by_cases hρ : (shiftedLevelCount β r : ℝ≥0) = 0
  · rw [hρ, inv_zero, NNReal.coe_zero, zero_mul]
    exact unselectedFactor_nonneg _
  · calc ((shiftedLevelCount β r : ℝ≥0)⁻¹ : ℝ≥0) * familyNorm _ ≤ ((shiftedLevelCount β r : ℝ≥0)⁻¹ : ℝ≥0) * ((shiftedLevelCount β r : ℝ≥0) * familyNorm P) :=
          mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg _)
      _ = familyNorm P := by
          rw [← mul_assoc, NNReal.coe_inv, inv_mul_cancel₀ (by exact_mod_cast hρ), one_mul]

theorem unselectedFactor_stack_sq_le {w : ZeroEstimates.Setup2} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ x, NeZero (q x)]
    (F : ∀ x, StructuralData w (ZMod (q x))) (b : σ → ℝ) (hNonneg6 : ∀ x, 0 ≤ b x)
    (hb : ∀ x (X : SampleDomain → ZMod (q x)), Uniform2 X → norm2 ((F x).Y X) ^ 2 ≤ b x) :
    familyNorm (StructuralData.stack F) ^ 2 ≤ ∑ x, b x := by
  have hSumBNonneg : 0 ≤ ∑ x, b x := Finset.sum_nonneg fun x _ => hNonneg6 x
  unfold familyNorm
  split_ifs with h
  · obtain ⟨hU, hI⟩ := (nondegenerate_family_iff (E := fun x o => h.choose o x)).mp h.choose_spec
    have hx : ∀ x, ((F x).Y fun o => h.choose o x).mean2 = 0 ∧ Invariant2 (fun o => h.choose o x) ((F x).Y fun o => h.choose o x) :=
      fun x => ⟨(F x).mean _ (hU x), (F x).fix _ (hU x)⟩
    obtain ⟨-, hn, -⟩ := splitPowerCoordinates hI hx hx
    show norm2 (coneSum Finset.univ fun x => (F x).Y fun o => h.choose o x) ^ 2 ≤ _
    rw [hn]
    exact Finset.sum_le_sum fun x _ => hb x _ (hU x)
  · simpa using hSumBNonneg

theorem le_rpow_of_pow_le {Θ T : ℝ} {c : ℕ} (hT : 1 ≤ T) (hc : 1000 ≤ c) (hΘ : Θ ^ c ≤ T) :
    Θ ≤ T ^ (1 / 1000 : ℝ) := by
  rcases le_or_gt Θ 1 with h1 | h1
  · exact h1.trans (Real.one_le_rpow hT (by norm_num))
  · have hThetaPowLeT : Θ ^ (1000 : ℕ) ≤ T := (pow_le_pow_right₀ h1.le hc).trans hΘ
    have hThetaNonneg : 0 ≤ Θ := by linarith
    calc Θ = (Θ ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hThetaNonneg]
          norm_num
      _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) hThetaPowLeT (by norm_num)

theorem crossEnergy_nonneg2 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : 0 ≤ crossEnergy n a b := by
  unfold crossEnergy
  exact Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
    div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)

end SectionNormBounds

open SectionNormBounds in
theorem exists_uniform_parameter_bounds : sectionNormSqBounds := by
  refine ⟨1000, 101, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc weightAut Q₂ Q q₁ smallModulus _ _ _ _ _ hN hR hQLeAux hLamBound hLogTwo hLogBound hLogBoundAux hLogBoundFinal
    J₂ ζ hζ v A B' Z hU
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hΘ : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := le_rpow_of_pow_le hOneLeT (le_refl _) hR.env.powerBound2
  have hu1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow hOneLeT (by norm_num)
  set M : ℝ := (Fintype.card (GridParameters Φ β r) : ℝ) with hMDef2
  have hMNonneg : 0 ≤ M := Nat.cast_nonneg _
  have hJAux := liftSections_of_regime hR J₂
  obtain ⟨hA, hNondegTail, -⟩ := nondegenerate_pair_iff.1 hU
  obtain ⟨hB', hNondegLast, -⟩ := nondegenerate_pair_iff.1 hNondegTail
  have hETLeOne : sc.e * sc.T ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ 1000)⁻¹ := hR.env.power_bound
    have h2 : (sc.T ^ 1000)⁻¹ ≤ sc.T⁻¹ :=
      inv_anti₀ hTPos (le_self_pow₀ hOneLeT (by norm_num))
    have h3 : sc.e * sc.T ≤ sc.T⁻¹ * sc.T := mul_le_mul_of_nonneg_right (h1.trans h2) hTPos.le
    rwa [inv_mul_cancel₀ hTPos.ne'] at h3
  have he0 : 0 ≤ sc.e := sc.tPowInvPos.le
  set G := ∑ x : GridParameters Φ β r, crossEnergy sc.n ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η)
    ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η) with hStepDef
  have hSumBound : ∀ t : ℝ, ∑ x : GridParameters Φ β r, (crossEnergy sc.n ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η)
      ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η) + t) = G + M * t := by
    intro t
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hMulBound9 : Θ * M ≤ sc.T ^ (1 / 1000 : ℝ) * M := mul_le_mul_of_nonneg_right hΘ hMNonneg
  refine ⟨?_, ?_, ?_⟩
  · rw [← unselectedFactor_eq_normFromZero _ A hA]
    refine le_trans (pow_le_pow_left₀ (unselectedFactor_nonneg _) (coordinate_family_norm_bound v _) 2) ?_
    refine le_trans (unselectedFactor_stack_sq_le (fun x => (J₂ x).toRationalApproximantFamily.toStructuralData)
      (fun x => crossEnergy sc.n ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η) ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η) +
        100 * sc.e * sc.T) (fun x => add_nonneg (crossEnergy_nonneg2 _ _ _) (by positivity))
      (fun x X hX => sub_le_iff_le_add'.1 (abs_le.1 ((J₂ x).normSq_sub_crossEnergy_le w hX)).2)) ?_
    rw [hSumBound]
    nlinarith
  · rw [← unselectedFactor_eq_normFromZero _ Z hNondegLast]
    refine le_trans (pow_le_pow_left₀ (unselectedFactor_nonneg _) (coordinate_family_norm_bound v _) 2) ?_
    refine le_trans (unselectedFactor_stack_sq_le (fun x => (ζ x).toStructuralData)
      (fun x => crossEnergy sc.n ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η) ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η) +
        1 / sc.T) (fun x => add_nonneg (crossEnergy_nonneg2 _ _ _) (by positivity))
      (fun x X hX => sub_le_iff_le_add'.1 (abs_le.1 ((hζ x).norm_sq_eq_weighted_step_sum _ hX)).2)) ?_
    rw [hSumBound]
    have hInvTLeOne : 1 / sc.T ≤ 1 := by rw [div_le_one hTPos]; exact hOneLeT
    nlinarith
  · have h1 := normFromZero_partitionElement_sq (W := w.A.toEquivariantModel) hB'.1
    rw [Uniform2.H hB', Fintype.card_pi] at h1
    simp only [ZMod.card, Finset.prod_const, Finset.card_univ] at h1
    rw [Nat.cast_pow, Real.log_pow] at h1
    rw [h1]
    have hQ : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := hLogBound.trans hR.hUSLe
    have h2 : (Fintype.card (GridParameters Φ β r) : ℝ) * Real.log Q ≤ M * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left hQ hMNonneg
    nlinarith

end ZetaTheory.SieveParams.ShearedNodeEstimates.NestedShiftDistance
