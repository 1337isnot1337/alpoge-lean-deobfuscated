/- Reading edition
Bounds the expected profile integral over admissible injective branch samples using a
point mass bound of 1/H′ for the sampled projective residues.
-/

module
public import P.AuxiliaryBounds.C.ChebyshevGeneralPositionSetup
public import P.AuxiliaryBounds.P.ProfileEnergyAndGramIdentities
public import P.AuxiliaryBounds.R.RandomClassificationDefectBounds

public import P.AuxiliaryBounds.I.IntegratedProfileDistanceBounds
public import P.AuxiliaryBounds.L.LayerProfileNormComputations

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone ZeroEstimates.ProfileSteps ZeroEstimates.LogIntegration

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} {system : Scheme2 D} {n : ℕ}
  {firstCoord secondCoord : SampleDomain → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset CoordSlot}
  {G : Subgroup RenamingGroup} [Fintype G] {Y N' H' : ℕ} {ε₁ δ' δ M η errorTerm9 ζ : ℝ}

open Classical in
def sampledProjectiveResidues (p : ℕ) [Fact p.Prime] (Y H' : ℕ) (G : Subgroup RenamingGroup) {k : ℕ} (x : Fin k → (Bool × Fin H') × G) :
    Finset (OnePoint (ZMod p)) :=
  Finset.univ.image fun j => (((Branching.branchSpace Y H' (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))


open Classical in
private theorem scaled_profile_stat_congr {N : Finset (OnePoint (ZMod p))} {d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {m : ℕ}
    {μ : ℝ} (h : ∀ v ∈ N, d v m μ = d' v m μ) : scaledNormalizedWeight N d m μ = scaledNormalizedWeight N d' m μ := by
  unfold scaledNormalizedWeight
  congr 1
  have hl := limitDensity_lipschitz N (fun v => d v m μ / μ.toNNReal) (fun v => d' v m μ / μ.toNNReal)
  have h0 : ∑ v ∈ N, |((d v m μ / μ.toNNReal : ℝ≥0) : ℝ) - ((d' v m μ / μ.toNNReal : ℝ≥0) : ℝ)| = 0 :=
    Finset.sum_eq_zero fun v hWitness => by simp [h v hWitness]
  rw [h0] at hl
  exact NNReal.coe_injective (sub_eq_zero.mp (abs_nonpos_iff.mp hl))

omit [Fact p.Prime] in
private theorem positive_excess_congr {N : Finset (OnePoint (ZMod p))} {d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {m : ℕ}
    {μ : ℝ} (h : ∀ v ∈ N, d v m μ = d' v m μ) : positiveWeightExcess N d m μ = positiveWeightExcess N d' m μ := by
  unfold positiveWeightExcess
  rw [Finset.sum_congr rfl fun v hWitness => by rw [h v hWitness]]

open Classical in
private theorem profile_integral_eq_pushed_integral (x : Fin k → OnePoint (ZMod p)) (hx : Function.Injective x) :
    profileEnergyDifference (ZeroEstimates.WeightSum.imageSupport x) t lam e om n =
      integratedSquareDifference p n (ZeroEstimates.WeightSum.imageSupport x)
        (ZeroEstimates.WeightSum.pushProfile (fun _ : Fin k => fun m μ => t.toNNReal * rStep t lam e om n m μ) x)
        (ZeroEstimates.WeightSum.pushProfile (fun _ : Fin k => fun m μ => t.toNNReal * sStep t lam e om n m μ) x) := by
  set g : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0 :=
    fun _ i ν => t.toNNReal * (rStep t lam e om n i ν - sStep t lam e om n i ν) with hg
  set a := ZeroEstimates.WeightSum.pushProfile (fun _ : Fin k => fun m μ => t.toNNReal * rStep t lam e om n m μ) x with ha
  set c := ZeroEstimates.WeightSum.pushProfile (fun _ : Fin k => fun m μ => t.toNNReal * sStep t lam e om n m μ) x with hc
  have hCoeffBound15 : ∀ m μ, ∀ v ∈ ZeroEstimates.WeightSum.imageSupport x, g v m μ = (a - c) v m μ := by
    intro m μ v hWitness
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hWitness
    simp only [hg, ha, hc, Pi.sub_apply, ZeroEstimates.WeightSum.pushProfile, hx.eq_iff, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, mul_tsub]
  have hS : ∀ m μ, scaledNormalizedWeight (ZeroEstimates.WeightSum.imageSupport x) g m μ = scaledNormalizedWeight (ZeroEstimates.WeightSum.imageSupport x) (a - c) m μ :=
    fun m μ => scaled_profile_stat_congr (hCoeffBound15 m μ)
  have hI : ∀ m μ, positiveWeightExcess (ZeroEstimates.WeightSum.imageSupport x) g m μ = positiveWeightExcess (ZeroEstimates.WeightSum.imageSupport x) (a - c) m μ :=
    fun m μ => positive_excess_congr (hCoeffBound15 m μ)
  show ∑ m ∈ Finset.range n, ∫ μ in admissibleInterval p, (1 / 2 : ℝ) * ((scaledNormalizedWeight (ZeroEstimates.WeightSum.imageSupport x) g m μ : ℝ) ^ 2 -
      (positiveWeightExcess (ZeroEstimates.WeightSum.imageSupport x) g m μ : ℝ) ^ 2) ∂logMeasure p = (1 / 2) * ∑ m ∈ Finset.range n,
    ∫ μ in admissibleInterval p, ((scaledNormalizedWeight (ZeroEstimates.WeightSum.imageSupport x) (a - c) m μ : ℝ) ^ 2 -
      (positiveWeightExcess (ZeroEstimates.WeightSum.imageSupport x) (a - c) m μ : ℝ) ^ 2) ∂logMeasure p
  simp_rw [hS, hI, integral_const_mul, Finset.mul_sum]

open Classical in
private theorem branch_point_mass_le_inv_width (hPLe3 : p ≤ Y + H') (hHPrimeLeP : H' ≤ p) (hYLeP : Y ≤ p) [NeZero H'] (v : OnePoint (ZMod p)) :
    ∑ θ : (Bool × Fin H') × G,
      (if (((Branching.branchSpace Y H' θ.1 : ℤ) : ZMod p) : OnePoint (ZMod p)) = v then
        (((Fintype.card ((Bool × Fin H') × G) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) else 0) ≤ 1 / (H' : ℝ) := by
  have hB : ((Finset.univ.filter fun b : Bool × Fin H' =>
      (((Branching.branchSpace Y H' b : ℤ) : ZMod p) : OnePoint (ZMod p)) = v).card : ℝ) /
        Fintype.card (Bool × Fin H') ≤ 1 / H' := by
    induction v using OnePoint.rec with
    | infty =>
      have h0 : (Finset.univ.filter fun b : Bool × Fin H' =>
          (((Branching.branchSpace Y H' b : ℤ) : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun b _ => OnePoint.coe_ne_infty _
      rw [h0, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
    | coe c => simpa only [OnePoint.coe_eq_coe] using Branching.residue_probability_le_inv_length hYLeP hPLe3 hHPrimeLeP c
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [Fintype.sum_prod_type]
  calc _ = ∑ b : Bool × Fin H', (Fintype.card G : ℝ) *
        (if (((Branching.branchSpace Y H' b : ℤ) : ZMod p) : OnePoint (ZMod p)) = v then
          (((Fintype.card ((Bool × Fin H') × G) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) else 0) := by
        simp [Finset.sum_const, Finset.card_univ]
    _ = ((Finset.univ.filter fun b : Bool × Fin H' =>
          (((Branching.branchSpace Y H' b : ℤ) : ZMod p) : OnePoint (ZMod p)) = v).card : ℝ) /
          Fintype.card (Bool × Fin H') := by
        rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          Fintype.card_prod]
        push_cast
        field_simp
    _ ≤ _ := hB

open Classical in
theorem expected_profile_integral_le [NeZero H'] (F : ChebyshevPositionData system n firstCoord secondCoord t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η errorTerm9 ζ) :
    (𝔼 x : Fin k → (Bool × Fin H') × G, if IsInjectiveInSet (orbitPoint5 p Y H' G) (excludedProjectivePoints p H' k) x then
        profileEnergyDifference (sampledProjectiveResidues p Y H' G x) t lam e om n else 0) ≤
      1 / 2 * n * Real.log p * (t ^ 2 + (k : ℝ) ^ 2 + ((k : ℝ) ^ 2 + 2) * lam ^ 2 / H') := by
  classical
  have hμ1 : ∀ μ ∈ admissibleInterval p, 1 ≤ μ ∧ μ < p := fun μ hμ =>
    ⟨(ZeroEstimates.Cone.mem_window_bounds F.hw hμ).1.le, (ZeroEstimates.Cone.mem_window_bounds F.hw hμ).2⟩
  have hTNonneg : 0 ≤ t := le_trans zero_le_one F.ht
  have hDiffLeOne : ∀ m, ∀ μ ∈ admissibleInterval p, ((rStep t lam e om n m μ - sStep t lam e om n m μ : ℝ≥0) : ℝ) ≤ 1 := by
    intro m μ hμ
    have hμ0 : 0 < μ := lt_of_lt_of_le zero_lt_one (hμ1 μ hμ).1
    by_cases hm : m < n
    · obtain ⟨-, -, h3, -⟩ := int_step_coe_eqs F.hyps hμ0 m
      obtain ⟨hx, hy, -⟩ := h3 hm
      have hd := (ZeroEstimates.ExceptionRate.gap_mem_Icc (profile_hypothesis_holds F.hyps hμ0) m hm).2
      unfold ZeroEstimates.ExceptionRate.d at hd
      rw [NNReal.coe_sub_def, hx, hy]
      exact max_le hd zero_le_one
    · have h0 : rStep t lam e om n m μ = 0 := by
        rw [(first_profiles_decreasing F.hyps).2.2.1.2.2.2 m (not_lt.mp hm)]; rfl
      rw [h0, zero_tsub]
      simp
  have hd : ∀ (i : Fin k) m, ∀ μ ∈ admissibleInterval p,
      (((fun (_ : Fin k) m μ => t.toNNReal * rStep t lam e om n m μ) i m μ -
        (fun (_ : Fin k) m μ => t.toNNReal * sStep t lam e om n m μ) i m μ : ℝ≥0) : ℝ) ≤ t := by
    intro i m μ hμ
    simp only
    rw [← mul_tsub, NNReal.coe_mul, Real.coe_toNNReal _ hTNonneg]
    simpa using mul_le_mul_of_nonneg_left (hDiffLeOne m μ hμ) hTNonneg
  have hl : ∀ m, ∀ μ ∈ admissibleInterval p, ∑ i : Fin k,
      (((fun (_ : Fin k) m μ => t.toNNReal * rStep t lam e om n m μ) i m μ -
        (fun (_ : Fin k) m μ => t.toNNReal * sStep t lam e om n m μ) i m μ : ℝ≥0) : ℝ) ≤ lam := by
    intro m μ hμ
    calc _ ≤ ∑ _i : Fin k, t := Finset.sum_le_sum fun i _ => hd i m μ hμ
      _ = lam := by rw [F.hyps.hLamEq7]; simp
  have hLamLeTwoP : lam ≤ 2 * p := by
    rw [F.hyps.hLamEq7]
    have := F.hKtLeP
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  have hA : ∀ (i : Fin k) m, Measurable ((fun (_ : Fin k) m μ => t.toNNReal * rStep t lam e om n m μ) i m) :=
    fun _ m => measurable_const.mul ((first_profiles_decreasing F.hyps).2.2.1.1 m)
  have hC : ∀ (i : Fin k) m, Measurable ((fun (_ : Fin k) m μ => t.toNNReal * sStep t lam e om n m μ) i m) :=
    fun _ m => measurable_const.mul ((first_profiles_decreasing F.hyps).2.2.2.1 m)
  have hcard : (Fintype.card ((Bool × Fin H') × G) : ℝ≥0) ≠ 0 := by
    have : 0 < Fintype.card ((Bool × Fin H') × G) := Fintype.card_pos
    exact_mod_cast this.ne'
  have hπ : ∀ i : Fin k, ∑ θ : (Bool × Fin H') × G,
      (fun (_ : Fin k) (_ : (Bool × Fin H') × G) => (Fintype.card ((Bool × Fin H') × G) : ℝ≥0)⁻¹) i θ = 1 := by
    intro i
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard
  have hPLe3 : p ≤ Y + H' := by
    have h1 : (p : ℝ) ≤ Y + H' := by
      have := F.hPrimeGapLe; have := F.hζ; have h0 : (0 : ℝ) ≤ H' := Nat.cast_nonneg H'
      nlinarith
    exact_mod_cast h1
  have hHPrimeLeP : H' ≤ p := by have := F.hPLower7; omega
  have hρ : ∀ (i : Fin k) (v : OnePoint (ZMod p)), ∑ θ : (Bool × Fin H') × G,
      (if (fun (_ : Fin k) (θ : (Bool × Fin H') × G) =>
          (((Branching.branchSpace Y H' θ.1 : ℤ) : ZMod p) : OnePoint (ZMod p))) i θ = v then
        (((fun (_ : Fin k) (_ : (Bool × Fin H') × G) =>
          (Fintype.card ((Bool × Fin H') × G) : ℝ≥0)⁻¹) i θ : ℝ≥0) : ℝ) else 0) ≤ 1 / (H' : ℝ) :=
    fun i v => branch_point_mass_le_inv_width hPLe3 hHPrimeLeP F.hYLeP v
  have key := ZeroEstimates.WeightSum.expected_integrated_defect_le
    (fun (_ : Fin k) (θ : (Bool × Fin H') × G) => (((Branching.branchSpace Y H' θ.1 : ℤ) : ZMod p) : OnePoint (ZMod p)))
    (fun (_ : Fin k) (_ : (Bool × Fin H') × G) => (Fintype.card ((Bool × Fin H') × G) : ℝ≥0)⁻¹)
    hπ (by positivity) hρ n _ _ hA hC hμ1 hd hl hLamLeTwoP
  have hCoeffBound15 : ∀ x : Fin k → (Bool × Fin H') × G,
      (if IsInjectiveInSet (orbitPoint5 p Y H' G) (excludedProjectivePoints p H' k) x then profileEnergyDifference (sampledProjectiveResidues p Y H' G x) t lam e om n
        else 0) ≤
      (if Function.Injective (fun j => (((Branching.branchSpace Y H' (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))) then
        integratedSquareDifference p n (ZeroEstimates.WeightSum.imageSupport fun j => (((Branching.branchSpace Y H' (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p)))
          (ZeroEstimates.WeightSum.pushProfile (fun _ : Fin k => fun m μ => t.toNNReal * rStep t lam e om n m μ)
            fun j => (((Branching.branchSpace Y H' (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p)))
          (ZeroEstimates.WeightSum.pushProfile (fun _ : Fin k => fun m μ => t.toNNReal * sStep t lam e om n m μ)
            fun j => (((Branching.branchSpace Y H' (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))) else 0) := by
    intro x
    by_cases hg : IsInjectiveInSet (orbitPoint5 p Y H' G) (excludedProjectivePoints p H' k) x
    · have hinj : Function.Injective (fun j => (((Branching.branchSpace Y H' (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))) :=
        fun a b hab => hg.1 (by simp only [Function.comp_apply, orbitPoint5]; exact congrArg _ hab)
      simp only [hg, hinj, ↓reduceIte]
      exact (profile_integral_eq_pushed_integral _ hinj).le
    · simp only [hg, ↓reduceIte]
      split_ifs
      · exact ZeroEstimates.Cone.SaturatedFiltration.integrated_square_difference_nonneg (n := n) _ _ _
      · exact le_rfl
  have hE : ∀ f : (Fin k → (Bool × Fin H') × G) → ℝ, (𝔼 x : Fin k → (Bool × Fin H') × G, f x) =
      ∑ x, (∏ _j : Fin k, (((Fintype.card ((Bool × Fin H') × G) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) * f x := by
    intro f
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [div_eq_inv_mul]
    simp
    left
    rw [← inv_pow]
    congr 1
    ring
  calc _ = _ := hE _
    _ ≤ _ := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hCoeffBound15 x) (Finset.prod_nonneg fun j _ => NNReal.coe_nonneg _)
    _ ≤ _ := key
    _ = _ := by rw [Fintype.card_fin]; ring

end ZeroEstimates
