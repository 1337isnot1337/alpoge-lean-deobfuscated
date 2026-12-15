/- Reading edition
Estimates Gram pairings, norms and distances of gathered profiles, proves approximate
compatibility with addition and scaling, and bounds pairings with several partition
elements.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
public import P.Zeta.G.GatheredPointEnergyComparisons
public import P.Zeta.R.ReductionApproxLinearity
public import P.Zeta.G.GatheredPointGramLowerBounds
public import P.Zeta.R.ReductionGramEstimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {sc : InfiniteDepthScaling} {c : ℕ} {B : ℝ}
  (R : RealizationSystem w sc c B)

theorem abs_gram_gather_sub_profile_gram_le {m q : ℕ} [NeZero q] {a a' : GaloisWeightFamily L} (hc : 1 ≤ c) (hTwoLeC3 : 2 ≤ c) (ha : ShiftChainCondition w sc c B m a)
    (ha' : ShiftChainCondition w sc c B m a') (hq : IsAdmissibleExtension w sc m q) {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) :
    |pairing2 (R.evalOrZero a q X) (R.evalOrZero a' q X) - totalCrossEnergy m a a'| ≤ sc.e * sc.T ^ 2 := by
  apply GatheredEnergyEstimates.abs_gram_gather_sub_profile_gram_le R <;> assumption

theorem norm_gather_sq_le2 {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} (hc : 1 ≤ c) (hTwoLeC3 : 2 ≤ c) (ha : ShiftChainCondition w sc c B m a) (hq : IsAdmissibleExtension w sc m q)
    {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) : norm2 (R.evalOrZero a q X) ^ 2 ≤ 2 * Fintype.card w.D * sc.T := by
  apply GatheredEnergyEstimates.norm_gather_sq_le2 R <;> assumption

theorem reduction_dist_sq_le_step_error_sum {m q : ℕ} [NeZero q] {a a' : GaloisWeightFamily L} (hc : 1 ≤ c) (hTwoLeC3 : 2 ≤ c) (ha : ShiftChainCondition w sc c B m a) (ha' : ShiftChainCondition w sc c B m a')
    (hq : IsAdmissibleExtension w sc m q) {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) :
    dist (R.evalOrZero a q X) (R.evalOrZero a' q X) ^ 2 ≤ energyDistanceSq m a a' + sc.e * sc.T ^ 2 := by
  apply GatheredEnergyEstimates.reduction_dist_sq_le_step_error_sum R <;> assumption

theorem dist_gather_le_sqrt_profile_dist_sq {m q : ℕ} [NeZero q] {a a' : GaloisWeightFamily L} (hc : 1 ≤ c) (hTwoLeC3 : 2 ≤ c) (ha : ShiftChainCondition w sc c B m a) (ha' : ShiftChainCondition w sc c B m a')
    (hq : IsAdmissibleExtension w sc m q) {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) :
    dist (R.evalOrZero a q X) (R.evalOrZero a' q X) ≤ √(energyDistanceSq m a a') + sc.e * sc.T ^ 2 := by
  apply GatheredEnergyEstimates.dist_gather_le_sqrt_profile_dist_sq R <;> assumption

theorem dist_gather_add_box_le {m q : ℕ} [NeZero q] {a a' : GaloisWeightFamily L} (hc : 1 ≤ c) (ha : ShiftChainCondition w sc c B m a) (ha' : ShiftChainCondition w sc c B m a')
    (haEq2 : ShiftChainCondition w sc c B m (a + a')) (hq : IsAdmissibleExtension w sc m q) {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) :
    dist (R.evalOrZero (a + a') q X) (R.evalOrZero a q X ⊞₂ R.evalOrZero a' q X) ≤ sc.e * sc.T ^ 2 := by
  apply ReductionApproxLinearity.dist_gather_add_box_le R <;> assumption

theorem dist_smul_profile_le {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} {κ : ℝ≥0} (hκ : κ ≤ 1) (hc : 1 ≤ c) (ha : ShiftChainCondition w sc c B m a)
    (hShiftScaled : ShiftChainCondition w sc c B m (κ • a)) (hq : IsAdmissibleExtension w sc m q) {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) :
    dist (R.evalOrZero (κ • a) q X) (κ • R.evalOrZero a q X) ≤ sc.e * sc.T ^ 2 := by
  apply ReductionApproxLinearity.dist_smul_profile_le R <;> assumption

theorem dist_gather_sum_box_sum_le {ν : Type} [Fintype ν] {m q : ℕ} [NeZero q] {a : ν → GaloisWeightFamily L}
    (hν : (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, ShiftChainCondition w sc c B m (a i)) (hs : ShiftChainCondition w sc c B m (∑ i, a i))
    (hSumChain : ∀ s : Finset ν, ShiftChainCondition w sc c B m (∑ i ∈ s, a i))
    (hq : IsAdmissibleExtension w sc m q) {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) :
    dist (R.evalOrZero (∑ i, a i) q X) (coneSum Finset.univ fun i => R.evalOrZero (a i) q X) ≤ sc.e * sc.T ^ 2 := by
  apply ReductionApproxLinearity.dist_gather_sum_box_sum_le R <;> assumption

theorem gram_gather_gather_lower_bound {m m' q q' : ℕ} [NeZero q] [NeZero q'] {a a' : GaloisWeightFamily L} (hc : 1 ≤ c) (ha : ShiftChainCondition w sc c B m a)
    (ha' : ShiftChainCondition w sc c B m' a') (hq : IsAdmissibleExtension w sc m q) (hq' : IsAdmissibleExtension w sc m' q') {X : SampleDomain → ResidueVector w.D q}
    {X' : SampleDomain → ResidueVector w.D q'} (hX : Uniform2 X) (hX' : Uniform2 X') :
    -(sc.e * sc.T ^ 2) ≤ pairing2 (R.evalOrZero a q X) (R.evalOrZero a' q' X') := by
  apply GatheredGramLowerBounds.gram_gather_gather_lower_bound R <;> assumption

theorem gram_partition_lower_bound {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} (hc : 1 ≤ c) (ha : ShiftChainCondition w sc c B m a) (hq : IsAdmissibleExtension w sc m q)
    {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) {Δ : Type} [Fintype Δ] {Z : SampleDomain → Δ} (hDataZ : Loc Z)
    (hH : H Z ≤ sc.T ^ 2) :
    -(sc.e * sc.T ^ 2) ≤ pairing2 (R.evalOrZero a q X) (partitionValue w.W Z) := by
  apply GatheredGramLowerBounds.gram_partition_lower_bound R <;> assumption

theorem abs_gram_gather_partition_sub_mass_le {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} (hc : 1 ≤ c) (hTwoLeC3 : 2 ≤ c) (ha : ShiftChainCondition w sc c B m a)
    (hq : IsAdmissibleExtension w sc m q) {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) :
    |pairing2 (R.evalOrZero a q X) (partitionValue w.W X) - totalWeightSum m a| ≤ sc.e * sc.T ^ 2 := by
  apply ReductionGramEstimates.abs_gram_gather_partition_sub_mass_le R <;> assumption

theorem gram_signedDigit_lower_bound {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} (hc : 1 ≤ c) (ha : ShiftChainCondition w sc c B m a) (hq : IsAdmissibleExtension w sc m q)
    {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) (topFiltration : SignedDigitExpansion) (hB : norm2 (topFiltration.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -totalWeightSum m a - sc.e * sc.T ^ 2 ≤ pairing2 (R.evalOrZero a q X) (topFiltration.neg2 w.W) := by
  apply GatheredGramLowerBounds.gram_signedDigit_lower_bound R <;> assumption

theorem gram_gather_optional_cell_le {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} (hc : 1 ≤ c) (ha : ShiftChainCondition w sc c B m a) (hq : IsAdmissibleExtension w sc m q)
    {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) {Ω v : ℕ} (hqEqOmegaMulV : q = Ω * v) (hPos22 : IsAdmissibleExtension w sc m Ω) :
    pairing2 (R.evalOrZero a q X) (partitionValue w.W fun o => coordinateQuotient2 Ω (X o)) ≤ sc.e * sc.T ^ 2 := by
  apply ReductionGramEstimates.gram_gather_optional_cell_le R <;> assumption

end ZetaTheory.RealizationSystem
