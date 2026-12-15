/- Reading edition
For two rational points close to combined approximants with bounded adjusted defects,
establishes a joint estimate under composite modulus data, with explicit positivity and
size hypotheses on all parameters.
-/

module
public import P.AuxiliaryBounds.C.CompositeModulusApproximationBounds
public import P.AuxiliaryBounds.P.PathApproximationGluing
public import P.AuxiliaryBounds.S.SplitPrimeEnergyEstimate
public import P.AuxiliaryBounds.P.PrimeComponentConstruction
public import P.AuxiliaryBounds.C.CompositeModulusPrimeDataPart2
public import P.AuxiliaryBounds.F.FiniteBasicStepRegularity
public import P.AuxiliaryBounds.N.NondegeneratePairToolkit
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {targetModulus : κ → ℕ} [∀ α, NeZero (targetModulus α)] {commonModulus : ℕ} [NeZero commonModulus]

namespace CompositeModulusData
variable (D : CompositeModulusData w c c₁ k κ targetModulus commonModulus) {X : κ × Fin D.N → SampleDomain → ResidueVector w.D commonModulus}

open Classical in
theorem composite_modulus_estimate (hX : Uniform2 fun o i => X i o) {yA yB ŷ basePoint6 : w.W.M.F} {targetType : Type} [Fintype targetType] {Z : SampleDomain → targetType}
    {R B B₁ B₂ δ κ' ρ E E₀ U₁ U₂ : ℝ}
    (hyA : w.IsRat yA R B) (hRatB : w.IsRat yB R B) (hAdjustedDALe : w.adjustedD (D.ν X) yA ≤ U₁) (hAdjustedDBLe : w.adjustedD (D.ν X) yB ≤ U₂)
    (hDistALe : dist yA (w.combinedApproximant (fun i : κ × Fin D.N => D.weightsA i.1) (fun i o => reduceCoords (targetModulus i.1) (X i o))) ≤ E)
    (hDistBLe : dist yB (w.combinedApproximant (fun i : κ × Fin D.N => D.JB i.1) X) ≤ E)
    (hΦ₁ : w.PathApproximation (partitionValue w.W fun o i => highResidues (targetModulus i.1) (D.v' i.1) (X i o)) R B₁ δ)
    (hΦ₂ : w.PathApproximation (partitionValue w.W fun o i => lowOuterResidues w.m0 (D.M i.1) D.v₁ (targetModulus i.1) (X i o)) R B₁ δ)
    (hDataZ : Uniform2 fun o => ((fun i => X i o), Z o))
    (hPolarProps : InFixedPolar ŷ ∧ ŷ.mean2 = 0 ∧ Invariant2 (fun o i => X i o) ŷ) (hDistLeE2 : dist (D.compositeApproximant X) ŷ ≤ E₀)
    (hS : InFixedPolar basePoint6 ∧ basePoint6.mean2 = 0 ∧ Invariant2 Z basePoint6)
    (hSApprox2 : ∃ S₁ : w.W.M.F, w.IsRat S₁ (22 * R + 56) (2 * B + 2 * B₁ + 100 * w.supportedSet * R * Real.log (100 * R / δ)) ∧
      FinitelySupported S₁ ∧ dist S₁ basePoint6 ≤ κ')
    (hFa : ∃ f : w.W.M.F, w.IsRat f (22 * R + 56) B₂ ∧ FinitelySupported f ∧ dist f (ρ.toNNReal • D.jointPartitionElement X) ≤ κ')
    (hcap : ∀ p ∈ D.Ps, (w.stageFactor p).b (ŷ ⊞₂ basePoint6) ((D.ν X).n p) ≤
      ∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + Real.log (Nat.card (D.ResiduePair i.1)) + 3 * D.g.η) +
        200 * D.sc.n * Real.log (D.g.β * D.innerScale.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
      D.g.β / D.innerScale.T)
    (hip : pairing2 (ŷ ⊞₂ basePoint6) (D.jointPartitionElement X) ≤ ∑ i : κ × Fin D.N, Real.log (Nat.card (D.ResiduePair i.1)) +
      Fintype.card κ * D.N / D.innerScale.T)
    (hNormSqLe7 : norm2 (ŷ ⊞₂ basePoint6) ^ 2 ≤ D.innerScale.T ^ 9)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hκ : 0 < κ')
    (hKappaLeOne : κ' ≤ 1) (hρ : 0 < ρ) (hE : 0 ≤ E) (hErrorNonneg12 : 0 ≤ E₀) :
    let R' := 22 * R + 56
    let B' := 2 * B + 2 * B₁ + 100 * w.supportedSet * R * Real.log (100 * R / δ)
    let nuVal := w.supportWeight (D.ν X)
    0 ≤ U₁ + U₂ + 2 * B₁ + B₂ + 100 * w.supportedSet * R * Real.log (100 * R / δ) + 30 * δ * nuVal +
      ∑ p ∈ D.Ps, w.logPrimeWeight p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) +
        200 * D.sc.n * Real.log (D.g.β * D.innerScale.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
        D.g.β / D.innerScale.T) +
      ∑ p ∈ D.P₂, w.logPrimeWeight p * (D.a₂ * (Fintype.card κ * D.N / D.innerScale.T + D.innerScale.T ^ 9 / (2 * ρ))) +
      100 * w.supportedSet ^ 3 * R' * Real.log (100 * w.supportedSet * R' * (B' + B₂ + 3) / κ') ^ 2 +
      10 * w.supportedSet * (2 * E + 30 * δ + E₀ + κ') * nuVal := by
  dsimp only
  have hXLoc : Loc (fun o (i : κ × Fin D.N) => X i o) := hX.1
  have hXIndepZ : Indep (fun o (i : κ × Fin D.N) => X i o) Z := Uniform2.linear_independent_of_cover hDataZ
  have hFirstZero : (partitionValue w.W fun o (i : κ × Fin D.N) => highResidues (targetModulus i.1) (D.v' i.1) (X i o)).mean2 = 0 :=
    (w.W.degree_norm_embed (partitionPath_isAdapted (hXLoc.comp fun x (i : κ × Fin D.N) => highResidues (targetModulus i.1) (D.v' i.1) (x i)))).1
  have hSecondZero : (partitionValue w.W fun o (i : κ × Fin D.N) => lowOuterResidues w.m0 (D.M i.1) D.v₁ (targetModulus i.1) (X i o)).mean2 = 0 :=
    (w.W.degree_norm_embed (partitionPath_isAdapted (hXLoc.comp fun x (i : κ × Fin D.N) => lowOuterResidues w.m0 (D.M i.1) D.v₁ (targetModulus i.1) (x i)))).1
  obtain ⟨y, hyR, hyDist, hyU⟩ := admissibleDefect.grid_box_weighted_degree_le w (D.ν X) hyA hRatB hAdjustedDALe hAdjustedDBLe hDistALe hDistBLe hFirstZero hSecondZero hΦ₁ hΦ₂ hR hδ hδ1
  have hDistHatLe : dist y ŷ ≤ 2 * E + 30 * δ + E₀ := by
    have h1 : dist y (D.compositeApproximant X) ≤ 2 * E + 30 * δ := hyDist
    linarith [dist_triangle y (D.compositeApproximant X) ŷ]
  have hBoxParamNonneg : 0 ≤ w.supportedSet := by linarith [w.reduction8.hundred]
  have hLogNonneg : 0 ≤ Real.log (100 * R / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ]; nlinarith)
  have hB' : 0 ≤ 2 * B + 2 * B₁ + 100 * w.supportedSet * R * Real.log (100 * R / δ) := by
    have : 0 ≤ 100 * w.supportedSet * R * Real.log (100 * R / δ) := by
      have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 100) hBoxParamNonneg) (by linarith : (0:ℝ) ≤ R)) hLogNonneg
      exact this
    linarith
  have hwt : ∀ p : Place2 L, 0 ≤ w.logPrimeWeight p := fun p =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.prop.one_lt.le)) (Nat.cast_nonneg _)
  have ha₂ : 0 ≤ D.a₂ :=
    le_trans (div_nonneg D.g.beta_pos.le (by linarith [D.sc.hundred_le_T])) D.hATwoLower
  have hsupp : (D.ν X).supp = D.Ps ∪ D.P₂ := localPointOfFamily_supp _ _
  have hn : ∀ p ∈ (D.ν X).supp, (D.ν X).n p = (w.stageFactor p).nu2 (D.primeComponent X p) := fun p hp =>
    localPointOfFamily_apply _ (hsupp ▸ hp)
  have hP₂ : ∀ p ∈ D.P₂, D.primeComponent X p = D.a₂.toNNReal • D.jointPartitionElement X := fun p hp => by
    have hp' : p ∉ D.Ps := Finset.disjoint_right.mp D.disjoint_primes hp
    simp only [CompositeModulusData.primeComponent, if_neg hp']
  obtain ⟨hF0, hSecond, hThird⟩ := D.boundedGraph_properties hX
  have hyf : FinitelySupported y := Ext.isFiniteBasic.finitely_supported hyR.fin
  have key := admissibleDefect.barrier_sum_nonneg w.toLocalExpansionData w.reduction8 hXLoc hXIndepZ.2.1 hXIndepZ (D.ν X) D.disjoint_primes hsupp (D.primeComponent X) hn
    (fun p _ => ⟨D.primeComponent_inFixedPolar hX p, D.primeComponent_regular hX p, D.primeComponent_fixedByStabilizer hX p⟩) hP₂ hF0 hSecond hThird le_rfl hyR hyf hDistHatLe
    hPolarProps.1 hPolarProps.2.1 hPolarProps.2.2 hyU hS.1 hS.2.1 hS.2.2 hSApprox2 hFa (by linarith) hB' hB₂ (by linarith) hκ hKappaLeOne
    (Real.toNNReal_pos.mpr hρ)
  rw [Real.coe_toNNReal _ ha₂, Real.coe_toNNReal _ hρ.le] at key
  have h1 : ∑ p ∈ D.Ps, w.logPrimeWeight p * (w.stageFactor p).b (ŷ ⊞₂ basePoint6) ((D.ν X).n p) ≤
      ∑ p ∈ D.Ps, w.logPrimeWeight p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) +
        Real.log (Nat.card (D.ResiduePair i.1)) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.innerScale.T) *
        (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.innerScale.T) :=
    Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hcap p hp) (hwt p)
  have h2 : ∑ p ∈ D.P₂, w.logPrimeWeight p * (D.a₂ * (pairing2 (ŷ ⊞₂ basePoint6) (D.jointPartitionElement X) + norm2 (ŷ ⊞₂ basePoint6) ^ 2 / (2 * ρ))) ≤
      ∑ p ∈ D.P₂, w.logPrimeWeight p * (D.a₂ * ((∑ i : κ × Fin D.N, Real.log (Nat.card (D.ResiduePair i.1)) +
        Fintype.card κ * D.N / D.innerScale.T) + D.innerScale.T ^ 9 / (2 * ρ))) := by
    refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ha₂) (hwt p)
    have := div_le_div_of_nonneg_right hNormSqLe7 (by positivity : (0:ℝ) ≤ 2 * ρ)
    linarith
  have h3 := D.weighted_log_card_le hX
  have h4 : ∑ p ∈ D.Ps ∪ D.P₂, w.logPrimeWeight p * ∑ i : κ × Fin D.N, D.hComm4 i.1 p * Real.log (Nat.card (D.ResiduePair i.1)) =
      ∑ p ∈ D.Ps, w.logPrimeWeight p * ∑ i : κ × Fin D.N, D.s i.1 p * Real.log (Nat.card (D.ResiduePair i.1)) +
      ∑ p ∈ D.P₂, w.logPrimeWeight p * (D.a₂ * ∑ i : κ × Fin D.N, Real.log (Nat.card (D.ResiduePair i.1))) := by
    rw [Finset.sum_union D.disjoint_primes]
    congr 1
    · refine Finset.sum_congr rfl fun p hp => ?_
      simp only [CompositeModulusData.hComm4, if_pos hp]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hp' : p ∉ D.Ps := Finset.disjoint_right.mp D.disjoint_primes hp
      simp only [CompositeModulusData.hComm4, if_neg hp', if_pos hp, Finset.mul_sum]
  have h5 : ∑ p ∈ D.Ps, w.logPrimeWeight p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) +
        Real.log (Nat.card (D.ResiduePair i.1)) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.innerScale.T) *
        (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.innerScale.T) =
      ∑ p ∈ D.Ps, w.logPrimeWeight p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) +
        200 * D.sc.n * Real.log (D.g.β * D.innerScale.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
        D.g.β / D.innerScale.T) +
      ∑ p ∈ D.Ps, w.logPrimeWeight p * ∑ i : κ × Fin D.N, D.s i.1 p * Real.log (Nat.card (D.ResiduePair i.1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← mul_add]
    congr 1
    rw [add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hSumP : ∑ p ∈ D.P₂, w.logPrimeWeight p * (D.a₂ * ((∑ i : κ × Fin D.N, Real.log (Nat.card (D.ResiduePair i.1)) +
        Fintype.card κ * D.N / D.innerScale.T) + D.innerScale.T ^ 9 / (2 * ρ))) =
      ∑ p ∈ D.P₂, w.logPrimeWeight p * (D.a₂ * (Fintype.card κ * D.N / D.innerScale.T + D.innerScale.T ^ 9 / (2 * ρ))) +
      ∑ p ∈ D.P₂, w.logPrimeWeight p * (D.a₂ * ∑ i : κ × Fin D.N, Real.log (Nat.card (D.ResiduePair i.1))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  linarith [key, h1, h2, h3, h4, h5, hSumP]

end CompositeModulusData
end ZeroEstimates.Field.Quantitative2
