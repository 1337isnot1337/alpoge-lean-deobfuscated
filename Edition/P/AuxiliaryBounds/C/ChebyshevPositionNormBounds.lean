/- Reading edition
Repeats the averaging and pairing bounds in the Chebyshev position setting, giving
explicit constant multiples of M² for digit sums, profile cones, orbit elements and the
averaged pairing minus the tangent defect.
-/

module
public import P.AuxiliaryBounds.C.ChebyshevGeneralPositionSetup
public import P.AuxiliaryBounds.L.LayeredDigitSumNormBounds
public import P.AuxiliaryBounds.D.DigitSumMidpointDistances
public import P.AuxiliaryBounds.P.PencilGeneratorChangeModP
public import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities
public import P.PrimeCoordinates.P.PAdicDigitsAndFinitaryLinearActions
public import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates
public import P.PrimeCoordinates.T.TransportedProjectiveLinePairs
public import P.Auxiliary.P.ProjectiveFiltrationLocalPairing
public import P.Auxiliary.G.GenericFibersOfProjectiveFiltrations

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

namespace NormBounds4

theorem expect_le_of_forall_le {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (B : ℝ) (h : ∀ i, f i ≤ B) :
    𝔼 i, f i ≤ B := by
  rw [Finset.expect_eq_sum_div_card, div_le_iff₀ (by exact_mod_cast Finset.univ_nonempty.card_pos)]
  calc ∑ i, f i ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _ => h i
    _ = B * (Finset.univ : Finset ι).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem abs_expect_le2 {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (B : ℝ) (h : ∀ i, |f i| ≤ B) :
    |𝔼 i, f i| ≤ B := by
  refine abs_le.2 ⟨?_, expect_le_of_forall_le f B fun i => (abs_le.1 (h i)).2⟩
  have := expect_le_of_forall_le (fun i => -f i) B fun i => by have := (abs_le.1 (h i)).1; linarith
  rw [Finset.expect_neg_distrib] at this
  linarith

theorem abs_localPairing_le (s : OnePoint (PrimeFieldClosure p)) (z : W.M.F) (w : FrobeniusProjectiveFiltration p W.M) : |ProjectiveFiltration.localPairing s z w| ≤ norm2 z * norm2 w := by
  have a := ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm w s z 0
  have b := ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm w s 0 z
  have hz : dist z (0 : W.M.F) = norm2 z := by
    rw [dist_comm]; simpa using dist_self_box (0 : W.M.F) z
  rw [ProjectiveFiltration.local_pairing_zero_left, sub_zero, hz] at a
  rw [ProjectiveFiltration.local_pairing_zero_left, zero_sub, dist_comm, hz] at b
  exact abs_le.2 ⟨by linarith, a⟩

end NormBounds4

open NormBounds4

namespace ChebyshevPositionData

variable (F : ChebyshevPositionData system n firstCoord secondCoord t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η errorTerm9 ζ)
include F

theorem omega_isDecreasingProfile : IsDecreasingProfile n om :=
  ZeroEstimates.Cone.MidpointGeometry.isDecreasingProfile_mono2 F.hyps.toBoundedStep (by
    have h1 := F.hyps.hNBound5
    have h2 : 0 < 1 / (2 * e) := by have := F.hyps.tPowInvPos; positivity
    exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith))

theorem norm_profileCone_le {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c)
    (ha4 : ∀ i μ, (a i μ : ℝ) ≤ 4 * M) (hCBound12 : ∀ i μ, (c i μ : ℝ) ≤ 4 * M) (s : OnePoint (ZMod p)) :
    norm2 (pairedCone system n a c firstCoord secondCoord s) ≤ 6 * M ^ 2 :=
  norm_layeredSum_pair_le system F.hw F.hM F.hn F.hnp ha hc ha4 hCBound12 (nondegenerate_shear F.exists_uniform_multiplier_of_lifts s).1

theorem step_profiles_le_four_mul_M (i : ℕ) (μ : ℝ) :
    (pS t lam e om n i μ : ℝ) ≤ 4 * M ∧ (qStep t lam e om n i μ : ℝ) ≤ 4 * M ∧
      (rStep t lam e om n i μ : ℝ) ≤ 4 * M ∧ (sStep t lam e om n i μ : ℝ) ≤ 4 * M := by
  have h := profiles_le_add F.hyps i μ
  have h1 := F.hSM; have h2 := F.hn; have h3 := F.hM
  exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2.1]⟩

theorem norm_digitPairSum_le : norm2 (digitPairSum system n om firstCoord secondCoord) ≤ 6 * M ^ 2 := by
  have hb : ∀ i μ, (om i μ : ℝ) ≤ 4 * M := fun i μ => by
    have := F.hyps.omega_le i μ; linarith [F.hSM, F.hM]
  exact norm_layeredSum_pair_le system F.hw F.hM F.hn F.hnp F.omega_isDecreasingProfile F.omega_isDecreasingProfile hb hb F.exists_uniform_multiplier_of_lifts

theorem norm_indexElement_eq : norm2 (indexElement W I₀) = norm2 (partitionValue W (restrictTo I₀)) := by
  have h1 := (indexElement_moments_and_norm_sq (W := W) I₀).2
  have h2 := normFromZero_partitionElement_sq (W := W) (Locality.loc_restrict I₀)
  exact (sq_eq_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1 (h1.trans h2.symm)

theorem normFromZero_smul_le (v : ℤ) (g : RenamingGroup) :
    norm2 (t.toNNReal • ((digitPairSum system n om firstCoord secondCoord ⊞₂ partitionValue W (shiftedDigitCombination Y N' v)) ⊞₂
      (1 / 2 + e.toNNReal) • (g • indexElement W I₀))) ≤ 8 * t * M ^ 2 := by
  have hScalarCondition : 0 ≤ t := F.hyps.t_pos.le
  rw [normOf_smul, Real.coe_toNNReal _ hScalarCondition]
  have h1 := AuxiliaryTheory.PrimeCoordinates.ForwardStep.norm_box_le_add (digitPairSum system n om firstCoord secondCoord ⊞₂ partitionValue W (shiftedDigitCombination Y N' v))
    ((1 / 2 + e.toNNReal) • (g • indexElement W I₀))
  have h2 := AuxiliaryTheory.PrimeCoordinates.ForwardStep.norm_box_le_add (digitPairSum system n om firstCoord secondCoord) (partitionValue W (shiftedDigitCombination Y N' v))
  rw [normOf_smul, Pigeonhole2.norm_from_zero_smul_renaming, F.norm_indexElement_eq] at h1
  have h3 := F.norm_digitPairSum_le
  have h4 := F.normLeM v
  have h5 := F.hNormBound23
  have hM := F.hM
  have hθ : ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) ≤ 3 / 4 := by
    have := F.hyps.power_bound
    push_cast
    rw [Real.coe_toNNReal']
    have : max e 0 ≤ 1 / 4 := max_le this (by norm_num)
    linarith
  have hCoefNonneg : (0 : ℝ) ≤ ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hT : 0 ≤ norm2 (partitionValue W (restrictTo I₀)) := normOf_nonneg _
  have hScaledLe : ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) * norm2 (partitionValue W (restrictTo I₀)) ≤ M := by
    nlinarith
  have hSqLower3 : M ≤ M ^ 2 := by nlinarith
  have : norm2 ((digitPairSum system n om firstCoord secondCoord ⊞₂ partitionValue W (shiftedDigitCombination Y N' v)) ⊞₂
      (1 / 2 + e.toNNReal) • (g • indexElement W I₀)) ≤ 8 * M ^ 2 := by linarith
  nlinarith

theorem norm_eta_le : norm2 F.T.β.η ≤ 7 * M ^ 2 := by
  have hs := F.T.β.dist_le4 ((0 : ZMod p) : OnePoint (ZMod p))
  have h1 := ProjectiveFiltration.normFromZero_genericFiber F.T.β.η (embed2 (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p)))
  have h2 := AuxiliaryTheory.PrimeCoordinates.ForwardStep.norm_le_norm_add_dist
    (F.T.β.η.eval2 (embed2 (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p))))
    (pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord ((0 : ZMod p) : OnePoint (ZMod p)))
  have hst := first_profiles_decreasing F.hyps
  have h3 := F.norm_profileCone_le hst.1 hst.2.1 (fun i μ => (F.step_profiles_le_four_mul_M i μ).1) (fun i μ => (F.step_profiles_le_four_mul_M i μ).2.1)
    ((0 : ZMod p) : OnePoint (ZMod p))
  have hε : ε₁ ≤ 1 := by
    have := F.hErrorLeDeltaSq; have := F.hδ1; have := F.hη; have := F.hErrorTermNonneg3; linarith
  have hM := F.hM
  have hSqLower3 : 1 ≤ M ^ 2 := by nlinarith
  rw [h1] at h2
  linarith

theorem norm_smul_profileCone_le (s : OnePoint (ZMod p)) :
    norm2 (t.toNNReal • pairedCone system n (rStep t lam e om n) (sStep t lam e om n) firstCoord secondCoord s) ≤ 6 * t * M ^ 2 := by
  have hScalarCondition : 0 ≤ t := F.hyps.t_pos.le
  have hst := first_profiles_decreasing F.hyps
  have h := F.norm_profileCone_le hst.2.2.1 hst.2.2.2 (fun i μ => (F.step_profiles_le_four_mul_M i μ).2.2.1)
    (fun i μ => (F.step_profiles_le_four_mul_M i μ).2.2.2) s
  rw [normOf_smul, Real.coe_toNNReal _ hScalarCondition]
  nlinarith

theorem abs_tangentDefect_le (s : OnePoint (PrimeFieldClosure p)) (w : FrobeniusProjectiveFiltration p W.M) :
    |tangentDefect system n firstCoord secondCoord t lam e om F.T.β.η s w| ≤ 13 * t * M ^ 2 * norm2 w := by
  have hScalarCondition : 0 ≤ t := F.hyps.t_pos.le
  unfold tangentDefect
  have h1 := abs_localPairing_le s (t.toNNReal • pairedCone system n (rStep t lam e om n) (sStep t lam e om n) firstCoord secondCoord
    (Function.invFun (embed2 (K := PrimeFieldClosure p) p) s)) w
  have h2 := F.norm_smul_profileCone_le (Function.invFun (embed2 (K := PrimeFieldClosure p) p) s)
  have h3 := abs_inner_le_norm_mul_norm F.T.β.η w
  have h4 := F.norm_eta_le
  have hw := normOf_nonneg w
  have h5 : norm2 (t.toNNReal • pairedCone system n (rStep t lam e om n) (sStep t lam e om n) firstCoord secondCoord
      (Function.invFun (embed2 (K := PrimeFieldClosure p) p) s)) * norm2 w ≤ 6 * t * M ^ 2 * norm2 w :=
    mul_le_mul_of_nonneg_right h2 hw
  have h6 : |t * pairing2 F.T.β.η w| ≤ 7 * t * M ^ 2 * norm2 w := by
    rw [abs_mul, abs_of_nonneg hScalarCondition]
    calc t * |pairing2 F.T.β.η w| ≤ t * (norm2 F.T.β.η * norm2 w) := mul_le_mul_of_nonneg_left h3 hScalarCondition
      _ ≤ t * (7 * M ^ 2 * norm2 w) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hw) hScalarCondition
      _ = 7 * t * M ^ 2 * norm2 w := by ring
  calc _ ≤ |ProjectiveFiltration.localPairing s (t.toNNReal • pairedCone system n (rStep t lam e om n) (sStep t lam e om n) firstCoord secondCoord
        (Function.invFun (embed2 (K := PrimeFieldClosure p) p) s)) w| + |t * pairing2 F.T.β.η w| := abs_sub _ _
    _ ≤ 13 * t * M ^ 2 * norm2 w := by linarith

end ChebyshevPositionData

theorem norm_orbitFieldElement_le (F : ChebyshevPositionData system n firstCoord secondCoord t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η errorTerm9 ζ)
    (θ : (Bool × Fin H') × G) : norm2 (orbitFieldElement system n om firstCoord secondCoord t e Y N' H' I₀ G θ) ≤ 8 * t * M ^ 2 := by
  unfold orbitFieldElement
  exact F.normFromZero_smul_le _ _

theorem tangentDefect_sub_le_dist (F : ChebyshevPositionData system n firstCoord secondCoord t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η errorTerm9 ζ)
    (s : OnePoint (PrimeFieldClosure p)) (w w' : FrobeniusProjectiveFiltration p W.M) :
    tangentDefect system n firstCoord secondCoord t lam e om F.T.β.η s w - tangentDefect system n firstCoord secondCoord t lam e om F.T.β.η s w' ≤
      13 * t * M ^ 2 * dist w w' := by
  unfold tangentDefect
  have hScalarCondition : 0 ≤ t := F.hyps.t_pos.le
  have h1 := ProjectiveFiltration.local_pairing_sub_le_norm_mul_dist w w' s (t.toNNReal • pairedCone system n (rStep t lam e om n) (sStep t lam e om n) firstCoord secondCoord
    (Function.invFun (embed2 (K := PrimeFieldClosure p) p) s))
  have h2 := F.norm_smul_profileCone_le (Function.invFun (embed2 (K := PrimeFieldClosure p) p) s)
  have h3 := inner_sub_le_norm_mul_dist F.T.β.η w' w
  have h4 := F.norm_eta_le
  have hd : 0 ≤ dist w w' := dist_nonneg
  rw [dist_comm] at h3
  have h5 := mul_le_mul_of_nonneg_right h2 hd
  have h6 : t * (norm2 F.T.β.η * dist w w') ≤ t * (7 * M ^ 2 * dist w w') :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hd) hScalarCondition
  have h7 : t * (pairing2 F.T.β.η w' - pairing2 F.T.β.η w) ≤ t * (norm2 F.T.β.η * dist w w') :=
    mul_le_mul_of_nonneg_left h3 hScalarCondition
  nlinarith

open Classical in
theorem expect_pairing_sub_defect_le [NeZero H'] (F : ChebyshevPositionData system n firstCoord secondCoord t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η errorTerm9 ζ)
    (w : FrobeniusProjectiveFiltration p W.M) (hw : norm2 w ≤ k * (8 * t * M ^ 2)) (A' : Set (OnePoint (PrimeFieldClosure p)))
    (hA' : A' ⊆ excludedProjectivePoints p H' k) :
    (𝔼 θ : (Bool × Fin H') × G, if orbitPoint5 p Y H' G θ ∈ A' then
        ProjectiveFiltration.localPairing (orbitPoint5 p Y H' G θ) (orbitFieldElement system n om firstCoord secondCoord t e Y N' H' I₀ G θ) w -
          tangentDefect system n firstCoord secondCoord t lam e om F.T.β.η (orbitPoint5 p Y H' G θ) w else 0) ≤
      10 ^ 4 * t * lam * M ^ 4 * (δ + ζ) := by
  have hScalarCondition : 0 ≤ t := F.hyps.t_pos.le
  have hM := F.hM
  have hwn := normOf_nonneg w
  set f : ℤ → ℝ := fun v => if embed2 (K := PrimeFieldClosure p) p (((v : ZMod p) : OnePoint (ZMod p))) ∈ A' then
      shiftedAveragedPairing I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
          (digitPairSum system n om firstCoord secondCoord ⊞₂ partitionValue W (shiftedDigitCombination Y N' v)) -
        tangentDefect system n firstCoord secondCoord t lam e om F.T.β.η (embed2 (K := PrimeFieldClosure p) p ((v : ZMod p) : OnePoint (ZMod p))) w
      else 0 with hf
  have hExpectationBound : (𝔼 θ : (Bool × Fin H') × G, if orbitPoint5 p Y H' G θ ∈ A' then
        ProjectiveFiltration.localPairing (orbitPoint5 p Y H' G θ) (orbitFieldElement system n om firstCoord secondCoord t e Y N' H' I₀ G θ) w -
          tangentDefect system n firstCoord secondCoord t lam e om F.T.β.η (orbitPoint5 p Y H' G θ) w else 0) =
      𝔼 x : Bool × Fin H', f (Branching.branchSpace Y H' x) := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
    refine Finset.expect_congr rfl fun x _ => ?_
    simp only [hf, orbitPoint5, orbitFieldElement, shiftedAveragedPairing]
    by_cases h : embed2 (K := PrimeFieldClosure p) p ((((Branching.branchSpace Y H' x : ℤ)) : ZMod p) : OnePoint (ZMod p)) ∈ A'
    · simp only [h, ↓reduceIte]
      rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
    · simp [h]
  have hAbsFBound : ∀ v, |f v| ≤ 21 * t * M ^ 2 * norm2 w := by
    intro v
    simp only [hf]
    split_ifs
    · have h1 : |shiftedAveragedPairing I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
          (digitPairSum system n om firstCoord secondCoord ⊞₂ partitionValue W (shiftedDigitCombination Y N' v))| ≤ 8 * t * M ^ 2 * norm2 w := by
        unfold shiftedAveragedPairing
        refine abs_expect_le2 _ _ fun g => (abs_localPairing_le _ _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (F.normFromZero_smul_le v g) hwn
      have h2 := F.abs_tangentDefect_le (embed2 (K := PrimeFieldClosure p) p ((v : ZMod p) : OnePoint (ZMod p))) w
      calc _ ≤ _ := abs_sub _ _
        _ ≤ 21 * t * M ^ 2 * norm2 w := by linarith
    · simp only [abs_zero]; positivity
  have hAverageEstimate := Branching.expect_pair_le_expect_add (H := Y) (H' := H') (p := p) (f := f) hAbsFBound F.hYLeP
    (by rw [Nat.cast_sub F.hYLeP]; exact F.hPrimeGapLe)
  have hsq : √(errorTerm9 + 2 * η + ε₁) ≤ δ := by
    calc √(errorTerm9 + 2 * η + ε₁) ≤ √(δ ^ 2) := Real.sqrt_le_sqrt F.hErrorLeDeltaSq
      _ = δ := Real.sqrt_sq F.hDeltaNonneg
  have hPLeYAddHPrime : p ≤ Y + H' := by
    have h1 := F.hPrimeGapLe
    have h2 : ζ * H' ≤ H' := mul_le_of_le_one_left (Nat.cast_nonneg _) F.hζ
    exact_mod_cast (show (p : ℝ) ≤ Y + H' by linarith)
  have hYLeP := F.hYLeP
  have hPairAverageBound : ∀ j : Fin H', (f ((j : ℤ) + 1) + f ((j : ℤ) + 1 + p)) / 2 ≤
      t * norm2 w * (100 * M ^ 2 * δ) := by
    intro j
    have hj := j.isLt
    have hCastAddPEq : ((((j : ℤ) + 1 + p : ℤ) : ZMod p) : OnePoint (ZMod p)) =
        ((((j : ℤ) + 1 : ℤ) : ZMod p) : OnePoint (ZMod p)) := by
      push_cast; simp
    simp only [hf, hCastAddPEq]
    split_ifs with h
    · obtain ⟨c, hc, hcb, -⟩ := hA' h
      have hvc : (((j : ℤ) + 1 : ℤ) : ZMod p) = c := by
        have := (embed2 (K := PrimeFieldClosure p) p).injective hc
        exact_mod_cast this
      have hs : ((((j : ℤ) + 1 : ℤ) : ZMod p) : OnePoint (ZMod p)) ∉ liftResidueSet p H' k := by
        intro hm
        simp only [liftResidueSet, Finset.mem_image] at hm
        obtain ⟨c', hc', he⟩ := hm
        have : c' = (((j : ℤ) + 1 : ℤ) : ZMod p) := by exact_mod_cast he
        exact hcb (hvc ▸ this ▸ hc')
      have hv1 : |((j : ℤ) + 1)| ≤ H' := abs_le.2 ⟨by omega, by omega⟩
      have hShiftDistBound : |((j : ℤ) + 1) + p - Y| ≤ 2 * H' := abs_le.2 ⟨by omega, by omega⟩
      have edge := (F.edges ((j : ℤ) + 1) hv1 hShiftDistBound).some
      have hnl := branchSpace_le_of_first_row_proportional system F.hw F.hyps F.exists_uniform_multiplier_of_lifts F.T F.hDeltaNonneg10 F.hM F.hn F.hnp F.hSM F.ht hs edge F.hη F.hErrorTermNonneg3
        (by linarith [F.hErrorLeDeltaSq, F.hδ1]) F.hH le_rfl F.hG w F.hNormBound23 (F.hpr _)
      rw [digitSum_shift_boxAdd_eq system F.exists_uniform_multiplier_of_lifts F.omega_isDecreasingProfile, digitSum_shift_boxAdd_eq system F.exists_uniform_multiplier_of_lifts F.omega_isDecreasingProfile] at hnl
      have hb : t * norm2 w * (100 * M ^ 2 * √(errorTerm9 + 2 * η + ε₁)) ≤ t * norm2 w * (100 * M ^ 2 * δ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
      simp only [tangentDefect, ImportedGap.invFun_projective_embedding]
      simp only [digitPairSum] at hnl ⊢
      linarith
    · simp only [add_zero, zero_div]
      have := F.hDeltaNonneg
      positivity
  have hj := expect_le_of_forall_le _ _ hPairAverageBound
  have hX : t * norm2 w ≤ 8 * t * lam * M ^ 2 := by
    rw [F.hyps.hLamEq7]
    calc t * norm2 w ≤ t * (k * (8 * t * M ^ 2)) := mul_le_mul_of_nonneg_left hw hScalarCondition
      _ = 8 * t * (k * t) * M ^ 2 := by ring
  have hLamNonneg : 0 ≤ lam := by rw [F.hyps.hLamEq7]; positivity
  have hDeltaNonneg := F.hDeltaNonneg
  have hParameterBound8 := F.hParameterBound8
  have hA : 0 ≤ 100 * M ^ 2 * δ := by positivity
  have hB : 0 ≤ 21 * M ^ 2 * ζ := by positivity
  have h1 : t * norm2 w * (100 * M ^ 2 * δ) ≤ 8 * t * lam * M ^ 2 * (100 * M ^ 2 * δ) :=
    mul_le_mul_of_nonneg_right hX hA
  have h2 : 21 * t * M ^ 2 * norm2 w * ζ ≤ 8 * t * lam * M ^ 2 * (21 * M ^ 2 * ζ) := by
    calc 21 * t * M ^ 2 * norm2 w * ζ = t * norm2 w * (21 * M ^ 2 * ζ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hX hB
  have h3 : 0 ≤ t * lam * M ^ 4 * δ := by positivity
  have h4 : 0 ≤ t * lam * M ^ 4 * ζ := by positivity
  rw [hExpectationBound]
  nlinarith

end ZeroEstimates
