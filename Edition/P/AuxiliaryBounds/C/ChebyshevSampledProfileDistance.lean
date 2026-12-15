/- Reading edition
Bounds the distance between sampled projective limits and layered profile targets
pointwise and in expectation, with errors controlled by δ, ζ, 1/k, 1/t and k³/H′.
-/

module
public import P.AuxiliaryBounds.C.ChebyshevOrbitEnergyBound
public import P.ZeroEstimates.S.SupportFiberLimitStabilityBound
public import P.AuxiliaryBounds.P.ProjectiveFiberDigitEstimate
public import P.AuxiliaryBounds.O.OrbitFieldElementApproximation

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

theorem fiber_dist_sq_le_of_good (F : ChebyshevPositionData system n firstCoord secondCoord t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η errorTerm9 ζ)
    (x : Fin k → (Bool × Fin H') × G) (hx : IsInjectiveInSet (orbitPoint5 p Y H' G) (excludedProjectivePoints p H' k) x) :
    dist (lam.toNNReal⁻¹ • (sampledProjectiveLimit p (orbitPoint5 p Y H' G) (orbitFieldElement system n om firstCoord secondCoord t e Y N' H' I₀ G) x).eval2
        ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) (layeredDigitSum system n (boundedXProfile t lam e om) firstCoord ⊞₂ layeredDigitSum system n (sideLengthProfile e om) secondCoord) ^ 2 ≤
      2 * lam⁻¹ ^ 2 * (norm2 (sampledProjectiveLimit p (orbitPoint5 p Y H' G) (orbitFieldElement system n om firstCoord secondCoord t e Y N' H' I₀ G) x) ^ 2 -
        lam ^ 2 * (blockMinGram p n (boundedXProfile t lam e om) (boundedXProfile t lam e om) + blockMinGram p n (sideLengthProfile e om) (sideLengthProfile e om))) +
      1440 * M ^ 4 * (η + ε₁) := by
  classical
  obtain ⟨hinj, -⟩ := hx
  have hLiftCondition := F.hLiftCondition
  let c : Fin k → OnePoint (ZMod p) := fun j => (((Branching.branchSpace Y H' (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))
  have hc : ∀ j, orbitPoint5 p Y H' G (x j) = embed2 (K := PrimeFieldClosure p) p (c j) := fun j => rfl
  have hCInjective : Function.Injective c := fun i j h => hinj (by simp only [Function.comp, hc, h])
  let N : Finset (OnePoint (ZMod p)) := Finset.univ.image c
  let jx : OnePoint (ZMod p) → Fin k := fun u => if h : ∃ j, c j = u then h.choose else ⟨0, by omega⟩
  have hJxLeftInverse : ∀ j, jx (c j) = j := fun j => by
    have h : ∃ j', c j' = c j := ⟨j, rfl⟩
    simp only [jx, dif_pos h]
    exact hCInjective h.choose_spec
  have hJxRightInverseOnN : ∀ u ∈ N, c (jx u) = u := by
    intro u hu
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu
    rw [hJxLeftInverse]
  let z : OnePoint (ZMod p) → W.M.F := fun u => orbitFieldElement system n om firstCoord secondCoord t e Y N' H' I₀ G (x (jx u))
  let L : OnePoint (ZMod p) → SampleDomain → ZMod (p ^ n) :=
    fun u o => firstCoord o + ((Branching.branchSpace Y H' (x (jx u)).1 : ℤ) : ZMod (p ^ n)) * secondCoord o
  let y : OnePoint (ZMod p) → W.M.F := fun u => (exists_fixed_orbit_approx F (x (jx u))).choose
  let B : OnePoint (ZMod p) → SignedDigitExpansion := fun u => ⟨((x (jx u)).2 : RenamingGroup), I₀⟩
  have hFiberEstimate3 : ∀ s, (sampledProjectiveLimit p (orbitPoint5 p Y H' G) (orbitFieldElement system n om firstCoord secondCoord t e Y N' H' I₀ G) x).eval2 s =
      (hEval6 N z).eval2 s := by
    intro s
    unfold sampledProjectiveLimit hEval6
    rw [generic_fiber_projective_limit, generic_fiber_projective_limit]
    have hMapNEqImage : N.map (embed2 (K := PrimeFieldClosure p) p) = Finset.univ.image (orbitPoint5 p Y H' G ∘ x) := by
      rw [Finset.map_eq_image, Finset.image_image]
      rfl
    rw [hMapNEqImage]
    apply supportFiberLimit_congr
    intro v hVMemImage
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hVMemImage
    have h : ∃ j', orbitPoint5 p Y H' G (x j') = (orbitPoint5 p Y H' G ∘ x) j := ⟨j, rfl⟩
    have hj' : h.choose = j := hinj h.choose_spec
    rw [dif_pos h, hj']
    simp only [Function.comp, hc, Function.leftInverse_invFun (embed2 (K := PrimeFieldClosure p) p).injective (c j), z, hJxLeftInverse]
  have hNormFromZeroEq : norm2 (sampledProjectiveLimit p (orbitPoint5 p Y H' G) (orbitFieldElement system n om firstCoord secondCoord t e Y N' H' I₀ G) x) = norm2 (hEval6 N z) := by
    rw [← ProjectiveFiltration.normFromZero_genericFiber _ ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), ← ProjectiveFiltration.normFromZero_genericFiber (hEval6 N z) ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)),
      hFiberEstimate3]
  have hN : N.card = k := by
    rw [Finset.card_image_of_injective _ hCInjective]
    simp
  have hPLeYAddHPrime : p ≤ Y + H' := by
    have h1 : (p : ℝ) ≤ Y + H' := by
      have := mul_le_mul_of_nonneg_right F.hζ (Nat.cast_nonneg (α := ℝ) H')
      linarith [F.hPrimeGapLe]
    exact_mod_cast h1
  have hNN : Disjoint N (liftResidueSet p H' k) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hu'
    have hBEqCast : b = ((Branching.branchSpace Y H' (x j).1 : ℤ) : ZMod p) := OnePoint.coe_injective hbe
    exact Branching.sample_residue_not_mem_reserved_block F.hYLeP hPLeYAddHPrime F.hPLower7 (x j).1 (hBEqCast ▸ hb)
  have hF : ∀ u ∈ N, IsAdaptedProjectiveBasis firstCoord secondCoord u (L u) ((fun _ => secondCoord) u) := by
    intro u hu
    have := relation_of_integer_shift firstCoord secondCoord (Branching.branchSpace Y H' (x (jx u)).1)
    rwa [show (((Branching.branchSpace Y H' (x (jx u)).1 : ℤ) : ZMod p) : OnePoint (ZMod p)) = u from hJxRightInverseOnN u hu] at this
  have hy : ∀ u ∈ N, FixedByFiniteCoordStabilizer (y u) := fun u _ => (exists_fixed_orbit_approx F (x (jx u))).choose_spec.1
  have hz : ∀ u ∈ N, dist (z u) (t.toNNReal • (((layeredDigitSum system n (truncatedProfile om n) (L u) ⊞₂
      layeredDigitSum system n om ((fun _ => secondCoord) u)) ⊞₂ y u) ⊞₂ (ExceptionRate.exceptionRateNNReal e).toNNReal • (B u).neg2 W)) ≤ t * η :=
    fun u _ => (exists_fixed_orbit_approx F (x (jx u))).choose_spec.2
  have hEtaLeOne : η ≤ 1 := by linarith [F.hErrorLeDeltaSq, F.hδ1, F.hη, F.hErrorTermNonneg3, F.hKLower10, F.hDeltaNonneg10]
  have hε₀ : 0 ≤ ε₁ := F.hKLower10.trans F.hDeltaNonneg10
  have hε₁ : ε₁ ≤ 1 := by linarith [F.hErrorLeDeltaSq, F.hδ1, F.hη, F.hErrorTermNonneg3]
  have hFourthPowBound3 : 1 ≤ 36 * M ^ 4 := by have := one_le_pow₀ (n := 4) F.hM; linarith
  have hl := dyadic_scaled_error_le_neg_rpow system F.hyps F.exists_uniform_multiplier_of_lifts F.T hN hNN L (fun _ => secondCoord) hF y hy B z F.hη hEtaLeOne hz (M := 36 * M ^ 4) hFourthPowBound3
    (blockMinGram_profiles_le F) hε₀ hε₁ F.hKLower10 F.hDeltaNonneg10
  rw [projEmbedding_zero, pairedCone_at_zero, ← hFiberEstimate3, ← hNormFromZeroEq] at hl
  have hLamLowerBound : 0 < lam := by
    rw [F.hyps.hLamEq7]
    have := F.hyps.t_pos
    have : (1 : ℝ) ≤ k := by exact_mod_cast F.hyps.k_pos
    positivity
  have hLamNNRealNeZero : lam.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hLamLowerBound).ne'
  have hP : layeredDigitSum system n (boundedXProfile t lam e om) firstCoord ⊞₂ layeredDigitSum system n (sideLengthProfile e om) secondCoord =
      lam.toNNReal⁻¹ • (lam.toNNReal • (layeredDigitSum system n (boundedXProfile t lam e om) firstCoord ⊞₂ layeredDigitSum system n (sideLengthProfile e om) secondCoord)) := by
    rw [smul_smul, inv_mul_cancel₀ hLamNNRealNeZero, one_smul]
  rw [hP, MetricCone.dist_smul_smul, NNReal.coe_inv, Real.coe_toNNReal _ hLamLowerBound.le]
  have hScaleAux24 : lam⁻¹ ^ 2 * lam ^ 2 = 1 := by field_simp
  calc (lam⁻¹ * dist _ _) ^ 2 = lam⁻¹ ^ 2 * dist ((sampledProjectiveLimit p (orbitPoint5 p Y H' G)
        (orbitFieldElement system n om firstCoord secondCoord t e Y N' H' I₀ G) x).eval2 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)))
        (lam.toNNReal • (layeredDigitSum system n (boundedXProfile t lam e om) firstCoord ⊞₂ layeredDigitSum system n (sideLengthProfile e om) secondCoord)) ^ 2 := by ring
    _ ≤ lam⁻¹ ^ 2 * (2 * (norm2 (sampledProjectiveLimit p (orbitPoint5 p Y H' G) (orbitFieldElement system n om firstCoord secondCoord t e Y N' H' I₀ G) x) ^ 2 -
        lam ^ 2 * (blockMinGram p n (boundedXProfile t lam e om) (boundedXProfile t lam e om) + blockMinGram p n (sideLengthProfile e om) (sideLengthProfile e om))) +
        40 * lam ^ 2 * (36 * M ^ 4) * (η + ε₁)) := by gcongr
    _ = _ := by linear_combination (1440 * M ^ 4 * (η + ε₁)) * hScaleAux24

open Classical in
theorem expected_fiber_dist_sq_le [NeZero H'] (F : ChebyshevPositionData system n firstCoord secondCoord t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η errorTerm9 ζ) :
    (𝔼 x : Fin k → (Bool × Fin H') × G, if IsInjectiveInSet (orbitPoint5 p Y H' G) (excludedProjectivePoints p H' k) x then
        dist (lam.toNNReal⁻¹ • (sampledProjectiveLimit p (orbitPoint5 p Y H' G) (orbitFieldElement system n om firstCoord secondCoord t e Y N' H' I₀ G) x).eval2 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)))
          (layeredDigitSum system n (boundedXProfile t lam e om) firstCoord ⊞₂ layeredDigitSum system n (sideLengthProfile e om) secondCoord) ^ 2 else 0) ≤
      10 ^ 6 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H') := by
  have hLiftCondition := F.hLiftCondition
  have hLamLowerBound : 0 < lam := by
    rw [F.hyps.hLamEq7]
    have := F.hyps.t_pos
    have : (1 : ℝ) ≤ k := by exact_mod_cast F.hyps.k_pos
    positivity
  have hEtaAddEpsNonneg : 0 ≤ η + ε₁ := by linarith [F.hη, F.hKLower10, F.hDeltaNonneg10]
  have hIfSpec : ∀ x : Fin k → (Bool × Fin H') × G,
      (if IsInjectiveInSet (orbitPoint5 p Y H' G) (excludedProjectivePoints p H' k) x then
        dist (lam.toNNReal⁻¹ • (sampledProjectiveLimit p (orbitPoint5 p Y H' G) (orbitFieldElement system n om firstCoord secondCoord t e Y N' H' I₀ G) x).eval2
          ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) (layeredDigitSum system n (boundedXProfile t lam e om) firstCoord ⊞₂ layeredDigitSum system n (sideLengthProfile e om) secondCoord) ^ 2
        else 0) ≤
      2 * lam⁻¹ ^ 2 * (if IsInjectiveInSet (orbitPoint5 p Y H' G) (excludedProjectivePoints p H' k) x then
        norm2 (sampledProjectiveLimit p (orbitPoint5 p Y H' G) (orbitFieldElement system n om firstCoord secondCoord t e Y N' H' I₀ G) x) ^ 2 -
          lam ^ 2 * (blockMinGram p n (boundedXProfile t lam e om) (boundedXProfile t lam e om) + blockMinGram p n (sideLengthProfile e om) (sideLengthProfile e om)) else 0) +
      1440 * M ^ 4 * (η + ε₁) := by
    intro x
    split_ifs with hx
    · exact fiber_dist_sq_le_of_good F x hx
    · rw [mul_zero, zero_add]
      exact mul_nonneg (by positivity) hEtaAddEpsNonneg
  refine (Finset.expect_le_expect fun x _ => hIfSpec x).trans ?_
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, Finset.expect_const Finset.univ_nonempty]
  have hmn := mul_le_mul_of_nonneg_left (injective_orbit_energy_expect_le F) (by positivity : (0 : ℝ) ≤ 2 * lam⁻¹ ^ 2)
  have hScaleAux24 : lam⁻¹ ^ 2 * lam ^ 2 = 1 := by field_simp
  have hδ1 : δ ≤ 1 := by nlinarith [F.hδ1, F.hDeltaNonneg]
  have hEtaAddEpsilonOneLeDelta : η + ε₁ ≤ δ := by nlinarith [F.hErrorLeDeltaSq, F.hη, F.hErrorTermNonneg3, F.hDeltaNonneg]
  have hX : δ ≤ δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H' := by
    have h1 := F.hParameterBound8
    have h2 : 0 ≤ 1 / t := by have := F.ht; positivity
    have h3 : 0 ≤ 1 / (k : ℝ) := by positivity
    have h4 : 0 ≤ (k : ℝ) ^ 3 / H' := by positivity
    linarith
  have hFourthPowBound3 : 0 ≤ M ^ 4 := by positivity
  have hScaledErrorNonneg : 0 ≤ M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H') :=
    mul_nonneg hFourthPowBound3 (F.hDeltaNonneg.trans hX)
  have he : 2 * lam⁻¹ ^ 2 * (10 ^ 5 * lam ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H')) =
      2 * 10 ^ 5 * (M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H')) := by
    linear_combination (2 * 10 ^ 5 * (M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H'))) * hScaleAux24
  have hq : M ^ 4 * (η + ε₁) ≤ M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H') :=
    mul_le_mul_of_nonneg_left (hEtaAddEpsilonOneLeDelta.trans hX) hFourthPowBound3
  nlinarith

theorem fiber_dist_le_uniform (F : ChebyshevPositionData system n firstCoord secondCoord t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η errorTerm9 ζ)
    (x : Fin k → (Bool × Fin H') × G) :
    dist (lam.toNNReal⁻¹ • (sampledProjectiveLimit p (orbitPoint5 p Y H' G) (orbitFieldElement system n om firstCoord secondCoord t e Y N' H' I₀ G) x).eval2 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)))
      (layeredDigitSum system n (boundedXProfile t lam e om) firstCoord ⊞₂ layeredDigitSum system n (sideLengthProfile e om) secondCoord) ≤ 20 * M ^ 2 := by
  classical
  have hLamLowerBound : 0 < lam := by
    rw [F.hyps.hLamEq7]
    have := F.hyps.t_pos
    have : (1 : ℝ) ≤ k := by exact_mod_cast F.hyps.k_pos
    positivity
  have ht := F.hyps.t_pos
  have hM := F.hM
  have hFiberEstimate3 : norm2 ((sampledProjectiveLimit p (orbitPoint5 p Y H' G) (orbitFieldElement system n om firstCoord secondCoord t e Y N' H' I₀ G) x).eval2
      ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) ≤ k * (8 * t * M ^ 2) := by
    unfold sampledProjectiveLimit
    rw [generic_fiber_projective_limit]
    refine (norm_supportFiberLimit_le p _ _ _).trans ((Finset.sum_le_card_nsmul _ _ (8 * t * M ^ 2) fun v _ => ?_).trans ?_)
    · split_ifs
      · exact norm_orbitFieldElement_le F _
      · rw [normOf_zero]
        positivity
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
  have hDistTriangle := dist_triangle (lam.toNNReal⁻¹ • (sampledProjectiveLimit p (orbitPoint5 p Y H' G)
    (orbitFieldElement system n om firstCoord secondCoord t e Y N' H' I₀ G) x).eval2 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) 0
    (layeredDigitSum system n (boundedXProfile t lam e om) firstCoord ⊞₂ layeredDigitSum system n (sideLengthProfile e om) secondCoord)
  rw [dist_comm 0] at hDistTriangle
  have h1 : dist (lam.toNNReal⁻¹ • (sampledProjectiveLimit p (orbitPoint5 p Y H' G)
      (orbitFieldElement system n om firstCoord secondCoord t e Y N' H' I₀ G) x).eval2 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) 0 ≤ 8 * M ^ 2 := by
    change norm2 _ ≤ _
    rw [normOf_smul, NNReal.coe_inv, Real.coe_toNNReal _ hLamLowerBound.le]
    have hLamInvMulEq : lam⁻¹ * (k * (8 * t * M ^ 2)) = 8 * M ^ 2 := by
      rw [F.hyps.hLamEq7]
      have hOneLeK : (1 : ℝ) ≤ k := by exact_mod_cast F.hyps.k_pos
      have : (k : ℝ) ≠ 0 := by linarith
      field_simp
    calc lam⁻¹ * norm2 _ ≤ lam⁻¹ * (k * (8 * t * M ^ 2)) := by gcongr
      _ = 8 * M ^ 2 := hLamInvMulEq
  have h2 : dist (layeredDigitSum system n (boundedXProfile t lam e om) firstCoord ⊞₂ layeredDigitSum system n (sideLengthProfile e om) secondCoord) 0 ≤ 6 * M ^ 2 := norm_profile_digit_sum_le F
  have : 0 ≤ M ^ 2 := by positivity
  linarith

end ZeroEstimates
