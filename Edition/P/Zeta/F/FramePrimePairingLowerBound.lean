/- Reading edition
Establishes a prime-place pairing lower bound for perturbed families in an admissible
frame across injective primes, bounding the loss by a quadratic inverse-scale error term.
-/

module
public import P.Zeta.L.LiftedResiduePartitionSum
public import P.Zeta.C.CRTSplittingAndIndependence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone IndependentCoordinates

theorem frame_prime_pairing_lower_bound (hH : BandApproximantExists) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : Setup2), AdaptedPathDistanceIdentity w.A →
    ∀ (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (S z : ℝ), TowerSandwichBounds c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.VanishingWeights sc (q α) (a α)) (ch : Finset σ) (q' degreeVec : σ → ℕ) [∀ α, NeZero (q' α)]
      [∀ α, NeZero (degreeVec α)] (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → (∀ j, A j ⊆ ch) → (∀ α ∈ ch, degreeVec α = primeProductOf Q A α) →
      (∀ α ∈ ch, (degreeVec α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c') ≤ q α) →
    ∀ (X₁ : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1)) (E : ∀ k : σ × Fin N, SampleDomain → ZMod (degreeVec k.1))
      (X' : ∀ k : σ × Fin N, SampleDomain → ZMod (q' k.1)), Uniform2 (fun ω k => (X₁ k ω, E k ω, X' k ω)) →
    ∀ j, w.localPairing2 (Q j) (w.stackedOutput N J (liftedInputs ch X₁ E X'))
        (w.liftedPartitionSum (heightScale5 sc g) Ω (Q j) (A j) X₁ E) - ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) ≤
      w.localPairing2 (Q j) (w.stackedOutput N J (liftedInputs ch X₁ E X')) ((heightScale5 sc g).toNNReal • w.errorOutput ch X₁ E) := by
  refine ⟨6, ?_⟩
  intro c' hc' w hI sc g S z hM σ _ _ N a q Ω _ hF J ch q' degreeVec _ _ m Q A hQ hLogQ hA hNatCast hqBound X₁ E X' hU j
  classical
  obtain ⟨hY, hNondegB, hUSpec⟩ := mutually_indep_and_nondegenerate_pairs hU
  set cc : ℝ≥0 := (heightScale5 sc g).toNNReal with hcc
  let U : ∀ k : σ × Fin N, SampleDomain → ZMod (Q j : ℕ) × ℕ := fun k ω =>
    if k.1 ∈ A j then ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1) else (0, 0)
  let R : ∀ k : σ × Fin N, SampleDomain → ℕ × ℕ := fun k ω =>
    if k.1 ∈ A j then ((X₁ k ω).val % Ω k.1, ((X₁ k ω).val + (E k ω).val) % (degreeVec k.1 / Q j))
    else if k.1 ∈ ch then ((X₁ k ω).val, (E k ω).val) else (0, 0)
  have hUY : ∀ k, determinedBy (U k) (pair2 (X₁ k) (pair2 (E k) (X' k))) := fun k ω ω' h => by
    simp only [pair2, Prod.mk.injEq] at h
    simp only [U, h.1, h.2.1]
  have hRDet : ∀ k, determinedBy (R k) (pair2 (X₁ k) (pair2 (E k) (X' k))) := fun k ω ω' h => by
    simp only [pair2, Prod.mk.injEq] at h
    simp only [R, h.1, h.2.1]
  have hPairDet : ∀ k, determinedBy (pair2 (X₁ k) (E k)) (pair2 (X₁ k) (pair2 (E k) (X' k))) := fun k ω ω' h => by
    simp only [pair2, Prod.mk.injEq] at h ⊢
    exact ⟨h.1, h.2.1⟩
  have hIndepU : mutuallyIndep U := mutually_indep_of_determined hY hUY
  have hIndepR : mutuallyIndep R := mutually_indep_of_determined hY hRDet
  have hIndepPairs : mutuallyIndep fun k => pair2 (U k) (R k) := mutually_indep_of_determined hY fun k => pair_determinedBy_restrict_union (hUY k) (hRDet k)
  have hPi : mutuallyIndep fun k => pair2 (X₁ k) (E k) := mutually_indep_of_determined hY hPairDet
  have hLocTriple : ∀ k, Loc (pair2 (X₁ k) (pair2 (E k) (X' k))) := fun k => (hNondegB k).1
  have hLocU2 : ∀ k, Loc (U k) := fun k => (hLocTriple k).of_determined (hUY k)
  have hLocR : ∀ k, Loc (R k) := fun k => (hLocTriple k).of_determined (hRDet k)
  have hPl : ∀ k, Loc (pair2 (X₁ k) (E k)) := fun k => (hLocTriple k).of_determined (hPairDet k)
  have hsplit : ∀ k : σ × Fin N, k.1 ∈ A j → NeZero (degreeVec k.1 / Q j) ∧
      Indep (U k) (R k) ∧ partitionValue w.A.toEquivariantModel (pair2 (X₁ k) (E k)) =
        partitionValue w.A.toEquivariantModel (U k) ⊞₂ partitionValue w.A.toEquivariantModel (R k) := by
    intro k hk
    have hch := hA j hk
    have hs := primeProduct_factor_coprime hQ A hk
    rw [← hNatCast k.1 hch] at hs
    have hD : NeZero (degreeVec k.1 / Q j) := ⟨fun h0 => by
      rw [h0, mul_zero] at hs; exact NeZero.ne (degreeVec k.1) hs.1.symm⟩
    have : NeZero (Q j : ℕ) := ⟨(Q j).2.ne_zero⟩
    have hOmegaPos : 0 < Ω k.1 := Nat.pos_of_ne_zero fun h0 => by
      have hd := hF.omegaDvdQ k.1
      rw [h0, zero_dvd_iff] at hd
      exact NeZero.ne (q k.1) hd
    obtain ⟨hi, hf⟩ := indep_crt_components (hUSpec k) (Q j) (degreeVec k.1 / Q j) (Ω k.1) hOmegaPos (hF.omegaDvdQ k.1) hs.1 hs.2
    have hUEq8 : U k = fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1) :=
      funext fun ω => by simp [U, hk]
    have hREq7 : R k = fun ω => ((X₁ k ω).val % Ω k.1, ((X₁ k ω).val + (E k ω).val) % (degreeVec k.1 / Q j)) :=
      funext fun ω => by simp [R, hk]
    refine ⟨hD, by rw [hUEq8, hREq7]; exact hi, ?_⟩
    rw [hUEq8, hREq7, ← (partitionElement_pair_of_indep hi).1]
    refine partitionElement_eq_of_refines hf fun ω ω' h => ?_
    simp only [pair2, Prod.mk.injEq] at h ⊢
    simp [h.1, h.2]
  have hIndepEach : ∀ k, Indep (U k) (R k) := by
    intro k
    by_cases hk : k.1 ∈ A j
    · exact (hsplit k hk).2.1
    · have hUEq8 : U k = fun _ => ((0 : ZMod (Q j : ℕ)), (0 : ℕ)) := funext fun ω => by simp [U, hk]
      rw [hUEq8]
      exact indep_const_unit _ (hLocR k)
  have hIndepJoint : Indep (fun ω k => U k ω) (fun ω k => R k ω) := indep_pi_of_mutuallyIndep_pairs hIndepPairs hIndepU hIndepR hIndepEach
  have hPartitionEq : ∀ k : σ × Fin N, k.1 ∈ ch → partitionValue w.A.toEquivariantModel (pair2 (X₁ k) (E k)) =
      partitionValue w.A.toEquivariantModel (U k) ⊞₂ partitionValue w.A.toEquivariantModel (R k) := by
    intro k hk
    by_cases hNotMem28 : k.1 ∈ A j
    · exact (hsplit k hNotMem28).2.2
    · have hUEq8 : U k = fun _ => ((0 : ZMod (Q j : ℕ)), (0 : ℕ)) := funext fun ω => by simp [U, hNotMem28]
      have hREq7 : R k = fun ω => ((X₁ k ω).val, (E k ω).val) := by
        funext ω; simp [R, hNotMem28, hk]
      rw [hUEq8, partitionElement_const, zero_box, hREq7]
      refine partitionElement_eq_of_refines (fun ω ω' h => ?_) fun ω ω' h => ?_
      · simp only [Prod.mk.injEq] at h
        simp only [pair2, Prod.mk.injEq]
        exact ⟨ZMod.val_injective _ h.1, ZMod.val_injective _ h.2⟩
      · simp only [pair2, Prod.mk.injEq] at h
        simp [h.1, h.2]
  have hFixedGen : ∀ (k : σ × Fin N) {Γ : Type} (V : SampleDomain → Γ), Loc V → determinedBy V (pair2 (X₁ k) (pair2 (E k) (X' k))) →
      ∀ c : ℝ≥0, (c • partitionValue w.A.toEquivariantModel V).mean2 = 0 ∧
        Invariant2 (pair2 (X₁ k) (pair2 (E k) (X' k))) (c • partitionValue w.A.toEquivariantModel V) := fun k Γ V hV hVDet c =>
    ⟨by rw [Filtration2.degree_smul, (polar_partitionElement hV).mean2, mul_zero],
      (stabilizer_fixed_closed_subcone _).1.smul _ _ ((partitionElement_fixedByStabilizer hV).mono hVDet)⟩
  have hcell : cc • w.errorOutput ch X₁ E = coneSum Finset.univ (fun k => cc • partitionValue w.A.toEquivariantModel (U k)) ⊞₂
      coneSum Finset.univ (fun k => cc • partitionValue w.A.toEquivariantModel (R k)) := by
    obtain ⟨𝒦, hCone5, hmem, -⟩ := exists_flatSubcone_of_indep (W := w.A.toEquivariantModel) hPi
      (x := fun k => partitionValue w.A.toEquivariantModel (pair2 (X₁ k) (E k))) fun k => ⟨polar_partitionElement (hPl k), partitionElement_fixedByStabilizer (hPl k)⟩
    unfold Setup2.errorOutput
    rw [ZeroEstimates.smul_box_sum, finsetBoxSum_filter_eq_ite hCone5 (fun k : σ × Fin N => k.1 ∈ ch) fun k _ => hCone5.smul _ _ (hmem k),
      (splitPowerCoordinates hY (fun k => hFixedGen k _ (hLocU2 k) (hUY k) cc) fun k => hFixedGen k _ (hLocR k) (hRDet k) cc).1]
    refine finsetBoxSum_congr fun k _ => ?_
    split_ifs with hk
    · rw [hPartitionEq k hk, smul_box]
    · have hNotMem28 : k.1 ∉ A j := fun h => hk (hA j h)
      have hUEq8 : U k = fun _ => ((0 : ZMod (Q j : ℕ)), (0 : ℕ)) := funext fun ω => by simp [U, hNotMem28]
      have hREq7 : R k = fun _ => ((0 : ℕ), (0 : ℕ)) := funext fun ω => by simp [R, hNotMem28, hk]
      rw [hUEq8, hREq7, partitionElement_const, partitionElement_const, MetricCone.smul_zero2, zero_box]
  have hEnergyEq : w.liftedPartitionSum (heightScale5 sc g) Ω (Q j) (A j) X₁ E =
      coneSum Finset.univ (fun k => cc • partitionValue w.A.toEquivariantModel (U k)) := by
    obtain ⟨𝒦, hCone5, hmem, -⟩ := exists_flatSubcone_of_indep (W := w.A.toEquivariantModel) hIndepU
      (x := fun k => partitionValue w.A.toEquivariantModel (U k)) fun k => ⟨polar_partitionElement (hLocU2 k), partitionElement_fixedByStabilizer (hLocU2 k)⟩
    have hUEq8 : ∀ k : σ × Fin N, k.1 ∈ A j → U k =
        fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1) :=
      fun k hk => funext fun ω => by simp [U, hk]
    unfold Setup2.liftedPartitionSum
    rw [finsetBoxSum_filter_eq_ite hCone5 (fun k : σ × Fin N => k.1 ∈ A j) fun k hk => by
      rw [← hUEq8 k hk]; exact hCone5.smul _ _ (hmem k)]
    refine finsetBoxSum_congr fun k _ => ?_
    split_ifs with hk
    · rw [← hUEq8 k hk]
    · have e0 : U k = fun _ => ((0 : ZMod (Q j : ℕ)), (0 : ℕ)) := funext fun ω => by simp [U, hk]
      rw [e0, partitionElement_const, MetricCone.smul_zero2]
  rw [finsetBoxSum_smul_partitionElement _ hIndepU hLocU2, finsetBoxSum_smul_partitionElement _ hIndepR hLocR] at hcell
  rw [finsetBoxSum_smul_partitionElement _ hIndepU hLocU2] at hEnergyEq
  have hFamilyNondegenerate : ∀ k, Uniform2 (liftedInputs ch X₁ E X' k) := by
    intro k
    by_cases hk : k.1 ∈ ch
    · have h := Uniform2.pair_add_function_of_snd (hNondegB k) fun p : ZMod (degreeVec k.1) × ZMod (q' k.1) =>
        ((p.1.val : ZMod (q k.1)) + ((degreeVec k.1 * p.2.val : ℕ) : ZMod (q k.1)))
      have e : liftedInputs ch X₁ E X' k = fun ω => X₁ k ω +
          (((E k ω).val : ZMod (q k.1)) + ((degreeVec k.1 * (X' k ω).val : ℕ) : ZMod (q k.1))) :=
        funext fun ω => by simp [liftedInputs, hk, add_assoc]
      rw [e]
      exact (nondegenerate_pair_iff.1 h).1
    · have e : liftedInputs ch X₁ E X' k = X₁ k := funext fun ω => by simp [liftedInputs, hk]
      rw [e]
      exact (nondegenerate_pair_iff.1 (hNondegB k)).1
  have hXY : ∀ k, determinedBy (liftedInputs ch X₁ E X' k) (pair2 (X₁ k) (pair2 (E k) (X' k))) := fun k ω ω' h => by
    simp only [pair2, Prod.mk.injEq] at h
    simp only [liftedInputs, h.1, h.2.1, h.2.2]
  set y := w.stackedOutput N J (liftedInputs ch X₁ E X') with hy
  have hy0 : y.mean2 = 0 := by
    rw [hy, Setup2.stackedOutput, Setup2.combinedApproximant]
    exact w.firstMoment_boxSum_eq_zero _ _ fun k _ => (J k.1).mean _ (hFamilyNondegenerate k)
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeBetaT : 1 ≤ g.β * sc.T := by
    have hb : sc.T ^ c' ≤ g.β := hM.width_params_exist.2.2.2.1
    have h1 : 1 ≤ sc.T ^ c' := one_le_pow₀ (by linarith)
    nlinarith
  have hS1 : (1 : ℝ) ≤ S := by linarith [hM.logBound2, hM.valLeOne]
  have hST : S ≤ sc.T := (le_self_pow₀ hS1 (by omega)).trans hM.hSPowLeT3
  have hTwoZLe : 2 * z ≤ sc.T := by
    have h1 : S ^ 2 ≤ S ^ c' := pow_le_pow_right₀ hS1 (by omega)
    nlinarith [hM.valLeOne, hM.logBound2, hM.hSPowLeT3]
  have hHeightLe : ∀ k : σ × Fin N, k.1 ∈ ch → H (R k) ≤ sc.T := by
    intro k hk
    have hRDetPair : determinedBy (R k) (pair2 (X₁ k) (E k)) := fun ω ω' h => by
      simp only [pair2, Prod.mk.injEq] at h
      simp only [R, h.1, h.2]
    have hCeilLeQ : (degreeVec k.1 : ℝ) ≤ q k.1 := by
      have h1 : (1 : ℝ) ≤ q' k.1 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
      have h2 : (1 : ℝ) ≤ (g.β * sc.T) ^ (2 * c') := one_le_pow₀ hOneLeBetaT
      have h3 := hqBound k.1 hk
      have h0 : (0 : ℝ) ≤ degreeVec k.1 := Nat.cast_nonneg _
      calc (degreeVec k.1 : ℝ) = degreeVec k.1 * 1 * 1 := by ring
        _ ≤ degreeVec k.1 * q' k.1 * (g.β * sc.T) ^ (2      * c') :=
          mul_le_mul (mul_le_mul_of_nonneg_left           h1 h0) h2 zero_le_one (by positivity)
        _ ≤ q k.1 := h3
    have hqPos : (0 : ℝ) < q k.1 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hCeilPos : (0 : ℝ) < degreeVec k.1 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    calc H (R k) ≤ H (pair2 (X₁ k) (E k)) := entropy_le_of_measurable (hPl k) hRDetPair
      _ ≤ Real.log (Fintype.card (ZMod (q k.1) × ZMod (degreeVec k.1))) := entropy_le_log_card (hPl k)
      _ = Real.log (q k.1) + Real.log (degreeVec k.1) := by
          rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul hqPos.ne' hCeilPos.ne']
      _ ≤ z + z := add_le_add (hF.qCondition k.1) ((Real.log_le_log hCeilPos hCeilLeQ).trans (hF.qCondition k.1))
      _ ≤ sc.T := by linarith
  have hip : -((((Fintype.card σ * N : ℕ) : ℝ)) * (100 * sc.e * sc.T)) ≤
      pairing2 y (partitionValue w.A.toEquivariantModel fun ω k => R k ω) := by
    have e1 : partitionValue w.A.toEquivariantModel (fun ω k => R k ω) =
        coneSum Finset.univ (fun k => (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel (R k)) := by
      rw [finsetBoxSum_smul_partitionElement _ hIndepR hLocR, one_smul]
    have hYSpec : ∀ k : σ × Fin N, ((J k.1).Y (liftedInputs ch X₁ E X' k)).mean2 = 0 ∧
        Invariant2 (pair2 (X₁ k) (pair2 (E k) (X' k))) ((J k.1).Y (liftedInputs ch X₁ E X' k)) := fun k =>
      ⟨(J k.1).mean _ (hFamilyNondegenerate k), ((J k.1).fix _ (hFamilyNondegenerate k)).mono (hXY k)⟩
    rw [hy, e1, Setup2.stackedOutput, Setup2.combinedApproximant, (splitPowerCoordinates hY hYSpec fun k => hFixedGen k _ (hLocR k) (hRDet k) 1).2.2]
    have hc : ((Fintype.card σ * N : ℕ) : ℝ) = ∑ _k : σ × Fin N, (1 : ℝ) := by
      simp [Fintype.card_prod, Fintype.card_fin]
    rw [hc, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [one_smul, one_mul]
    by_cases hk : k.1 ∈ ch
    · exact Setup2.VanishingWeights.gram_partition_lower_bound w (J k.1) (hFamilyNondegenerate k) (hLocR k) (hHeightLe k hk)
    · have hNotMem28 : k.1 ∉ A j := fun h => hk (hA j h)
      have hREq7 : R k = fun _ => ((0 : ℕ), (0 : ℕ)) := funext fun ω => by simp [R, hNotMem28, hk]
      rw [hREq7, partitionElement_const, inner_zero_right2]
      have := sc.tPowInvPos
      nlinarith
  have hScaleNonneg : 0 ≤ heightScale5 sc g := by
    unfold heightScale5
    have := g.betaPos
    positivity
  have ht : heightScale5 sc g ≤ 2 * z * g.β := by
    unfold heightScale5
    have h1 : (sc.n : ℝ) * g.β ≤ z * g.β := mul_le_mul_of_nonneg_right hM.scaled_linear_term_le_fourth_pow g.betaPos.le
    have h2 := hM.scaled_bound_le
    have h3 : (0 : ℝ) ≤ sc.n * g.β := by have := g.betaPos; positivity
    calc (sc.n : ℝ) * g.β * Real.exp (g.K * g.η) ≤ z * g.β * 2 :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (by nlinarith [hM.logBound2, g.betaPos])
      _ = 2 * z * g.β := by ring
  have he : sc.e * sc.T ^ 6 ≤ 1 := by
    have hTPowPos : 0 < sc.T ^ c' := by positivity
    have h1 : sc.T ^ 6 ≤ sc.T ^ c' := pow_le_pow_right₀ (by linarith) hc'
    have h2 : sc.e * sc.T ^ c' ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hM.width_params_exist.1.1 hTPowPos.le
      rwa [inv_mul_cancel₀ hTPowPos.ne'] at this
    have := sc.tPowInvPos
    nlinarith
  have hnum := parameter_product_bound hHundredLeT (hM.logBound2.trans hM.valLeOne) hM.valLeOne hST sc.tPowInvPos.le he g.betaPos.le ht
    (Nat.cast_nonneg (Fintype.card σ * N))
  have hLocU : Loc fun ω k => U k ω := loc_family_of_loc hLocU2
  have hFixedU : Invariant2 (fun ω k => U k ω) (cc • partitionValue w.A.toEquivariantModel fun ω k => U k ω) :=
    (stabilizer_fixed_closed_subcone _).1.smul _ _ (partitionElement_fixedByStabilizer hLocU)
  have hx0 : (cc • partitionValue w.A.toEquivariantModel fun ω k => U k ω).mean2 = 0 := by
    rw [Filtration2.degree_smul, (polar_partitionElement hLocU).mean2, mul_zero]
  have key := pairing_add_partitionElement_le hI (Q j) hIndepJoint.symm hFixedU hx0 hy0 cc
  have hCcEq : (cc : ℝ) = heightScale5 sc g := Real.coe_toNNReal _ hScaleNonneg
  have hLowerBound : -(((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2)) ≤
      cc * pairing2 y (partitionValue w.A.toEquivariantModel fun ω k => R k ω) := by
    rw [hCcEq]
    have := mul_le_mul_of_nonneg_left hip hScaleNonneg
    nlinarith
  unfold Setup2.localPairing2
  rw [hEnergyEq, hcell]
  linarith

end ZetaTheory
