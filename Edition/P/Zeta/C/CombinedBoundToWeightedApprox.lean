/- Reading edition
Combines a reduction lemma, numeric budget inequalities and a combined approximation bound
to show uniformly scaled weights satisfy weighted approximation with error increased by
1/S.
-/

module

public import P.Zeta.S.ShiftedProfileWeights
public import P.ZeroEstimates.P.PlainLimitApproximationDefinitions
public import P.ZeroEstimates.W.WeightFamilySizeConditions
public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.S.ShiftChainReductionApproximation
public import P.ZeroEstimates.B.BalancedSplittingIntoResiduesAndQuotients
public import P.ZeroEstimates.W.WeightedRationalApproximantAssembly
public import P.ZeroEstimates.W.WeightedConeSumIdentities
public import P.ZeroEstimates.S.SparseConeSumsAndModularIndependence
public import P.ZeroEstimates.W.WeightedRationalApproximantSums
public import P.ZeroEstimates.M.ModularCouplingsAndConeDistanceFormula

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ShearApproximation

theorem exists_nondegenerate_prime_power_coupling {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : (α : σ) → SampleDomain → ZMod (q α)} (hX : Uniform2 fun o α => X α o) (P : Nat.Primes) (n : ℕ) {τ : ℝ}
    (hτ : τ ≤ 1) (hq : ∀ α, ((P : ℕ) : ℝ) ^ n ≤ τ * q α) :
    ∃ E : σ → SampleDomain → ZMod ((P : ℕ) ^ n), Uniform2 (fun o α => E α o) ∧
      ∀ α, prob (fun o => E α o ≠ project2 ((P : ℕ) ^ n) (lift2 (X α)) o) ≤ τ := by
  obtain ⟨hXBase, hIX⟩ := hX.1
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := Nat.cast_pos.2 P.2.pos
  have hPPowLeQ : ∀ α, (P : ℕ) ^ n ≤ q α := by
    intro α
    have hQNonneg2 : (0 : ℝ) ≤ q α := Nat.cast_nonneg _
    have h1 : τ * q α ≤ q α := by nlinarith
    have : ((P : ℕ) : ℝ) ^ n ≤ q α := (hq α).trans h1
    exact_mod_cast this
  obtain ⟨E, Q, hEProperty, -, hpr⟩ := ZeroEstimates.exists_independent_residue_decoder hX (Z := fun _ : SampleDomain => ()) ⟨∅, fun _ _ _ => rfl⟩
    (indep_of_disjoint_supports hIX (I' := ∅) (fun _ _ _ => rfl) (Finset.disjoint_empty_right _)) hPPowLeQ
  let e : ((α : σ) → ZMod ((P : ℕ) ^ n) × Fin (q α / (P : ℕ) ^ n)) ≃
      ((α : σ) → ZMod ((P : ℕ) ^ n)) × ((α : σ) → Fin (q α / (P : ℕ) ^ n)) :=
    { toFun := fun r => (fun α => (r α).1, fun α => (r α).2)
      invFun := fun r α => (r.1 α, r.2 α)
      left_inv := fun r => rfl
      right_inv := fun r => rfl }
  have hE : Uniform2 (pair2 (fun o α => E α o) (fun o α => Q α o)) := Locality.nondegenerate_comp_equiv hEProperty e
  refine ⟨E, Locality.nondegenerate_fst_of_pair hE, fun α => ?_⟩
  have hsub : {o | E α o ≠ project2 ((P : ℕ) ^ n) (lift2 (X α)) o} ⊆
      {o | lift2 (X α) o ≠ lift2 (E α) o + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q α o : ℕ) : ℤ)} := by
    intro o ho heq
    apply ho
    simp only [project2]
    rw [heq]
    simp only [AuxiliaryTheory.PrimeCoordinates.lift2, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self,
      zero_mul, add_zero]
  have hQNonneg2 : (0 : ℝ) < q α := Nat.cast_pos.2 (NeZero.pos (q α))
  calc prob (fun o => E α o ≠ project2 ((P : ℕ) ^ n) (lift2 (X α)) o)
      ≤ prob (fun o => lift2 (X α) o ≠ lift2 (E α) o + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q α o : ℕ) : ℤ)) :=
        measureReal_mono hsub
    _ ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := hpr α
    _ ≤ τ := by
      rw [div_le_iff₀ hQNonneg2]
      push_cast
      exact hq α

theorem mass_le_one {N G e Λ : ℝ} (hN : 1 ≤ N) (hNLeG4 : N ≤ G) (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1)
    (hΛ : (G / e) ^ 20 ≤ Λ) :
    8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / e)) / e ^ 3
      ≤ Λ := by
  set S := N * (G + 2) with hS
  have hS0 : 0 < S := by positivity
  have hThreeLeS : 3 ≤ S := by nlinarith
  have hS2 : S ≤ 2 * G ^ 2 := by
    have h1 : N * (G + 2) ≤ G * (G + 2) := mul_le_mul_of_nonneg_right hNLeG4 (by linarith)
    nlinarith
  have hx : 0 < 2 * S / e := by positivity
  have hLogNonneg : 0 ≤ Real.log (2 * S / e) := Real.log_nonneg (by rw [le_div_iff₀ he]; nlinarith)
  have hL : Real.log (2 * S / e) ≤ 4 * G ^ 2 / e := by
    have h1 : Real.log (2 * S / e) ≤ 2 * S / e := (Real.log_le_sub_one_of_pos hx).trans (by linarith)
    exact h1.trans (div_le_div_of_nonneg_right (by linarith) he.le)
  have hNCubeLeGCube : N ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ (by linarith) hNLeG4 3
  have hGNonneg : 0 ≤ G := by linarith
  have hGSqLePowDivE : G ^ 2 ≤ G ^ 5 / e := by
    have h1 : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact h1.trans (le_div_self (by positivity) he he1)
  have hH : N * G + 2000 * N * S * Real.log (2 * S / e) ≤ 16001 * (G ^ 5 / e) := by
    have h1 : N * G ≤ G ^ 2 := by nlinarith
    have h2 : 2000 * N * S * Real.log (2 * S / e) ≤ 2000 * G * (2 * G ^ 2) * (4 * G ^ 2 / e) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hNLeG4 (by norm_num)) hS2 hS0.le (by positivity)) hL hLogNonneg
        (by positivity)
    have h3 : 2000 * G * (2 * G ^ 2) * (4 * G ^ 2 / e) = 16000 * (G ^ 5 / e) := by ring
    linarith
  have hSumNonneg : 0 ≤ N * G + 2000 * N * S * Real.log (2 * S / e) := by positivity
  have hP : 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) ≤
      8 * (2 * G ^ 2) * G ^ 3 * (16001 * (G ^ 5 / e)) :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hS2 (by norm_num)) hNCubeLeGCube (by positivity) (by positivity)) hH
      hSumNonneg (by positivity)
  have hGPowLower : (256016 : ℝ) ≤ G ^ 10 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hG 10)
  have hEPowTwentyLeFourth : e ^ 20 ≤ e ^ 4 := pow_le_pow_of_le_one he.le he1 (by norm_num)
  refine le_trans ?_ hΛ
  calc 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) / e ^ 3
      ≤ 8 * (2 * G ^ 2) * G ^ 3 * (16001 * (G ^ 5 / e)) / e ^ 3 :=
        div_le_div_of_nonneg_right hP (by positivity)
    _ = 256016 * G ^ 10 / e ^ 4 := by field_simp; ring
    _ ≤ (G / e) ^ 20 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      calc 256016 * G ^ 10 * e ^ 20 ≤ 256016 * G ^ 10 * e ^ 4 :=
            mul_le_mul_of_nonneg_left hEPowTwentyLeFourth (by positivity)
        _ ≤ G ^ 10 * G ^ 10 * e ^ 4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGPowLower (by positivity)) (by positivity)
        _ = G ^ 20 * e ^ 4 := by ring

theorem scaled_inv_pow_le_of_add_five_le {S : ℝ} (hS : 100 ≤ S) (j k : ℕ) (hjk : j + 5 ≤ k) : 22 * S * S⁻¹ ^ k ≤ S⁻¹ ^ j := by
  have hS0 : 0 < S := by linarith
  have hu0 : 0 < S⁻¹ := inv_pos.2 hS0
  have hu : S⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) hS
  obtain ⟨t, rfl⟩ : ∃ t, k = j + 4 + 1 + t := ⟨k - (j + 5), by omega⟩
  have hSMulInv : S * S⁻¹ = 1 := mul_inv_cancel₀ hS0.ne'
  have h4 : S⁻¹ ^ 4 ≤ 100⁻¹ ^ 4 := pow_le_pow_left₀ hu0.le hu 4
  have ht : S⁻¹ ^ t ≤ 1 := pow_le_one₀ hu0.le (hu.trans (by norm_num))
  have hj : 0 ≤ S⁻¹ ^ j := by positivity
  have e1 : 22 * S * S⁻¹ ^ (j + 4 + 1 + t) = 22 * (S * S⁻¹) * S⁻¹ ^ j * S⁻¹ ^ 4 * S⁻¹ ^ t := by ring
  rw [e1, hSMulInv]
  have hScaledInvFourthLeOne : 22 * S⁻¹ ^ 4 ≤ 1 := by nlinarith
  calc 22 * 1 * S⁻¹ ^ j * S⁻¹ ^ 4 * S⁻¹ ^ t ≤ 22 * 1 * S⁻¹ ^ j * S⁻¹ ^ 4 * 1 := by gcongr
    _ = S⁻¹ ^ j * (22 * S⁻¹ ^ 4) := by ring
    _ ≤ S⁻¹ ^ j * 1 := mul_le_mul_of_nonneg_left hScaledInvFourthLeOne hj
    _ = S⁻¹ ^ j := mul_one _

end ShearApproximation

theorem weightedApprox_of_combined_bound {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {S G : ℝ} (hreg : GrowthScale sc.ω S G) (hST : S ≤ sc.T)
    (hELe10 : sc.e ≤ S⁻¹ ^ 14) (hTauLe13 : sc.τ ≤ tau2 S) {σ : Type} [Fintype σ]
    [DecidableEq σ] [Nonempty σ] {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : SizeParams sc.ω S sc.n q)
    {a : σ → ℕ → ℝ → ℝ≥0} (ha : HasUniformProfileBounds sc.ω S sc.n fun _ => a) (J : ∀ α, w.VanishingWeights sc (q α) (a α))
    {R D ε : ℝ} (hR : R ≤ S ^ 7) (hD : D ≤ G) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (h : w.CombinedApproxBound J R D ε)
    {c₀ : ℝ≥0} (hc₀ : (c₀ : ℝ) = (Fintype.card σ : ℝ) ^ (-(1 / 2 : ℝ))) :
    w.Has2 sc.ω S sc.n (fun _ α => c₀ • a α) q (c₀ * D) (ε + 1 / S) := by
  classical
  intro X hX
  have hS : (100 : ℝ) ≤ S := hreg.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hCardLeS : (Fintype.card σ : ℝ) ≤ S := ha.2.1
  have hN1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hT := sc.hundred_le_T
  have hScaleCondition := sc.threshold_le_half
  have hep := sc.tPowInvPos
  have he1 : sc.e ≤ 1 := sc.power_bound.trans (by rw [div_le_one (by linarith)]; linarith)
  have hτ1 : sc.τ ≤ 1 := sc.tauBound2.trans
    (pow_le_one₀ (div_nonneg hep.le (by linarith)) ((div_le_self hep.le (by linarith)).trans he1))
  have hTauLeFourTau : sc.τ ≤ 4 * tau2 S := by
    have : 0 ≤ ZeroEstimates.tau2 S := by unfold ZeroEstimates.tau2; positivity
    linarith
  have hXNondeg : ∀ α, Uniform2 (X α) := ZeroEstimates.nondegenerate_component3 hX
  have hCZeroNonneg : (0 : ℝ) ≤ c₀ := c₀.2
  have hCZeroLeOne : (c₀ : ℝ) ≤ 1 := by
    rw [hc₀]; exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have hC0Sqrt : (c₀ : ℝ) * Real.sqrt (Fintype.card σ) = 1 := by
    rw [hc₀, Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]; norm_num
  obtain ⟨y, hy, hyx⟩ := h X hX
  have hyr : IsRat w.d (c₀ • y) (c₀ * R) (c₀ * D) := hy.smul w.additionLawsExistIff c₀
  have hst : HasUniformProfileBounds sc.ω S sc.n fun (_ : Nat.Primes) α => c₀ • a α := by
    refine ⟨fun P _ => ⟨fun α => (J α).toBoundedStep.smul c₀, fun α m μ => ?_⟩, ha.2.1, ha.2.2⟩
    have h1 : ((a α m μ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast (J α).le_one m μ
    have h2 : (0 : ℝ) ≤ a α m μ := (a α m μ).2
    show ((c₀ * a α m μ : ℝ≥0) : ℝ) ≤ S
    push_cast
    nlinarith
  have ht := ZeroEstimates.shift_chain_of_integer_lifts (by linarith) hst hq hX
  have hex : ∀ P : Nat.Primes, ∃ E : σ → SampleDomain → ZMod ((P : ℕ) ^ sc.n), P ∈ sc.ω.S →
      Uniform2 (fun o α => E α o) ∧ ∀ α, prob (fun o => E α o ≠ project2 ((P : ℕ) ^ sc.n) (lift2 (X α)) o) ≤ sc.τ := by
    intro P
    by_cases hP : P ∈ sc.ω.S
    · have hPLeY : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
      have hq' : ∀ α, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ * q α := by
        intro α
        have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) hPLeY _
        have h2 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h1
        have h3 := (J α).hat
        linarith
      obtain ⟨E, hShearNondeg, hShearApprox⟩ := ShearApproximation.exists_nondegenerate_prime_power_coupling hX P sc.n hτ1 hq'
      exact ⟨E, fun _ => ⟨hShearNondeg, hShearApprox⟩⟩
    · exact ⟨fun _ _ => 0, fun h' => absurd h' hP⟩
  choose E hE using hex
  have hUnivBound := (w.weighted_box_sum_path_approx Finset.univ (le_of_eq Finset.card_univ) Fintype.card_pos
    (fun α => (J α).Y (X α)) (fun _ => 1) sc.ω (fun α _ => (J α).mean _ (hXNondeg α))
    (fun α _ => (J α).approx _ (hXNondeg α)) (fun _ _ => le_rfl) (by linarith) (by linarith) hep he1 hep rfl
    (ShearApproximation.mass_le_one hN1 (by linarith) (by linarith) hep he1 sc.lambdaLe)).2
  simp only [one_smul] at hUnivBound
  have hUnivErrorBound := PrimeWeights2.forMostGoodPrimes_finset_conj (ω := sc.ω) Finset.univ (fun _ => sc.e)
    (fun α P => ∀ E' : SampleDomain → ZMod ((P : ℕ) ^ sc.n), IsApproximateReduction sc.τ E' (lift2 (X α)) →
      dist (w.A.restrictValue P ((J α).Y (X α))) (w.cone2 P sc.n (a α) E') ≤ sc.e)
    fun α _ => (J α).names (X α) (hXNondeg α)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hUnivErrorBound
  have hRS : (c₀ : ℝ) * R ≤ S ^ 7 := by
    rcases le_total 0 R with hRSign | hRSign
    · calc (c₀ : ℝ) * R ≤ 1 * R := mul_le_mul_of_nonneg_right hCZeroLeOne hRSign
        _ = R := one_mul R
        _ ≤ S ^ 7 := hR
    · have h1 : (c₀ : ℝ) * R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hCZeroNonneg hRSign
      have h2 : (0 : ℝ) ≤ S ^ 7 := by positivity
      linarith
  have hCardSuccMulErrorLe : (Fintype.card σ + 1 : ℝ) * sc.e ≤ 22 * S * S⁻¹ ^ 14 :=
    mul_le_mul (by linarith) hELe10 hep.le (by positivity)
  have hErrBound2 : (21 * Fintype.card σ + 1 : ℝ) * sc.e ≤ 22 * S * S⁻¹ ^ 14 :=
    mul_le_mul (by linarith) hELe10 hep.le (by positivity)
  have hErrorLeInvNinth : (Fintype.card σ : ℝ) * sc.e + sc.e ≤ S⁻¹ ^ 9 := by
    have h1 := ShearApproximation.scaled_inv_pow_le_of_add_five_le hS 9 14 (by norm_num)
    have e1 : (Fintype.card σ + 1 : ℝ) * sc.e = Fintype.card σ * sc.e + sc.e := by ring
    linarith
  have hTotalErrorLeInvSq : 20 * (Fintype.card σ : ℝ) * sc.e + sc.e + Fintype.card σ * sc.e ≤ S⁻¹ ^ 2 := by
    have h1 := ShearApproximation.scaled_inv_pow_le_of_add_five_le hS 2 14 (by norm_num)
    have e1 : (21 * Fintype.card σ + 1 : ℝ) * sc.e = 20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e := by
      ring
    linarith
  refine w.rational_approx_of_local_closeness hreg ht hyr hRS E (fun P hP => ⟨(hE P hP).1, fun α => ((hE P hP).2 α).trans hTauLeFourTau⟩)
    (g := fun _ => ε) (fun _ => hε) (e := ε) (by linarith) (PrimeWeights2.weighted_sum_le_of_bound (ω := sc.ω) fun _ _ => le_rfl) ?_
  refine PrimeWeights2.ForMostGoodPrimes.mono (ω := sc.ω) (PrimeWeights2.ForMostGoodPrimes.conj2 (ω := sc.ω) hUnivErrorBound hUnivBound) hErrorLeInvNinth ?_
  rintro P hP ⟨hn, hm⟩
  have hEP := hE P hP
  have hECoordNondeg := ZeroEstimates.nondegenerate_coord12 hEP.1
  have hyx' : dist y (coneSum Finset.univ fun α => (J α).Y (X α)) ≤ ε * Real.sqrt (Fintype.card σ) := hyx
  have hsum : dist (coneSum Finset.univ fun α => w.A.restrictValue P ((J α).Y (X α)))
      (coneSum Finset.univ fun α => w.cone2 P sc.n (a α) (E P α)) ≤ Fintype.card σ * sc.e := by
    refine (dist_finset_box_sum_le_sum_dist _ _ _).trans ?_
    calc ∑ α, dist (w.A.restrictValue P ((J α).Y (X α))) (w.cone2 P sc.n (a α) (E P α)) ≤ ∑ _α : σ, sc.e :=
          Finset.sum_le_sum fun α _ => hn α (Finset.mem_univ _) (E P α) ⟨hECoordNondeg α, hEP.2 α⟩
      _ = Fintype.card σ * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hDistToBoxSumLe : dist (w.A.restrictValue P y) (coneSum Finset.univ fun α => w.cone2 P sc.n (a α) (E P α)) ≤
      ε * Real.sqrt (Fintype.card σ) + (20 * Fintype.card σ * sc.e + sc.e) + Fintype.card σ * sc.e :=
    (dist_triangle4 _ (w.A.restrictValue P (coneSum Finset.univ fun α => (J α).Y (X α)))
      (coneSum Finset.univ fun α => w.A.restrictValue P ((J α).Y (X α))) _).trans
      (add_le_add (add_le_add ((AuxiliaryTheory.PrimeCoordinates.lipschitz_reduce P y _).trans hyx') hm) hsum)
  have hScaledBoxEq : w.coneSum2 P sc.n (fun α => c₀ • a α) (E P) =
      c₀ • coneSum Finset.univ fun α => w.cone2 P sc.n (a α) (E P α) := by
    unfold ZeroEstimates.Setup2.coneSum2
    rw [smul_boxSum]
    congr 1
    funext α
    exact w.cone_smul_profile P (J α).toBoundedStep c₀ (hECoordNondeg α)
  show dist (w.A.restrictValue P (c₀ • y)) (w.coneSum2 P sc.n (fun α => c₀ • a α) (E P)) ≤ ε + S⁻¹ ^ 2
  rw [AuxiliaryTheory.ArithmeticModel.reduce_smul, hScaledBoxEq, AuxiliaryTheory.MetricCone.dist_smul_smul]
  have hTotalErrorNonneg : 0 ≤ 20 * (Fintype.card σ : ℝ) * sc.e + sc.e + Fintype.card σ * sc.e := by positivity
  have hC0Bound : (c₀ : ℝ) * (20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e) ≤
      20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e := mul_le_of_le_one_left hTotalErrorNonneg hCZeroLeOne
  calc (c₀ : ℝ) * dist (w.A.restrictValue P y) (coneSum Finset.univ fun α => w.cone2 P sc.n (a α) (E P α))
      ≤ c₀ * (ε * Real.sqrt (Fintype.card σ) + (20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e)) := by
        refine mul_le_mul_of_nonneg_left ?_ hCZeroNonneg
        linarith
    _ = ε * (c₀ * Real.sqrt (Fintype.card σ)) +
          c₀ * (20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e) := by ring
    _ ≤ ε + S⁻¹ ^ 2 := by rw [hC0Sqrt]; linarith

end ZetaTheory.GridApproximation
