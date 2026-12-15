/- Reading edition
Combines theta translation identities and determinant lower bounds to construct a finite
bihomogeneous system representing theta constants, series and fourth powers of fibre
determinants.
-/

import P.Periods.T.ThetaJetReindexingAndReduction
import P.AdditionalResults.B.BihomogeneousHeightComparison

section

open ArithBounds.CoordinateBoundParameters
namespace PeriodLatticeRealization

open Height Module

def ThetaTangentHeightBound (g N c : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (Ω : Matrix (Fin g) (Fin g) ℂ)
  (a : RealCoordinatePair (Fin g)) y x w, IsPeriodMatrix Ω → matchesClassValue i y (thetaNullValue N Ω) →
    matchesClassValue i x (trivialAbelianVariety N Ω a) →
    matchesClassValue i w (tangent2 N Ω a) →
      (g + 1) * logHeight x + logHeight y ≤ logHeight w + c * finrank ℚ L

def ComputableBound : Prop := ∃ c : ℕ → ℕ → ℕ, Computable₂ c ∧ ∀ g N : ℕ, 2 * reductionConstant g ≤ N → 4 ∣ N →
    ThetaTangentHeightBound g N (c g N)

end PeriodLatticeRealization

end

section

open ArithBounds.CoordinateBoundParameters
namespace PeriodLatticeRealization

open Matrix Complex ArithmeticCore.AbelianHeights2

variable {g N : ℕ}

private theorem combined_consistency_factorization {Ω : Matrix (Fin g) (Fin g) ℂ} (h : IsPeriodMatrix Ω)
    (a b : RealCoordinatePair (Fin g)) (l : Fin g → ℤ) :
    expPiI (2 * (parameterTimesShear b l ⬝ᵥ periodMap Ω a)) * term Ω b l =
      expPiI (-(complexifyVector a.1 ⬝ᵥ periodMap Ω a)) * expPiI (symplecticPairing3 b a) * term Ω
        (a + b) l := by
  rw [mul_assoc, term_translate_by_torsion h.1, ← mul_assoc, ← exp_pi_i_add, neg_add_cancel, exp_pi_i_zero, one_mul]

private theorem theta_value_entry_eq_phase_mul {Ω : Matrix (Fin g) (Fin g) ℂ} (h : IsPeriodMatrix Ω)
    (a : RealCoordinatePair (Fin g)) (b : BoundedCoordinatePair (Fin g) N) :
    thetaJetEntry N (Ω, periodMap Ω a) (.inr b) (.inl (.inl true)) =
      expPiI (-(complexifyVector a.1 ⬝ᵥ periodMap Ω a)) * thetaCharacteristicPhase b * eventual_base_mem N Ω a b none := by
  simp only [right_jet_eq_weighted_theta_sum (P := (Ω, periodMap Ω a)) h, Pi.smul_apply, smul_eq_mul, weightedThetaJetSeries,
    thetaJetWeight, combined_consistency_factorization h, eventual_base_mem,
    of_apply, jets_eq_tsum, Option.elim_none, ite_true, one_mul, tsum_mul_left]
  ring

private theorem theta_deriv_entry_eq_phase_mul {Ω : Matrix (Fin g) (Fin g) ℂ} (h : IsPeriodMatrix Ω)
    (a : RealCoordinatePair (Fin g)) (b : BoundedCoordinatePair (Fin g) N)
    (j : Fin g) : thetaJetEntry N (Ω, periodMap Ω a) (.inr b) (.inl (.inr j)) =
      expPiI (-(complexifyVector a.1 ⬝ᵥ periodMap Ω a)) * thetaCharacteristicPhase b *
        (eventual_base_mem N Ω a b (some j) - a.1 j * eventual_base_mem N Ω a b none) := by
  have e : ∑' l, parameterTimesShear (boundedToRealPair b) l j * term Ω (a + boundedToRealPair b) l =
      jets2 Ω (a + boundedToRealPair b) (some j) - a.1 j * jets2 Ω
        (a + boundedToRealPair b) none := by
    rw [jets_eq_tsum, jets_eq_tsum, ← tsum_mul_left,
      ← (summable_norm_jet_terms h.2 _ _).of_norm.tsum_sub
      ((summable_norm_jet_terms h.2 _ _).of_norm.mul_left _)]
    refine tsum_congr fun l => ?_
    simp only [parameterTimesShear, Option.elim, Prod.fst_add, Pi.add_apply, ofReal_add]
    ring
  simp only [right_jet_eq_weighted_theta_sum (P := (Ω, periodMap Ω a)) h, Pi.smul_apply, smul_eq_mul, weightedThetaJetSeries,
    thetaJetWeight, combined_consistency_factorization h, eventual_base_mem,
    of_apply, ite_true, mul_left_comm (parameterTimesShear _ _ _), tsum_mul_left, e]
  ring

theorem exists_theta_and_det_scale {Ω : Matrix (Fin g) (Fin g) ℂ} (h : IsPeriodMatrix Ω)
    (a : RealCoordinatePair (Fin g)) : ∃ d : ℂ, 1 ≤ ‖d‖ ∧
    (∀ b : BoundedCoordinatePair (Fin g) N,
      thetaSeries N Ω (periodMap Ω a) b = d * thetaCharacteristicPhase b * trivialAbelianVariety N Ω a b) ∧
      ∀ f, thetaFibreDeterminant N f (Ω, periodMap Ω a) = d ^ (g + 1) * (∏ i,
        thetaCharacteristicPhase (f i)) * tangent2 N Ω a f := by
  refine ⟨expPiI (-(complexifyVector a.1 ⬝ᵥ periodMap Ω a)), ?_, fun b => ?_, fun f => ?_⟩
  · rw [norm_exp_pi_i, periodMap, dotProduct_add, dot_product_complexify, neg_im, add_im,
      ofReal_im, add_zero, im_complexify_dot_product,
      im_mul_vec_complexify, mul_neg, neg_neg, Real.one_le_exp_iff]
    exact mul_nonneg Real.pi_pos.le (by simpa using h.2.posSemidef.dotProduct_mulVec_nonneg a.1)
  · exact theta_value_entry_eq_phase_mul h a b
  · rw [thetaFibreDeterminant, tangent2,
      show expPiI (-(complexifyVector a.1 ⬝ᵥ periodMap Ω a)) ^ (g + 1) * ∏ i, thetaCharacteristicPhase (f i) =
      ∏ i, expPiI (-(complexifyVector a.1 ⬝ᵥ periodMap Ω a)) * thetaCharacteristicPhase (f i) by
        simp [Finset.prod_mul_distrib], ← det_mul_column,
      ← det_transpose, ← det_transpose (of _)]
    refine det_eq_of_forall_row_eq_smul_add_const (fun t => t.elim 0 fun j =>
      -(a.1 j : ℂ)) none rfl fun t i => ?_
    cases t with
    | none => simpa [trivialAbelianVariety] using theta_value_entry_eq_phase_mul h a (f i)
    | some j =>
      simp only [transpose_apply, of_apply, submatrix_apply, Option.elim_some, id, theta_deriv_entry_eq_phase_mul h]
      ring

theorem exists_fibre_det_exp_lower_bound (hN : 2 * reductionConstant g ≤ N) : ∃ r c : ℝ, 0 < c ∧
    4 ^ g * r < Real.pi / (32 * (g + 1).factorial) ∧ ∀ P : ThetaEvaluationPoint g, LatticeBasisCoordinateBound P.1 →
      ∃ f, c * Real.exp (-(r * imaginaryTrace2 P.1)) ≤ ‖thetaFibreDeterminant N f P‖ ^ 4 := by
  have L₀ : (0 : ℝ) < reductionConstant g := by
    unfold reductionConstant
    positivity
  have hN' : 2 * (reductionConstant g : ℝ) ≤ N := by exact_mod_cast hN
  have N₀ : (0 : ℝ) < N := by linarith
  refine ⟨4 * (4 * Real.pi * (g + 1) * g ^ 2 / N ^ 2), (1 / (2 * N ^ g)) ^ 4, by positivity,
    lt_of_le_of_lt ?_ (theta_level_error_lt_factorial_bound g), fun P hP => ?_⟩
  · rw [Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), mul_comm 4, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  obtain ⟨E, hE⟩ := hP.siegelProof.exists_period_map_equiv
  obtain ⟨a, ha⟩ := E.surjective P.2
  obtain ⟨d, d₁, -, hd⟩ := exists_theta_and_det_scale (N := N) hP.siegelProof a
  obtain ⟨f, hf⟩ := hP.exists_shifted_wronskian_lower_bound (N := N) (by omega) a
  refine ⟨f, ?_⟩
  have e : ‖thetaFibreDeterminant N f P‖ = ‖d‖ ^ (g + 1) * ‖wronskian2 P.1 fun i =>
    a + boundedToRealPair (f i)‖ := by
    have e₁ : tangent2 N P.1 a f = (∏ i, expPiI (symplecticPairing3 (boundedToRealPair (f i)) a)) *
      wronskian2 P.1 fun i => a + boundedToRealPair (f i) :=
      det_mul_column _ _
    rw [show P = (P.1, periodMap P.1 a) by rw [← hE, ha], hd, e₁]
    simp [thetaCharacteristicPhase, dot_product_complexify, norm_exp_pi_i]
  rw [mul_assoc 4, ← mul_neg, show (4 : ℝ) * _ = (4 : ℕ) * _ from rfl, Real.exp_nat_mul, ← mul_pow,
    e]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  exact hf.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ d₁))
    (by positivity))

end PeriodLatticeRealization

end

section

open ArithBounds.CoordinateBoundParameters
namespace PeriodLatticeRealization

open Matrix Complex ArithmeticCore.AbelianHeights2 BoundedFourierSystems

variable {g N : ℕ}

private theorem finite_criteria_card_le (hN : N ≠ 0) (p : ThetaJetTransformation g N → Prop) :
    Finite {s // p s} ∧ Nat.card {s // p s} ≤ (N ^ (2 * g) * (4 * N ^ 2)) ^ (2 * N ^ (2 * g)) := by
  have h : 0 < 4 * N ^ 2 := by positivity
  let f : {s // p s} → ThetaRowIndex g N → BoundedCoordinatePair (Fin g) N × Polynomial.nthRootsFinset (4 * N ^ 2)
    (1 : ℂ) := fun s b =>
    (b.elim s.1.left s.1.right,
      ⟨s.1.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.1.theta_phase_pow_eq_one b)⟩)
  have inj : Function.Injective f := fun s t e => Subtype.ext <| ThetaJetTransformation.ext
    (funext fun b => congrArg Prod.fst (congrFun e (.inl b))) (funext fun b =>
      congrArg Prod.fst (congrFun e (.inr b)))
    (funext fun b => congrArg (·.2.1) (congrFun e b))
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (BoundedCoordinatePair (Fin g) N) = N ^ (2 * g) := by simp [two_mul, pow_add]
  rw [Nat.card_fun, Nat.card_prod, Nat.card_sum, e, Nat.card_eq_finsetCard, ← two_mul]
  gcongr
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

private theorem norm_iteratedJump_eq_theta (hM : N ≠ 0) (s : ThetaJetTransformation g N) (P : ThetaEvaluationPoint g)
    (r : ThetaRowIndex g N)
    (t : ThetaColumnIndex g) : ‖s.importedIteratedJumpAckermannBound P r t‖ = ‖thetaJetEntry N P (r.map s.left s.right) t‖ := by
  rw [ThetaJetTransformation.importedIteratedJumpAckermannBound, Pi.smul_apply, norm_smul,
    norm_eq_one_of_pow_eq_one (s.theta_phase_pow_eq_one r) (by positivity),
    one_mul]

private theorem norm_thetaConstant_eq_theta (hM : N ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (h : IsPeriodMatrix Ω) (b : BoundedCoordinatePair (Fin g) N) :
    ‖thetaConstant N Ω b‖ = ‖theta7 Ω (boundedToRealPair b)‖ := by
  rw [theta_constant_eq_phase_mul_char h.1, norm_mul, norm_eq_one_of_pow_eq_one (theta_phase_pow_eq_one2 b) (by
    positivity),
    one_mul]

private theorem norm_iteratedJump_inl_eq (hM : N ≠ 0) (s : ThetaJetTransformation g N) {P : ThetaEvaluationPoint g}
    (h : IsPeriodMatrix P.1)
    (a : BoundedCoordinatePair (Fin g) N) :
      ‖s.importedIteratedJumpAckermannBound P (.inl a) (.inl (.inl false))‖ = ‖theta7 P.1 (boundedToRealPair (s.left a))‖ :=
  (norm_iteratedJump_eq_theta hM s P (.inl a) (.inl (.inl false))).trans (norm_thetaConstant_eq_theta hM h (s.left a))

private theorem hasDerivAt_of_mul_eq_scalar_mul {F : ℂ → ℂ} {η c x : ℂ} {n : ℕ} (hn : n ≠ 0) (hη : η ^ n = 1)
    (h : HasDerivAt (fun t => η * F t) (c * (η * x)) 0) : HasDerivAt F (c * x) 0 := by
  have h0 : η ≠ 0 := fun e => by simp [e, hn] at hη
  simpa only [mul_left_comm c, inv_mul_cancel_left₀ h0] using h.const_mul η⁻¹

theorem exists_bihomogeneous_theta_system (hN : 2 * reductionConstant g ≤ N) (h₂ : Even N) :
    ∃ (S : Type) (_ : Fintype S)
    (X : BihomogeneousSystem (Sym2 (Fin g) ⊕ Fin g) (BoundedCoordinatePair (Fin g) N) (BoundedCoordinatePair (Fin g) N)
      (Option (Fin g) → BoundedCoordinatePair (Fin g) N) S 8
      (4 * (g + 1))) (r t : ℝ), X.Sized2 (combinedDimensionLevelBound g N) ∧ 4 ^ g * r < t ∧
      (∀ χ, CoversQuarterClasses χ → X.HasBaseDecay χ t) ∧ X.HasExponentialFormLowerBound r ∧
      ∃ (s : S) (n : ℂ), ∀ P : ThetaEvaluationPoint g, IsPeriodMatrix P.1 → ∃ ξ ∈ X.domain,
        X.base s ξ = thetaConstant N P.1 ∧
        X.fibre s ξ = thetaSeries N P.1 P.2 ∧ X.form s ξ = fun f =>
          n * thetaFibreDeterminant N f P ^ 4 := by
  have hL : reductionConstant g ≤ N := by omega
  have hM : N ≠ 0 := (lt_of_lt_of_le (by unfold reductionConstant; positivity) hL).ne'
  obtain ⟨fin, card⟩ := finite_criteria_card_le (g := g) hM ThetaJetTransformation.IsBiTotal
  let := Fintype.ofFinite {s : ThetaJetTransformation g N // s.IsBiTotal}
  obtain ⟨o, o₁, o₂⟩ := ThetaJetTransformation.exists_identity_change (g := g) (M := N)
  obtain ⟨hRNonneg3, hR⟩ := uniform_lower_bound_of_reduced g
  have hC := norm_theta_jet_entry_le_nat g hM (mul_ne_zero two_ne_zero hRNonneg3)
  obtain ⟨n, hn⟩ : ∃ n, n = N ^ (8 * Fintype.card (Option (Fin g))) := ⟨_, rfl⟩
  let W (s : ThetaJetTransformation g N) (P : ThetaEvaluationPoint g) (f : Option (Fin g) →
    BoundedCoordinatePair (Fin g) N) : ℂ :=
    (of fun i t : Option (Fin g) => s.importedIteratedJumpAckermannBound P (.inr (f i)) (.inl (t.elim (.inl true) .inr))).det
  have c₁ : Fintype.card (Sym2 (Fin g) ⊕ Fin g) ≤ (g + 2) ^ 2 := by
    have := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))
    rw [Fintype.card_prod, Fintype.card_fin] at this
    rw [Fintype.card_sum, Fintype.card_fin]
    nlinarith
  have c₂ : Fintype.card (BoundedCoordinatePair (Fin g) N) = N ^ (2 * g) := by simp [two_mul, pow_add]
  have c₃ : N ^ (2 * g) ≤ N ^ (2 * g * (g + 1)) := Nat.pow_le_pow_right hM.bot_lt (by nlinarith)
  have ex : ∀ (s : ThetaJetTransformation g N) f, HasBoundedFourierExpansion {ξ | IsPeriodMatrix (thetaPointOfCoords N ξ).1}
    (combinedDimensionLevelBound g N) fun ξ =>
      fourierMonomial (thetaCoordinateShiftExponent g N) ξ ^ (4 * (g + 1)) * (n * W s (thetaPointOfCoords N ξ) f ^ 4) :=
        fun s f => by
    have k := s.bounded_fourier_scaled_det_fourth hM (fun i => .inr (f i)) fun t => .inl (t.elim (.inl true) .inr)
    rw [← hn] at k
    simp only [Sum.isRight_inr, Finset.filter_true, Finset.card_univ, Fintype.card_option,
      Fintype.card_fin] at k
    refine k.mono (le_trans ?_ (show 4 * ((g + 2) * (N ^ 2 + N + 2 + 2 * g + (g + 2) ^ 2) +
      (g + 1).factorial) ≤ _ by
      unfold combinedDimensionLevelBound; omega))
    nlinarith [Nat.mul_le_mul_left (g + 1) c₁]
  have up : ∀ (s : ThetaJetTransformation g N) ξ, ThetaPointLowerBound N (2 * factorialPowerBound g) (thetaPointOfCoords N ξ) →
      (∀ r t, ‖s.importedIteratedJumpAckermannBound (thetaPointOfCoords N ξ) r t‖ ≤ combinedDimensionLevelBound g N) ∧
        ∀ f, ‖n * W s (thetaPointOfCoords N ξ) f ^ 4‖ ≤ combinedDimensionLevelBound g N := fun s ξ hξ => by
    have k := fun r t =>
      (norm_iteratedJump_eq_theta hM s _ r t).trans_le (hC _ (ThetaPointLowerBound.signMatrix (mul_ne_zero two_ne_zero hRNonneg3) hξ) hξ _ _)
    have le : n * ((g + 1).factorial * (3 ^ ((g + 4) * (2 * factorialPowerBound g)) * 4 ^ g) ^ (g +
      1)) ^ 4 ≤ combinedDimensionLevelBound g N := by
      rw [hn, Fintype.card_option, Fintype.card_fin]
      exact Nat.le_add_left _ _
    generalize 3 ^ ((g + 4) * (2 * factorialPowerBound g)) * 4 ^ g = C at k le
    refine ⟨fun r t => (k r t).trans (Nat.cast_le.2 (le_trans ?_ le)), fun f =>
      le_trans ?_ (Nat.cast_le.2 le)⟩
    · exact (((Nat.le_self_pow g.succ_ne_zero C).trans (Nat.le_mul_of_pos_left _
        (g + 1).factorial_pos)).trans
        (Nat.le_self_pow four_ne_zero _)).trans (Nat.le_mul_of_pos_left _
          (hn ▸ pow_pos hM.bot_lt _))
    · rw [norm_mul, norm_pow, Complex.norm_natCast]
      push_cast
      gcongr
      exact (det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => k _ _).trans_eq (by simp)
  have both : ∀ {s t : ThetaJetTransformation g N} {P Q Z}, s.AffineCompatible P Q → t.AffineCompatible P Z → ∃ c d : ℂ,
    c ≠ 0 ∧ d ≠ 0 ∧
      (fun a => s.importedIteratedJumpAckermannBound Q (.inl a) (.inl (.inl false))) = c • (fun a =>
        t.importedIteratedJumpAckermannBound Z (.inl a) (.inl (.inl false))) ∧
      (fun b => s.importedIteratedJumpAckermannBound Q (.inr b) (.inl (.inl true))) = d • (fun b =>
        t.importedIteratedJumpAckermannBound Z (.inr b) (.inl (.inl true))) ∧
      (fun f => n * W s Q f ^ 4) = (c ^ 8 * d ^ (4 * (g + 1))) • fun f => n * W t Z f ^ 4 := by
    rintro s t P Q Z ⟨c, d, hc, hd, h₁⟩ ⟨c', d', hc', hd', h₃⟩
    refine ⟨c' / c, d' / d, div_ne_zero hc' hc, div_ne_zero hd' hd, funext fun a => ?_,
      funext fun b => ?_,
      funext fun f => ?_⟩
    · have e : c * _ = c' * _ := (h₁.value2 (.inl a) false).symm.trans (h₃.value2 (.inl a) false)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hc]
    · have e : d * _ = d' * _ := (h₁.value2 (.inr b) true).symm.trans (h₃.value2 (.inr b) true)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hd]
    · rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, div_pow, div_pow, div_mul_div_comm,
        div_mul_eq_mul_div,
        ← h₃.stableLead f, h₁.stableLead f,
          mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hd))]
  let X : BihomogeneousSystem (Sym2 (Fin g) ⊕ Fin g) (BoundedCoordinatePair (Fin g) N) (BoundedCoordinatePair (Fin g) N)
    (Option (Fin g) → BoundedCoordinatePair (Fin g) N)
      {s : ThetaJetTransformation g N // s.IsBiTotal} 8 (4 * (g + 1)) :=
    { domain := {ξ | IsPeriodMatrix (thetaPointOfCoords N ξ).1}
      reduced := {ξ | IsReducedThetaPoint N (thetaPointOfCoords N ξ)}
      base := fun s ξ a => s.1.importedIteratedJumpAckermannBound (thetaPointOfCoords N ξ) (.inl a) (.inl (.inl false))
      fibre := fun s ξ b => s.1.importedIteratedJumpAckermannBound (thetaPointOfCoords N ξ) (.inr b) (.inl (.inl true))
      form := fun s ξ f => n * W s.1 (thetaPointOfCoords N ξ) f ^ 4
      denominator := thetaCoordinateShiftExponent g N
      size := fun ξ => imaginaryTrace2 (thetaPointOfCoords N ξ).1
      isOpen := is_open_siegel_coords
      isPreconnected := is_preconnected_siegel_coords
      siegel := fun ξ hξ => (IsReducedThetaPoint.reduced hξ).siegelProof
      floor_scaled_dim_mem_Icc := fun ξ hξ t ht => siegel_add_const_of_im_nonneg hξ ht
      baseBound4 := fun s a => ⟨_, by simpa using s.1.has_fourier_exp hM (.inl a) false⟩
      unitBound2 := fun s b => ⟨_, by simpa using s.1.has_fourier_exp hM (.inr b) true⟩
      bounded_fourier_scaled_frame_form := fun s f => ⟨_, ex s.1 f⟩
      conjugate := fun s s' ξ hξ => by
        obtain ⟨P, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨Q, k₁, k₃⟩ := s'.2.1 P h₁
        obtain ⟨combined, rfl⟩ := exists_theta_coords_of_is_symm hM k₁.1
        exact ⟨combined, k₁, both h₃ k₃⟩
      reduce := fun s ξ hξ => by
        obtain ⟨P, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨t, Q, k₁, k₂, k₃⟩ := primitive_model_of_integral_short hM h₂ h₁
        obtain ⟨combined, rfl⟩ := exists_theta_coords_of_is_symm hM k₂.reduced.symm
        exact ⟨⟨t, k₁⟩, combined, k₂, both h₃ k₃⟩
      upper := ⟨N ^ 2 * (4 * g + 8) * factorialPowerBound g, combinedDimensionLevelBound g N,
        {ξ | ThetaPointLowerBound N (2 * factorialPowerBound g) (thetaPointOfCoords N ξ)}, fun ξ hξ =>
          (hR N hM _ hξ).approximable_level_step_sub_inv hRNonneg3,
        fun ξ hξ => ThetaPointLowerBound.signMatrix (mul_ne_zero two_ne_zero hRNonneg3) hξ, fun ξ hξ B hB t ht =>
          (hR N hM _ hξ).shift hRNonneg3 hB ht,
        fun s ξ hξ => ⟨fun _ => (up s.1 ξ hξ).1 _ _, fun _ => (up s.1 ξ hξ).1 _ _, (up s.1 ξ hξ).2⟩⟩
      lower := fun s ξ hξ => by
        obtain ⟨a, ha⟩ := (IsReducedThetaPoint.reduced hξ).exists_theta_norm_ge_half hL
        obtain ⟨b, hb⟩ := IsReducedThetaPoint.exists_theta_norm_ge_half hξ hL
        obtain ⟨a, rfl⟩ := s.1.surjLeft a
        obtain ⟨b, rfl⟩ := s.1.surjRight b
        exact ⟨⟨a, ha.trans_eq (norm_iteratedJump_inl_eq hM _ (IsReducedThetaPoint.reduced hξ).siegelProof a).symm⟩, b,
          hb.trans_eq (norm_iteratedJump_eq_theta hM s.1 (thetaPointOfCoords N ξ) (.inr b) (.inl (.inl true))).symm⟩
      compact := fun t => by
        obtain ⟨K, k₁, k₂, k₃⟩ := exists_compact_of_reduced_and_bounded (g := g) hM t
        exact ⟨_, is_compact_theta_point_preimage hM k₁, fun ξ hξ => k₂ _ hξ, fun ξ hξ h =>
          k₃ _ hξ h⟩
      coordBound := fun s ξ hξ c d v hc hd => by
        have h4 : 4 * N ^ 2 ≠ 0 := by positivity
        simp only [theta_point_of_coords_add_smul] at hc hd
        refine coords_eq_zero_of_theta_point_zero hM
          ((IsReducedThetaPoint.reduced hξ).eq_zero_of_proportional_derivatives hL
          (theta_point_period_is_symm v) (c := c) (d := d) (fun b => ?_) fun b => ?_)
        · obtain ⟨a, rfl⟩ := s.1.surjLeft b
          exact hasDerivAt_of_mul_eq_scalar_mul h4 (s.1.theta_phase_pow_eq_one (.inl a)) (hc a)
        · obtain ⟨a, rfl⟩ := s.1.surjRight b
          exact hasDerivAt_of_mul_eq_scalar_mul h4 (s.1.theta_phase_pow_eq_one (.inr a)) (hd a) }
  obtain ⟨r, c, hc, hr, low⟩ := exists_fibre_det_exp_lower_bound hN
  have two : (g + 2) ^ 2 + 2 * g ≤ combinedDimensionLevelBound g N := le_trans (by nlinarith [Nat.zero_le (N ^ 2 + N)])
    (show 4 * ((g + 2) * (N ^ 2 + N + 2 + 2 * g + (g + 2) ^ 2)) ≤ _ by unfold combinedDimensionLevelBound; omega)
  have sized : X.Sized2 (combinedDimensionLevelBound g N) :=
    { card := ⟨by omega, by unfold combinedDimensionLevelBound; omega, by unfold combinedDimensionLevelBound; omega, by
        rw [Fintype.card_fun, c₂, Fintype.card_option, Fintype.card_fin, ← pow_mul,
          combinedDimensionLevelBound]; omega, by
        rw [← Nat.card_eq_fintype_card, combinedDimensionLevelBound]; omega⟩
      degree := le_trans (b := g * N ^ 2) (by simp [X, thetaCoordinateShiftExponent, Finsupp.degree_eq_sum])
        (by unfold combinedDimensionLevelBound; omega)
      base := fun s a => by
        simpa using (s.1.has_fourier_exp hM (.inl a) false).mono (B := combinedDimensionLevelBound g N) (by omega)
      fibre := fun s b => by
        simpa using (s.1.has_fourier_exp hM (.inr b) true).mono (B := combinedDimensionLevelBound g N) (by omega)
      form := fun s f => ex s.1 f
      upper := fun ξ hξ B hB t ht => by
        have k := (hR N hM _ hξ).shift hRNonneg3 (le_trans (by unfold combinedDimensionLevelBound; omega) hB) ht
        exact ⟨ThetaPointLowerBound.signMatrix (mul_ne_zero two_ne_zero hRNonneg3) k, fun s =>
          ⟨fun _ => (up s.1 _ k).1 _ _, fun _ => (up s.1 _ k).1 _ _, (up s.1 _ k).2⟩⟩ }
  refine ⟨_, _, X, r, _, sized, hr, fun χ hχ => ⟨12 ^ (2 * (g + 1).factorial * g), fun s ξ hξ =>
    ?_⟩,
    ⟨c, hc, fun s ξ hξ => ?_⟩, ⟨o, o₁⟩, n, fun P hP => ?_⟩
  · obtain ⟨a, ha⟩ := s.1.rowSupportSize χ hχ (torsion_of_smooth_case 4 (1, 0)) ⟨_, sub_zero _⟩
    exact ⟨a, (norm_iteratedJump_inl_eq hM _ (IsReducedThetaPoint.reduced hξ).siegelProof _).trans_le
      ((IsReducedThetaPoint.reduced hξ).norm_theta_le_exp_decay ha)⟩
  · obtain ⟨f, hf⟩ := low _ (IsReducedThetaPoint.reduced hξ)
    obtain ⟨f, rfl⟩ := s.1.surjRight.comp_left f
    refine ⟨f, hf.trans ?_⟩
    have e : W s.1 (thetaPointOfCoords N ξ) f =
        (∏ i, s.1.phase (.inr (f i))) * thetaFibreDeterminant N (s.1.right ∘ f) (thetaPointOfCoords N ξ) :=
          det_mul_column _ _
    change _ ≤ ‖n * W s.1 (thetaPointOfCoords N ξ) f ^ 4‖
    rw [e, norm_mul, norm_pow, norm_mul, norm_prod, Complex.norm_natCast,
      Finset.prod_eq_one fun i _ => norm_eq_one_of_pow_eq_one (s.1.theta_phase_pow_eq_one _) (by
        positivity), one_mul]
    exact le_mul_of_one_le_left (by
      positivity) (Nat.one_le_cast.2 (hn ▸ Nat.pos_of_ne_zero (pow_ne_zero _ hM)))
  · obtain ⟨ξ, rfl⟩ := exists_theta_coords_of_is_symm hM hP.1
    refine ⟨ξ, hP, ?_, ?_, ?_⟩ <;> simp only [X, W, o₂] <;> rfl

end PeriodLatticeRealization

end
