/- Reading edition
Proves computability of an explicit theta level bound and combines admissibility results
to obtain cone and frame realizations for sufficiently large multiples of four.
-/

module
public import P.AbelianHeights.U.UniformThetaReductionLevels
public import P.AbelianHeights.S.SiegelReductionIntoFundamentalSet
public import P.AbelianHeights.L.LevelModelExistencePart2
public import P.AbelianHeights.H.HomogeneousScalingFrameRealizationPart2
public import P.AbelianHeights.L.LevelHypothesesFrameData
public import P.AbelianHeights.C.CoefficientRingAlgebraAssembly
public import Mathlib.Computability.Partrec

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

private theorem primrec_pow5 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem primrec_factorial5 : Primrec Nat.factorial := by
  have hf : Primrec₂ fun n a : ℕ => (n + 1) * a :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp .fst (.const 1)) .snd
  refine (Primrec.nat_rec₁ 1 hf).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

private theorem primrec_symmetricIndexCount : Primrec symmetricIndexCount :=
  Primrec.nat_div.comp (Primrec.nat_mul.comp .id (Primrec.nat_add.comp .id (.const 1))) (.const 2)

private theorem primrec_reductionDenominatorBound : Primrec reductionDenominatorBound := by
  have h1 : Primrec fun g : ℕ => 2 * (g + 1) ^ 2 * 4 ^ g :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2)
      (primrec_pow5.comp (Primrec.nat_add.comp .id (.const 1)) (.const 2))) (primrec_pow5.comp (.const 4) .id)
  have h2 : Primrec fun g : ℕ => 2 + 2 * g ^ 2 * 2 ^ g :=
    Primrec.nat_add.comp (.const 2) (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (.const 2) (primrec_pow5.comp .id (.const 2))) (primrec_pow5.comp (.const 2) .id))
  exact Primrec.nat_mul.comp h1 (Primrec.nat_add.comp (primrec_pow5.comp h2 .id) (.const 1))

private theorem primrec_thetaErrorDenominator : Primrec thetaErrorDenominator := by
  have hs : Primrec fun g : ℕ => symmetricIndexCount g + 1 := Primrec.nat_add.comp primrec_symmetricIndexCount (.const 1)
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2)
    (primrec_factorial5.comp hs)) hs) (primrec_pow5.comp (.const 2) hs)

private theorem primrec_thetaLevelThreshold : Primrec₂ thetaLevelThreshold := by
  have hPrimrecSq : Primrec fun p : ℕ × ℕ => p.2 ^ 2 := primrec_pow5.comp .snd (.const 2)
  have h1 : Primrec fun p : ℕ × ℕ => 1 + 4 * p.1 * p.2 ^ 2 :=
    Primrec.nat_add.comp (.const 1) (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 4) .fst) hPrimrecSq)
  have h2 : Primrec fun p : ℕ × ℕ => 3 ^ (p.1 + 16 * p.1 * p.2 ^ 2) :=
    primrec_pow5.comp (.const 3)
      (Primrec.nat_add.comp .fst (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 16) .fst) hPrimrecSq))
  have h3 : Primrec fun p : ℕ × ℕ => 48 * 3 ^ (p.1 + 16 * p.1 * p.2 ^ 2) * p.2 ^ 6 * thetaErrorDenominator p.1 :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 48) h2)
      (primrec_pow5.comp .snd (.const 6))) (primrec_thetaErrorDenominator.comp .fst)
  exact Primrec.nat_add.comp h1 h3

theorem computable_dual_height_jump : Computable dual_height_jump :=
  (Primrec.nat_mul.comp (.const 2) (primrec_thetaLevelThreshold.comp .id primrec_reductionDenominatorBound)).to_comp.of_eq fun g =>
    (dual_height_jump.eq_1 g).symm

theorem admissible_of_dual_height_jump_le {g M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) (hle : dual_height_jump g ≤ M) :
    IsAdmissibleThetaLevel g (1 / reductionDenominatorBound g) M := by
  have hD : (0 : ℝ) < reductionDenominatorBound g := by exact_mod_cast reduction_denominator_bound_pos g
  have hL : 2 * thetaLevelThreshold g (reductionDenominatorBound g) ≤ M := (dual_height_jump.eq_1 g).symm.trans_le hle
  refine ⟨one_div_pos.mpr hD, hM, h4, fun g' hg' => ?_, theta_estimates_of_level_ge_bound (reduction_denominator_bound_pos g) (by omega),
    theta_estimates_of_level_ge_bound (reduction_denominator_bound_pos g) (by omega)⟩
  refine (siegel_reduction_exists g' hM h4).lower_left_trace_eq_zero (one_div_le_one_div_of_le ?_ ?_)
  · exact_mod_cast reduction_denominator_bound_pos g'
  · exact_mod_cast reduction_denominator_bound_mono hg'

theorem theta_realizations_of_level_bound : ∀ g : ℕ, 2 ≤ g → ∀ M : ℕ, 0 < M → dual_height_jump g ≤ M → 4 ∣ M →
    (∃ T : ThetaConeRealization g M, T.IsAdmissible7) ∧ thetaJacobianTrdegBound g M ∧ frameRealizableOverExtension g M ∧
      thetaJacobianIndependenceTransfer g M := by
  intro g hg M hM hle h4
  have hL := admissible_of_dual_height_jump_le hM h4 hle
  have hF : ∀ g' ≤ g, thetaJacobianProperties g' M := fun g' hg' => frame_data_of_level_hyp (hL.mono hg')
  obtain ⟨hfin, hFProp, -, -, hFLast⟩ := hF g le_rfl
  exact ⟨exists_good_level_model Growth4.exists_weighted_normalization Growth4.exists_regular_in_span_of_height_two
    Growth4.height_two_of_integral_extension Growth4.generic_regular_pair_base_change hg hL hF, hFProp, frame_realizable_of_finite hfin, hFLast⟩

end ArithmeticCore.AbelianHeights2
