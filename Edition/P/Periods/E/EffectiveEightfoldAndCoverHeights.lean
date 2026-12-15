/- Reading edition
Derives effective eightfold theta heights from divisible level estimates or effective
weighted tangent bounds and combines comparison estimates to control cover heights.
-/

import P.Periods.E.EffectivePeriodAndPolarizationConditions
import P.Periods.T.ThetaHeightBoundsFromFieldExtensions
import P.Periods.C.ComputableDivisibleThetaLevels

namespace PeriodLatticeRealization

open Matrix NumberField Module FieldOfDefinitionBounds AbelianVarietyArithmetic diagonalEqualizer diagonalEqualizer.stepFiber Jacobian2

variable {M β : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem eightfold_height_of_divisible_levels (h : UniformThetaHeightBound M C) (level : ∀ g, twiceFactorialPeriodBound g ∣ M g) (b : ℕ) :
    EffectiveEightfoldThetaHeight fun _ => b := exists_computable_theta_period_bound h level b

theorem exists_computable_bounded_max {f : ℕ × ℕ → ℕ} {k : ℕ → ℕ} (hf : Computable f) (hk : Computable k) :
    ∃ m : ℕ → ℕ, Computable m ∧ ∀ n, ∀ g ≤ k n, f (n, g) ≤ m n :=
  ⟨fun n => ((List.range (k n + 1)).map fun g => f (n, g)).sum, by fun_prop, fun n _ => le_sum_map_range fun g => f (n, g)⟩

theorem eightfold_height_of_effective_tangent (h : HeightFunctions.IsEffective) : EffectiveEightfoldThetaHeight id := by
  obtain ⟨M, C, hM, hC, h, level⟩ := exists_computable_divisible_levels h
  obtain ⟨S, hS, s⟩ := generatedBySmallTrace_of_finite
  have hComputable4 : Computable fun n => 32 * n := by fun_prop
  obtain ⟨m, cm, hm⟩ := exists_computable_bounded_max (hM.comp .snd) hComputable4
  have hComp := computable_selfPowerBound
  have cp : Computable levelThirtyTwoDegreeBound := by
    unfold levelThirtyTwoDegreeBound
    fun_prop
  obtain ⟨D, hDComputable, hD⟩ : ∃ D : ℕ → ℕ, Computable D ∧ ∀ n, torsionFieldDegreeBound (levelThirtyTwoDegreeBound n + m n) = D n :=
    ⟨_, Computable.comp (f := torsionFieldDegreeBound) (by unfold torsionFieldDegreeBound; fun_prop) (AbelianVarietyArithmetic.tailComplementSum.add cp cm), fun _ => rfl⟩
  obtain ⟨c, cc, hc⟩ := exists_computable_bounded_max (f := fun x => ((List.range (D x.1 + 1)).map (C x.2)).sum)
    (AbelianVarietyArithmetic.tailComplementSum.list_nat_sum (AbelianVarietyArithmetic.tailComplementSum.map (by fun_prop) (hC.comp (Computable.snd.comp .fst) .snd))) hComputable4
  replace hc (n g) (l : g ≤ 32 * n) (d) (l' : d ≤ D n) : C g d ≤ c n := (le_sum_map_range _ l').trans (hc n g l)
  obtain ⟨e, ce, he⟩ := exists_computable_bounded_max
    (f := fun x => M x.2 ^ x.2 * M x.2 ^ x.2 * (M x.2 ^ x.2 * M x.2 ^ x.2)) (by fun_prop) hComputable4
  obtain ⟨W, hW, w⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((boundedIntLists ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, AbelianVarietyArithmetic.tailComplementSum.list_nat_sum (AbelianVarietyArithmetic.tailComplementSum.map computable_height_coefficient_lists (AbelianVarietyArithmetic.tailComplementSum.list_length2 .snd)), fun _ => rfl⟩
  obtain ⟨Y, hY, y⟩ : ∃ Y : ℕ → ℕ, Computable Y ∧ ∀ n, Y n =
      selfPowerBound (D n) * (torsionLevelBound n n * (torsionLevelBound n n).factorial + torsionLevelBound n n + 1) := by
    obtain ⟨P, hPComputable, p⟩ : ∃ P : ℕ → ℕ, Computable P ∧ ∀ n, torsionLevelBound n n = P n := by
      unfold torsionLevelBound
      generalize selfPowerBound = τ, levelThirtyTwoDegreeBound = d at hComp cp ⊢
      exact ⟨fun n => d n + n + 3 ^ (τ (d n) * (n * n.factorial + n + 1)), by fun_prop, fun _ => rfl⟩
    simp only [p]
    generalize selfPowerBound = τ at hComp ⊢
    exact ⟨fun n => τ (D n) * (P n * (P n).factorial + P n + 1), by fun_prop, fun _ => rfl⟩
  refine ⟨fun n => S ((W (3 ^ (c n * (1 + Y n) + D n)) + 1) ^ e n + 16 * n) + 3 ^ (c n * (1 + Y n) + D n),
    by fun_prop, fun n K _ A σ U t u hb (hA : _ ≤ n) hK good x => ?_⟩
  specialize hm n
  specialize hD n
  specialize hc n
  specialize he n
  specialize y n
  beta_reduce
  generalize m n = m, D n = D, c n = c, e n = e, Y n = Y at hm hD hc he y ⊢
  have g₁ : 8 * AbelianVarietyGalois.dim A ≤ 32 * n := by omega
  have g₄ : 8 * AbelianVarietyGalois.dim A * 4 ≤ 32 * n := by omega
  obtain ⟨Ω, factor, own, k⟩ := exists_period_data_with_field_bounds n n K A σ U t u hb hA hK good x
  obtain ⟨j, remaining_condition, pr⟩ := exists_polarized_complex_structure factor.1
  refine ⟨Ω, j, factor, ?_, remaining_condition, ?_⟩
  · obtain ⟨M₀, hNormOne10, θ⟩ := h (8 * AbelianVarietyGalois.dim A)
    obtain ⟨L, _, z, rfl, deg, additional_joint_input_proof⟩ := own _ (levelThirtyTwoDegreeBound n + m) M₀ hNormOne10
      (le_add_right (le_add_left (by omega))) (le_add_left (hm _ g₁))
    rw [hD] at deg additional_joint_input_proof
    have le : n ≤ torsionLevelBound n n := le_add_right le_add_self
    exact (z.bounded_theta_height_of_log_height M₀ hNormOne10 (le_add_left deg) (θ.logHeight_le_of_integral_bounded z (hc _ g₁ _ deg)
      (additional_joint_input_proof.trans (Nat.cast_le.2 (by rw [y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, hNormOne10, θ⟩ := h (8 * AbelianVarietyGalois.dim A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (exists_bounded_theta_coordinate_field (b := levelThirtyTwoDegreeBound n + m) M₀ hNormOne10 le_self_add
    (le_add_left (hm _ g₄)))
  refine (s _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr (remaining_condition.power2.polarization_bound_of_theta_heights
    (H := 3 ^ (c * (1 + Y) + D)) M₀ hNormOne10 (level _) (le_add_right ?_) fun V ⟨hV, N, hN, hExp⟩ => ?_)).mono le_self_add
  · rw [thetaHeightPigeonholeBound, ← w]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (he _ g₄))
  obtain ⟨L, _, z, rfl, deg, additional_joint_input_proof⟩ := p V ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hV fun z => by
      rw [hExp, ← mem_fourfold_period_lattice_iff, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  rw [hD] at deg additional_joint_input_proof
  rw [← y] at additional_joint_input_proof
  exact ⟨L, ‹_›, z, rfl, (le_add_left deg).trans (Nat.lt_pow_self (by decide)).le,
    mul_height_le_three_pow_of_log_height (θ.logHeight_le_of_integral_bounded z (hc _ g₄ _ deg) additional_joint_input_proof)⟩

theorem cover_height_of_computable_beta (hβ : Computable β) (f : EffectivePeriodComparison) (q : IsogenyHeightTransfer) (s : EffectiveEightfoldThetaHeight β) :
    EffectiveCoverThetaHeight β := by
  obtain ⟨F, hF, f⟩ := f
  obtain ⟨Q, hQ, q⟩ := q
  obtain ⟨S, hS, s⟩ := s
  have := degree_discriminant_bound_computable
  have hH : Computable fun x : ℕ × ℕ => Q (degreeDiscriminantBound (β x.1 + 8 + x.2.factorial) + S x.1 +
      (9 * β x.1 + (F (S x.1 + 16 * β x.1 + x.2)).factorial)) := by
    generalize degreeDiscriminantBound = p at this ⊢
    fun_prop
  refine ⟨fun n k => Q (degreeDiscriminantBound (β n + 8 + k.factorial) + S n + (9 * β n + (F (S n + 16 * β n + k)).factorial)),
    hH, fun n k K _ A σ U t u hb hA hK good x Ω ⟨hBase, N, hN, ker, exp⟩ => ?_⟩
  obtain ⟨W, j, factor, low, remaining_condition, span⟩ := s n K A σ U t u hb hA hK good x
  have inside := f _ _ (S n + 16 * β n + k) _ W j Ω (by omega) factor remaining_condition (span.mono (by omega))
    ⟨hBase, N, hN, ker, fun v hvMem => by
      obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left k (S n + 16 * β n))
      rw [ha, mul_nsmul]
      exact nsmul_mem (exp v hvMem) a⟩
  have k₀ := k.factorial_ne_zero
  obtain ⟨T, out, -⟩ := exists_effective_form K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := period_data_of_normalized_exp (A := model5 A) (g := AbelianVarietyGalois.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ hBase hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := exists_bounded_field_of_residues (n := β n + 8 + k.factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.toLevelStructure k₀ r)
    (by omega) k₀ le_add_self fun _ => B.hasCompatibleGaloisLift k₀ r
  exact eq ▸ q _ _ _ _ L z W (le_add_left (by omega)) (Nat.factorial_ne_zero _)
    (le_add_right (le_add_right (le_add_right deg))) factor.1 (low.mono (le_add_right le_add_self)) (eq.symm ▸ inside)

end PeriodLatticeRealization
