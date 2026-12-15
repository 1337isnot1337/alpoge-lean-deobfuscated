/- Reading edition
Constructs computable bounds for theta heights and polarized period data, then combines
them with search procedures to produce lists of period polynomial encodings.
-/

import P.Periods.P.PeriodEncodingUniquenessAndSearch
import P.Periods.E.EightfoldThetaHeightCertificates
import P.Periods.E.EffectivePeriodPolynomialEnumeration

namespace PeriodLatticeRealization

open Matrix NumberField Module FieldOfDefinitionBounds AbelianVarietyArithmetic diagonalEqualizer diagonalEqualizer.stepFiber Jacobian2

def BoundedPolarizedPeriodData (b n h : ℕ) : Prop := ForBoundedPeriodLattices b n fun {g} Λ => ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
  IsSiegelLatticeEmbedding Λ Ω ∧ HasBoundedThetaHeight h Ω ∧ IsComplexStructure (periodMatrix Ω) j ∧ GeneratedBySmallTrace j (-J _ ℤ) h

attribute [local irreducible] Computable in
theorem exists_computable_period_data_bound2 : ∃ H : (ℕ × ℕ) × ℕ → ℕ, Computable H ∧ ∀ M C, UniformThetaHeightBound M C → (∀ g, twiceFactorialPeriodBound g ∣ M g) →
    ∀ b m D n, torsionFieldDegreeBound (levelThirtyTwoDegreeBound b + m) = D → (∀ g ≤ 32 * b, M g ≤ m) → (∀ g ≤ 32 * b, ∀ d ≤ D, C g d ≤ n) →
      (∀ g ≤ 32 * b, M g ^ g * M g ^ g * (M g ^ g * M g ^ g) ≤ n) → BoundedPolarizedPeriodData b n (H ((n, b), D)) := by
  obtain ⟨S, hS, s⟩ := generatedBySmallTrace_of_finite
  obtain ⟨W, hW, w⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((boundedIntLists ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, AbelianVarietyArithmetic.tailComplementSum.list_nat_sum (AbelianVarietyArithmetic.tailComplementSum.map computable_height_coefficient_lists (AbelianVarietyArithmetic.tailComplementSum.list_length2 .snd)), fun _ => rfl⟩
  obtain ⟨Y, hY, y⟩ : ∃ Y : (ℕ × ℕ) × ℕ → ℕ, Computable Y ∧ ∀ n b D, Y ((n, b), D) =
      selfPowerBound D * (torsionLevelBound b n * (torsionLevelBound b n).factorial + torsionLevelBound b n + 1) := by
    have hComp := computable_selfPowerBound
    have cp : Computable levelThirtyTwoDegreeBound := by
      unfold levelThirtyTwoDegreeBound
      fun_prop
    obtain ⟨P, hPComp, p⟩ : ∃ P : ℕ × ℕ → ℕ, Computable P ∧ ∀ n b, torsionLevelBound b n = P (n, b) := by
      unfold torsionLevelBound
      generalize selfPowerBound = τ, levelThirtyTwoDegreeBound = d at hComp cp ⊢
      exact ⟨fun x => d x.2 + x.1 + 3 ^ (τ (d x.2) * (x.1 * x.1.factorial + x.1 + 1)), by fun_prop, fun _ _ => rfl⟩
    simp only [p]
    generalize selfPowerBound = τ at hComp ⊢
    exact ⟨fun x => τ x.2 * (P x.1 * (P x.1).factorial + P x.1 + 1), by fun_prop, fun _ _ _ => rfl⟩
  refine ⟨fun x => S ((W (3 ^ (x.1.1 * (1 + Y x) + x.2)) + 1) ^ x.1.1 + 16 * x.1.2) + 3 ^ (x.1.1 * (1 + Y x) + x.2),
    by fun_prop, fun M C h level b m D n hD hm hc he K _ A σ U t u hb hA hK good x => ?_⟩
  specialize y n b D
  dsimp only
  generalize Y ((n, b), D) = Y at y ⊢
  have g₁ : 8 * AbelianVarietyGalois.dim A ≤ 32 * b := by omega
  have g₄ : 8 * AbelianVarietyGalois.dim A * 4 ≤ 32 * b := by omega
  obtain ⟨Ω, factor, own, k⟩ := exists_period_data_with_field_bounds b n K A σ U t u hb hA hK good x
  obtain ⟨j, hJSpec, pr⟩ := exists_polarized_complex_structure factor.1
  refine ⟨Ω, j, factor, ?_, hJSpec, ?_⟩
  · obtain ⟨M₀, hNormOne10, θ⟩ := h (8 * AbelianVarietyGalois.dim A)
    obtain ⟨L, _, z, rfl, deg, additional_joint_input_proof⟩ := own _ (levelThirtyTwoDegreeBound b + m) M₀ hNormOne10
      (le_add_right (le_add_left (by omega))) (le_add_left (hm _ g₁))
    rw [hD] at deg additional_joint_input_proof
    have le : n ≤ torsionLevelBound b n := le_add_right le_add_self
    exact (z.bounded_theta_height_of_log_height M₀ hNormOne10 (le_add_left deg) (θ.logHeight_le_of_integral_bounded z (hc _ g₁ _ deg)
      (additional_joint_input_proof.trans (Nat.cast_le.2 (by rw [y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, hNormOne10, θ⟩ := h (8 * AbelianVarietyGalois.dim A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (exists_bounded_theta_coordinate_field (b := levelThirtyTwoDegreeBound b + m) M₀ hNormOne10 le_self_add
    (le_add_left (hm _ g₄)))
  refine (s _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr (hJSpec.power2.polarization_bound_of_theta_heights
    (H := 3 ^ (n * (1 + Y) + D)) M₀ hNormOne10 (level _) (le_add_right ?_) fun V ⟨hV, N, hN, hNSpec⟩ => ?_)).mono le_self_add
  · rw [thetaHeightPigeonholeBound, ← w]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (he _ g₄))
  obtain ⟨L, _, z, rfl, deg, additional_joint_input_proof⟩ := p V ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hV fun z => by
      rw [hNSpec, ← mem_fourfold_period_lattice_iff, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  rw [hD] at deg additional_joint_input_proof
  rw [← y] at additional_joint_input_proof
  exact ⟨L, ‹_›, z, rfl, (le_add_left deg).trans (Nat.lt_pow_self (by decide)).le,
    mul_height_le_three_pow_of_log_height (θ.logHeight_le_of_integral_bounded z (hc _ g₄ _ deg) additional_joint_input_proof)⟩

theorem exists_bounded_representation3 : ∃ β : ℕ → ℕ, (∀ n, β n ≤ n) ∧ EffectiveEightfoldThetaHeight β ∧ ∀ M C, UniformThetaHeightBound M C →
    (∀ g, twiceFactorialPeriodBound g ∣ M g) → ∀ b n, b ≤ n → aggregateLevelHeightBound M C b ≤ n → b ≤ β n := by
  classical
  obtain ⟨H, hH, h⟩ := exists_computable_period_data_bound2
  obtain ⟨G, hG, le⟩ := exists_computable_bounded_max (f := fun x => ((List.range (x.1 + 1)).map fun D => H (x, D)).sum)
    (tailComplementSum.list_nat_sum (tailComplementSum.map (tailComplementSum.computable_list_range4 (tailComplementSum.add .fst (.const 1))) (h := fun x D => H (x, D)) hH)) .id
  refine ⟨fun n => Nat.findGreatest (BoundedPolarizedPeriodData · n (G n)) n, fun n => Nat.findGreatest_le n, ⟨G, hG, fun n =>
    Nat.findGreatest_spec (P := (BoundedPolarizedPeriodData · n (G n))) n.zero_le fun K _ _ _ _ _ _ o => absurd o finrank_pos.not_ge⟩,
    fun M C θ level b n l p => Nat.le_findGreatest l fun K _ A σ U t u hb hA hK good x => ?_⟩
  have s {f : ℕ → ℕ} {i k : ℕ} (o : i ≤ k) : f i ≤ ∑ i ∈ .range (k + 1), f i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 o)
  have q := fun g (o : g ≤ 32 * b) => ((s o).trans le_add_self).trans p
  obtain ⟨Ω, j, a₁, a₂, a₃, a₄⟩ := h M C θ level b _ _ n rfl (fun _ => s)
    (fun g o d o' => ((s o').trans le_add_self).trans (q g o)) (fun g o => le_self_add.trans (q g o))
      K A σ U t u hb hA hK good x
  have := (le_sum_map_range (fun D => H ((n, b), D)) (le_self_add.trans p)).trans (le n b l)
  exact ⟨Ω, j, a₁, a₂.mono this, a₃, a₄.mono this⟩

theorem exists_computable_encoding_lists : EffectivePeriodPolynomialEnumeration := by
  intro _ field
  obtain ⟨β, hβ, s, hSSpec⟩ := exists_bounded_representation3
  obtain ⟨H, hH, complete⟩ := s.exists_small_standard_certificate hβ
  obtain ⟨R, hR, search⟩ := computable_period_encoding_search field
  have n : Computable fun x : (ℕ × ℕ) × AbelianVarietyGalois.AlgNumbers × ℕ => x.2.2 := tailComplementSum.snd .snd
  have := hH.comp (n.pair (tailComplementSum.add (tailComplementSum.add n (tailComplementSum.toPaired .fst)) (tailComplementSum.snd .fst)))
  refine ⟨_, ComputableFormRepresentationBound.computable_list_flatMap (tailComplementSum.computable_list_range4 (tailComplementSum.add (tailComplementSum.toPaired .fst) (.const 1)))
    (hR.comp ((tailComplementSum.snd .fst).pair (Computable.snd.pair (this.comp .fst)))), fun b E α n _ h₂ =>
      ⟨fun x hx => ?_, fun e C hCMem p deg additional_joint_input_proof A good => ?_⟩⟩
  · obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨k, m, c, valid, certificate_valid⟩ := (search α n g _).1 x hx
    obtain ⟨A, good, hValid13⟩ := statement_of_good_tables theta_reduction_criterion g k m c _ n h₂ valid
    exact ⟨A, ⟨good.1.trans (Nat.lt_succ_iff.1 (List.mem_range.1 hg)), good.2⟩, certificate_valid A hValid13⟩
  · have l := hSSpec _ _ (theta_bounds_of_weighted_tangent hCMem) (rigidity_level_dvd_scaled_level e) b (n + b + E) (by omega)
      (le_add_left p)
    obtain ⟨k, m, c, valid, small, hValid13⟩ := complete _ n (n + b + E) A h₂ (by omega)
      (deg.trans (min_le_min_right _ l)) additional_joint_input_proof ⟨good.1.trans l, good.2⟩
    obtain ⟨x, hx, certificate_valid⟩ := (search α n _ _).2 k m c valid small
    exact ⟨x, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hx⟩, certificate_valid A hValid13⟩

end PeriodLatticeRealization
