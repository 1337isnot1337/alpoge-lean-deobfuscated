/- Reading edition
Proves that either a coordinate-step subspace configuration exists or commutation modulo
primes forces divisibility by a polynomially bounded integer, and shows such
configurations force smallness.
-/

import P.PureShimura.M.ModularSubspaceAvoidanceTransport

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FinitenessEstimates.ExponentAssembly
open Matrix PureShimura2.L PureShimura2.Datum2 PureShimura2.H PureShimura2.FinitenessEstimates.Ab
open PureShimura2.PrimeFiltrationFamily (int_cast_mulVec_rat lie_image_span_mono)
open PureShimura2.LinearGroup (commutatorPreimage)
open PureShimura2.LinearGroup.HeightBoundedSubspaces (mem_commutatorPreimage_iff ad_cast_int)
open Siegel2.uniformHeightOrSubspace (Control IsShortProduct)
open Siegel2.uniformHeightOrSubspace.G (bound_mono8 isLinearApproach_one)
open MixedShimura3 (DoubleBracketRelation)

theorem exists_coordStep_or_divisor_bound (lv : F.CanonicalHeights2) (height_bound_of_growth_and_placement : SpanCongruenceBound) (cg : MixedShimura3.StabilizerSubspaceBound) (D : Datum2) : ∃ c : ℕ, ∀ (G H : Type) [Group G] [Group H] (ρ : Bool → G →* D.level2 3) 𝒯,
    StructuralData ρ 𝒯 → ∀ s ∈ 𝒯, ∀ (σ σ' : H →* D.level2 3) (A : Set H) y (B : ℝ) U N v x, 2 ≤ B → Control B y → TaggedSlotIndex σ A B → TaggedSlotIndex σ' A B → D.TorsionMatrixCompatibility U (s false) →
    D.IsCellProjection U N v → Stab (DomainSizeBound (s false) (s false)) (twoSidedOrbit σ σ' A y) → IsInvariant3 (ρ false) (ρ false) (twoSidedOrbit σ σ' A y) → IsCentral (twoSidedOrbit σ σ' A y) x →
    ad D.L ℝ (s false) *ᵥ x ≠ 0 → CoordStepRel 𝒯 v (s false) ∨ ∃ (w : _) (m : ℕ), DoubleBracketRelation D (s false) v w ∧ 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
      ∀ l : ℕ, l.Prime → (∀ z ∈ twoSidedOrbit σ σ' A y, Commute (gatherAt l z) (gatherAt l w)) → l ∣ m := by
  obtain ⟨c₁, height_bound_of_growth_and_placement⟩ := height_bound_of_growth_and_placement D
  obtain ⟨c₂, cg⟩ := cg D
  refine ⟨(c₁ * (c₁ + 1) + 1) * c₂, fun G H _ _ ρ 𝒯 F s hs σ σ' A y B U N v x hB hy sh hMem64 hn hp st hFirstCondition hSecondCondition ne => ?_⟩
  obtain ⟨b, n, w, -, hw, -, sp⟩ := height_bound_of_growth_and_placement H σ σ' A y B hB hy sh hMem64
  obtain ⟨sub, e⟩ := right_independent_of_basis_change hw sp
  obtain ⟨V, t, k, o⟩ := cg U _ N v n ((fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) ∘ w) (B ^ (c₁ * (c₁ + 1) + 1)) hn hp
    (hB.trans (scale_le_level_bound hB _)) (fun i => bound_mono8 (b c₁ _ (hw i)).1 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) (by unfold Stab; rwa [e])
  rw [← pow_mul] at o
  exact o.imp (realPeriodCoords lv F hs hFirstCondition st t (fun a p => (k a p).trans (forall_congr' fun z => imp_congr_left
    ⟨fun h u m => exists_cm_field_of_imaginary_roots (Set.forall_mem_range.2 h) u (e.ge m), fun h i => h _ (intCast_mem_realSpan (sub ⟨i, rfl⟩))⟩)) hSecondCondition ne)
    fun ⟨w, m, h0, h1, h2, h3⟩ => ⟨w, m, h0, h1, h2, fun l q hl => h3 l q fun i => hl _ (sub ⟨i, rfl⟩)⟩

def ConjugateCommutationDivisorBound : Prop := ForAllGradedFamilies fun D c _ _ ρ 𝒯 A B => ∀ s ∈ 𝒯, ∀ U N v, D.TorsionMatrixCompatibility U (s false) → D.IsCellProjection U N v → TaggedSlotIndex (ρ false) A B → ¬ CoordStepRel 𝒯 v (s false) →
  (TaggedSlotIndex (ρ true) A B → (∃ b, (fun _ => b) ∈ 𝒯) → s true ≠ s false → ∃ (w : _) (m : ℕ), DoubleBracketRelation D (s false) v w ∧ 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l : ℕ, l.Prime → (∀ γ, Commute (gatherAt l (ρ true γ * (ρ false γ)⁻¹).1.1) (gatherAt l w)) → l ∣ m) ∧
  ∀ T, Control B (ρ false T).1.1 → ρ false T ≠ 1 → ∃ (w : _) (m : ℕ), DoubleBracketRelation D (s false) v w ∧ 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l : ℕ, l.Prime → (∀ γ, Commute (gatherAt l (ρ false (γ * T * γ⁻¹)).1.1) (gatherAt l w)) → l ∣ m
theorem main_assembly2 (lv : F.CanonicalHeights2) (eq : heightComparison3) (un : PolyGrowthCongruentIsUnipotent) (height_bound_of_growth_and_placement : SpanCongruenceBound) (cg : MixedShimura3.StabilizerSubspaceBound) : ConjugateCommutationDivisorBound := fun D => by
  obtain ⟨c, rr⟩ := exists_coordStep_or_divisor_bound lv height_bound_of_growth_and_placement cg D
  obtain ⟨e, eq⟩ := eq D
  refine ⟨c, fun G _ ρ 𝒯 A B F gen hB s hs U N v hn hp sh hLevelCondition => ⟨fun hMem64 ⟨b, hb⟩ ne => ?_, fun T hT h1 => ?_⟩⟩
  · have st := pairOrbit_isPairingInvolution (ρ := ρ) gen
    have hStabB : Stab (DomainSizeBound b b) (pairOrbit ρ A) := realSpan_map_mem_of_generators _ _ (pairOrbit_induction
      (by rw [castReal_one, pairAd_apply, mul_one, one_mul, sub_self]; exact zero_mem _) fun j a y hy ih => pairing_mem_span_conj lv F (st j) hb hy ih a)
    obtain ⟨w, m, m0, m1, rho_inv_mul_rho, base_ad_cube_mul_vec⟩ := (rr G _ ρ 𝒯 F s hs _ _ (generatorPairs ρ A) 1 B U N v (s true - s false) hB (bound_mono8 isLinearApproach_one (by linarith))
      (by rintro _ ⟨_ | _, a, h, rfl⟩; exacts [sh a h, hMem64 a h]) (by rintro _ ⟨j, a, h, rfl⟩; exact sh a h) hn hp
      (fun y hy => pairAd_sub _ _ b b y ▸ add_mem (F.key false false _ (st false) s hs _ hb y hy) (hStabB y hy)) (st false)
      (fun z h => sub_eq_zero.2 (h _ (by
        have := F.key false true _ (st true) s hs _ hb _ (intCast_mem_realSpan mem_twoSidedOrbit_self)
        rwa [castReal_one, pairAd_apply, mul_one, one_mul, ← ad_sub, sub_sub_sub_cancel_right] at this)))
      fun k => ne (((eq _ hn.1).2 _ ((F.mem s hs).1 _)).1 (by rwa [mulVec_sub, ad_mulVec_self, sub_zero] at k)).symm).resolve_left hLevelCondition
    exact ⟨w, m, m0, m1, rho_inv_mul_rho, fun l q hl => base_ad_cube_mul_vec l q (pairOrbit_reduction_commute hl)⟩
  · have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
    have st : IsInvariant3 (ρ false) (ρ false) (twoSidedOrbit (ρ false) (ρ false) A (ρ false T).1.1) := fun γ => conj_mem_twoSidedOrbit (top γ)
    have hConjugateEq : ∀ γ, (ρ false γ).1.1 * (ρ false T).1.1 * (ρ false γ)⁻¹.1.1 = (ρ false (γ * T * γ⁻¹)).1.1 := fun γ => by
      rw [map_mul, map_mul, map_inv]; rfl
    have hStabConjugates : Stab (DomainSizeBound (s false) (s false)) (twoSidedOrbit (ρ false) (ρ false) A (ρ false T).1.1) := realSpan_map_mem_of_generators _ _ fun z hz => by
      obtain ⟨Z, hSplitLeft, hSplitRight⟩ := F.split
      rw [← pairAd_sub _ _ Z Z]
      refine add_mem (hSplitRight _ st s hs _ (intCast_mem_realSpan hz)) ?_
      obtain ⟨γ, -, rfl⟩ := hz
      have := ad_action_eq_conj lv (ρ false (γ * T * γ⁻¹)) Z
      rw [hSplitLeft] at this
      simp only [hConjugateEq]
      rw [pairAd_apply, congrArg (· * toReal2 _) this, mul_assoc, endoRange, mul_one, sub_self]
      exact zero_mem _
    refine ((rr G G ρ 𝒯 F s hs _ _ A _ B U N v (s false - act2 (ρ false T).1 (s false)) hB hT sh sh hn hp hStabConjugates st
      (fun z h => sub_eq_zero.2 ?_) fun k => h1 ?_).resolve_left hLevelCondition).imp fun w ⟨m, m0, m1, rho_inv_mul_rho, base_ad_cube_mul_vec⟩ =>
        ⟨m, m0, m1, rho_inv_mul_rho, fun l q hl => base_ad_cube_mul_vec l q ?_⟩
    · have m' : Commute (toReal2 (ρ false T)⁻¹.1.1) z := inv_mem (show ρ false T ∈ congruenceCentralizer z from h _ (intCast_mem_realSpan mem_twoSidedOrbit_self))
      have := (h _ (hStabConjugates _ (intCast_mem_realSpan mem_twoSidedOrbit_self))).mul_left m'
      rw [pairAd_apply, sub_mul, mul_assoc (ad D.L ℝ _), toReal2_mul_inv_eq_one, mul_one, ← ad_action_eq_conj lv, ← ad_sub] at this
      exact this
    · rw [mulVec_sub, ad_mulVec_self, zero_sub, neg_eq_zero] at k
      have e1 := ((eq _ hn.1).2 _ (PrimeFiltrationFamily.arithmetic_action_mem_domain (isAut_unipotent_real lv _) hn.1)).1 k
      have hFixedByPowers : ∀ k : ℕ, s false = act2 ((ρ false T).1 ^ k) (s false) := fun k => by
        induction k with
        | zero => exact (PrimeFiltrationFamily.arithmeticAction_one_apply _).symm
        | succ k ih => rw [pow_succ, PrimeFiltrationFamily.arithmeticAction_mul_apply, ← e1, ← ih]
      refine Subtype.ext (Units.ext ((un _ _ (max 2 ‖s false‖ ^ e) 0 (F.four false T) fun k => ?_).2 rfl))
      rw [pow_zero, mul_one, ← Units.val_pow_eq_pow_val]
      exact (((((eq _ hn.1).2 _ hn.1).2 1 fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩).2 _ (le_max_left _ _)
        (one_le_two.trans (le_max_left _ _)) (le_max_right _ _)).2 _ (pow_mem (ρ false T).2 k) (hFixedByPowers k)).1
    · rintro _ ⟨γ, -, rfl⟩
      simpa only [hConjugateEq] using hl γ

theorem small_of_coordStep (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (defectIdeal : LatticeIndexBound) (D : Datum2) : ∃ c : ℕ, ∀ (𝒯 : Set (Bool → Vec2 D.n ℝ)) (B : ℝ), 2 ≤ B → ∀ s ∈ 𝒯, ∀ τ ∈ 𝒯,
    ∀ U N v U' (N' : ℕ), IsSubalgebraAdmissible D U (s false) → D.IsCellProjection U N v → CoordStepRel 𝒯 v (s false) → IsSubalgebraAdmissible D U' (τ false) → D.PrimePowerOrbitLocalSpec U' N' → (N' : ℝ) ≤ B →
      D.TorsionMatrixCompatibility U' (s false) → Small2 D (s false) (B ^ c) := by
  obtain ⟨c, defectIdeal⟩ := defectIdeal D
  refine ⟨2 * c, fun 𝒯 B hB s hs τ hτ U N v U' N' ha p ⟨V, W, hVProperties, ne, hVInclusion, hFirstTerm, hCombinedInput, z⟩ ha' hd hN hn => ?_⟩
  have hDiagonalCondition : ∀ {U y}, D.TorsionMatrixCompatibility U y → D.IsAdmissibleExtension (commutatorPreimage D U U) y := fun o => ⟨o.1, commutatorPreimage_isSub, mem_commutatorPreimage_iff2.2 o.2.2⟩
  have pf := ((minLie D V _).2 hVProperties).2.1
  have m1 : V ≤ D.partner (s false) := hVProperties.2 _ (admissible_minimal_subspace hn.1).2.1 ((inf_le_inf_right _ fun a m =>
    mem_commutatorPreimage_iff2.2 ((diffOp_self_eq_zero_iff p (compatible_of_admissible ha.1) _).1 (z a m))).trans (tripleUltrafilter ha.1 ha.2))
  have o' := compatible_of_admissible ha'.1
  have m0 := (((energyBounds D U' _ o').2.1 _ (compatible_of_admissible (hDiagonalCondition o')) fun _ m => ⟨m.1, lie_image_span_mono (fun a q => mem_commutatorPreimage_iff.2 fun b r => o'.2.1 b r a q) m.2⟩).2
    (Nat.div_le_div_right (Submodule.finrank_mono (le_inf (tripleUltrafilter ha'.1 o'.2.1) inf_le_right)))).ge
      ⟨hn.1, sub_mem (hDiagonalCondition hn).2.2 (hDiagonalCondition o').2.2⟩
  have rho_inv_mul_rho : V ≤ U' := m1.trans (sInf_le ⟨o'.2.1, sub_add_cancel (s false) (τ false) ▸ add_mem m0.2 ha'.1.2.2⟩)
  have base_ad_cube_mul_vec : D.partner (τ false) ≤ commutatorPreimage D W W := sInf_le (hDiagonalCondition (hCombinedInput τ hτ)).2
  obtain ⟨M, n1, hNewLevelSpec⟩ := defectIdeal U' V _ N' hn hVProperties.1 rho_inv_mul_rho (fun z q => ad_mem_of_mem_commutatorPreimage pf le_rfl fun a h => le_of_compatible hVProperties (hCombinedInput s hs) hVInclusion hFirstTerm
    (ad_mem_of_mem_commutatorPreimage pf hVInclusion (fun a h => base_ad_cube_mul_vec (ha'.2 z q a (rho_inv_mul_rho h))) a h)) pf hd
  refine ⟨V, M, ne, hVProperties, m1, hNewLevelSpec, (Nat.cast_le.2 n1).trans ?_⟩
  push_cast
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) c

end PureShimura2.FinitenessEstimates.ExponentAssembly
