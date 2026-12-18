/- Reading edition
Gives an explicit exponent in the commute-or-bounded-divisor dichotomy for two-sided
orbits, deduces the reduced finiteness bound, and doubles a constant using energy and
minimality hypotheses.
-/

import P.SpecialPoints.S.ScheduledMatrixGrowthBounds
import P.PureShimura.T.TwoSidedOrbitCommutationReduction

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FinitenessEstimates.Ab
open PureShimuraBounds2.H PureShimuraBounds2.H.G
open PureShimuraBounds2.K (Sc levelPowerOperator le_affineLineGrading_of_le)
variable {s : Sc} {D : Datum2} {c c₁ c₂ i j : ℕ}
open Matrix PureShimura2.Datum2 PureShimura2.H
open PureShimura2.L hiding arithmeticAction_one_apply arithmeticAction_mul_apply
open PureShimura2.PrimeFiltrationFamily (int_cast_mulVec_rat arithmeticAction_mul_apply arithmeticAction_one_apply lie_image_span_mono)
open PureShimura2.LinearGroup (commutatorPreimage)
open PureShimura2.LinearGroup.HeightBoundedSubspaces (mem_commutatorPreimage_iff ad_cast_int)
open Siegel2.uniformHeightOrSubspace (Control IsShortProduct)
open Siegel2.uniformHeightOrSubspace.G (bound_mono8 isLinearApproach_one)
theorem commute_or_divisor_explicit_exponent (height_bound_of_growth_and_placement : chartConst2 D c₁) (cg : periodConst D c₂) : ∀ (G : Type) [Group G] (σ σ' : G →* D.level2 3) (A : Set G) y (B : ℝ) U τ N v,
    2 ≤ B → Control B y → TaggedSlotIndex σ A B → TaggedSlotIndex σ' A B → D.TorsionMatrixCompatibility U τ → D.IsCellProjection U N v → (N : ℝ) ≤ B → Stab (DomainSizeBound τ τ) (twoSidedOrbit σ σ' A y) →
      (∀ z ∈ realSpan3 (twoSidedOrbit σ σ' A y), Commute z (toReal2 v)) ∨
        ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ ((c₁ * (c₁ + 1) + 1) * c₂) ∧ ∀ l, (∀ z ∈ twoSidedOrbit σ σ' A y, Commute (gatherAt l z) (gatherAt l v)) → l ∣ m := by
  intro G _ σ σ' A y B U τ N v hB hy s s' hn hp hN st
  obtain ⟨b, n, w, -, hw, li, sp⟩ := height_bound_of_growth_and_placement G σ σ' A y B hB hy s s'
  obtain ⟨sub, e⟩ := right_independent_of_basis_change hw sp
  have := cg U τ N v n ((fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) ∘ w) (B ^ (c₁ * (c₁ + 1) + 1)) hn hp (hB.trans (scale_le_level_bound hB _))
    (hN.trans (scale_le_level_bound hB _)) (fun i => bound_mono8 (b c₁ _ (hw i)).1 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) li (by unfold Stab; rwa [e])
  rw [e, ← pow_mul] at this
  exact this.imp_right fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, fun l hl => h3 l fun i => hl _ (sub ⟨i, rfl⟩)⟩
theorem of_components (lv : F.CanonicalHeights2) (eq : heightComparison3) (un : PolyGrowthCongruentIsUnipotent) (height_bound_of_growth_and_placement : chartConst2 D c₁) (cg : periodConst D c₂) : reducedFinitenessBound D ((c₁ * (c₁ + 1) + 1) * c₂) := by
  have rr := commute_or_divisor_explicit_exponent height_bound_of_growth_and_placement cg
  generalize (c₁ * (c₁ + 1) + 1) * c₂ = c at rr ⊢
  obtain ⟨e, eq⟩ := eq D
  refine fun G _ ρ 𝒯 A B F gen hB s hs U N v hn hp hN sh => ⟨fun index ⟨b, hb⟩ ne => ?_, fun T hT h1 => ?_⟩
  · have st := pairOrbit_isPairingInvolution (ρ := ρ) gen
    have hStabB : Stab (DomainSizeBound b b) (pairOrbit ρ A) := realSpan_map_mem_of_generators _ _ (pairOrbit_induction
      (by rw [castReal_one, pairAd_apply, mul_one, one_mul, sub_self]; exact zero_mem _) fun j a y hy ih => pairing_mem_span_conj lv F (st j) hb hy ih a)
    refine (rr _ _ _ (generatorPairs ρ A) 1 B U _ N v hB (bound_mono8 isLinearApproach_one (by linarith)) (by rintro _ ⟨_ | _, a, h, rfl⟩; exacts [sh a h, index a h])
      (by rintro _ ⟨j, a, h, rfl⟩; exact sh a h) hn hp hN fun y hy => pairAd_sub _ _ b b y ▸
        add_mem (F.key false false _ (st false) s hs _ hb y hy) (hStabB y hy)).imp
      (fun h => ⟨s true - s false, fun γ => sub_eq_zero.2 (h _ ?_), fun k => ne (((eq _ hn.1).2 _ ((F.mem s hs).1 _)).1 (by
        rwa [mulVec_sub, ad_mulVec_self, sub_zero] at k)).symm⟩) fun ⟨m, m1, rho_inv_mul_rho, base_ad_cube_mul_vec⟩ => ⟨m, m1, rho_inv_mul_rho, fun l v' hl => base_ad_cube_mul_vec l (pairOrbit_reduction_commute hl)⟩
    rw [ad_action_eq_conj lv]
    refine realSpan_mul_mem_of_stable (st false γ) _ ?_
    have := F.key false true _ (st true) s hs _ hb _ (intCast_mem_realSpan mem_twoSidedOrbit_self)
    rwa [castReal_one, pairAd_apply, mul_one, one_mul, ← ad_sub, sub_sub_sub_cancel_right] at this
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
    refine (rr G _ _ A _ B U _ N v hB hT sh sh hn hp hN hStabConjugates).imp (fun h => ⟨s false - act2 (ρ false T).1 (s false),
      fun γ => sub_eq_zero.2 ?_, fun k => h1 ?_⟩) fun ⟨m, m1, rho_inv_mul_rho, base_ad_cube_mul_vec⟩ => ⟨m, m1, rho_inv_mul_rho, fun l hl => base_ad_cube_mul_vec l ?_⟩
    · have m : ρ false γ * ρ false T * (ρ false γ)⁻¹ ∈ congruenceCentralizer (toReal2 v) := h _ (intCast_mem_realSpan ⟨γ, top γ, rfl⟩)
      have m' : Commute (toReal2 ((ρ false γ).1.1 * (ρ false T)⁻¹.1.1 * (ρ false γ)⁻¹.1.1)) (toReal2 v) := by
        have := inv_mem m
        rw [conj_inv] at this
        exact this
      have := (h _ (realSpan_mul_mem_of_stable (st γ) _ (hStabConjugates _ (intCast_mem_realSpan mem_twoSidedOrbit_self)))).mul_left m'
      rw [castReal_mul, castReal_mul, pairAd_apply, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (toReal2 (ρ false γ).1.1), endoRange, mul_one,
        mul_assoc (toReal2 (ρ false γ).1.1), sub_mul, mul_assoc (ad D.L ℝ _), toReal2_mul_inv_eq_one, mul_one, ← ad_action_eq_conj lv, ← ad_sub, ← ad_action_eq_conj lv] at this
      exact this
    · rw [mulVec_sub, ad_mulVec_self, zero_sub, neg_eq_zero] at k
      have e1 := ((eq _ hn.1).2 _ (PrimeFiltrationFamily.arithmetic_action_mem_domain (isAut_unipotent_real lv _) hn.1)).1 k
      have hFixedByPowers : ∀ k : ℕ, s false = act2 ((ρ false T).1 ^ k) (s false) := fun k => by
        induction k with
        | zero => exact (arithmeticAction_one_apply _).symm
        | succ k ih => rw [pow_succ, arithmeticAction_mul_apply, ← e1, ← ih]
      refine Subtype.ext (Units.ext ((un _ _ (max 2 ‖s false‖ ^ e) 0 (F.four false T) fun k => ?_).2 rfl))
      rw [pow_zero, mul_one, ← Units.val_pow_eq_pow_val]
      exact (((((eq _ hn.1).2 _ hn.1).2 1 fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩).2 _ (le_max_left _ _)
        (one_le_two.trans (le_max_left _ _)) (le_max_right _ _)).2 _ (pow_mem (ρ false T).2 k) (hFixedByPowers k)).1
    · rintro _ ⟨γ, -, rfl⟩
      simpa only [hConjugateEq] using hl γ
theorem bound_doubling_of_energy_minimal (lv : F.CanonicalHeights2) (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (defectIdeal : latticeIndexConst D c) : transferConst2 D (2 * c) := by
  refine fun G _ ρ 𝒯 _ B F _ hB s hs τ hτ U N v U' N' ha p ⟨x, hxMem, hxSpec⟩ ha' hd hN hn => ?_
  have hDiagonalCondition : ∀ {U y}, D.TorsionMatrixCompatibility U y → D.IsAdmissibleExtension (commutatorPreimage D U U) y := fun o => ⟨o.1, commutatorPreimage_isSub, mem_commutatorPreimage_iff2.2 o.2.2⟩
  obtain ⟨W, le, mem, hWSpec⟩ := exists_le_and_torsionMatrixCompatibility lv F hs (hDiagonalCondition (compatible_of_admissible ha.1))
  obtain ⟨V, hVLe, hVCondition, hLower⟩ := (minLie D W _).1 (hWSpec s hs)
  have pf := ((minLie D V _).2 hVCondition).2.1
  have hInfLeReduceV : project2 W ⊓ D.pp (s false) ≤ project2 V := (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (lie_image_span_mono hVLe)) (by
    rw [finrank_inf_pp_eq_two_mul (hWSpec s hs), finrank_inf_pp_eq_two_mul hVCondition.1]
    exact Nat.mul_le_mul_left 2 ((energyBounds D W _ (hWSpec s hs)).2.1 V hVCondition.1 hLower.ge).1)).ge.trans inf_le_left
  have m1 : V ≤ D.partner (s false) := hVCondition.2 _ (admissible_minimal_subspace hn.1).2.1 ((inf_le_inf_right _ (lie_image_span_mono (hVLe.trans le))).trans (tripleUltrafilter ha.1 ha.2))
  have o' := compatible_of_admissible ha'.1
  have m0 := (((energyBounds D U' _ o').2.1 _ (compatible_of_admissible (hDiagonalCondition o')) fun _ m => ⟨m.1, lie_image_span_mono (fun a q => mem_commutatorPreimage_iff.2 fun b r => o'.2.1 b r a q) m.2⟩).2
    (Nat.div_le_div_right (Submodule.finrank_mono (le_inf (tripleUltrafilter ha'.1 o'.2.1) inf_le_right)))).ge
      ⟨hn.1, sub_mem (hDiagonalCondition hn).2.2 (hDiagonalCondition o').2.2⟩
  have rho_inv_mul_rho : V ≤ U' := m1.trans (sInf_le ⟨o'.2.1, sub_add_cancel (s false) (τ false) ▸ add_mem m0.2 ha'.1.2.2⟩)
  have base_ad_cube_mul_vec : D.partner (τ false) ≤ commutatorPreimage D W W := sInf_le (hDiagonalCondition (hWSpec τ hτ)).2
  obtain ⟨M, n1, hNewLevelSpec⟩ := defectIdeal U' V _ N' hn hVCondition.1 rho_inv_mul_rho (fun z q => ad_mem_of_mem_commutatorPreimage pf le_rfl fun a h => le_of_compatible hVCondition (hWSpec s hs) hVLe hInfLeReduceV
    (ad_mem_of_mem_commutatorPreimage pf hVLe (fun a h => base_ad_cube_mul_vec (ha'.2 z q a (rho_inv_mul_rho h))) a h)) pf hd
  refine ⟨V, M, fun h0 => hxSpec ?_, hVCondition, m1, hNewLevelSpec, (Nat.cast_le.2 n1).trans ?_⟩
  · refine (realSpan_le_iff (U := V) (W := ⊥)).2 (fun w k => ?_) (hInfLeReduceV ⟨PrimeFiltrationFamily.ad_mulVec_mem_real_span (hWSpec s hs) (mem x fun γ =>
      mem_commutatorPreimage_iff2.2 ((diffOp_self_eq_zero_iff p (compatible_of_admissible ha.1) _).1 (hxMem γ))), _, rfl⟩)
    rw [h0, Submodule.mem_bot] at k
    exact k ▸ funext fun _ => Rat.cast_zero
  · push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) c
end PureShimura2.FinitenessEstimates.Ab
