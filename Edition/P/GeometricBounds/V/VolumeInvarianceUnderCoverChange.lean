/- Reading edition
Combines regular function growth bounds and effective twists to compare perturbed section
dimensions and establish volume invariance under the prescribed change of cover.
-/

import P.GeometricBounds.V.VolumeEstimatesAndPositivityAssembly

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.Normalization2
open Hyperbolic2 (ComplexVec normSq2)

private theorem weighted_sections_mono {X : Type} [TopologicalSpace X] {n : ℕ} (U : BranchedDomain X n) {φ ψ : X → ℝ}
    (h : ∀ x, φ x ≤ ψ x) : U.bergmanSpaceWithPotential φ ⊆ U.bergmanSpaceWithPotential ψ := by
  rintro f ⟨hf, hz, hm⟩
  refine ⟨hf, hz, lt_of_le_of_lt ?_ hm⟩
  unfold BranchedDomain.mass2
  refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => ?_
  dsimp only
  gcongr
  exact h _

private lemma is_affine_pair_cover_id {X : Type} [TopologicalSpace X] {N : ℕ} (U : BranchedDomain X N) : U.IsCoveringOfDegree id 1 := by
  refine ⟨fun x _ => IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, (Homeomorph.prodUnique _ Unit).symm,
      fun _ => rfl⟩, fun x _ => ?_⟩
  simp

private lemma sum_norm_sq_nonneg29 {N : ℕ} (v : ComplexVec N) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma alpha_nonneg {X : Type} {N : ℕ} (U : BranchedDomain X N) (x : X) : 0 ≤ U.α x :=
  Real.log_nonneg (le_add_of_nonneg_right (sum_norm_sq_nonneg29 _))

private lemma section_dim_mono (l : BoxEstimates) {X : Type} [TopologicalSpace X] {N : ℕ} (U : BranchedDomain X N) (hU : U.IsFiniteCover)
    {φ ψ : X → ℝ} (hψ : U.IsAdmissibleFunction ψ) (h : ∀ x, φ x ≤ ψ x) : dim (U.bergmanSpaceWithPotential φ) ≤ dim (U.bergmanSpaceWithPotential ψ) := by
  have := ((l.chartAux _ X U hU).2 ψ hψ).1
  exact Submodule.finrank_mono (Submodule.span_mono (weighted_sections_mono U h))

private lemma limsup_nonneg_of_eventually_nonneg {u : ℝ → ℝ} (h : ∀ᶠ s in atTop, 0 ≤ u s) : 0 ≤ limsup u atTop := by
  rw [limsup_eq]
  refine Real.sInf_nonneg fun a ha => ?_
  have ha' : ∀ᶠ s in atTop, u s ≤ a := ha
  obtain ⟨s, hs1, hsProp⟩ := (h.and ha').exists
  linarith

private lemma eventually_dim_le_of_effective_twist (l : BoxEstimates) (lawExists : EffectiveTwistDimensionMonotonicity) {X : Type} [TopologicalSpace X] {N : ℕ}
    (W : BranchedDomain X N) (hW : W.IsConnectedFiniteCover) {ψ P Q : X → ℝ} (hψ : W.IsAdmissibleFunction ψ) (hP : W.IsAdmissibleFunction P) (hQ : W.IsAdmissibleFunction Q)
    (hP0 : ∀ x, 0 ≤ P x) (hQNonneg : ∀ x, 0 ≤ Q x) {a b : ℝ} (hb : 0 < b) (ha : 0 ≤ a) {g : X → ℂ}
    (hg : g ∈ W.boundedStepPoints (a • P - b • Q)) (hg0 : g ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > (0 : ℝ), ∀ᶠ s : ℝ in atTop, dim (W.bergmanSpaceWithPotential (s • (ψ + ε • Q))) ≤ dim (W.bergmanSpaceWithPotential (s • (ψ + δ • P))) := by
  set ε := δ * b / (2 * (a + 1)) with hEpsDef
  have hε : 0 < ε := by positivity
  refine ⟨ε, hε, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * (a + 1) / δ)] with s hs
  have hsδ : 2 * (a + 1) ≤ s * δ := (div_le_iff₀ hδ).1 hs
  have hs0 : 0 ≤ s := by
    have : 0 ≤ 2 * (a + 1) / δ := by positivity
    linarith
  set m := ⌈s * ε / b⌉₊
  have hRatioNonneg : 0 ≤ s * ε / b := by positivity
  have hm1 : s * ε / b ≤ m := Nat.le_ceil _
  have hMLtCeil : (m : ℝ) < s * ε / b + 1 := Nat.ceil_lt_add_one hRatioNonneg
  have hmb : s * ε ≤ m * b := by rwa [div_le_iff₀ hb] at hm1
  have ht : s * ε / b * (2 * (a + 1)) = s * δ := by
    rw [hEpsDef]
    field_simp
  have hMaLe : (m : ℝ) * a ≤ s * δ := by
    nlinarith [mul_le_mul_of_nonneg_right hMLtCeil.le ha, mul_nonneg hRatioNonneg ha]
  have hSmulPsiQ : W.IsAdmissibleFunction (s • (ψ + ε • Q)) :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ hψ (Submodule.smul_mem _ _ hQ))
  have hDiffMem : W.IsAdmissibleFunction (a • P - b • Q) := Submodule.sub_mem _ (Submodule.smul_mem _ _ hP) (Submodule.smul_mem _ _ hQ)
  have hSmulPsiP : W.IsAdmissibleFunction (s • (ψ + δ • P)) :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ hψ (Submodule.smul_mem _ _ hP))
  have hmul := (lawExists N X X W id 1 (s • (ψ + ε • Q)) (a • P - b • Q) g m hW (is_affine_pair_cover_id W) hSmulPsiQ hDiffMem hg hg0).1
  refine hmul.trans (section_dim_mono l W hW.1 hSmulPsiP fun x => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right hmb (hQNonneg x), mul_le_mul_of_nonneg_right hMaLe (hP0 x)]

private lemma volume_le_of_eventual_dim_le (l : BoxEstimates) {X : Type} [TopologicalSpace X] {n : ℕ} (U V : BranchedDomain X (n + 1))
    (hU : U.IsFiniteCover) {φ : X → ℝ} (hφ : U.IsAdmissibleFunction φ)
    (h : ∀ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ᶠ s : ℝ in atTop,
      dim (V.bergmanSpaceWithPotential (s • (φ + ε • V.α))) ≤ dim (U.bergmanSpaceWithPotential (s • (φ + δ • U.α)))) :
    V.volume3 φ ≤ U.volume3 φ := by
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.2 one_pos⟩⟩
  unfold BranchedDomain.volume3
  refine le_ciInf fun δ => ?_
  obtain ⟨ε, hε, hEpsSpec6⟩ := h δ δ.2
  have hAlphaMem6 : U.IsAdmissibleFunction U.α := Submodule.subset_span (l.hData27 _ X U hU).2.2.2.2.2.2.1
  have hPhiAlphaMem : U.IsAdmissibleFunction (φ + (δ : ℝ) • U.α) := Submodule.add_mem _ hφ (Submodule.smul_mem _ _ hAlphaMem6)
  obtain ⟨C, hC⟩ := ((l.chartAux _ X U hU).2 _ hPhiAlphaMem).2.2.2.2
  refine (ciInf_le ⟨0, ?_⟩ ⟨ε, hε⟩).trans ?_
  · rintro _ ⟨e, rfl⟩
    refine limsup_nonneg_of_eventually_nonneg ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    exact div_nonneg (by positivity) (pow_nonneg hs.le _)
  · refine limsup_le_limsup ?_ ?_ ?_
    · filter_upwards [hEpsSpec6, eventually_gt_atTop 0] with s hs hs0
      have hd : (dim (V.bergmanSpaceWithPotential (s • (φ + ε • V.α))) : ℝ) ≤ dim (U.bergmanSpaceWithPotential (s • (φ + (δ : ℝ) • U.α))) := by
        exact_mod_cast hs
      gcongr
    · exact isCoboundedUnder_le_of_eventually_le atTop (x := 0)
        (by filter_upwards [eventually_gt_atTop 0] with s hs; exact div_nonneg (by positivity) (pow_nonneg hs.le _))
    · refine isBoundedUnder_of_eventually_le (a := (n + 1).factorial * C) ?_
      filter_upwards [eventually_ge_atTop 1] with s hs
      have hpos : (0 : ℝ) < s ^ (n + 1) := pow_pos (lt_of_lt_of_le one_pos hs) _
      rw [div_le_iff₀ hpos, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC s hs) (by positivity)

private lemma exists_delta_eval_growth_bound (l : BoxEstimates) {X : Type} [TopologicalSpace X] {N : ℕ} (U : BranchedDomain X N) (hU : U.IsFiniteCover) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U.Ω,
      ‖MvPolynomial.eval (U.p x) U.Δ‖ ≤ C * (1 + normSq2 (U.p x)) ^ (U.Δ.totalDegree + 1) := by
  obtain ⟨-, a, C₀, hC₀⟩ := (l.hData27 N X U hU).1 U.Δ
  have hOneLeMax : (1 : ℝ) ≤ max 1 C₀ := le_max_left _ _
  refine ⟨max 1 C₀, zero_le_one.trans hOneLeMax, fun x hx => ?_⟩
  have hP : 1 ≤ 1 + normSq2 (U.p x) := le_add_of_nonneg_right (sum_norm_sq_nonneg29 _)
  have hP0 : 0 ≤ 1 + normSq2 (U.p x) := zero_le_one.trans hP
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (zero_le_one.trans hOneLeMax) (pow_nonneg hP0 _))
    (Nat.succ_ne_zero a)).1 ?_
  calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (a + 1)
      = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖MvPolynomial.eval (U.p x) U.Δ‖ := pow_succ _ _
    _ ≤ C₀ * (1 + normSq2 (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := hC₀ x hx
    _ ≤ max 1 C₀ ^ (a + 1) * (1 + normSq2 (U.p x)) ^ ((a + 1) * (U.Δ.totalDegree + 1)) :=
        mul_le_mul ((le_max_right _ _).trans (le_self_pow₀ hOneLeMax (Nat.succ_ne_zero a)))
          (pow_le_pow_right₀ hP (Nat.mul_le_mul_right _ (Nat.le_succ a))) (pow_nonneg hP0 _)
          (pow_nonneg (zero_le_one.trans hOneLeMax) _)
    _ = (max 1 C₀ * (1 + normSq2 (U.p x)) ^ (U.Δ.totalDegree + 1)) ^ (a + 1) := by
        rw [mul_pow, ← pow_mul, mul_comm (a + 1)]

private lemma regular_growth_for_large_powers (l : BoxEstimates) {X : Type} [TopologicalSpace X] {N : ℕ} (U : BranchedDomain X N) (hU : U.IsFiniteCover)
    {f : X → ℂ} (hf : U.IsRegularFunction f) : ∃ a : ℕ, ∀ A, a ≤ A → ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U.Ω,
      ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖f x‖ ≤ C * (1 + normSq2 (U.p x)) ^ (A * (U.Δ.totalDegree + 1)) := by
  obtain ⟨-, a, C, hC⟩ := hf
  obtain ⟨C₁, hC1Pos, hC₁⟩ := exists_delta_eval_growth_bound l U hU
  refine ⟨a, fun A hA => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hA
  refine ⟨C₁ ^ k * max C 0, by positivity, fun x hx => ?_⟩
  have hP0 : 0 ≤ 1 + normSq2 (U.p x) := add_nonneg zero_le_one (sum_norm_sq_nonneg29 _)
  calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (a + k) * ‖f x‖
      = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ k * (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖) := by ring
    _ ≤ (C₁ * (1 + normSq2 (U.p x)) ^ (U.Δ.totalDegree + 1)) ^ k *
        (max C 0 * (1 + normSq2 (U.p x)) ^ (a * (U.Δ.totalDegree + 1))) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC₁ x hx) k)
          ((hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hP0 _)))
          (by positivity) (by positivity)
    _ = C₁ ^ k * max C 0 * (1 + normSq2 (U.p x)) ^ ((a + k) * (U.Δ.totalDegree + 1)) := by
        rw [mul_pow, ← pow_mul, show (a + k) * (U.Δ.totalDegree + 1) =
          (U.Δ.totalDegree + 1) * k + a * (U.Δ.totalDegree + 1) by ring, pow_add]
        ring

private lemma exists_nonzero_alpha_twist_section (l : BoxEstimates) {X : Type} [TopologicalSpace X] {n : ℕ} (U V : BranchedDomain X n) (J : X → ℂ)
    (hU : U.IsFiniteCover) (hUV : U.IsLeadingScaledAuto V J) :
    ∃ (N : ℕ) (g : X → ℂ), g ∈ V.boundedStepPoints ((N : ℝ) • U.α - (1 : ℝ) • V.α) ∧ g ≠ 0 := by
  obtain ⟨-, ⟨x₀, hx₀⟩, ⟨h, hh, hDomainEq2, hpf⟩, hUVAux2, -⟩ := hUV
  choose f hf hfe using hpf
  obtain ⟨a₀, ha₀⟩ := regular_growth_for_large_powers l U hU hh
  choose a ha using fun i => regular_growth_for_large_powers l U hU (hf i)
  set A := a₀ + ∑ i, a i
  obtain ⟨C₀, -, hC₀⟩ := ha₀ A (Nat.le_add_right _ _)
  choose C hCNonneg hC using fun i => ha i A
    ((Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)).trans (Nat.le_add_left _ _))
  set d := U.Δ.totalDegree + 1
  have hD : V.IsRegularAlong fun x => MvPolynomial.eval (U.p x) U.Δ := (hUVAux2 _ ((l.hData27 n X U hU).1 U.Δ)).1
  have hVProp : V.IsRegularAlong h := (hUVAux2 h hh).1
  have hXMemNe : x₀ ∈ U.Ω ∧ h x₀ ≠ 0 := by rw [hDomainEq2] at hx₀; exact hx₀
  refine ⟨2 * (A * d), V.Ω.indicator fun x => MvPolynomial.eval (U.p x) U.Δ ^ A * h x, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro O σ hσ
    refine (((hD O σ hσ).pow A).mul (hVProp O σ hσ)).congr fun ξ hξ => ?_
    simp [indicator_of_mem (hσ.2.2 ξ hξ).1]
  · exact fun x hx => indicator_of_notMem hx _
  · refine ⟨C₀ ^ 2 + ∑ i, C i ^ 2, fun x hx => ?_⟩
    have hxU : x ∈ U.Ω ∧ h x ≠ 0 := by rw [hDomainEq2] at hx; exact hx
    rw [indicator_of_mem hx]
    have hP : 0 < 1 + normSq2 (U.p x) := add_pos_of_pos_of_nonneg one_pos (sum_norm_sq_nonneg29 _)
    have hQ : 0 < 1 + normSq2 (V.p x) := add_pos_of_pos_of_nonneg one_pos (sum_norm_sq_nonneg29 _)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul, BranchedDomain.α]
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hP, Real.exp_log hQ, ← mul_div_assoc, le_div_iff₀ hQ]
    have e1 : ∀ i, (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖h x‖) ^ 2 * ‖V.p x i‖ ^ 2 =
        (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖f i x‖) ^ 2 := by
      intro i
      rw [← hfe i x hx, norm_mul]
      ring
    have hSqBound : (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖h x‖) ^ 2 ≤ (C₀ * (1 + normSq2 (U.p x)) ^ (A * d)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hC₀ x hxU.1) 2
    have bi : ∀ i, (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖f i x‖) ^ 2 ≤
        (C i * (1 + normSq2 (U.p x)) ^ (A * d)) ^ 2 := fun i =>
      pow_le_pow_left₀ (by positivity) (hC i x hxU.1) 2
    calc ‖MvPolynomial.eval (U.p x) U.Δ ^ A * h x‖ ^ 2 * (1 + normSq2 (V.p x))
        = (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖h x‖) ^ 2 +
            ∑ i, (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖f i x‖) ^ 2 := by
          rw [mul_add, mul_one, norm_mul, norm_pow]
          unfold Hyperbolic2.normSq2
          rw [Finset.mul_sum]
          simp_rw [e1]
      _ ≤ (C₀ * (1 + normSq2 (U.p x)) ^ (A * d)) ^ 2 + ∑ i, (C i * (1 + normSq2 (U.p x)) ^ (A * d)) ^ 2 :=
          add_le_add hSqBound (Finset.sum_le_sum fun i _ => bi i)
      _ = (C₀ ^ 2 + ∑ i, C i ^ 2) * (1 + normSq2 (U.p x)) ^ (2 * (A * d)) := by
          rw [add_mul (C₀ ^ 2), Finset.sum_mul]
          simp_rw [mul_pow, ← pow_mul, mul_comm (A * d) 2]
  · intro h0
    have := congrFun h0 x₀
    rw [indicator_of_mem hx₀] at this
    exact mul_ne_zero (pow_ne_zero _ (hU.2.1 x₀ hXMemNe.1)) hXMemNe.2 this

theorem volume_invariance_step : VolumeInvarianceStep := by
  intro l _ lawExists _ hStruct n X _ U V J φ hU hUV hφ
  have hUs := hU.1
  have hChangeSpec := l.change (n + 1) X U V J hU hUV
  have hV : V.IsConnectedFiniteCover := hChangeSpec.1
  have hSpanMono : ∀ ψ, U.IsAdmissibleFunction ψ → V.IsAdmissibleFunction ψ := hChangeSpec.2.2.1
  have hcov := hChangeSpec.2.2.2 X id 1 (is_affine_pair_cover_id U)
  have rigidToUniversal := l.hData27 (n + 1) X U hUs
  have hNext3 := l.hData27 (n + 1) X V hV.1
  have hAlphaMem6 : U.IsAdmissibleFunction U.α := Submodule.subset_span rigidToUniversal.2.2.2.2.2.2.1
  have hAlphaMem : V.IsAdmissibleFunction V.α := Submodule.subset_span hNext3.2.2.2.2.2.2.1
  have hcont : ∀ ψ, U.IsAdmissibleFunction ψ → ContinuousOn ψ U.Ω := fun ψ hψ => (rigidToUniversal.2.2.2.2.2.2.2.2 ψ hψ).1
  have hdim : ∀ ψ, U.IsAdmissibleFunction ψ → dim (V.bergmanSpaceWithPotential ψ) = dim (U.bergmanSpaceWithPotential ψ) := fun ψ hψ =>
    (hcov.2.2.2.2 ψ (hcont ψ hψ)).2.2.1
  have hsU : ∀ s δ : ℝ, U.IsAdmissibleFunction (s • (φ + δ • U.α)) := fun s δ =>
    Submodule.smul_mem _ _ (Submodule.add_mem _ hφ (Submodule.smul_mem _ _ hAlphaMem6))
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · obtain ⟨N, g, hg, hg0⟩ := exists_nonzero_alpha_twist_section l U V J hUs hUV
    refine volume_le_of_eventual_dim_le l U V hUs hφ fun δ hδ => ?_
    obtain ⟨ε, hε, hEpsSpec6⟩ := eventually_dim_le_of_effective_twist l lawExists V hV (hSpanMono φ hφ) (hSpanMono _ hAlphaMem6) hAlphaMem (alpha_nonneg U)
      (alpha_nonneg V) one_pos (Nat.cast_nonneg N) hg hg0 hδ
    exact ⟨ε, hε, hEpsSpec6.mono fun s hs => hs.trans (hdim _ (hsU s δ)).le⟩
  · obtain ⟨c, k, hk, g, hg, hg0⟩ := (hStruct n X V U.α hV (hSpanMono _ hAlphaMem6)).2.2.2.2.2.2.2.2
    rw [smul_sub, smul_smul] at hg
    refine volume_le_of_eventual_dim_le l V U hV.1 (hSpanMono φ hφ) fun δ hδ => ?_
    obtain ⟨ε, hε, hEpsSpec6⟩ := eventually_dim_le_of_effective_twist l lawExists V hV (hSpanMono φ hφ) hAlphaMem (hSpanMono _ hAlphaMem6) (alpha_nonneg V)
      (alpha_nonneg U) (Nat.cast_pos.2 hk) (by positivity) hg hg0 hδ
    exact ⟨ε, hε, hEpsSpec6.mono fun s hs => (hdim _ (hsU s ε)).symm.le.trans hs⟩
  · obtain ⟨h, hh, hDomainEq2, -⟩ := hUV.2.2.1
    constructor
    · rintro ⟨k, hk, f, hf, hfEq⟩
      have hSmulMem7 : U.IsAdmissibleFunction ((k : ℝ) • φ) := Submodule.smul_mem _ _ hφ
      obtain ⟨g, hg, hgf⟩ := (hcov.2.2.2.2 _ (hcont _ hSmulMem7)).2.1 f hf
      obtain ⟨x, hx⟩ := Function.ne_iff.1 hfEq
      have hxV : x ∈ V.Ω := by
        by_contra hxV
        exact hx (hf.2.1 x hxV)
      refine ⟨k, hk, g, hg, fun hg0 => hx ?_⟩
      have := hgf hxV
      rw [hg0] at this
      exact this.symm
    · rintro ⟨k, hk, g, hg, hg0⟩
      have hsub : V.Ω ⊆ U.Ω := fun x hx => by
        rw [hDomainEq2] at hx
        exact hx.1
      have hgV : V.IsRegularAlong g := hcov.2.1 g hg.1
      refine ⟨k, hk, V.Ω.indicator g, ⟨?_, fun x hx => indicator_of_notMem hx _, ?_⟩, ?_⟩
      · intro O σ hσ
        refine (hgV O σ hσ).congr fun ξ hξ => ?_
        simp [indicator_of_mem (hσ.2.2 ξ hξ).1]
      · obtain ⟨C, hC⟩ := hg.2.2
        exact ⟨C, fun x hx => by rw [indicator_of_mem hx]; exact hC x (hsub hx)⟩
      · obtain ⟨x₁, hx₁⟩ := Function.ne_iff.1 hg0
        have hx1Mem : x₁ ∈ U.Ω := by
          by_contra h'
          exact hx₁ (hg.2.1 x₁ h')
        have hAddition3 := l.hAddition3 (n + 1) X U hUs
        have hclo := (hAddition3.2.2.2.2.2.2.1 hU.2.isPreconnected g hg.1 ⟨x₁, hx1Mem, hx₁⟩).1
        obtain ⟨x₀, hx₀⟩ := hUV.2.1
        have hContOn : ContinuousOn h U.Ω := hAddition3.2.2.2.2.2.1 h hh.1
        obtain ⟨t, ht, hPreimEq⟩ := continuousOn_iff'.1 hContOn {0}ᶜ isOpen_compl_singleton
        have hXMemNe : x₀ ∈ U.Ω ∧ h x₀ ≠ 0 := by
          rw [hDomainEq2] at hx₀
          exact hx₀
        have hx0Mem : x₀ ∈ t := by
          have : x₀ ∈ h ⁻¹' {0}ᶜ ∩ U.Ω := ⟨hXMemNe.2, hXMemNe.1⟩
          rw [hPreimEq] at this
          exact this.1
        obtain ⟨y, hyT, hyU, hy⟩ := mem_closure_iff.1 (hclo hXMemNe.1) t ht hx0Mem
        have hyV : y ∈ V.Ω := by
          have : y ∈ t ∩ U.Ω := ⟨hyT, hyU⟩
          rw [← hPreimEq] at this
          rw [hDomainEq2]
          exact ⟨this.2, this.1⟩
        intro h0
        have := congrFun h0 y
        rw [indicator_of_mem hyV] at this
        exact hy this

end ArithmeticCore.MilnorWood2.Normalization2
