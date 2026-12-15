/- Reading edition
Combines injectivity of linear maps, vanishing criteria on subcovers, and pointwise
section estimates to bound dimensions of section spaces and assemble the volume
approximation step.
-/

import P.GeometricBounds.V.VolumeEstimatesAndPositivityAssembly

noncomputable section

open MeasureTheory Set Filter Topology

namespace ArithmeticCore.MilnorWood2.Normalization2
open Hyperbolic2 (ComplexVec normSq2)

private lemma sum_norm_sq_nonneg9 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma le_of_frequently_choose_bound {n : ℕ} {c D : ℝ} (hD : 0 ≤ D)
    (h : ∃ᶠ k : ℕ in atTop,
      c * (k : ℝ) ^ (n + 1) ≤ (n + 1).factorial * (D * ((k + (n + 1)).choose (n + 1) : ℕ))) :
    c ≤ D := by
  by_contra hc
  push Not at hc
  have hlim : Tendsto (fun k : ℕ => D * (1 + (n + 1 : ℝ) / k) ^ (n + 1)) atTop (𝓝 (D * (1 + 0) ^ (n + 1))) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)).pow _)
  rw [add_zero, one_pow, mul_one] at hlim
  obtain ⟨k, hk, hGtC, hKGe4⟩ :=
    (h.and_eventually ((hlim.eventually (gt_mem_nhds hc)).and (eventually_ge_atTop 1))).exists
  have hkPos : (0 : ℝ) < k := by exact_mod_cast hKGe4
  have hFactChooseLe : ((n + 1).factorial : ℝ) * ((k + (n + 1)).choose (n + 1) : ℕ) ≤ ((k : ℝ) + (n + 1)) ^ (n + 1) := by
    have := Nat.descFactorial_le_pow (k + (n + 1)) (n + 1)
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    exact_mod_cast this
  have h1 : D * (1 + (n + 1 : ℝ) / k) ^ (n + 1) * (k : ℝ) ^ (n + 1) = D * ((k : ℝ) + (n + 1)) ^ (n + 1) := by
    rw [mul_assoc, ← mul_pow]
    congr 2
    field_simp
  have h2 : c * (k : ℝ) ^ (n + 1) ≤ D * ((k : ℝ) + (n + 1)) ^ (n + 1) :=
    calc c * (k : ℝ) ^ (n + 1) ≤ _ := hk
      _ = D * (((n + 1).factorial : ℝ) * ((k + (n + 1)).choose (n + 1) : ℕ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hFactChooseLe hD
  have h3 : D * (1 + (n + 1 : ℝ) / k) ^ (n + 1) * (k : ℝ) ^ (n + 1) < c * (k : ℝ) ^ (n + 1) :=
    mul_lt_mul_of_pos_right hGtC (pow_pos hkPos _)
  linarith

private lemma dim_eq_zero_of_all_zero {X : Type} {A : Set (X → ℂ)} (h : ∀ f ∈ A, f = 0) : dim A = 0 := by
  unfold dim
  rw [Submodule.span_eq_bot.2 h]
  exact finrank_bot ℂ _

private lemma dim_le_of_injective_map {X : Type} {A B : Set (X → ℂ)} (T : (X → ℂ) →ₗ[ℂ] (X → ℂ))
    (hB : Module.Finite ℂ (Submodule.span ℂ B)) (hAB : ∀ f ∈ A, T f ∈ B)
    (hinj : ∀ f ∈ Submodule.span ℂ A, T f = 0 → f = 0) : dim A ≤ dim B := by
  have hMapSpanLe : Submodule.map T (Submodule.span ℂ A) ≤ Submodule.span ℂ B := by
    rw [Submodule.map_span]
    exact Submodule.span_mono (by rintro _ ⟨f, hf, rfl⟩; exact hAB f hf)
  let S : Submodule.span ℂ A →ₗ[ℂ] Submodule.span ℂ B :=
    (T.domRestrict (Submodule.span ℂ A)).codRestrict (Submodule.span ℂ B) fun f => hMapSpanLe ⟨f, f.2, rfl⟩
  have hS : Function.Injective S := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have : T f = 0 := by simpa [S] using congrArg Subtype.val hf
    exact Subtype.ext (hinj f f.2 this)
  exact LinearMap.finrank_le_finrank_of_injective hS

private lemma regular_pow (hL : BoxEstimates) {n : ℕ} {X : Type} [TopologicalSpace X] {U : BranchedDomain X n} (hU : U.IsFiniteCover)
    {h : X → ℂ} (hh : U.IsRegularFunction h) (k : ℕ) : U.IsRegularFunction (h ^ k) := by
  obtain ⟨hRegular52, hRegularProp, -⟩ := hL.hData27 n X U hU
  induction k with
  | zero =>
    have := hRegular52 1
    simp only [map_one] at this
    rw [pow_zero]
    exact this
  | succ k ih =>
    rw [pow_succ]
    exact (hRegularProp _ _ ih hh).2

private lemma eq_zero_of_vanish_on_subcover (hL : BoxEstimates) {n : ℕ} {X : Type} [TopologicalSpace X] {U V : BranchedDomain X n}
    {J : X → ℂ} (hU : U.IsConnectedFiniteCover) (hUV : U.IsLeadingScaledAuto V J) {f : X → ℂ} (hf : U.IsRegularAlong f)
    (hoff : ∀ x ∉ U.Ω, f x = 0) (hVanish61 : ∀ x ∈ V.Ω, f x = 0) : f = 0 := by
  obtain ⟨-, ⟨x₀, hx₀⟩, ⟨g, hg, hOmegaEq16, -⟩, -⟩ := hUV
  obtain ⟨-, -, -, -, -, hcont, hRegProp, -⟩ := hL.hAddition3 n X U hU.1
  funext x
  by_cases hx : x ∈ U.Ω
  swap
  · exact hoff x hx
  by_contra hfx
  have hConst13 := (hRegProp hU.2.isPreconnected f hf ⟨x, hx, hfx⟩).1
  rw [hOmegaEq16] at hx₀
  obtain ⟨hx0Mem, hgx0Ne⟩ := hx₀
  have hEventuallyNe : ∀ᶠ y in 𝓝[U.Ω] x₀, g y ≠ 0 := (hcont g hg.1 x₀ hx0Mem).eventually_ne hgx0Ne
  have hmem : x₀ ∈ closure {y ∈ U.Ω | f y ≠ 0} := hConst13 hx0Mem
  rw [mem_closure_iff_nhdsWithin_neBot] at hmem
  have hle : 𝓝[{y ∈ U.Ω | f y ≠ 0}] x₀ ≤ 𝓝[U.Ω] x₀ := nhdsWithin_mono _ fun y hy => hy.1
  obtain ⟨y, hgy, hy⟩ := ((hEventuallyNe.filter_mono hle).and self_mem_nhdsWithin).exists
  exact hy.2 (hVanish61 y (by rw [hOmegaEq16]; exact ⟨hy.1, hgy⟩))

private lemma power_product_bound {s d a w u e C₁ C₂ : ℝ} {E k : ℕ} (hk : 0 < k) (hs : 0 ≤ s) (hd : 0 ≤ d) (hw : 0 ≤ w)
    (hu : 1 ≤ u) (h₁ : s ^ (2 / (k : ℝ)) * d ^ (2 * E) ≤ C₁ * w) (h₂ : w * u ≤ C₂ * (a ^ 2 * e)) :
    s ^ 2 * d ^ (2 * (E * k)) ≤ (max C₁ 0 * C₂) ^ k * (a ^ (2 * k) * e ^ k) := by
  have hw' : w ≤ C₂ * (a ^ 2 * e) := le_trans (le_mul_of_one_le_right hw hu) h₂
  have hb : s ^ (2 / (k : ℝ)) * d ^ (2 * E) ≤ max C₁ 0 * C₂ * (a ^ 2 * e) :=
    calc _ ≤ C₁ * w := h₁
      _ ≤ max C₁ 0 * w := mul_le_mul_of_nonneg_right (le_max_left _ _) hw
      _ ≤ max C₁ 0 * (C₂ * (a ^ 2 * e)) := mul_le_mul_of_nonneg_left hw' (le_max_right _ _)
      _ = _ := by ring
  have ha : 0 ≤ s ^ (2 / (k : ℝ)) * d ^ (2 * E) := by positivity
  have hPowLe := pow_le_pow_left₀ ha hb k
  have hRpowPow : (s ^ (2 / (k : ℝ))) ^ k = s ^ 2 := by
    rw [← Real.rpow_mul_natCast hs, div_mul_cancel₀ _ (by positivity : (k : ℝ) ≠ 0)]
    exact Real.rpow_two s
  calc s ^ 2 * d ^ (2 * (E * k)) = (s ^ (2 / (k : ℝ)) * d ^ (2 * E)) ^ k := by
        rw [mul_pow, hRpowPow, ← pow_mul, mul_assoc]
    _ ≤ _ := hPowLe
    _ = _ := by ring

private lemma dim_le_of_pointwise_bound (hL : BoxEstimates) {n : ℕ} {X : Type} [TopologicalSpace X] {U V : BranchedDomain X n}
    {J : X → ℂ} (hU : U.IsConnectedFiniteCover) (hUV : U.IsLeadingScaledAuto V J) {ψ : X → ℝ} (hψ : U.IsAdmissibleFunction ψ) (E k : ℕ)
    {h : X → ℂ} (hh : U.IsRegularFunction h) (hNonvanishing17 : ∀ x ∈ V.Ω, h x ≠ 0)
    (hbound : ∀ σ ∈ U.boundedStepPoints ψ, ∃ C : ℝ, ∀ x ∈ V.Ω, ‖σ x‖ ^ 2 * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * (E * k)) ≤
      C * (‖h x‖ ^ (2 * k) * (1 + normSq2 (V.p x)) ^ k)) :
    dim (U.boundedStepPoints ψ) ≤ dim (V.boundedStepPoints ((k : ℝ) • V.α)) := by
  have hUs := hU.1
  obtain ⟨hVs, -, ⟨g, -, hOmegaEq16, -⟩, hVSub, -⟩ := id hUV
  have hVU : ∀ x ∈ V.Ω, x ∈ U.Ω := fun x hx => by rw [hOmegaEq16] at hx; exact hx.1
  obtain ⟨hRegular52, -⟩ := hL.hData27 n X U hUs
  obtain ⟨-, hVSize, hVAux13, -, hVBound, -, hVEstimate2, -⟩ := hL.hData27 n X V hVs
  obtain ⟨-, hUChart⟩ := hL.chartAux n X U hUs
  obtain ⟨-, hVChart⟩ := hL.chartAux n X V hVs
  obtain ⟨-, -, hUMass, -⟩ := hL.mass n X U hUs
  set P : X → ℂ := fun x => MvPolynomial.eval (U.p x) (U.Δ ^ (E * k)) with hP
  have hm : V.IsRegularFunction (P * (h ^ k)⁻¹) :=
    (hVSize _ _ (hVSub _ (hRegular52 _))
      (hVBound _ (hVSub _ (regular_pow hL hUs hh k)) fun x hx => pow_ne_zero _ (hNonvanishing17 x hx))).2
  have hm0 : ∀ x ∈ V.Ω, (P * (h ^ k)⁻¹) x ≠ 0 := by
    intro x hx
    simp only [hP, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, map_pow]
    exact mul_ne_zero (pow_ne_zero _ (hUs.2.1 x (hVU x hx))) (inv_ne_zero (pow_ne_zero _ (hNonvanishing17 x hx)))
  have hSmulNonvanishing : V.IsAdmissibleFunction ((k : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span hVEstimate2)
  apply dim_le_of_injective_map (LinearMap.mulLeft ℂ (V.Ω.indicator (P * (h ^ k)⁻¹))) (hVChart _ hSmulNonvanishing).2.1
  · intro σ hσ
    have hUSigma : U.IsRegularFunction σ := (hUChart ψ hψ).2.2.1 σ (Or.inr hσ)
    obtain ⟨C, hC⟩ := hbound σ hσ
    refine ⟨?_, ?_, C, ?_⟩
    · refine (hVAux13 _ _ (hVSize _ _ hm (hVSub _ hUSigma)).2 fun x hx => ?_).1
      simp [Set.indicator_of_mem hx]
    · intro x hx
      simp [Set.indicator_of_notMem hx]
    · intro x hx
      have hb := hC x hx
      have ha : 0 < ‖h x‖ ^ k := pow_pos (norm_pos_iff.2 (hNonvanishing17 x hx)) k
      have he : Real.exp (((k : ℝ) • V.α) x) = (1 + normSq2 (V.p x)) ^ k := by
        rw [Pi.smul_apply, smul_eq_mul, Real.exp_nat_mul, BranchedDomain.α, Real.exp_log (by
          have := sum_norm_sq_nonneg9 (V.p x); linarith)]
      rw [he, LinearMap.mulLeft_apply, Pi.mul_apply, Set.indicator_of_mem hx]
      simp only [hP, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, map_pow, norm_mul, norm_inv, norm_pow]
      rw [show (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (E * k) * (‖h x‖ ^ k)⁻¹ * ‖σ x‖) ^ 2 =
          ‖σ x‖ ^ 2 * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * (E * k)) / (‖h x‖ ^ k) ^ 2 by
        field_simp; ring, div_le_iff₀ (by positivity)]
      calc _ ≤ _ := hb
        _ = _ := by ring
  · intro f hf hfProp
    have hfA : f ∈ U.boundedStepPoints ψ := (hUMass ψ).subset (SetLike.mem_coe.2 hf)
    obtain ⟨hfhol, hfBound2, -⟩ := hfA
    refine eq_zero_of_vanish_on_subcover hL hU hUV hfhol hfBound2 fun x hx => ?_
    have := congrFun hfProp x
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, Set.indicator_of_mem hx, Pi.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_left (hm0 x hx)

theorem volume_approximation_step : VolumeApproximationStep := by
  intro hL _ zero_estimates dimension_properties _ hInput exists_dominating_family n X _ U φ hU hφ hvol ε hε
  have hUs := hU.1
  obtain ⟨-, -, -, -, -, -, hSuccBound, -⟩ := hL.hData27 (n + 1) X U hUs
  have hAlphaNonvanishing : U.IsAdmissibleFunction U.α := Submodule.subset_span hSuccBound
  have hα0 : ∀ x, 0 ≤ U.α x := fun x =>
    Real.log_nonneg (by have := sum_norm_sq_nonneg9 (U.p x); linarith)
  set φ' : X → ℝ := φ + (ε / 2) • U.α with hφ'
  have hPhiPrime : U.IsAdmissibleFunction φ' := Submodule.add_mem _ hφ (Submodule.smul_mem _ _ hAlphaNonvanishing)
  obtain ⟨E, c, hdom⟩ := exists_dominating_family (n + 1) X U φ' hUs hPhiPrime
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨l, hl⟩ := exists_nat_gt ((c + 1) / (ε / 2))
  have hConst13 : (c : ℝ) + 1 ≤ l * (ε / 2) := ((div_lt_iff₀ hε2).1 hl).le
  have hlPosReal : (0 : ℝ) < l := lt_of_le_of_lt (by positivity) hl
  have hlPos2 : 0 < l := by exact_mod_cast hlPosReal
  obtain ⟨r, W, hW, hDomBound⟩ := hdom l
  have key : ∀ D : ℝ, 0 ≤ D → (∀ k : ℕ, 1 ≤ k → (dim (U.boundedStepPoints ((k : ℝ) • (l : ℝ) • φ')) : ℝ) ≤
      D * ((k + (n + 1)).choose (n + 1) : ℕ)) → (l : ℝ) ^ (n + 1) * U.volume3 φ ≤ D := by
    intro D hD hdim
    obtain ⟨-, hhom, -⟩ := dimension_properties n X U φ hU hφ
    rw [← hhom l hlPosReal]
    refine le_of_forall_lt_imp_le_of_dense fun c' hc' => ?_
    have hZeroEst := (zero_estimates n X U ((l : ℝ) • φ) c' hUs (Submodule.smul_mem _ _ hφ)).2 hc' (l * (ε / 2))
      (by positivity)
    refine le_of_frequently_choose_bound (n := n) hD ((hZeroEst.and_eventually (eventually_ge_atTop 1)).mono ?_)
    rintro k ⟨hk, hKGe4⟩
    have hw : (k : ℝ) • ((l : ℝ) • φ + ((l : ℝ) * (ε / 2)) • U.α) = (k : ℝ) • (l : ℝ) • φ' := by
      funext x
      simp only [hφ', Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [hw] at hk
    calc _ ≤ _ := hk
      _ ≤ _ := mul_le_mul_of_nonneg_left (hdim k hKGe4) (by positivity)
  by_cases hWZero6 : W = 0
  · exfalso
    have h0 := key 0 le_rfl fun k hk => ?_
    · have : 0 < (l : ℝ) ^ (n + 1) * U.volume3 φ := by positivity
      linarith
    · rw [zero_mul, Nat.cast_nonpos]
      refine dim_eq_zero_of_all_zero fun σ hσ => ?_
      have hkPos : (0 : ℝ) < k := by exact_mod_cast hk
      obtain ⟨C, hC⟩ := hDomBound k hkPos σ hσ
      funext x
      by_cases hx : x ∈ U.Ω
      · have hb := hC x hx
        have hsq : exists_lattice_matrix_factorization W x = 0 := by simp [hWZero6, exists_lattice_matrix_factorization, normSq2]
        rw [hsq, mul_zero] at hb
        have hΔ : 0 < ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E) := pow_pos (norm_pos_iff.2 (hUs.2.1 x hx)) _
        have h1 : ‖σ x‖ ^ (2 / (k : ℝ)) = 0 := by
          refine le_antisymm ?_ (Real.rpow_nonneg (norm_nonneg _) _)
          by_contra hNonzero
          push Not at hNonzero
          have := mul_pos hNonzero hΔ
          linarith
        rw [Real.rpow_eq_zero (norm_nonneg _) (by positivity)] at h1
        simpa using h1
      · exact hσ.2.1 x hx
  have hCombNonvanishing : U.IsAdmissibleFunction ((l : ℝ) • φ' + (c : ℝ) • U.α) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hPhiPrime) (Submodule.smul_mem _ _ hAlphaNonvanishing)
  obtain ⟨V, h, C₂, ⟨⟨J, hUV⟩, h', hhRegular, hhBound⟩, hhEstimate, hComparison24⟩ :=
    hInput (n + 1) r X U ((l : ℝ) • φ' + (c : ℝ) • U.α) W hU hCombNonvanishing hW hWZero6
  have hVU : ∀ x ∈ V.Ω, x ∈ U.Ω := by
    obtain ⟨-, -, ⟨g, -, hOmegaEq16, -⟩, -⟩ := hUV
    intro x hx
    rw [hOmegaEq16] at hx
    exact hx.1
  refine ⟨V, l, hlPos2, ⟨⟨J, hUV⟩, h', ?_, hhBound⟩, ?_⟩
  · obtain ⟨hDiag, hoff, C, hC⟩ := hhRegular
    refine ⟨hDiag, hoff, max C 0, fun x hx => ?_⟩
    have hle : ((l : ℝ) • φ' + (c : ℝ) • U.α + U.α - V.α) x ≤ ((l : ℝ) • (φ + ε • U.α) - V.α) x := by
      have := mul_le_mul_of_nonneg_right hConst13 (hα0 x)
      simp only [hφ', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    calc ‖h' x‖ ^ 2 ≤ C * Real.exp (((l : ℝ) • φ' + (c : ℝ) • U.α + U.α - V.α) x) := hC x hx
      _ ≤ max C 0 * Real.exp (((l : ℝ) • φ' + (c : ℝ) • U.α + U.α - V.α) x) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hle) (le_max_right _ _)
  · have hVs : V.IsFiniteCover := hUV.1
    have hdim : ∀ k : ℕ, 1 ≤ k → dim (U.boundedStepPoints ((k : ℝ) • (l : ℝ) • φ')) ≤ dim (V.boundedStepPoints ((k : ℝ) • V.α)) := by
      intro k hk
      have hkPos : (0 : ℝ) < k := by exact_mod_cast hk
      refine dim_le_of_pointwise_bound hL hU hUV (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hPhiPrime)) E k hhEstimate
        (fun x hx => (hComparison24 x hx).1) fun σ hσ => ?_
      obtain ⟨C₁, hC₁⟩ := hDomBound k hkPos σ hσ
      exact ⟨(max C₁ 0 * C₂) ^ k, fun x hx => power_product_bound hk (norm_nonneg _) (norm_nonneg _)
        (sum_norm_sq_nonneg9 _) (by have := sum_norm_sq_nonneg9 (U.p x); linarith) (hC₁ x (hVU x hx)) (hComparison24 x hx).2⟩
    have hKeyWeight := key V.indexWeight (Nat.cast_nonneg _) fun k hk => by
      have h1 := (hdim k hk).trans ((hL.chartAux (n + 1) X V hVs).1 k)
      exact_mod_cast h1
    exact_mod_cast hKeyWeight

end ArithmeticCore.MilnorWood2.Normalization2
