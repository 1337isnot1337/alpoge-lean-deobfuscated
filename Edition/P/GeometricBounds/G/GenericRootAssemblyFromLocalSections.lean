/- Reading edition
Combines local section hypotheses with restriction to smaller open sets to assemble the
generic root conclusion from a nonvanishing witness.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

noncomputable section

open Set Filter Topology

namespace ArithmeticCore.MilnorWood2.Order
open Hyperbolic2 (ComplexVec)

private theorem local_section_restrict_open {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n}
    {O O' : Set (ComplexVec n)} {σ : ComplexVec n → X} (h : U.IsLocalSection O σ) (hOpen50 : IsOpen O') (hsub : O' ⊆ O) :
    U.IsLocalSection O' σ :=
  ⟨hOpen50, h.2.1.mono hsub, fun ξ hξ => h.2.2 ξ (hsub hξ)⟩

theorem generic_root_assembly : OpenNonzeroLiftsFromLocalSections := by
  classical
  intro hL hF n X Z G _ _ _ _ U π s hU hπ hs hz
  obtain ⟨z₀, hZ0Mem2, hz₀⟩ := hz
  obtain ⟨S1, -, -, placesFour, -⟩ := hL.hAddition3 n X U hU.1
  obtain ⟨pairedRowProduct, BinaryField, IntegralScalingHeightBound, hFour4⟩ := hF n X Z G U π hU.1 hπ
  have ident : ∀ (B : Set (ComplexVec n)) (σ : ComplexVec n → Z) (g : G), IsPreconnected B → (U.pull π).IsLocalSection B σ →
      ∀ ξ ∈ B, (∀ᶠ ζ in 𝓝 ξ, s (g • σ ζ) = 0) → ∀ ζ ∈ B, s (g • σ ζ) = 0 := by
    intro B σ g hB hσ ξ hξ hEventuallyNe3 ζ hζ
    have hd : DifferentiableOn ℂ (s ∘ fun ξ => g • σ ξ) B := hs B _ ((BinaryField B σ hσ).2.1 g)
    have han := ((hL.hyperbolic_inputs_hold.holomorphicDiscAlgebra n B hσ.1).1 _ hd).1
    exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hB hξ hEventuallyNe3 hζ
  have transfer : ∀ (B B' : Set (ComplexVec n)) (σ σ' : ComplexVec n → Z) (ξ : ComplexVec n), IsPreconnected B →
      (U.pull π).IsLocalSection B σ → (U.pull π).IsLocalSection B' σ' → ξ ∈ B → ξ ∈ B' → π (σ' ξ) = π (σ ξ) →
      (∀ g : G, ∀ ζ ∈ B', s (g • σ' ζ) = 0) → ∀ g : G, ∀ ζ ∈ B, s (g • σ ζ) = 0 := by
    intro B B' σ σ' ξ hB hσ hσ' hξ hXi heq hAll13 g
    obtain ⟨h, hh⟩ := hFour4 B σ B' σ' ξ hσ hσ' hξ hXi heq
    refine ident B σ g hB hσ ξ hξ ?_
    filter_upwards [hh, hσ'.1.mem_nhds hXi] with ζ hζ hZetaMem8
    have h0 := hAll13 (g * h⁻¹) ζ hZetaMem8
    rwa [hζ, smul_smul, inv_mul_cancel_right] at h0
  have chart2 : ∀ x ∈ U.Ω, ∃ (B : Set (ComplexVec n)) (σ : ComplexVec n → Z), Convex ℝ B ∧ (U.pull π).IsLocalSection B σ ∧
      U.p x ∈ B ∧ π (σ (U.p x)) = x := by
    intro x hx
    obtain ⟨z, rfl⟩ := hπ.surj x hx
    obtain ⟨O, τ, hτ, hO, hImTauSub⟩ := IntegralScalingHeightBound z hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hτ.1 _ hO
    exact ⟨Metric.ball (U.p (π z)) r, τ, convex_ball _ _, local_section_restrict_open hτ Metric.isOpen_ball hball,
      Metric.mem_ball_self hr, by rw [hImTauSub]⟩
  have controlled_approx_of_same_point : ∀ (B : Set (ComplexVec n)) (σ : ComplexVec n → Z) (x : X), x ∈ U.Ω → (U.pull π).IsLocalSection B σ → U.p x ∈ B →
      π (σ (U.p x)) = x → ∀ᶠ x' in 𝓝[U.Ω] x, U.p x' ∈ B ∧ π (σ (U.p x')) = x' := by
    intro B σ x hx hσ hB hSupported20
    have h1 := placesFour B (π ∘ σ) (BinaryField B σ hσ).1 (U.p x) hB
    simp only [Function.comp_apply, hSupported20] at h1
    filter_upwards [(S1 x hx).tendsto.eventually_mem (hσ.1.mem_nhds hB), h1] with x' h2 h3
    exact ⟨h2, h3⟩
  let SupportedOnSlots : X → Prop := fun x => ∃ (B : Set (ComplexVec n)) (σ : ComplexVec n → Z), Convex ℝ B ∧
    (U.pull π).IsLocalSection B σ ∧ U.p x ∈ B ∧ π (σ (U.p x)) = x ∧ ∀ g : G, ∀ ζ ∈ B, s (g • σ ζ) = 0
  have hTransfer31 : ∀ (x : X) (B : Set (ComplexVec n)) (σ : ComplexVec n → Z), Convex ℝ B → (U.pull π).IsLocalSection B σ →
      U.p x ∈ B → π (σ (U.p x)) = x → (SupportedOnSlots x ↔ ∀ g : G, ∀ ζ ∈ B, s (g • σ ζ) = 0) := by
    intro x B σ hBc hσ hB hSupported20
    constructor
    · rintro ⟨B', σ', -, hσ', hB', hSigmaEqB, hAll13⟩
      exact transfer B B' σ σ' (U.p x) hBc.isPreconnected hσ hσ' hB hB' (hSigmaEqB.trans hSupported20.symm) hAll13
    · exact fun h => ⟨B, σ, hBc, hσ, hB, hSupported20, h⟩
  have locally : ∀ x ∈ U.Ω, ∀ᶠ x' in 𝓝[U.Ω] x, (SupportedOnSlots x' ↔ SupportedOnSlots x) := by
    intro x hx
    obtain ⟨B, σ, hBc, hσ, hB, hSupported20⟩ := chart2 x hx
    filter_upwards [controlled_approx_of_same_point B σ x hx hσ hB hSupported20] with x' hx'
    rw [hTransfer31 x' B σ hBc hσ hx'.1 hx'.2, hTransfer31 x B σ hBc hσ hB hSupported20]
  have alive : ∀ x ∈ U.Ω, ¬SupportedOnSlots x := by
    have hcont : ContinuousOn (fun x => decide (SupportedOnSlots x)) U.Ω := by
      intro x hx
      rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
      filter_upwards [locally x hx] with x' hx'
      simp only [hx']
    have hNotSupported : ¬SupportedOnSlots (π z₀) := by
      rintro ⟨B, σ, -, hσ, hB, hSupported20, hAll13⟩
      obtain ⟨g, hg⟩ := (hπ.trans (σ (U.p (π z₀))) z₀ (hσ.2.2 _ hB).1 hSupported20.symm).exists
      have h0 := hAll13 g _ hB
      rw [hg] at h0
      exact hz₀ h0
    intro x hx hd
    have h := hU.2.isPreconnected.constant hcont hx hZ0Mem2
    simp [hd, hNotSupported] at h
  obtain ⟨pZero, hGen2⟩ : ∃ pZero : ComplexVec n, MvPolynomial.eval pZero U.Δ ≠ 0 := by
    by_contra h
    push Not at h
    exact hU.1.1 (MvPolynomial.funext fun ξ => by simp [h ξ])
  obtain ⟨B, hOpenAux, hBc, hBaseMem8, hBProp⟩ : ∃ B : Set (ComplexVec n), IsOpen B ∧ Convex ℝ B ∧ pZero ∈ B ∧
      ∀ ξ ∈ B, MvPolynomial.eval ξ U.Δ ≠ 0 := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
      (isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const) pZero hGen2
    exact ⟨Metric.ball pZero r, Metric.isOpen_ball, convex_ball _ _, Metric.mem_ball_self hr, fun ξ hξ => hball hξ⟩
  obtain ⟨τ, hτ, hbij⟩ := pairedRowProduct B hOpenAux hBc hBProp
  have hZetaAux2 : ∀ i, ∃ g : G, ∃ ζ ∈ B, s (g • τ i ζ) ≠ 0 := by
    intro i
    have hmem := (hτ i).2.2 pZero hBaseMem8
    have hp : U.p (π (τ i pZero)) = pZero := hmem.2
    by_contra h
    push Not at h
    exact alive _ hmem.1 ⟨B, τ i, hBc, hτ i, by rw [hp]; exact hBaseMem8, by rw [hp], h⟩
  choose g hg using hZetaAux2
  have hcont : ∀ i, ContinuousOn (fun ξ => s (g i • τ i ξ)) B := fun i =>
    (hs B _ ((BinaryField B (τ i) (hτ i)).2.1 (g i))).continuousOn
  have step : ∀ i (V : Set (ComplexVec n)), IsOpen V → V ⊆ B → V.Nonempty → ∃ ξ ∈ V, s (g i • τ i ξ) ≠ 0 := by
    intro i V hV hDisjoint29 ⟨ξ, hξ⟩
    by_contra h
    push Not at h
    obtain ⟨ζ, hζ, hNonzero⟩ := hg i
    exact hNonzero (ident B (τ i) (g i) hBc.isPreconnected (hτ i) ξ (hDisjoint29 hξ)
      (Filter.eventually_of_mem (hV.mem_nhds hξ) h) ζ hζ)
  have dense : ∀ (S : Finset (Fin U.indexWeight)) (V : Set (ComplexVec n)), IsOpen V → V ⊆ B → V.Nonempty →
      ∃ ξ ∈ V, ∀ i ∈ S, s (g i • τ i ξ) ≠ 0 := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · exact fun V _ _ ⟨ξ, hξ⟩ => ⟨ξ, hξ, by simp⟩
    · intro a S _ ih V hV hDisjoint29 hVNontrivial
      have hV' : IsOpen (V ∩ (fun ξ => s (g a • τ a ξ)) ⁻¹' {0}ᶜ) :=
        ((hcont a).mono hDisjoint29).isOpen_inter_preimage hV isOpen_compl_singleton
      obtain ⟨ξ₁, hXi1Mem, hMemTarget2⟩ := step a V hV hDisjoint29 hVNontrivial
      obtain ⟨ξ, ⟨hXiDomain, hEvalXi⟩, hXi9⟩ := ih _ hV' (inter_subset_left.trans hDisjoint29) ⟨ξ₁, hXi1Mem, hMemTarget2⟩
      refine ⟨ξ, hXiDomain, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hEvalXi
      · exact hXi9 i hi
  refine ⟨{ξ ∈ B | ∀ i, s (g i • τ i ξ) ≠ 0}, ?_, ?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro ξ ⟨hXiMem9, hξ⟩
    have hB := hOpenAux.mem_nhds hXiMem9
    have hEventuallyNe3 : ∀ i, ∀ᶠ ζ in 𝓝 ξ, s (g i • τ i ζ) ≠ 0 := fun i =>
      ((hcont i).continuousAt hB).eventually_ne (hξ i)
    filter_upwards [hB, Filter.eventually_all.2 hEventuallyNe3] with ζ h1 h2 using ⟨h1, h2⟩
  · obtain ⟨ξ, hξ, h⟩ := dense Finset.univ B hOpenAux subset_rfl ⟨pZero, hBaseMem8⟩
    exact ⟨ξ, hξ, fun i => h i (Finset.mem_univ i)⟩
  · rintro ξ ⟨hXiMem9, hξ⟩
    refine ⟨hBProp ξ hXiMem9, fun x hx => ?_⟩
    obtain ⟨i, -, rfl⟩ := (hbij ξ hXiMem9).surjOn hx
    exact ⟨g i • τ i ξ, hπ.inv _ _, hξ i⟩

end ArithmeticCore.MilnorWood2.Order
