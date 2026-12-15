/- Reading edition
Combines existence and uniqueness of continuous covering lifts on convex domains with
polynomial complement properties to establish the lifting reduction.
-/

import P.GeometricBounds.C.CanonicalWeightFromLocalEstimates

noncomputable section

open Metric Set Filter Topology

namespace ArithmeticCore.MilnorWood2.ArithmeticModel
open Hyperbolic2 (ComplexVec)

variable {n : ℕ}

private theorem exists_continuous_lift_on_convex {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
    {s : Set B} (hp : IsCoveringMapOn p s) {O : Set (ComplexVec n)} (hO : Convex ℝ O) {f : ComplexVec n → B}
    (hf : ContinuousOn f O) (hMapsTo22 : MapsTo f O s) {basePoint32 : ComplexVec n} (h₀ : basePoint32 ∈ O) {e₀ : E} (he : p e₀ = f basePoint32) :
    ∃ g : ComplexVec n → E, ContinuousOn g O ∧ g basePoint32 = e₀ ∧ ∀ ζ ∈ O, p (g ζ) = f ζ := by
  have : ContractibleSpace O := hO.contractibleSpace ⟨basePoint32, h₀⟩
  have : LocallyPathConnectedSpace O := hO.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF₀, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts (A := O)
    ⟨O.domRestrict f, hf.domRestrict⟩ (a₀ := ⟨basePoint32, h₀⟩) he (fun a => hMapsTo22 a.2)
  classical
  refine ⟨fun ζ => if h : ζ ∈ O then F ⟨ζ, h⟩ else e₀, ?_, by simp [h₀, hF₀], fun ζ hζ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    ext ⟨ζ, h⟩
    simp [h]
  · dsimp only
    split_ifs
    exact congrFun hF ⟨ζ, hζ⟩

private theorem eqOn_of_lifts_agree_at_point {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
    {s : Set B} (hp : IsCoveringMapOn p s) {O : Set (ComplexVec n)} (hO : Convex ℝ O) {g₁ g₂ : ComplexVec n → E}
    (h₁ : ContinuousOn g₁ O) (h₂ : ContinuousOn g₂ O) (hs : ∀ ζ ∈ O, p (g₁ ζ) ∈ s)
    (hp₁₂ : ∀ ζ ∈ O, p (g₁ ζ) = p (g₂ ζ)) {ζ₁ : ComplexVec n} (hζ₁ : ζ₁ ∈ O) (h : g₁ ζ₁ = g₂ ζ₁) :
    EqOn g₁ g₂ O := by
  have : ContractibleSpace O := hO.contractibleSpace ⟨ζ₁, hζ₁⟩
  have : LocallyPathConnectedSpace O := hO.locallyPathConnectedSpace
  have hf : ContinuousOn (fun ζ => p (g₁ ζ)) O := hp.continuousOn.comp h₁ (fun ζ hζ => hs ζ hζ)
  obtain ⟨F, -, hF⟩ := hp.existsUnique_continuousMap_lifts (A := O)
    ⟨O.domRestrict fun ζ => p (g₁ ζ), hf.domRestrict⟩ (a₀ := ⟨ζ₁, hζ₁⟩) (e₀ := g₁ ζ₁) rfl (fun a => hs a.1 a.2)
  have e₁ := hF ⟨O.domRestrict g₁, h₁.domRestrict⟩ ⟨rfl, rfl⟩
  have e₂ := hF ⟨O.domRestrict g₂, h₂.domRestrict⟩ ⟨h.symm, funext fun a => (hp₁₂ a.1 a.2).symm⟩
  intro ζ hζ
  exact congrArg (fun F : C(O, E) => F ⟨ζ, hζ⟩) (e₁.trans e₂.symm)

theorem covering_lift_reduction : ConfigurationLiftingReduction := by
  intro hconn n d e X X' _ _ V y π O ι Y basePoint32 z₀ hcov hlift hO hconv hSection hY hYOn3 hYMem hIsUnit hz₀
  obtain ⟨E, κ, hκ, hLiftSpec, hinj⟩ := hlift
  set O' := {ζ ∈ O | MvPolynomial.eval ζ V.Δ ≠ 0}
  have hOpen : IsOpen O' := hSection.1
  have hSubset : O' ⊆ O := fun ζ h => h.1
  have hΔ : V.Δ ≠ 0 := fun h => hIsUnit (by simp [h])
  have hpre : IsPreconnected O' := (hconn n O V.Δ hO hΔ).2.2 hconv
  have h₀' : basePoint32 ∈ O' := ⟨hYMem, hIsUnit⟩
  have hYEq : ∀ ζ ∈ O', Y ζ = y (ι ζ) := fun ζ h => (hYOn3 ζ h.1).2 h.2
  obtain ⟨Ŷ, hLiftContinuous, hLiftSpec16, hLiftBase2⟩ := exists_continuous_lift_on_convex E.covering hconv hY (fun ζ hζ => (hYOn3 ζ hζ).1) hYMem
    (e₀ := κ z₀) (by rw [hLiftSpec, hz₀, hYEq basePoint32 h₀'])
  have key : ∀ ζ₁ ∈ O', ∃ r > 0, ball ζ₁ r ⊆ O' ∧ ∀ ζ₂ ∈ ball ζ₁ r, ∀ z₂, π z₂ = ι ζ₂ → κ z₂ = Ŷ ζ₂ →
      ∃ σ : ComplexVec n → X', ContinuousOn σ (ball ζ₁ r) ∧ ∀ ζ ∈ ball ζ₁ r, π (σ ζ) = ι ζ ∧ κ (σ ζ) = Ŷ ζ := by
    intro ζ₁ hζ₁
    obtain ⟨r, hr, hBallSub10⟩ := Metric.isOpen_iff.1 hOpen ζ₁ hζ₁
    refine ⟨r, hr, hBallSub10, fun ζ₂ hζ₂ z₂ hπ hκ₂ => ?_⟩
    obtain ⟨σ, hSigmaCont3, hSigmaSpec, hσ⟩ := exists_continuous_lift_on_convex hcov.1 (convex_ball ζ₁ r) (hSection.2.1.mono hBallSub10)
      (fun ζ hζ => (hSection.2.2 ζ (hBallSub10 hζ)).1) hζ₂ hπ
    have heq : EqOn (fun ζ => κ (σ ζ)) Ŷ (ball ζ₁ r) := by
      refine eqOn_of_lifts_agree_at_point E.covering (convex_ball ζ₁ r) (hκ.comp_continuousOn hSigmaCont3)
        (hLiftContinuous.mono (hBallSub10.trans hSubset)) (fun ζ hζ => ?_) (fun ζ hζ => ?_) hζ₂ (by simp [hSigmaSpec, hκ₂])
      · rw [hLiftSpec, hσ ζ hζ, ← hYEq ζ (hBallSub10 hζ)]
        exact (hYOn3 ζ (hSubset (hBallSub10 hζ))).1
      · rw [hLiftSpec, hσ ζ hζ, hLiftBase2 ζ (hSubset (hBallSub10 hζ)), hYEq ζ (hBallSub10 hζ)]
    exact ⟨σ, hSigmaCont3, fun ζ hζ => ⟨hσ ζ hζ, heq hζ⟩⟩
  set S := {ζ | ∃ z, π z = ι ζ ∧ κ z = Ŷ ζ}
  have hLocal : ∀ ζ₁ ∈ O', ∃ r > 0, (ball ζ₁ r ∩ S).Nonempty → ζ₁ ∈ interior S := by
    intro ζ₁ hζ₁
    obtain ⟨r, hr, -, hσ⟩ := key ζ₁ hζ₁
    refine ⟨r, hr, fun ⟨ζ₂, hζ₂, z₂, hπ, hκ₂⟩ => ?_⟩
    obtain ⟨σ, -, hσ'⟩ := hσ ζ₂ hζ₂ z₂ hπ hκ₂
    exact mem_interior.2 ⟨ball ζ₁ r, fun ζ hζ => ⟨σ ζ, hσ' ζ hζ⟩, isOpen_ball, mem_ball_self hr⟩
  have hInterior : O' ⊆ interior S := by
    refine hpre.subset_of_closure_inter_subset isOpen_interior ⟨basePoint32, h₀', ?_⟩ ?_
    · obtain ⟨r, hr, h⟩ := hLocal basePoint32 h₀'
      exact h ⟨basePoint32, mem_ball_self hr, z₀, hz₀, hLiftSpec16.symm⟩
    · rintro ζ ⟨hMem, hζ⟩
      obtain ⟨r, hr, h⟩ := hLocal ζ hζ
      obtain ⟨ζ₂, hZetaTwoMem, hζ₂⟩ := Metric.mem_closure_iff.1 hMem r hr
      exact h ⟨ζ₂, by rw [mem_ball, dist_comm]; exact hζ₂, interior_subset hZetaTwoMem⟩
  have hS : ∀ ζ ∈ O', ∃ z, π z = ι ζ ∧ κ z = Ŷ ζ := fun ζ h => (interior_subset : interior S ⊆ S) (hInterior h)
  have huniq : ∀ ζ z z', π z = ι ζ → κ z = Ŷ ζ → π z' = ι ζ → κ z' = Ŷ ζ → z = z' :=
    fun ζ z z' h₁ h₂ h₁' h₂' => hinj (Prod.ext (h₁.trans h₁'.symm) (h₂.trans h₂'.symm))
  classical
  let τ : ComplexVec n → X' := fun ζ => if h : ∃ z, π z = ι ζ ∧ κ z = Ŷ ζ then h.choose else z₀
  have hτ : ∀ ζ ∈ O', π (τ ζ) = ι ζ ∧ κ (τ ζ) = Ŷ ζ := fun ζ h => by
    simp only [τ]
    split_ifs with hh
    · exact hh.choose_spec
    · exact absurd (hS ζ h) hh
  have hContOn : ContinuousOn τ O' := by
    intro ζ₁ hζ₁
    obtain ⟨r, hr, hBallSub10, hσ⟩ := key ζ₁ hζ₁
    obtain ⟨σ, hSigmaCont3, hσ'⟩ := hσ ζ₁ (mem_ball_self hr) (τ ζ₁) (hτ ζ₁ hζ₁).1 (hτ ζ₁ hζ₁).2
    have hEventuallyEq : σ =ᶠ[𝓝 ζ₁] τ := by
      filter_upwards [ball_mem_nhds ζ₁ hr] with ζ hζ
      exact huniq ζ _ _ (hσ' ζ hζ).1 (hσ' ζ hζ).2 (hτ ζ (hBallSub10 hζ)).1 (hτ ζ (hBallSub10 hζ)).2
    exact ((hSigmaCont3.continuousAt (ball_mem_nhds ζ₁ hr)).congr hEventuallyEq).continuousWithinAt
  refine ⟨τ, ⟨hOpen, hContOn, fun ξ hξ => ?_⟩, ?_, fun ζ hζ₁ hζ₂ => (hτ ζ ⟨hζ₁, hζ₂⟩).1⟩
  · have hTauAtXi := (hτ ξ hξ).1
    refine ⟨?_, ?_⟩
    · show π (τ ξ) ∈ V.Ω
      rw [hTauAtXi]
      exact (hSection.2.2 ξ hξ).1
    · show V.p (π (τ ξ)) = ξ
      rw [hTauAtXi]
      exact (hSection.2.2 ξ hξ).2
  · exact huniq basePoint32 _ _ (hτ basePoint32 h₀').1 (hτ basePoint32 h₀').2 hz₀ hLiftSpec16.symm

end ArithmeticCore.MilnorWood2.ArithmeticModel
