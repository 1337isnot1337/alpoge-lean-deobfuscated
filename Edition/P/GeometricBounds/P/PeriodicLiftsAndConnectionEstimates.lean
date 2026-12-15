/- Reading edition
Combines uniqueness of lifts, periodic monodromy, conjugation invariance of increments,
and integration over repeated periods to derive a connection estimate.
-/

import P.GeometricBounds.O.OrderedLevelStageInterfaces

noncomputable section

open Set
open scoped Classical

namespace ArithmeticCore.MilnorWood2.OrderedLevels
open _root_.ArithmeticCore.MilnorWood2.Order

section Lifts

variable {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  {π : Z → X} {Ω : Set X}

private theorem lift_eq_on_preconnected (hπ : IsPrincipalCoverOn G π Ω) {s : Set ℝ} (hs : IsPreconnected s)
    {γ₁ γ₂ : ℝ → Z} (h₁ : ContinuousOn γ₁ s) (h₂ : ContinuousOn γ₂ s) (hMemOmega4 : ∀ θ ∈ s, π (γ₁ θ) ∈ Ω)
    (he : ∀ θ ∈ s, π (γ₁ θ) = π (γ₂ θ)) {basePoint40 : ℝ} (h₀ : basePoint40 ∈ s) (h : γ₁ basePoint40 = γ₂ basePoint40) :
    EqOn γ₁ γ₂ s := by
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  have hCovRestrict := hπ.covering.isCoveringMap_restrictPreimage
  let f₁ : s → π ⁻¹' Ω := fun θ => ⟨γ₁ θ, hMemOmega4 θ θ.2⟩
  let f₂ : s → π ⁻¹' Ω := fun θ => ⟨γ₂ θ, by
    show π (γ₂ θ) ∈ Ω
    rw [← he θ θ.2]; exact hMemOmega4 θ θ.2⟩
  have hf₁ : Continuous f₁ := h₁.domRestrict.subtype_mk _
  have hf₂ : Continuous f₂ := h₂.domRestrict.subtype_mk _
  have hcomp : Ω.restrictPreimage π ∘ f₁ = Ω.restrictPreimage π ∘ f₂ := by
    funext θ
    exact Subtype.ext (he θ θ.2)
  have := hCovRestrict.eq_of_comp_eq hf₁ hf₂ hcomp ⟨basePoint40, h₀⟩ (Subtype.ext h)
  intro θ hθ
  exact congrArg Subtype.val (congrFun this ⟨θ, hθ⟩)

private theorem exists_periodic_lift_with_monodromy (hπ : IsPrincipalCoverOn G π Ω) {x : ℝ → X} (hx : Continuous x)
    (hMemOmega3 : ∀ θ, x θ ∈ Ω) {l : ℝ} (hper : Function.Periodic x l) :
    ∃ (γ : ℝ → Z) (g : G), Continuous γ ∧ (∀ θ, π (γ θ) = x θ) ∧ ∀ θ, γ (θ + l) = g • γ θ := by
  obtain ⟨z₀, hz₀⟩ := hπ.surj (x 0) (hMemOmega3 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    hπ.covering.existsUnique_continuousMap_lifts (⟨x, hx⟩ : C(ℝ, X)) (a₀ := 0) hz₀ hMemOmega3
  have hProjLift : ∀ θ, π (F θ) = x θ := fun θ => congrFun hF θ
  obtain ⟨g, hg, -⟩ := hπ.trans (F 0) (F l) (by rw [hProjLift]; exact hMemOmega3 0)
    (by rw [hProjLift, hProjLift, hper.eq])
  refine ⟨F, g, F.continuous, hProjLift, fun θ => ?_⟩
  have := lift_eq_on_preconnected (s := univ) hπ isPreconnected_univ
    (γ₁ := fun θ => F (θ + l)) (γ₂ := fun θ => g • F θ)
    (F.continuous.comp (continuous_id.add continuous_const)).continuousOn
    ((hπ.cont g).comp F.continuous).continuousOn
    (fun θ _ => by simp only [hProjLift]; exact hMemOmega3 _)
    (fun θ _ => by simp only [hProjLift, hπ.inv, hper θ]) (mem_univ 0) (by simp [hg])
  exact this (mem_univ θ)

end Lifts

private theorem lift_shift_nat_mul_period {Z G : Type} [Group G] [MulAction G Z] {γ : ℝ → Z} {g : G} {l : ℝ} (h : ∀ θ, γ (θ + l) = g • γ θ) (n : ℕ)
    (θ : ℝ) : γ (θ + n * l) = g ^ n • γ θ := by
  induction n generalizing θ with
  | zero => simp
  | succ n ih =>
    have : θ + ((n + 1 : ℕ) : ℝ) * l = (θ + n * l) + l := by push_cast; ring
    rw [this, h, ih, ← mul_smul, ← pow_succ']

section Gauge

variable {X Z G T : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] {C : BranchedDomain X 1} {π : Z → X} {c : T → T → ℝ} {w μ : X → ℝ} {a : X → ℂ →L[ℝ] ℝ}
  {u : Z → T → ℝ}

private theorem increment_of_conjugate (hπ : IsPrincipalCoverOn G π C.Ω) (hc : ConnectionEstimates G C π c w μ a u) {g : G}
    {b : T} {M : ℝ} (hb : ∀ z, π z ∈ C.Ω → u z (g • b) = u z b + M) (h : G) (z : Z)
    (hz : π z ∈ C.Ω) : u z ((h * g * h⁻¹) • h • b) = u z (h • b) + M := by
  have hz' : π (h⁻¹ • z) ∈ C.Ω := by rw [hπ.inv]; exact hz
  have key : ∀ y : T, u z (h • y) = u (h⁻¹ • z) y := fun y => by
    have := hc.inv h (h⁻¹ • z) y hz'
    rwa [smul_inv_smul] at this
  rw [mul_smul, mul_smul, inv_smul_smul, key, key, hb _ hz']

omit [TopologicalSpace X] in
private theorem connectionEstimatesOnProduct (hc : ConnectionEstimates G C π c w μ a u) (z₀ : Z) :
    ConnectionEstimates G C π (fun t b : Z × T => u (if π t.1 ∈ C.Ω then t.1 else z₀) b.2) w μ a
      (fun z b => u z b.2) where
  inv g z b hz := hc.inv g z b.2 hz
  shift z b b' M hz h := by
    have := h (z, b.2)
    simpa [hz] using this
  leaf O τ hτ := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hc.leaf O τ hτ
    exact ⟨h₁, h₂, fun b => h₃ b.2, fun t ht => ⟨(h₄ t ht).1, (h₄ t ht).2.1, fun b => (h₄ t ht).2.2 b.2⟩⟩

end Gauge

private theorem integral_nat_mul_period {f : ℝ → ℝ} {l : ℝ} (hf : Function.Periodic f l)
    (hc : Continuous f) (n : ℕ) : ∫ θ in (0 : ℝ)..n * l, f θ = n * ∫ θ in (0 : ℝ)..l, f θ := by
  have := hf.intervalIntegral_add_zsmul_eq (n : ℤ) 0 fun t₁ t₂ => hc.intervalIntegrable t₁ t₂
  simpa [zsmul_eq_mul] using this

theorem connection_bound_of_periodic_lifts : LoopPeriodStep := by
  intro setup6 trace bound X Z G T _ _ _ _ _ C π c w μ a u x η l m hC hπ hconn hl hx hη hxOmega hper hPerAux
  have hMemOmega3 : ∀ θ, x θ ∈ C.Ω := fun θ => (hxOmega θ).1
  obtain ⟨γ, g, hLiftStart, hLiftPer, hMonodromy2⟩ := exists_periodic_lift_with_monodromy hπ hx hMemOmega3 hper
  obtain ⟨n, hn, b, hb⟩ := hPerAux γ hLiftStart.continuousOn (fun θ _ => hLiftPer θ) g (by simpa using hMonodromy2 0)
  have hbu : ∀ z, π z ∈ C.Ω → u z (g ^ n • b) = u z b + n * m := fun z hz =>
    hconn.shift z b (g ^ n • b) (n * m) hz hb
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hLiftUnique : ∀ γ' : ℝ → Z, ContinuousOn γ' (Icc 0 (n * l)) → (∀ θ ∈ Icc 0 (n * l), π (γ' θ) = x θ) →
      ∀ g' : G, γ' (n * l) = g' • γ' 0 → ∃ b' : Z × T, ∀ t' : Z × T,
        u (if π t'.1 ∈ C.Ω then t'.1 else γ 0) (g' • b').2 =
          u (if π t'.1 ∈ C.Ω then t'.1 else γ 0) b'.2 + n * m := by
    intro γ' hGammaCont hGammaProj g' hg'
    have h0 : (0 : ℝ) ∈ Icc 0 (n * l) := ⟨le_rfl, by positivity⟩
    have hnl : (n * l : ℝ) ∈ Icc 0 (n * l) := ⟨by positivity, le_rfl⟩
    obtain ⟨h, hh, -⟩ := hπ.trans (γ 0) (γ' 0) (by rw [hLiftPer]; exact hMemOmega3 0) (by rw [hLiftPer, hGammaProj 0 h0])
    have heq := lift_eq_on_preconnected hπ isPreconnected_Icc (γ₁ := fun θ => h • γ θ) (γ₂ := γ')
      ((hπ.cont h).comp hLiftStart).continuousOn hGammaCont (fun θ _ => by rw [hπ.inv, hLiftPer]; exact hMemOmega3 θ)
      (fun θ hθ => by rw [hπ.inv, hLiftPer, hGammaProj θ hθ]) h0 hh
    have hEndpoint : γ' (n * l) = (h * g ^ n * h⁻¹) • γ' 0 := by
      rw [← heq hnl]
      have := lift_shift_nat_mul_period hMonodromy2 n 0
      rw [zero_add] at this
      simp only [this, ← hh, mul_smul, inv_smul_smul]
    have hConjugate2 : g' = h * g ^ n * h⁻¹ := by
      have hz : π (γ' 0) ∈ C.Ω := by rw [hGammaProj 0 h0]; exact hMemOmega3 0
      have hProjEq : π (γ' (n * l)) = π (γ' 0) := by
        rw [hGammaProj _ hnl, hGammaProj 0 h0, (hper.nat_mul n).eq]
      exact (hπ.trans (γ' 0) (γ' (n * l)) hz hProjEq).unique hg'.symm hEndpoint.symm
    refine ⟨(γ' 0, h • b), fun t' => ?_⟩
    have hρ : π (if π t'.1 ∈ C.Ω then t'.1 else γ 0) ∈ C.Ω := by
      split_ifs with ht
      · exact ht
      · rw [hLiftPer]; exact hMemOmega3 0
    rw [hConjugate2]
    exact increment_of_conjugate hπ hconn hbu h _ hρ
  have key := bound X Z G (Z × T) C π (fun t b : Z × T => u (if π t.1 ∈ C.Ω then t.1 else γ 0) b.2)
    w μ a (fun z b => u z b.2) x η (n * l) (n * m) hC hπ (connectionEstimatesOnProduct hconn (γ 0))
    (by positivity) hx.continuousOn hη (fun θ _ => hxOmega θ) ((hper.nat_mul n).eq) hLiftUnique
  have hEtaPeriodic : Function.Periodic η l := fun θ => by rw [← (hxOmega θ).2, ← (hxOmega (θ + l)).2, hper θ]
  have hDerivPeriodic : Function.Periodic (deriv η) l := fun θ => by
    rw [← deriv_comp_add_const]
    exact congrArg (fun f => deriv f θ) (funext hEtaPeriodic)
  obtain ⟨ha, hμ, -⟩ := trace X Z G T C π c w μ a u hC hπ hconn
  have hd : Continuous (deriv η) := hη.continuous_deriv le_rfl
  have hax : Continuous fun θ => a (x θ) := ha.comp_continuous hx hMemOmega3
  have hMuCont : Continuous fun θ => μ (x θ) := hμ.comp_continuous hx hMemOmega3
  have h₁ : Continuous fun θ => a (x θ) (deriv η θ) := hax.clm_apply hd
  have h₂ : Continuous fun θ => √(μ (x θ)) * ‖deriv η θ‖ := hMuCont.sqrt.mul hd.norm
  have p₁ : Function.Periodic (fun θ => a (x θ) (deriv η θ)) l := fun θ => by
    simp only [hper θ, hDerivPeriodic θ]
  have p₂ : Function.Periodic (fun θ => √(μ (x θ)) * ‖deriv η θ‖) l := fun θ => by
    simp only [hper θ, hDerivPeriodic θ]
  rw [integral_nat_mul_period p₁ h₁, integral_nat_mul_period p₂ h₂,
    ← mul_sub, abs_mul, abs_of_pos hnpos] at key
  exact le_of_mul_le_mul_left key hnpos

end ArithmeticCore.MilnorWood2.OrderedLevels
