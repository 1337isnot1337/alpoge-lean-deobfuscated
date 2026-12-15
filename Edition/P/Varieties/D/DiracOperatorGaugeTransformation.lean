/- Reading edition
Establishes linearity and smoothness lemmas for the combined ∂ plus ∂̄ operator and
Clifford actions, then derives how it transforms under coordinate changes and potential
differences between local Kähler primitives.
-/

import P.Varieties.A.AnalyticOperatorModelAxiomBundle

noncomputable section

open Filter Topology Complex
open scoped ContDiff

namespace ProjectiveVarieties2.OperatorModel
namespace OperatorBounds
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : FormFiberModel n V) {y : E n}

theorem standardPencil_congr {f f' : E n → V} (h : f =ᶠ[𝓝 y] f') : G.fullOperator f y = G.fullOperator f' y := by
  simp only [FormFiberModel.fullOperator, FormFiberModel.delOp, FormFiberModel.zerothOrderOp, holomorphicPartial, antiholomorphicPartial, h.fderiv_eq]

theorem dirac_sub_add {f₁ f₂ f₃ : E n → V} (h₁ : ContDiffAt ℝ ∞ f₁ y) (h₂ : ContDiffAt ℝ ∞ f₂ y) (h₃ : ContDiffAt ℝ ∞ f₃ y) :
    G.fullOperator (fun z => f₁ z - f₂ z + f₃ z) y = G.fullOperator f₁ y - G.fullOperator f₂ y + G.fullOperator f₃ y := by
  have h : fderiv ℝ (fun z => f₁ z - f₂ z + f₃ z) y = fderiv ℝ f₁ y - fderiv ℝ f₂ y + fderiv ℝ f₃ y :=
    (((h₁.differentiableAt (by simp)).hasFDerivAt.sub (h₂.differentiableAt (by simp)).hasFDerivAt).add
      (h₃.differentiableAt (by simp)).hasFDerivAt).fderiv
  have a : ∀ j, holomorphicPartial j (fun z => f₁ z - f₂ z + f₃ z) y = holomorphicPartial j f₁ y - holomorphicPartial j f₂ y + holomorphicPartial j f₃ y := fun j => by
    simp only [holomorphicPartial, h, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
    module
  have b : ∀ j, antiholomorphicPartial j (fun z => f₁ z - f₂ z + f₃ z) y = antiholomorphicPartial j f₁ y - antiholomorphicPartial j f₂ y + antiholomorphicPartial j f₃ y := fun j => by
    simp only [antiholomorphicPartial, h, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
    module
  simp only [FormFiberModel.fullOperator, FormFiberModel.delOp, FormFiberModel.zerothOrderOp, a, b, map_add, map_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

theorem cont_diff_at_clifford_action {ξ : E n → E n →L[ℝ] ℂ} (h : ContDiffAt ℝ ∞ ξ y) : ContDiffAt ℝ ∞ (fun z => G.e (ξ z)) y :=
  (G.e.contDiff.restrict_scalars ℝ).contDiffAt.comp y h

theorem cont_diff_at_clifford_apply {ξ : E n → E n →L[ℝ] ℂ} {f : E n → V} (h : ContDiffAt ℝ ∞ ξ y) (hf : ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (fun z => G.e (ξ z) (f z)) y :=
  ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := V) (F := V)).contDiff.restrict_scalars ℝ).contDiffAt.comp y ((cont_diff_at_clifford_action G h).prodMk hf)

theorem contDiffAt_sum_smul {θ : E n → Fin n → ℂ} {ζ : Fin n → E n → E n →L[ℝ] ℂ} (h : ContDiffAt ℝ ∞ θ y) (h' : ∀ j, ContDiffAt ℝ ∞ (ζ j) y) :
    ContDiffAt ℝ ∞ (fun z => ∑ j, θ z j • ζ j z) y := ContDiffAt.sum fun j _ => (contDiffAt_pi.1 h j).smul (h' j)

theorem cont_diff_at_fderiv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {τ : E n → F} (h : ContDiffAt ℝ ∞ τ y) : ContDiffAt ℝ ∞ (fderiv ℝ τ) y :=
  h.fderiv_right (by simp)

theorem symbol_comp_Gamma_comm (A : E n →L[ℝ] E n) (θ : Fin n → ℂ) (v : V) : G.e (∑ j, θ j • (coordProj2 j ∘L A)) (G.Γ A v) = G.Γ A (G.e (∑ j, θ j • coordProj2 j) v) := by
  rw [show ∑ j, θ j • (coordProj2 j ∘L A) = (∑ j, θ j • coordProj2 j) ∘L A by ext; simp]
  exact (congrArg (· v) (G.conj4 A _)).symm

theorem standardPencil_change_of_chart [FiniteDimensional ℂ V] (e1 : DelBarIdentities) (e2 : DiffeoNaturality) (hChartData4 : chartOperatorIdentities) {τ : E n → E n} {f f' : E n → V} {g g₀ : E n → SquareMatrix n}
    {θ hBase64 : E n → Fin n → ℂ} {ψ : E n → ℂ} {ξ : E n → E n →L[ℝ] ℂ} (hτ : ContDiffAt ℝ ∞ τ y) (hf' : ContDiffAt ℝ ∞ f' (τ y))
    (hf : ∀ᶠ z in 𝓝 y, f z = G.Γ (fderiv ℝ τ z) (f' (τ z))) (p : IsLocalKahlerPrimitive g θ (τ y)) (p₀ : IsLocalKahlerPrimitive g₀ hBase64 y) (hψ : ContDiffAt ℝ ∞ ψ y)
    (hξ : ∀ᶠ z in 𝓝 y, ξ z = ∑ j, θ (τ z) j • (coordProj2 j ∘L fderiv ℝ τ z) - ∑ j, hBase64 z j • coordProj2 j + fderiv ℝ ψ z) :
    G.fullOperator (fun z => G.e (ξ z) (f z)) y + G.e (ξ y) (G.fullOperator f y) =
      I • (G.Γ (fderiv ℝ τ y) (G.L (g (τ y)) (f' (τ y))) - G.L (g₀ y) (f y)) := by
  obtain ⟨s1, d1⟩ := e2 n V G f' τ y hτ hf'
  have sf : ContDiffAt ℝ ∞ f y := s1.congr_of_eventuallyEq hf
  obtain ⟨s2, d2⟩ := e2 n V G _ τ y hτ (cont_diff_at_clifford_apply G (contDiffAt_sum_smul p.self_of_nhds.1 fun j => contDiffAt_const (c := coordProj2 j)) hf')
  have a := ((((hChartData4 n V G).1 g θ _ p).self_of_nhds).2 f' hf').1
  have a₀ := ((((hChartData4 n V G).1 g₀ hBase64 _ p₀).self_of_nhds).2 f sf).1
  have b := ((e1 n V G f y sf).2.2.2.2.2.2.2.2.2.1 ψ hψ).2
  have l := dirac_sub_add G s2 (cont_diff_at_clifford_apply G (contDiffAt_sum_smul p₀.self_of_nhds.1 fun j => contDiffAt_const (c := coordProj2 j)) sf) (cont_diff_at_clifford_apply G (cont_diff_at_fderiv hψ) sf)
  have c : G.e (∑ j, θ (τ y) j • (coordProj2 j ∘L fderiv ℝ τ y)) (G.fullOperator f y) = _ := (congrArg _ ((standardPencil_congr G hf).trans d1)).trans (symbol_comp_Gamma_comm G _ _ _)
  rw [standardPencil_congr G ((hf.and hξ).mono fun z h => ?_), l, d2, b, hξ.self_of_nhds, smul_sub, ← map_smul, ← a, ← a₀, map_add, map_add, map_sub,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, c]
  · abel
  · beta_reduce
    rw [h.2, map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ← symbol_comp_Gamma_comm, ← h.1]

end OperatorBounds
open OperatorBounds

theorem dirac_gauge_transform_of_inputs : ChartAnalysisLaws → transportMultiplicationOperators → transportedLaplacianDefect := by
  intro C iso n V _ _ _ G Z K Z₀ K₀ Φ hΦ e e' he hePrime ⟨η, hη⟩
  have hIsoRight := (iso n V G Z K Z₀ K₀ Φ hΦ e e' he hePrime).1.right
  have tau : ∀ {c₀ : ComplexChart n Z₀.M} {c : ComplexChart n Z.M} {x}, IsHolomorphicChart c₀ → IsHolomorphicChart c → x ∈ c₀.source → Φ x ∈ c.source →
      ContDiffAt ℝ ∞ (pullbackChart Φ c ∘ c₀.symm) (c₀ x) ∧ (pullbackChart Φ c ∘ c₀.symm) (c₀ x) = c (Φ x) := fun {c₀ c x} h₀ h m₀ m =>
    ⟨((C.D1 n Z₀).2.2.2.1 c₀ _ ((C.D1 n Z₀).1 c₀ h₀).1 (((C.seriesInput n Z₀ Z Φ).1 hΦ).2 c ((C.D1 n Z).1 c h).1) x ⟨m₀, trivial, m⟩).1,
      congrArg (fun z => c (Φ z)) (c₀.left_inv m₀)⟩
  have hSmooth : IsLocallySmoothRep (G.chartOperator fun x => G.e (η x)) := (C.auxInput10 n V G Z₀).1 _ fun x => by
    obtain ⟨c₀, c, hBase64, θ, ψ, h₀, h, m₀, m, p₀, p, q⟩ := hη x
    obtain ⟨t1, t2⟩ := tau h₀ h m₀ m
    have s₀ := ((C.D1 n Z₀).1 c₀ h₀).1
    refine ⟨c₀, s₀, m₀, (cont_diff_at_clifford_action G (((contDiffAt_sum_smul (ContDiffAt.comp (c₀ x) (t2 ▸ p.self_of_nhds.1) t1) fun j => (contDiffAt_const (c := coordProj2 j)).clm_comp (cont_diff_at_fderiv t1)).sub
      (contDiffAt_sum_smul p₀.self_of_nhds.1 fun j => contDiffAt_const (c := coordProj2 j))).add (cont_diff_at_fderiv q.self_of_nhds.1))).congr_of_eventuallyEq ?_⟩
    filter_upwards [q, c₀.open_target.mem_nhds (c₀.map_source m₀)] with z a b
    rw [((C.auxInput10 n V G Z₀).2.1 c₀ s₀ z b).2.2.2, a.2]
    rfl
  have act : ∀ {Z : KahlerManifold n} (K : SectionHilbertModel G Z) a, IsLocallySmoothRep (G.chartOperator a) → ∀ s c, IsOrientedSmoothChart c → ∀ z ∈ c.target,
      G.rep (K.ι (K.liftOperator a s)) c z = G.chartOperator a c z (G.rep (K.ι s) c z) := fun {Z} K a l s c h z m => by
    rw [show K.ι (K.liftOperator a s) = _ from funext ((C.PointwiseActionOperators n V G Z K).1 a l s)]
    exact (((C.auxInput10 n V G Z).2.1 c h z m).1 a).2.1 _
  have hModelTarget : ∀ {Z : KahlerManifold n} (K : SectionHilbertModel G Z) s c, IsHolomorphicChart c → ∀ z ∈ c.target,
      G.rep (K.ι (K.P.L s)) c z = G.L (chartMetric Z.g c z) (G.rep (K.ι s) c z) := fun {Z} K s c h z m => by
    rw [← ((C.auxInput10 n V G Z).2.2.1 c h z m).2.2.2.1]
    exact act K _ ((C.auxInput10 n V G Z).2.2.2.1 _ (by simp)) s c ((C.D1 n Z).1 c h).1 z m
  have hContDiffRep : ∀ {Z : KahlerManifold n} (K : SectionHilbertModel G Z) s c, IsOrientedSmoothChart c → ∀ z ∈ c.target, ContDiffAt ℝ ∞ (G.rep (K.ι s) c) z ∧
      G.rep (K.ι (K.d s)) c z = G.fullOperator (G.rep (K.ι s) c) z := fun {Z} K s c h z m => by
    rw [K.d_eq]
    exact ((C.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c h z m
  obtain ⟨W, hW⟩ : ∃ W, W = K₀.liftOperator fun x => G.e (η x) := ⟨_, rfl⟩
  have key : ∀ s, K₀.d (W s) + W (K₀.d s) = I • (e (K.P.L (e' s)) - K₀.P.L s) := fun s => K₀.inj (funext fun x => by
    obtain ⟨c₀, c, hBase64, θ, ψ, h₀, h, m₀, m, p₀, p, q⟩ := hη x
    obtain ⟨t1, t2⟩ := tau h₀ h m₀ m
    have s₀ := ((C.D1 n Z₀).1 c₀ h₀).1
    have s₁ := ((C.D1 n Z).1 c h).1
    have y₀ := c₀.map_source m₀
    have y₁ : (pullbackChart Φ c ∘ c₀.symm) (c₀ x) ∈ c.target := t2 ▸ c.map_source m
    have pl : ∀ t, ∀ᶠ z in 𝓝 (c₀ x), G.rep (K₀.ι (e t)) c₀ z =
        G.Γ (fderiv ℝ (pullbackChart Φ c ∘ c₀.symm) z) (G.rep (K.ι t) c ((pullbackChart Φ c ∘ c₀.symm) z)) := fun t => by
      have o : (pullbackChart Φ c).source ∈ 𝓝 (c₀.symm (c₀ x)) := by
        rw [c₀.left_inv m₀]
        exact (pullbackChart Φ c).open_source.mem_nhds ⟨trivial, m⟩
      filter_upwards [c₀.open_target.mem_nhds y₀, (c₀.continuousAt_symm y₀).preimage_mem_nhds o] with z a b
      have := (((C.D2 n V G Z₀).1 (K₀.ι (e t)) (c₀.symm z)).2 c₀ s₀ (c₀.map_target a)).2 _ (((C.seriesInput n Z₀ Z Φ).1 hΦ).2 c s₁) b
      rw [c₀.right_inv a] at this
      exact this.trans (congrArg _ (he c s₁ t _ (c.map_source b.2)))
    have w : ∀ t, ∀ z ∈ c₀.target, G.rep (K₀.ι (W t)) c₀ z = G.e (chartCovector η c₀ z) (G.rep (K₀.ι t) c₀ z) := fun t z a => by
      rw [hW, act K₀ _ hSmooth t c₀ s₀ z a, ((C.auxInput10 n V G Z₀).2.1 c₀ s₀ z a).2.2.2]
    have w' : G.rep (K₀.ι (W s)) c₀ =ᶠ[𝓝 (c₀ x)] fun z => G.e (chartCovector η c₀ z) (G.rep (K₀.ι s) c₀ z) := by
      filter_upwards [c₀.open_target.mem_nhds y₀] using w s
    have p' : IsLocalKahlerPrimitive (chartMetric Z.g c) θ ((pullbackChart Φ c ∘ c₀.symm) (c₀ x)) := by rw [t2]; exact p
    have k := standardPencil_change_of_chart G C.delBarIds C.E2 C.E8 (ξ := chartCovector η c₀) (f := G.rep (K₀.ι (e (e' s))) c₀) t1 (hContDiffRep K (e' s) c s₁ _ y₁).1 (pl (e' s)) p' p₀
      q.self_of_nhds.1 (q.mono fun z a => a.2)
    rw [← hModelTarget K _ c h _ y₁, ← (pl _).self_of_nhds, hIsoRight, ← hModelTarget K₀ s c₀ h₀ _ y₀, ← (hContDiffRep K₀ s c₀ s₀ _ y₀).2, ← w _ _ y₀,
      ← standardPencil_congr G w', ← (hContDiffRep K₀ _ c₀ s₀ _ y₀).2] at k
    have r := fun u => (((C.D2 n V G Z₀).1 (K₀.ι u) x).2 c₀ s₀ m₀).1
    refine (r _).trans ((congrArg _ ?_).trans (r _).symm)
    simpa only [FormFiberModel.rep, map_add, map_smul, map_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply] using k)
  refine ⟨-I • W, LinearMap.ext fun s => ?_⟩
  change e (K.P.L (e' s)) - K₀.P.L s = K₀.d (-I • W s) + -I • W (K₀.d s)
  rw [map_smul, ← smul_add, key, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]

end ProjectiveVarieties2.OperatorModel
