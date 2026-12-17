/- Reading edition
Develops closure rules for the approximate action relation under nearby families,
pullbacks, sums, scaling, inverses, smoothing, pushforwards and stacking, with the stacked
error combined in quadrature.
-/

module

public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.G.GradedFamilyActionAddition
public import P.Zeta.R.ReweightTransferAtZero
public import P.Zeta.S.SmoothingPreservesTransfer
public import P.Zeta.T.TransferPushAndShearLemmas
public import P.Zeta.S.StackedGradedFamilyActionBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}

namespace TransferCertificate

section Basic

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem Nondegenerate2.nondegenerate_fst_of_pair {A : SampleDomain → Γ} {X : SampleDomain → Δ} (h : Uniform2 fun o => (A o, X o)) : Uniform2 A :=
  Uniform2.comp h (fst_isBalanced (Γ := Γ) (Φ := Δ))

theorem Nondegenerate2.nondegenerate_snd_of_pair {A : SampleDomain → Γ} {X : SampleDomain → Δ} (h : Uniform2 fun o => (A o, X o)) : Uniform2 X :=
  Uniform2.comp h (snd_isBalanced (Φ := Γ) (Γ := Δ))

theorem Nondegenerate2.nondegenerate_pair_of_bijective_action3 {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d) {A : SampleDomain → Γ}
    {X : SampleDomain → Δ} (h : Uniform2 fun o => (A o, X o)) : Uniform2 fun o => (act (A o) (X o), X o) := by
  have hg : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, rfl⟩ := he
      simp only [Prod.mk.injEq, and_true]
      exact (hb d).1 h1
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hb d).2 c
      exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩
  exact Uniform2.comp h (uniform_fibers_equiv (Equiv.ofBijective _ hg))


theorem le_mono_error2 {act : Γ → Δ → Γ} {ξ : StructuralData w Γ} {y : StructuralData w Δ} {δ δ' : ℝ} (h : Le act ξ y δ) (hδ : δ ≤ δ') :
    Le act ξ y δ' := by
  exact ⟨h.1, fun A X hUniformPair => (h.2 A X hUniformPair).trans hδ⟩

theorem le_of_close_left {act : Γ → Δ → Γ} {ξ nearbyData : StructuralData w Γ} {y : StructuralData w Δ} {δ e : ℝ} (h : Le act ξ y δ)
    (hn : ControlledApprox ξ nearbyData e) : Le act nearbyData y (δ + 2 * e) := by
  refine ⟨h.1, fun A X hUniformPair => ?_⟩
  have hA := Nondegenerate2.nondegenerate_fst_of_pair hUniformPair
  have hA' := Nondegenerate2.nondegenerate_fst_of_pair (Nondegenerate2.nondegenerate_pair_of_bijective_action3 h.1 hUniformPair)
  have h1 := dist_box_eq_of_compatible (nearbyData.Y A) (y.Y X) (ξ.Y A) (y.Y X)
  have h2 := dist_box_eq_of_compatible (ξ.Y fun o => act (A o) (X o)) (y.Y X) (nearbyData.Y fun o => act (A o) (X o)) (y.Y X)
  have e1 := hn A hA
  have e2 := hn _ hA'
  rw [dist_self, add_zero] at h1 h2
  rw [dist_comm] at e1
  have h3 := h.2 A X hUniformPair
  calc _ ≤ dist (nearbyData.Y A ⊞₂ y.Y X) (ξ.Y A ⊞₂ y.Y X) +
        dist (ξ.Y A ⊞₂ y.Y X) (nearbyData.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) := dist_triangle _ _ _
    _ ≤ dist (nearbyData.Y A ⊞₂ y.Y X) (ξ.Y A ⊞₂ y.Y X) + (dist (ξ.Y A ⊞₂ y.Y X)
        (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) + dist (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X)
        (nearbyData.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X)) := by gcongr; exact dist_triangle _ _ _
    _ ≤ δ + 2 * e := by linarith

theorem le_of_close_right {act : Γ → Δ → Γ} {ξ : StructuralData w Γ} {y y' : StructuralData w Δ} {δ e : ℝ} (h : Le act ξ y δ)
    (hn : ControlledApprox y y' e) : Le act ξ y' (δ + 2 * e) := by
  refine ⟨h.1, fun A X hUniformPair => ?_⟩
  have hX := Nondegenerate2.nondegenerate_snd_of_pair hUniformPair
  have e1 := hn X hX
  have h1 := dist_box_eq_of_compatible (ξ.Y A) (y'.Y X) (ξ.Y A) (y.Y X)
  have h2 := dist_box_eq_of_compatible (ξ.Y fun o => act (A o) (X o)) (y.Y X) (ξ.Y fun o => act (A o) (X o)) (y'.Y X)
  rw [dist_self, zero_add] at h1 h2
  have h3 := h.2 A X hUniformPair
  rw [dist_comm (y'.Y X)] at h1
  calc _ ≤ dist (ξ.Y A ⊞₂ y'.Y X) (ξ.Y A ⊞₂ y.Y X) +
        dist (ξ.Y A ⊞₂ y.Y X) (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y'.Y X) := dist_triangle _ _ _
    _ ≤ dist (ξ.Y A ⊞₂ y'.Y X) (ξ.Y A ⊞₂ y.Y X) + (dist (ξ.Y A ⊞₂ y.Y X)
        (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) + dist (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X)
        (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y'.Y X)) := by gcongr; exact dist_triangle _ _ _
    _ ≤ δ + 2 * e := by linarith

theorem le_comap_right {Δ' : Type} [Fintype Δ'] {act : Γ → Δ → Γ} {ξ : StructuralData w Γ} {y : StructuralData w Δ} {δ : ℝ}
    (h : Le act ξ y δ) {f : Δ' → Δ} (hf : isBalancedMap f) : Le (fun a d => act a (f d)) ξ (comap2 f hf y) δ := by
  refine ⟨fun d => h.1 (f d), fun A X hUniformPair => ?_⟩
  obtain ⟨hA, hX, hi⟩ := nondegenerate_pair_iff.1 hUniformPair
  have hX' : Uniform2 fun o => f (X o) := Uniform2.comp hX hf
  have hi' : Indep A fun o => f (X o) := hi.mono (fun _ _ h => h) (fun _ _ h => by simp only [h])
  have hU : Uniform2 fun o => (A o, f (X o)) := nondegenerate_pair_iff.2 ⟨hA, hX', hi'⟩
  exact h.2 A (fun o => f (X o)) hU

theorem le_comap_equiv_left {Γ' : Type} [Fintype Γ'] {act : Γ → Δ → Γ} {ξ : StructuralData w Γ} {y : StructuralData w Δ} {δ : ℝ}
    (h : Le act ξ y δ) (e : Γ' ≃ Γ) :
    Le (fun a d => e.symm (act (e a) d)) (comap2 e (uniform_fibers_equiv e) ξ) y δ := by
  refine ⟨fun d => (e.symm.bijective.comp (h.1 d)).comp e.bijective, fun A X hUniformPair => ?_⟩
  have hU : Uniform2 fun o => (e (A o), X o) := by
    have hg : Function.Bijective fun p : Γ' × Δ => (e p.1, p.2) :=
      (Equiv.prodCongr e (Equiv.refl Δ)).bijective
    exact Uniform2.comp hUniformPair (uniform_fibers_equiv (Equiv.ofBijective _ hg))
  have h3 := h.2 (fun o => e (A o)) X hU
  show dist (ξ.Y (fun o => e (A o)) ⊞₂ y.Y X)
    (ξ.Y (fun o => e (e.symm (act (e (A o)) (X o)))) ⊞₂ y.Y X) ≤ δ
  simp only [Equiv.apply_symm_apply]
  exact h3

theorem add_le_two_pow {act : Γ → Δ → Γ} {ξ nearbyData : StructuralData w Γ} {y y' : StructuralData w Δ} {δ δ' : ℝ} (h : Le act ξ y δ)
    (h' : Le act nearbyData y' δ') : Le act (add ξ nearbyData) (add y y') (δ + δ') := by
  exact ActionBoundAddition.add_le_two_pow h h'

theorem le_add_right2 {act : Γ → Δ → Γ} {ξ : StructuralData w Γ} {y : StructuralData w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (p : StructuralData w Δ) : Le act ξ (add y p) δ := by
  exact ActionBoundAddition.le_add_right2 h p

theorem le_smul {act : Γ → Δ → Γ} {ξ : StructuralData w Γ} {y : StructuralData w Δ} {δ : ℝ} (h : Le act ξ y δ) (c : ℝ≥0) :
    Le act (ξ.smul c) (y.smul c) (c * δ) := by
  refine ⟨h.1, fun A X hUniformPair => ?_⟩
  show dist (c • ξ.Y A ⊞₂ c • y.Y X) (c • ξ.Y (fun o => act (A o) (X o)) ⊞₂ c • y.Y X) ≤ c * δ
  rw [← smul_box, ← smul_box, MetricCone.dist_smul_smul]
  exact mul_le_mul_of_nonneg_left (h.2 A X hUniformPair) c.2

theorem le_reweight_zero {Θ targetType : Type} [Fintype Θ] [Fintype targetType] {act : Γ → Δ → Γ}
    (hact : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Δ → targetType)
    (b : targetType → Θ → Θ) (hb : ∀ e, Function.Injective (b e)) (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) :
    Le act (reweight ρ φ (topPath : StructuralData w Γ)) (reweight ρ ψ (topPath : StructuralData w Δ)) 0 := by
  exact ReweightLemmas.le_reweight_zero hact ρ φ ψ b hb hφ

theorem le_comp {act act' : Γ → Δ → Γ} {ξ : StructuralData w Γ} {y : StructuralData w Δ} {δ δ' : ℝ} (h : Le act ξ y δ)
    (h' : Le act' ξ y δ') : Le (fun a d => act' (act a d) d) ξ y (δ + δ') := by
  refine ⟨fun d => ((h'.1 d).comp (h.1 d)), fun A X hUniformPair => ?_⟩
  have h1 := h.2 A X hUniformPair
  have h2 := h'.2 (fun o => act (A o) (X o)) X (Nondegenerate2.nondegenerate_pair_of_bijective_action3 h.1 hUniformPair)
  exact (dist_triangle _ _ _).trans (by linarith)

theorem le_inverse_action {act act' : Γ → Δ → Γ} {ξ : StructuralData w Γ} {y : StructuralData w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (h₁ : ∀ a d, act' (act a d) d = a) (h₂ : ∀ a d, act (act' a d) d = a) : Le act' ξ y δ := by
  have hb' : ∀ d, Function.Bijective fun a => act' a d := fun d =>
    ⟨fun a b hab => by
      have := congrArg (fun x => act x d) hab
      simpa only [h₂] using this,
     fun a => ⟨act a d, h₁ a d⟩⟩
  refine ⟨hb', fun A X hUniformPair => ?_⟩
  have h3 := h.2 (fun o => act' (A o) (X o)) X (Nondegenerate2.nondegenerate_pair_of_bijective_action3 hb' hUniformPair)
  have e : (fun o => act (act' (A o) (X o)) (X o)) = A := funext fun o => h₂ (A o) (X o)
  rw [e, dist_comm] at h3
  exact h3

theorem le_smoothing {act : Γ → Δ → Γ} {ξ : StructuralData w Γ} {y : StructuralData w Δ} {δ : ℝ} (h : Le act ξ y δ) (θ : ℝ≥0) :
    Le act (cutOutInWeight θ ξ) (cutOutInWeight θ y) δ := by
  exact SmoothingLemmas.le_smoothing h θ

theorem le_push_left {Φ : Type} [Fintype Φ] [Nonempty Φ] {act : Γ × Φ → Δ → Γ × Φ} {actPair : Γ → Δ → Γ}
    (h₀ : ∀ d, Function.Bijective fun a => actPair a d) (hfst : ∀ p d, (act p d).1 = actPair p.1 d)
    {ξ : StructuralData w (Γ × Φ)} {y : StructuralData w Δ} {δ : ℝ} (h : Le act ξ y δ) : Le actPair (push ξ) y δ := by
  exact PushLemmas2.le_push_left h₀ hfst h

theorem le_push_right {Φ : Type} [Fintype Φ] [Nonempty Φ] {act : Γ → Δ × Φ → Γ} {actPair : Γ → Δ → Γ}
    (hsnd : ∀ a p, act a p = actPair a p.1) {ξ : StructuralData w Γ} {y : StructuralData w (Δ × Φ)} {δ : ℝ} (h : Le act ξ y δ) :
    Le actPair ξ (push y) δ := by
  exact PushLemmas2.le_push_right hsnd h

theorem le_push_both {Φ Ψ : Type} [Fintype Φ] [Fintype Ψ] [Nonempty Φ] [Nonempty Ψ] {act : Γ × Φ → Δ × Ψ → Γ × Φ}
    {actPair : Γ → Δ → Γ} (h₀ : ∀ d, Function.Bijective fun a => actPair a d)
    (hfst : ∀ p r, (act p r).1 = actPair p.1 r.1) {ξ : StructuralData w (Γ × Φ)} {y : StructuralData w (Δ × Ψ)} {δ : ℝ}
    (h : Le act ξ y δ) : Le actPair (push ξ) (push y) δ := by
  exact PushLemmas2.le_push_both h₀ hfst h

end Basic

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
  [∀ α, Fintype (Δ α)]

theorem le_stack {act : ∀ α, Γ α → Δ α → Γ α} {F : ∀ α, StructuralData w (Γ α)} {G : ∀ α, StructuralData w (Δ α)} {δ : σ → ℝ}
    (h : ∀ α, Le (act α) (F α) (G α) (δ α)) :
    Le (fun a d α => act α (a α) (d α)) (StructuralData.stack F) (StructuralData.stack G) (Real.sqrt (∑ α, δ α ^ 2)) := by
  exact StackedActionBounds.le_stack h

end Pi

end TransferCertificate

end ZetaTheory
