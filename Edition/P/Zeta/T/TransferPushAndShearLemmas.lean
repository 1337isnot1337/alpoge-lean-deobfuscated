/- Reading edition
Shows nondegeneracy survives bijective relabeling, auxiliary uniform coordinates and
bijective shear actions, that stabilizer projection is action invariant, and that the Le
relation descends along pushforwards on either or both factors.
-/

module
public import P.Zeta.G.GradedFamilyChartAveraging

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.TransferCertificate.PushLemmas2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]


theorem nondegenerate_comp_bijective2 {Γ' Δ' : Type} [Fintype Γ'] [Fintype Δ'] {E : SampleDomain → Γ'} (h : Uniform2 E) {f : Γ' → Δ'}
    (hf : Function.Bijective f) : Uniform2 (f ∘ E) :=
  h.comp (AuxiliaryTheory.PrimeCoordinates.uniform_fibers_equiv (Equiv.ofBijective f hf))

theorem exists_aux_left_nondegenerate (Φ : Type) [Fintype Φ] [Nonempty Φ] {A : SampleDomain → Γ} {X : SampleDomain → Δ}
    (h : Uniform2 (pair2 A X)) : ∃ U : SampleDomain → Φ, Uniform2 (pair2 (pair2 A U) X) := by
  obtain ⟨U, hU, hi⟩ := exists_nondegenerate_indep Φ h.1
  have h3 : Uniform2 (pair2 U (pair2 A X)) := nondegenerate_pair_iff.2 ⟨hU, h, hi⟩
  exact ⟨U, nondegenerate_comp_bijective2 h3 (f := fun x => ((x.2.1, x.1), x.2.2))
    (Function.bijective_iff_has_inverse.2 ⟨fun x => (x.1.2, x.1.1, x.2), fun _ => rfl, fun _ => rfl⟩)⟩

theorem exists_aux_right_nondegenerate (Φ : Type) [Fintype Φ] [Nonempty Φ] {A : SampleDomain → Γ} {X : SampleDomain → Δ}
    (h : Uniform2 (pair2 A X)) : ∃ U : SampleDomain → Φ, Uniform2 (pair2 A (pair2 X U)) := by
  obtain ⟨U, hU, hi⟩ := exists_nondegenerate_indep Φ h.1
  have h3 : Uniform2 (pair2 U (pair2 A X)) := nondegenerate_pair_iff.2 ⟨hU, h, hi⟩
  exact ⟨U, nondegenerate_comp_bijective2 h3 (f := fun x => (x.2.1, x.2.2, x.1))
    (Function.bijective_iff_has_inverse.2 ⟨fun x => (x.2.2, x.1, x.2.1), fun _ => rfl, fun _ => rfl⟩)⟩

theorem nondegenerate_act_pair {Γ' : Type} [Fintype Γ'] {act : Γ' → Δ → Γ'}
    (hb : ∀ d, Function.Bijective fun a => act a d) {A : SampleDomain → Γ'} {X : SampleDomain → Δ} (h : Uniform2 (pair2 A X)) :
    Uniform2 (pair2 (fun o => act (A o) (X o)) X) := by
  refine nondegenerate_comp_bijective2 h (f := fun p : Γ' × Δ => (act p.1 p.2, p.2)) ⟨?_, ?_⟩
  · rintro ⟨a, d⟩ ⟨a', d'⟩ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, rfl⟩ := he
    rw [(hb d).1 h1]
  · rintro ⟨c, d⟩
    obtain ⟨a, ha⟩ := (hb d).2 c
    exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩

omit [Fintype Γ] [Fintype Δ] in
theorem dist_stabilizer_proj_le {Γ' : Type} (Z : SampleDomain → Γ') (u u' : w.A.M.F) : dist (stabilizerProj Z u) (stabilizerProj Z u') ≤ dist u u' := by
  simpa [stabilizerProj] using (CompleteCATZeroSpace.lipschitz_proj ((stabilizer_fixed_closed_subcone Z).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone Z).2)).dist_le_mul u u'

omit [Fintype Γ] [Fintype Δ] in
theorem stabilizerProj_act_eq {actPair : Γ → Δ → Γ} (h₀ : ∀ d, Function.Bijective fun a => actPair a d)
    (A : SampleDomain → Γ) (X : SampleDomain → Δ) (u : w.A.M.F) :
    stabilizerProj (pair2 X fun o => actPair (A o) (X o)) u = stabilizerProj (pair2 X A) u := by
  refine stabilizer_proj_eq_of_mutual_dep (fun o o' e => ?_) (fun o o' e => ?_) u
  · simp only [Prod.mk.injEq] at e ⊢
    exact ⟨e.1, by rw [e.1, e.2]⟩
  · simp only [Prod.mk.injEq] at e ⊢
    refine ⟨e.1, (h₀ (X o)).1 ?_⟩
    simp only
    rw [e.2, e.1]

theorem le_push_left {Φ : Type} [Fintype Φ] [Nonempty Φ] {act : Γ × Φ → Δ → Γ × Φ} {actPair : Γ → Δ → Γ}
    (h₀ : ∀ d, Function.Bijective fun a => actPair a d) (hfst : ∀ p d, (act p d).1 = actPair p.1 d)
    {ξ : StructuralData w (Γ × Φ)} {y : StructuralData w Δ} {δ : ℝ} (h : Le act ξ y δ) : Le actPair (push ξ) y δ := by
  refine ⟨h₀, fun A X hAIdentity => ?_⟩
  obtain ⟨U, hU⟩ := exists_aux_left_nondegenerate Φ hAIdentity
  obtain ⟨hAU, hX, hi⟩ := nondegenerate_pair_iff.1 hU
  have hActPairEq : (fun o => act (pair2 A U o) (X o)) =
      pair2 (fun o => actPair (A o) (X o)) (fun o => (act (A o, U o) (X o)).2) :=
    funext fun o => Prod.ext (hfst _ _) rfl
  have hU' := nondegenerate_act_pair h.1 hU
  rw [hActPairEq] at hU'
  obtain ⟨hLeftNondeg, -, hi'⟩ := nondegenerate_pair_iff.1 hU'
  have hd := h.2 (pair2 A U) X hU
  rw [hActPairEq] at hd
  have hYCondition : InFixedPolar (y.Y X) := polar_of_mean_zero_of_dimensionProduct w.A.prod (y.mean X hX)
  have p1 := pair_proj_box_of_indep hi.symm (fun _ _ e => congrArg Prod.fst e) hYCondition (y.fix X hX) (ξ.fix _ hAU)
  have p2 := pair_proj_box_of_indep hi'.symm (fun _ _ e => congrArg Prod.fst e) hYCondition (y.fix X hX) (ξ.fix _ hLeftNondeg)
  rw [stabilizerProj_act_eq h₀] at p2
  rw [push_apply_of_nondegenerate_pair ξ A U hAU, push_apply_of_nondegenerate_pair ξ _ _ hLeftNondeg, box_comm _ (y.Y X), box_comm _ (y.Y X), ← p1, ← p2]
  refine (dist_stabilizer_proj_le _ _ _).trans ?_
  rw [box_comm (y.Y X), box_comm (y.Y X)]
  exact hd

theorem le_push_right {Φ : Type} [Fintype Φ] [Nonempty Φ] {act : Γ → Δ × Φ → Γ} {actPair : Γ → Δ → Γ}
    (hsnd : ∀ a p, act a p = actPair a p.1) {ξ : StructuralData w Γ} {y : StructuralData w (Δ × Φ)} {δ : ℝ} (h : Le act ξ y δ) :
    Le actPair ξ (push y) δ := by
  have h₀ : ∀ d, Function.Bijective fun a => actPair a d := fun d => by
    obtain ⟨φ⟩ := ‹Nonempty Φ›
    simpa only [hsnd] using h.1 (d, φ)
  refine ⟨h₀, fun A X hAIdentity => ?_⟩
  obtain ⟨U, hU⟩ := exists_aux_right_nondegenerate Φ hAIdentity
  obtain ⟨hA, hUNondegenerate, hi⟩ := nondegenerate_pair_iff.1 hU
  have hact : (fun o => act (A o) (pair2 X U o)) = fun o => actPair (A o) (X o) :=
    funext fun o => hsnd _ _
  have hU' := nondegenerate_act_pair h.1 hU
  rw [hact] at hU'
  obtain ⟨hA', -, hi'⟩ := nondegenerate_pair_iff.1 hU'
  have hd := h.2 A (pair2 X U) hU
  rw [hact] at hd
  have p1 := pair_proj_box_of_indep hi (fun _ _ e => congrArg Prod.fst e) (polar_of_mean_zero_of_dimensionProduct w.A.prod (ξ.mean A hA)) (ξ.fix A hA)
    (y.fix _ hUNondegenerate)
  have p2 := pair_proj_box_of_indep hi' (fun _ _ e => congrArg Prod.fst e) (polar_of_mean_zero_of_dimensionProduct w.A.prod (ξ.mean _ hA'))
    (ξ.fix _ hA') (y.fix _ hUNondegenerate)
  have e : ∀ u : w.A.M.F, stabilizerProj (pair2 (fun o => actPair (A o) (X o)) X) u = stabilizerProj (pair2 A X) u := by
    intro u
    rw [stabilizer_proj_eq_of_mutual_dep (Z' := pair2 X fun o => actPair (A o) (X o)) (fun _ _ e => by
        simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.2, e.1⟩) (fun _ _ e => by
        simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.2, e.1⟩), stabilizerProj_act_eq h₀,
      stabilizer_proj_eq_of_mutual_dep (Z := pair2 X A) (Z' := pair2 A X) (fun _ _ e => by
        simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.2, e.1⟩) (fun _ _ e => by
        simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.2, e.1⟩)]
  rw [e] at p2
  rw [push_apply_of_nondegenerate_pair y X U hUNondegenerate, ← p1, ← p2]
  exact (dist_stabilizer_proj_le _ _ _).trans hd

theorem le_push_both {Φ Ψ : Type} [Fintype Φ] [Fintype Ψ] [Nonempty Φ] [Nonempty Ψ] {act : Γ × Φ → Δ × Ψ → Γ × Φ}
    {actPair : Γ → Δ → Γ} (h₀ : ∀ d, Function.Bijective fun a => actPair a d)
    (hfst : ∀ p r, (act p r).1 = actPair p.1 r.1) {ξ : StructuralData w (Γ × Φ)} {y : StructuralData w (Δ × Ψ)} {δ : ℝ}
    (h : Le act ξ y δ) : Le actPair (push ξ) (push y) δ :=
  le_push_right (act := fun a r => actPair a r.1) (fun _ _ => rfl)
    (le_push_left (actPair := fun a r => actPair a r.1) (fun r => h₀ r.1) hfst h)

end ZetaTheory.TransferCertificate.PushLemmas2
