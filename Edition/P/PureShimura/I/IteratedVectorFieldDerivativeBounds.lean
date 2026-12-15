/- Reading edition
Defines iterated derivatives along analytic vector fields and an inductive family of
expressions with size and degree tags, proving analyticity, ring membership, norm bounds
and closure under differentiation.
-/

import P.PureShimura.V.VectorFieldJetsAndConjugationAxioms

set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.LocalLiftData
open Filter Topology
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {V : ι → E → E} {p : E} {F G : E → ℂ} {x : ι} {σ : ℂ ≃+* ℂ}

theorem iterDeriv_append (u w : List ι) : aevalTower_aeval_scaled V (u ++ w) F = aevalTower_aeval_scaled V u (aevalTower_aeval_scaled V w F) := List.foldr_append
theorem coordWeight_congr (h : F =ᶠ[𝓝 p] G) : coordWeight V x F =ᶠ[𝓝 p] coordWeight V x G := (h.fderiv (𝕜 := ℂ)).mono fun q e => by rw [coordWeight, coordWeight, e]
theorem iterated_congr (h : F =ᶠ[𝓝 p] G) (w : List ι) : aevalTower_aeval_scaled V w F =ᶠ[𝓝 p] aevalTower_aeval_scaled V w G := by
  induction w with
  | nil => exact h
  | cons _ _ ih => exact coordWeight_congr ih
theorem coordWeight_const (a : ℂ) : coordWeight V x (fun _ => a) = 0 := funext fun q => by simp [coordWeight]
theorem coordWeight_add (a : AnalyticAt ℂ F p) (b : AnalyticAt ℂ G p) : coordWeight V x (F + G) =ᶠ[𝓝 p] coordWeight V x F + coordWeight V x G :=
  (a.eventually_analyticAt.and b.eventually_analyticAt).mono fun q h => by
    rw [coordWeight, fderiv_add h.1.differentiableAt h.2.differentiableAt]; rfl
theorem coordWeight_mul2 (a : AnalyticAt ℂ F p) (b : AnalyticAt ℂ G p) : coordWeight V x (F * G) =ᶠ[𝓝 p] F * coordWeight V x G + G * coordWeight V x F :=
  (a.eventually_analyticAt.and b.eventually_analyticAt).mono fun q h => by
    rw [coordWeight, fderiv_mul h.1.differentiableAt h.2.differentiableAt]; rfl
theorem analyticAt_coordWeight (v : AnalyticAt ℂ (V x) p) (a : AnalyticAt ℂ F p) : AnalyticAt ℂ (coordWeight V x F) p :=
  ((ContinuousLinearMap.id ℂ (E →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂ a.fderiv v
theorem analyticAt_iteratedDeriv2 (v : ∀ x, AnalyticAt ℂ (V x) p) (a : AnalyticAt ℂ F p) (w : List ι) : AnalyticAt ℂ (aevalTower_aeval_scaled V w F) p := by
  induction w with
  | nil => exact a
  | cons _ _ ih => exact analyticAt_coordWeight (v _) ih

inductive SubFamily (Γ : Set (E → ℂ)) (p : E) : ℕ → ℕ → (E → ℂ) → Prop
  | gen {g} : g ∈ Γ → SubFamily Γ p 1 1 g
  | zero : SubFamily Γ p 0 0 0
  | add {N N' d F G} : SubFamily Γ p N d F → SubFamily Γ p N' d G → SubFamily Γ p (N + N') d (F + G)
  | mul {N N' d d' F G} : SubFamily Γ p N d F → SubFamily Γ p N' d' G → SubFamily Γ p (N * N') (d + d') (F * G)
  | mono {N N' d d' F G} : SubFamily Γ p N d F → N ≤ N' → d ≤ d' → F =ᶠ[𝓝 p] G → SubFamily Γ p N' d' G
variable {Γ : Set (E → ℂ)} {N d M : ℕ}
theorem SubFamily.hAnalytic2 (a : ∀ g ∈ Γ, AnalyticAt ℂ g p) (h : SubFamily Γ p N d F) : AnalyticAt ℂ F p := by
  induction h with
  | gen m => exact a _ m
  | zero => exact analyticAt_const
  | add _ _ u v => exact u.add v
  | mul _ _ u v => exact u.mul v
  | mono _ _ _ e u => exact u.congr e
theorem SubFamily.mem_subring2 {S : Subring ℂ} (a : ∀ g ∈ Γ, g p ∈ S) (h : SubFamily Γ p N d F) : F p ∈ S := by
  induction h with
  | gen m => exact a _ m
  | zero => exact zero_mem S
  | add _ _ u v => exact add_mem u v
  | mul _ _ u v => exact mul_mem u v
  | mono _ _ _ e u => exact e.eq_of_nhds ▸ u
theorem SubFamily.le {R : ℝ} (r : 1 ≤ R) (a : ∀ g ∈ Γ, ‖σ (g p)‖ ≤ R) (h : SubFamily Γ p N d F) : ‖σ (F p)‖ ≤ N * R ^ d := by
  induction h with
  | gen m => simpa using a _ m
  | zero => simp
  | add _ _ u v => rw [Pi.add_apply, map_add, Nat.cast_add, add_mul]; exact norm_add_le_of_le u v
  | mul _ _ u v =>
    rw [Pi.mul_apply, map_mul, Nat.cast_mul, pow_add, mul_mul_mul_comm]; exact norm_mul_le_of_le u v
  | mono _ i j e u => exact e.eq_of_nhds ▸ u.trans (by gcongr)
theorem SubFamily.coordWeight (a : ∀ g ∈ Γ, AnalyticAt ℂ g p) (b : ∀ g ∈ Γ, SubFamily Γ p M M (coordWeight V x g)) (h : SubFamily Γ p N d F) :
    SubFamily Γ p (N * d * M) (d + M) (coordWeight V x F) := by
  induction h with
  | gen m => exact (b _ m).mono (by omega) (by omega) .rfl
  | zero => exact SubFamily.zero.mono zero_le zero_le (coordWeight_const 0).symm.eventuallyEq
  | add s t u v => exact (u.add v).mono (le_of_eq (by ring)) le_rfl (coordWeight_add (s.hAnalytic2 a) (t.hAnalytic2 a)).symm
  | mul s t u v =>
    exact ((s.mul v).add ((t.mul u).mono le_rfl (by omega) .rfl)).mono (le_of_eq (by ring)) (by omega)
      (coordWeight_mul2 (s.hAnalytic2 a) (t.hAnalytic2 a)).symm
  | mono _ i j e u => exact u.mono (by gcongr) (by omega) (coordWeight_congr e)

theorem twistedKillingForm : AlgebraicDerivativeBounds := by
  rintro E ι _ _ _ V v p F ⟨m, u, i₀, e, h⟩ s
  choose P hP using fun i => (h i).2
  let Γ := fun b : Finset ℂ => Set.range (fun i q => u q i) ∪ Function.const E '' b
  have k : ∀ Q : MvPolynomial (Fin m) ℂ, ∀ᶠ b in atTop, ∀ᶠ N in atTop, SubFamily (Γ b) p N N fun q => MvPolynomial.eval (u q) Q := by
    have l : ∀ {b N d F G}, SubFamily (Γ b) p N d F → F = G → ∀ᶠ N in atTop, SubFamily (Γ b) p N N G := fun h e =>
      ((eventually_ge_atTop _).and (eventually_ge_atTop _)).mono fun _ c => h.mono c.1 c.2 e.eventuallyEq
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => exact (eventually_ge_atTop {a}).mono fun b c => l (.gen (.inr ⟨a, c (Finset.mem_singleton_self a), rfl⟩))
              (funext fun q => (MvPolynomial.eval_C a).symm)
    | add _ _ i j => exact (i.and j).mono fun b c => (c.1.and c.2).exists.elim fun _ c => l (c.1.add c.2)
                      (funext fun q => (map_add _ _ _).symm)
    | mul_X _ n i => exact i.mono fun b c => c.exists.elim fun _ c => l (c.mul (.gen (.inl ⟨n, rfl⟩)))
                      (funext fun q => by simp)
  obtain ⟨b, hEventuallyAll, hSecondEventual⟩ := ((eventually_all.2 fun i => (eventually_all_finset s).2 fun x _ => k (P i x)).and
    (eventually_all.2 fun i => eventually_ge_atTop {u p i})).exists
  obtain ⟨M, hM⟩ := (eventually_all.2 fun i => (eventually_all_finset s).2 (hEventuallyAll i)).exists
  have g : ∀ g ∈ Γ b, AnalyticAt ℂ g p ∧ g p ∈ b ∧ ∀ x ∈ s, SubFamily (Γ b) p M M (coordWeight V x g) := by
    rintro _ (⟨i, rfl⟩ | ⟨a, m, rfl⟩)
    · exact ⟨(h i).1, hSecondEventual i (Finset.mem_singleton_self _), fun x c => (hM i x c).mono le_rfl le_rfl (hP i x).symm⟩
    · exact ⟨analyticAt_const, m, fun x _ => SubFamily.zero.mono zero_le zero_le (coordWeight_const a).symm.eventuallyEq⟩
  have j : ∀ w : List ι, (∀ x ∈ w, x ∈ s) → SubFamily (Γ b) p (((M + 1) ^ 2) ^ (w.length + 1) * w.length.factorial)
      ((M + 1) * (w.length + 1)) (aevalTower_aeval_scaled V w F) := fun w c => by
    induction w with
    | nil => exact (SubFamily.gen (.inl ⟨i₀, rfl⟩)).mono (Nat.succ_le_of_lt (by positivity)) (by simp) e.symm
    | cons x w ih =>
      refine ((ih fun y m => c y (.tail _ m)).coordWeight (fun a m => (g a m).1) fun a m => (g a m).2.2 x (c x (.head _))).mono
        ((Nat.mul_le_mul_left _ M.le_succ).trans_eq ?_) ?_ .rfl
      · rw [List.length_cons, Nat.factorial_succ, Nat.succ_eq_add_one]; ring
      · rw [List.length_cons, mul_add_one _ (w.length + 1)]; omega
  refine ⟨b, fun w c => (j w c).mem_subring2 fun a m => Subring.subset_closure (g a m).2.1, fun R =>
    ⟨(M + 1) ^ 2 * max R 1 ^ (M + 1), fun σ r w c => ((j w c).le (le_max_right R 1) fun a m =>
      (r _ (g a m).2.1).trans (le_max_left _ _)).trans_eq ?_⟩⟩
  rw [mul_pow, pow_mul]; push_cast; ring

end PureShimura2.scaleFactor5.LocalLiftData
