/- Reading edition
Changes coordinates to apply a Weierstrass division step repeatedly, showing analytic
germs are finitely generated modulo a triangular system, and deduces each germ satisfies a
monic equation using characteristic polynomials.
-/

import P.AdditionalResults.T.TowerArgumentStatementInterfaces

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.F.WeierstrassIntegrality

noncomputable section

open Filter Topology

abbrev CoordSpace2 (r p N : ℕ) : Type := (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)

lemma analyticAt_linearMap {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E →ₗ[ℂ] F) (x : E) :
    AnalyticAt ℂ f x := by
  have := (LinearMap.toContinuousLinearMap f).analyticAt x
  simpa using this

lemma analyticAt_linearEquiv {N : ℕ} (B : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (x : Fin N → ℂ) :
    AnalyticAt ℂ (fun t => B t) x := by
  simpa using analyticAt_linearMap B.toLinearMap x

lemma analyticAt_eval_coord {ι : Type} [Fintype ι] (o : ι) (x : ι → ℂ) :
    AnalyticAt ℂ (fun v : ι → ℂ => v o) x :=
  (analyticAt_pi_iff (f := fun (i : ι) (v : ι → ℂ) => v i) (e := x)).mp analyticAt_id o

lemma analyticAt_equiv_coord {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (i : Fin N) (x : CoordSpace2 r p N) :
    AnalyticAt ℂ (fun w : CoordSpace2 r p N => A w.2.2 i) x := by
  have h1 : AnalyticAt ℂ (fun w : CoordSpace2 r p N => w.2.2) x := analyticAt_snd.comp analyticAt_snd
  exact (analyticAt_eval_coord i _).comp ((analyticAt_linearEquiv A _).comp h1)

lemma truncate_zero {N : ℕ} (t : Fin N → ℂ) : bounded_specialization_none 0 t = t := by
  funext i
  simp [bounded_specialization_none]

abbrev RemainingCoordIndex (r p N k : ℕ) : Type := Fin r ⊕ Fin p ⊕ {i : Fin N // k < (i : ℕ)}

def toWeierstrassCoords {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N) (w : CoordSpace2 r p N) :
    Option (RemainingCoordIndex r p N k) → ℂ :=
  fun o => o.elim (A w.2.2 ⟨k, hk⟩) (Sum.elim w.1 (Sum.elim w.2.1 (fun i => A w.2.2 i.1)))

def fromWeierstrassCoords {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (v : Option (RemainingCoordIndex r p N k) → ℂ) :
    CoordSpace2 r p N :=
  (fun a => v (some (Sum.inl a)), fun b => v (some (Sum.inr (Sum.inl b))),
    A.symm (fun i => if (i : ℕ) = k then v none else
      if h : k < (i : ℕ) then v (some (Sum.inr (Sum.inr ⟨i, h⟩))) else 0))

lemma toWeierstrassCoords_none {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N)
    (w : CoordSpace2 r p N) : toWeierstrassCoords A k hk w none = A w.2.2 ⟨k, hk⟩ := rfl

lemma from_to_weierstrassCoords {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N)
    (w : CoordSpace2 r p N) : fromWeierstrassCoords A k (toWeierstrassCoords A k hk w) = (w.1, w.2.1, A.symm (bounded_specialization_none k (A w.2.2))) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show A.symm _ = A.symm _
  congr 1
  funext i
  simp only [toWeierstrassCoords, bounded_specialization_none, Option.elim]
  by_cases h1 : (i : ℕ) = k
  · have hi : i = ⟨k, hk⟩ := Fin.ext h1
    subst hi
    simp
  · by_cases h3 : k < (i : ℕ)
    · simp [h1, h3, show ¬ (i : ℕ) < k by omega]
    · simp [h1, h3, show (i : ℕ) < k by omega]

lemma fromWeierstrassCoords_axis {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (u : ℂ) :
    fromWeierstrassCoords (r := r) (p := p) A k (fun o => o.elim u fun _ => 0) =
      ((0 : Fin r → ℂ), (0 : Fin p → ℂ), u • A.symm (basisVec2 N k)) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show A.symm _ = u • A.symm (basisVec2 N k)
  rw [← map_smul]
  congr 1
  funext i
  by_cases h1 : (i : ℕ) = k
  · simp [h1, basisVec2]
  · by_cases h3 : k < (i : ℕ) <;> simp [h1, h3, basisVec2]

lemma toWeierstrassCoords_zero {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N) :
    toWeierstrassCoords A k hk (0 : CoordSpace2 r p N) = 0 := by
  funext o
  rcases o with _ | (a | b | i) <;> simp [toWeierstrassCoords]

lemma fromWeierstrassCoords_zero {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) :
    fromWeierstrassCoords (r := r) (p := p) A k 0 = 0 := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show A.symm _ = 0
  convert map_zero A.symm using 2
  funext i
  simp

lemma analyticAt_toWeierstrassCoords {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N)
    (x : CoordSpace2 r p N) : AnalyticAt ℂ (toWeierstrassCoords A k hk) x := by
  show AnalyticAt ℂ (fun w => fun o => toWeierstrassCoords A k hk w o) x
  refine AnalyticAt.pi (f := fun o w => toWeierstrassCoords A k hk w o) fun o => ?_
  rcases o with _ | (a | b | i)
  · show AnalyticAt ℂ (fun w : CoordSpace2 r p N => A w.2.2 ⟨k, hk⟩) x
    exact analyticAt_equiv_coord A _ x
  · show AnalyticAt ℂ (fun w : CoordSpace2 r p N => w.1 a) x
    exact (analyticAt_eval_coord a _).comp analyticAt_fst
  · show AnalyticAt ℂ (fun w : CoordSpace2 r p N => w.2.1 b) x
    exact (analyticAt_eval_coord b _).comp (analyticAt_fst.comp analyticAt_snd)
  · show AnalyticAt ℂ (fun w : CoordSpace2 r p N => A w.2.2 i.1) x
    exact analyticAt_equiv_coord A _ x

lemma analyticAt_fromWeierstrassCoords {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ)
    (v0 : Option (RemainingCoordIndex r p N k) → ℂ) :
    AnalyticAt ℂ (fun v => fromWeierstrassCoords (r := r) (p := p) A k v) v0 := by
  simp only [fromWeierstrassCoords]
  refine AnalyticAt.prod ?_ (AnalyticAt.prod ?_ ?_)
  · exact AnalyticAt.pi fun a => analyticAt_eval_coord _ _
  · exact AnalyticAt.pi fun b => analyticAt_eval_coord _ _
  · refine (analyticAt_linearEquiv A.symm _).comp (AnalyticAt.pi fun i => ?_)
    by_cases h1 : (i : ℕ) = k
    · simp only [if_pos h1]
      exact analyticAt_eval_coord _ _
    · simp only [if_neg h1]
      by_cases h3 : k < (i : ℕ)
      · simp only [dif_pos h3]
        exact analyticAt_eval_coord _ _
      · simp only [dif_neg h3]
        exact analyticAt_const

lemma weierstrass_division_step (hW : weierstrassDivisionStmt) {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N)
    (P : CoordSpace2 r p N → ℂ) (hP : AnalyticAt ℂ P 0) (hPEventually : CoordinateConstraint A k P)
    (hNotZero2 : ¬ ((fun u : ℂ => P (0, 0, u • A.symm (basisVec2 N k))) =ᶠ[𝓝 0] fun _ => 0)) :
    ∃ μ : ℕ, ∀ g : CoordSpace2 r p N → ℂ, AnalyticAt ℂ g 0 → CoordinateConstraint A k g →
      ∃ (h : CoordSpace2 r p N → ℂ) (R : Fin μ → CoordSpace2 r p N → ℂ), AnalyticAt ℂ h 0 ∧
        (∀ i, AnalyticAt ℂ (R i) 0 ∧ CoordinateConstraint A (k + 1) (R i)) ∧
        g =ᶠ[𝓝 0] fun w => h w * P w + ∑ i, R i w * (A w.2.2 ⟨k, hk⟩) ^ (i : ℕ) := by
  have hOrderNeTop : analyticOrderAt
      (fun u : ℂ => (P ∘ fromWeierstrassCoords A k) (fun o : Option (RemainingCoordIndex r p N k) => o.elim u fun _ => 0)) 0 ≠ ⊤ := by
    rw [Ne, analyticOrderAt_eq_top]
    intro h
    apply hNotZero2
    filter_upwards [h] with u hu
    simpa [fromWeierstrassCoords_axis] using hu
  obtain ⟨μ, hμ⟩ := ENat.ne_top_iff_exists.mp hOrderNeTop
  refine ⟨μ, fun g hg hgd => ?_⟩
  have hPCompAnalytic : AnalyticAt ℂ (P ∘ fromWeierstrassCoords A k) 0 := hP.comp_of_eq (analyticAt_fromWeierstrassCoords A k 0) (fromWeierstrassCoords_zero A k)
  have hGCompAnalytic : AnalyticAt ℂ (g ∘ fromWeierstrassCoords A k) 0 := hg.comp_of_eq (analyticAt_fromWeierstrassCoords A k 0) (fromWeierstrassCoords_zero A k)
  obtain ⟨h, R, hh, hR, heq⟩ := hW (RemainingCoordIndex r p N k) (P ∘ fromWeierstrassCoords A k) μ hPCompAnalytic hμ.symm (g ∘ fromWeierstrassCoords A k) hGCompAnalytic
  have hTendstoZero : Tendsto (toWeierstrassCoords A k hk) (𝓝 (0 : CoordSpace2 r p N)) (𝓝 0) := by
    have := (analyticAt_toWeierstrassCoords A k hk (0 : CoordSpace2 r p N)).continuousAt.tendsto
    rwa [toWeierstrassCoords_zero] at this
  have heq1 := heq.comp_tendsto hTendstoZero
  have hs : AnalyticAt ℂ (fun w : CoordSpace2 r p N => fun y => toWeierstrassCoords A k hk w (some y)) 0 :=
    AnalyticAt.pi fun y => (analyticAt_eval_coord (some y) _).comp (analyticAt_toWeierstrassCoords A k hk 0)
  refine ⟨h ∘ toWeierstrassCoords A k hk, fun i w => R i (fun y => toWeierstrassCoords A k hk w (some y)),
    hh.comp_of_eq (analyticAt_toWeierstrassCoords A k hk 0) (toWeierstrassCoords_zero A k hk), fun i => ⟨?_, ?_⟩, ?_⟩
  · exact (hR i).comp_of_eq hs (by funext y; simp [toWeierstrassCoords_zero])
  · refine Filter.Eventually.of_forall fun w => ?_
    show R i (fun y => toWeierstrassCoords A k hk w (some y)) =
      R i (fun y => toWeierstrassCoords A k hk (w.1, w.2.1, A.symm (bounded_specialization_none (k + 1) (A w.2.2))) (some y))
    congr 1
    funext y
    rcases y with a | b | ⟨j, hj⟩
    · rfl
    · rfl
    · show A w.2.2 j = A (A.symm (bounded_specialization_none (k + 1) (A w.2.2))) j
      rw [LinearEquiv.apply_symm_apply]
      simp only [bounded_specialization_none]
      rw [if_neg (by omega)]
  · filter_upwards [heq1, hgd, hPEventually] with w h1 h2 h3
    simp only [Function.comp_apply, from_to_weierstrassCoords, toWeierstrassCoords_none] at h1
    rw [h2, h1, ← h3]
    rfl

def InLocalIdeal {r p N s : ℕ} (P : Fin s → CoordSpace2 r p N → ℂ) (g : CoordSpace2 r p N → ℂ) : Prop :=
  ∃ H : Fin s → CoordSpace2 r p N → ℂ, (∀ j, AnalyticAt ℂ (H j) 0) ∧
    g =ᶠ[𝓝 0] fun w => ∑ j, H j w * P j w

lemma InLocalIdeal.congr {r p N s : ℕ} {P : Fin s → CoordSpace2 r p N → ℂ} {g g' : CoordSpace2 r p N → ℂ}
    (h : InLocalIdeal P g) (e : g =ᶠ[𝓝 0] g') : InLocalIdeal P g' := by
  obtain ⟨H, hH, hg⟩ := h
  exact ⟨H, hH, e.symm.trans hg⟩

lemma InLocalIdeal.zero_mem2 {r p N s : ℕ} {P : Fin s → CoordSpace2 r p N → ℂ} : InLocalIdeal P (fun _ => 0) :=
  ⟨fun _ _ => 0, fun _ => analyticAt_const, Filter.Eventually.of_forall fun w => by simp⟩

lemma InLocalIdeal.add {r p N s : ℕ} {P : Fin s → CoordSpace2 r p N → ℂ} {g1 g2 : CoordSpace2 r p N → ℂ}
    (h1 : InLocalIdeal P g1) (h2 : InLocalIdeal P g2) : InLocalIdeal P (fun w => g1 w + g2 w) := by
  obtain ⟨H1, hH1Spec, e1⟩ := h1
  obtain ⟨H2, hH2Spec, e2⟩ := h2
  refine ⟨fun j w => H1 j w + H2 j w, fun j => (hH1Spec j).fun_add (hH2Spec j), ?_⟩
  filter_upwards [e1, e2] with w a b
  rw [a, b, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma InLocalIdeal.mul_left_mem {r p N s : ℕ} {P : Fin s → CoordSpace2 r p N → ℂ} {a g : CoordSpace2 r p N → ℂ}
    (ha : AnalyticAt ℂ a 0) (h : InLocalIdeal P g) : InLocalIdeal P (fun w => a w * g w) := by
  obtain ⟨H, hH, e⟩ := h
  refine ⟨fun j w => a w * H j w, fun j => ha.fun_mul (hH j), ?_⟩
  filter_upwards [e] with w hw
  rw [hw, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma InLocalIdeal.gen {r p N s : ℕ} (P : Fin s → CoordSpace2 r p N → ℂ) (genIdx2 : Fin s) : InLocalIdeal P (P genIdx2) :=
  ⟨fun j _ => if j = genIdx2 then 1 else 0, fun _ => analyticAt_const,
    Filter.Eventually.of_forall fun w => by simp⟩

lemma InLocalIdeal.sum2 {r p N s : ℕ} {P : Fin s → CoordSpace2 r p N → ℂ} {ι : Type} [Fintype ι]
    (g : ι → CoordSpace2 r p N → ℂ) (h : ∀ i, InLocalIdeal P (g i)) : InLocalIdeal P (fun w => ∑ i, g i w) := by
  classical
  have key : ∀ t : Finset ι, InLocalIdeal P (fun w => ∑ i ∈ t, g i w) := by
    intro t
    refine Finset.induction_on t ?_ ?_
    · simpa using (InLocalIdeal.zero_mem2 : InLocalIdeal P (fun _ => 0))
    · intro a t ha ih
      simpa [Finset.sum_insert ha] using (h a).add ih
  exact key Finset.univ

lemma exists_finite_remainder_basis (hW : weierstrassDivisionStmt) {r p N s : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → CoordSpace2 r p N → ℂ) (hT : isTriangularSystem A P) :
    ∀ k, k ≤ s → ∃ (ι : Type) (_ : Fintype ι) (M : ι → CoordSpace2 r p N → ℂ),
      (∀ γ, AnalyticAt ℂ (M γ) 0) ∧
      ∀ Φ : CoordSpace2 r p N → ℂ, AnalyticAt ℂ Φ 0 → ∃ φ : ι → CoordSpace2 r p N → ℂ,
        (∀ γ, AnalyticAt ℂ (φ γ) 0 ∧ CoordinateConstraint A k (φ γ)) ∧
        InLocalIdeal P (fun w => Φ w - ∑ γ, φ γ w * M γ w) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Unit, inferInstance, fun _ _ => 1, fun _ => analyticAt_const,
      fun Φ hΦ => ⟨fun _ => Φ, fun _ => ⟨hΦ, ?_⟩, ?_⟩⟩
    · exact Filter.Eventually.of_forall fun w => by simp [truncate_zero]
    · exact InLocalIdeal.zero_mem2.congr (Filter.Eventually.of_forall fun w => by simp)
  | succ k ih =>
    intro hkCond
    have hKLtS : k < s := by omega
    have hKLtN : k < N := by have := hT.1; omega
    obtain ⟨ι, hι, M, hM, hDecomp34⟩ := ih (by omega)
    obtain ⟨μ, hμ⟩ := weierstrass_division_step hW A k hKLtN (P ⟨k, hKLtS⟩) (hT.2 ⟨k, hKLtS⟩).1
      (hT.2 ⟨k, hKLtS⟩).2.1 (hT.2 ⟨k, hKLtS⟩).2.2
    refine ⟨ι × Fin μ, inferInstance, fun q w => M q.1 w * (A w.2.2 ⟨k, hKLtN⟩) ^ (q.2 : ℕ),
      fun q => (hM q.1).fun_mul ((analyticAt_equiv_coord A _ 0).fun_pow _), fun Φ hΦ => ?_⟩
    obtain ⟨φ, hφ, hI⟩ := hDecomp34 Φ hΦ
    choose hq R hActMem2 hR heq using fun γ => hμ (φ γ) (hφ γ).1 (hφ γ).2
    refine ⟨fun q => R q.1 q.2, fun q => hR q.1 q.2, ?_⟩
    have hI2 : InLocalIdeal P (fun w => ∑ γ, M γ w *
        (φ γ w - ∑ i, R γ i w * (A w.2.2 ⟨k, hKLtN⟩) ^ (i : ℕ))) := by
      refine InLocalIdeal.sum2 _ fun γ => InLocalIdeal.mul_left_mem (hM γ) ?_
      refine (InLocalIdeal.mul_left_mem (hActMem2 γ) (InLocalIdeal.gen P ⟨k, hKLtS⟩)).congr ?_
      filter_upwards [heq γ] with w hw
      rw [hw]
      ring
    have key : ∀ w, (Φ w - ∑ γ, φ γ w * M γ w) + ∑ γ, M γ w *
        (φ γ w - ∑ i, R γ i w * (A w.2.2 ⟨k, hKLtN⟩) ^ (i : ℕ)) =
        Φ w - ∑ q : ι × Fin μ, R q.1 q.2 w * (M q.1 w * (A w.2.2 ⟨k, hKLtN⟩) ^ (q.2 : ℕ)) := by
      intro w
      rw [Fintype.sum_prod_type]
      have e : ∀ γ, M γ w * (φ γ w - ∑ i, R γ i w * (A w.2.2 ⟨k, hKLtN⟩) ^ (i : ℕ)) =
          φ γ w * M γ w - ∑ i, R γ i w * (M γ w * (A w.2.2 ⟨k, hKLtN⟩) ^ (i : ℕ)) := by
        intro γ
        rw [mul_sub, Finset.mul_sum]
        exact congrArg₂ (· - ·) (mul_comm _ _) (Finset.sum_congr rfl fun _ _ => by ring)
      rw [Finset.sum_congr rfl fun γ _ => e γ, Finset.sum_sub_distrib]
      ring
    exact (hI.add hI2).congr (Filter.Eventually.of_forall fun w => key w)

theorem finite_generation_mod_system (hW : weierstrassDivisionStmt) : triangularDivision := by
  intro r p N s A P hT
  obtain ⟨ι, hι, M, hM, hDecomp34⟩ := exists_finite_remainder_basis hW A P hT s le_rfl
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => M (e.symm i), fun i => hM _, fun Φ hΦ => ?_⟩
  obtain ⟨φ, hφ, H, hH, hI⟩ := hDecomp34 Φ hΦ
  refine ⟨fun i => φ (e.symm i), H, fun i => hφ _, hH, ?_⟩
  filter_upwards [hI] with w hw
  show Φ w = ∑ i, φ (e.symm i) w * M (e.symm i) w + ∑ j, H j w * P j w
  have hs : ∑ i, φ (e.symm i) w * M (e.symm i) w = ∑ γ, φ γ w * M γ w :=
    Equiv.sum_comp e.symm (fun γ => φ γ w * M γ w)
  rw [hs]
  linear_combination hw

lemma analyticAt_eval_mvPolynomial2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type}
    (q : MvPolynomial σ ℤ) (F : σ → E → ℂ) (x : E) (hF : ∀ i, AnalyticAt ℂ (F i) x) :
    AnalyticAt ℂ (fun w => MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => F i w) q) x := by
  induction q using MvPolynomial.induction_on
  next a =>
    show AnalyticAt ℂ (fun w => MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => F i w)
      (MvPolynomial.C a)) x
    simp only [MvPolynomial.eval₂_C]
    exact analyticAt_const
  next a b ha hb =>
    simpa using ha.fun_add hb
  next a i ha =>
    simpa using ha.fun_mul (hF i)

lemma analyticAt_charpoly_coeff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (F : Fin n → Fin n → E → ℂ) (x : E) (hF : ∀ a b, AnalyticAt ℂ (F a b) x) (i : ℕ) :
    AnalyticAt ℂ (fun w => (Matrix.of fun a b => F a b w).charpoly.coeff i) x := by
  have key : ∀ w, (Matrix.of fun a b => F a b w).charpoly.coeff i =
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun idx26 : Fin n × Fin n => F idx26.1 idx26.2 w)
        ((Matrix.charpoly.univ ℤ (Fin n)).coeff i) := fun w =>
    (Matrix.charpoly.univ_coeff_eval₂Hom (Fin n) (Int.castRingHom ℂ)
      (fun idx26 : Fin n × Fin n => F idx26.1 idx26.2 w) i).symm
  have hCoeffFunEq : (fun w => (Matrix.of fun a b => F a b w).charpoly.coeff i) = fun w =>
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun idx26 : Fin n × Fin n => F idx26.1 idx26.2 w)
        ((Matrix.charpoly.univ ℤ (Fin n)).coeff i) := funext key
  rw [hCoeffFunEq]
  exact analyticAt_eval_mvPolynomial2 ((Matrix.charpoly.univ ℤ (Fin n)).coeff i) (fun idx26 w => F idx26.1 idx26.2 w) x
    (fun idx26 => hF idx26.1 idx26.2)

open Matrix in
theorem integral_dependence_of_finite_generation (h4 : triangularDivision) : integralDependence := by
  intro r p N s A P hT Φ hΦ
  obtain ⟨n, M, hM, hDecomp34⟩ := h4 r p N s A P hT
  obtain ⟨ψ, H0, -, -, h1⟩ := hDecomp34 (fun _ => 1) analyticAt_const
  choose φ H hφ hH hPhiMLower using fun γ => hDecomp34 (fun w => Φ w * M γ w) (hΦ.fun_mul (hM γ))
  refine ⟨n, fun i w => (Matrix.of fun a b => φ a b w).charpoly.coeff (i : ℕ),
    fun i => ⟨analyticAt_charpoly_coeff φ 0 (fun a b => (hφ a b).1) i, ?_⟩, ?_⟩
  · have hEventually : ∀ᶠ w in 𝓝 (0 : CoordSpace2 r p N), ∀ a b,
        φ a b w = φ a b (w.1, w.2.1, A.symm (bounded_specialization_none s (A w.2.2))) :=
      Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b => (hφ a b).2
    exact hEventually.mono fun w hw => by simp only [hw]
  · filter_upwards [h1, Filter.eventually_all.mpr hPhiMLower] with w hw1 hPhiEq19 hP
    set B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b => φ a b w with hB
    have hK : (Matrix.scalar (Fin n) (Φ w) - B) *ᵥ (fun γ => M γ w) = 0 := by
      funext γ
      have e1 : (Matrix.scalar (Fin n) (Φ w) *ᵥ (fun γ => M γ w)) γ = Φ w * M γ w := by
        simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
      have e2 : (B *ᵥ fun γ => M γ w) γ = ∑ γ', φ γ γ' w * M γ' w := by
        simp [hB, Matrix.mulVec, dotProduct]
      rw [Matrix.sub_mulVec, Pi.sub_apply, e1, e2, hPhiEq19 γ]
      simp [hP]
    have hDetZero : (Matrix.scalar (Fin n) (Φ w) - B).det = 0 := by
      by_contra hd
      have hz := Matrix.eq_zero_of_mulVec_eq_zero hd hK
      have hz' : ∀ γ, M γ w = 0 := fun γ => congrFun hz γ
      simp [hz', hP] at hw1
    have hCharpolyEval : B.charpoly.eval (Φ w) = 0 := by
      rw [Matrix.eval_charpoly]
      exact hDetZero
    have hn : B.charpoly.natDegree = n := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hc1 : B.charpoly.coeff n = 1 := by
      have := (Matrix.charpoly_monic B).coeff_natDegree
      rwa [hn] at this
    rw [Polynomial.eval_eq_sum_range, hn, Finset.sum_range_succ, hc1, one_mul] at hCharpolyEval
    have hs : ∑ i : Fin n, B.charpoly.coeff (i : ℕ) * Φ w ^ (i : ℕ) =
        ∑ i ∈ Finset.range n, B.charpoly.coeff i * Φ w ^ i :=
      Fin.sum_univ_eq_sum_range (fun i => B.charpoly.coeff i * Φ w ^ i) n
    show Φ w ^ n + ∑ i : Fin n, B.charpoly.coeff (i : ℕ) * Φ w ^ (i : ℕ) = 0
    rw [hs, add_comm]
    exact hCharpolyEval

theorem integral_dependence_of_division (hW : weierstrassDivisionStmt) : integralDependence := integral_dependence_of_finite_generation (finite_generation_mod_system hW)

end

end ModularFiniteness.F.WeierstrassIntegrality
