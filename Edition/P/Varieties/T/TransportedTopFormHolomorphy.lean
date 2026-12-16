/- Reading edition
Shows that the bounded generators and forms package implies transported top forms depend
holomorphically on parameters, via a chart-wise criterion for complex differentiability of
model sections.
-/

import P.Varieties.A.AnalyticOperatorModelAxiomBundle
import P.Varieties.P.ParametricHolomorphicDerivatives
set_option autoImplicit false

noncomputable section

open Filter Topology Asymptotics
open scoped ContDiff

namespace ProjectiveVarieties2.OperatorModel

namespace OperatorExpansion
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

def row (j : Fin n) : (E n →L[ℝ] E n) →L[ℂ] E n →L[ℝ] ℂ where
  toFun X := coordProj2 j ∘L X
  map_add' _ _ := ContinuousLinearMap.ext fun _ => rfl
  map_smul' _ _ := ContinuousLinearMap.ext fun _ => rfl
  cont := continuous_const.clm_comp continuous_id

theorem holomorphic (G : FormFiberModel n V) {A : B → E n →L[ℝ] E n} {s : B} (h : DifferentiableAt ℂ A s) :
    DifferentiableAt ℂ (fun t => G.Γ (A t) G.top) s := by
  rw [FormFiberModel.top, List.ofFn_eq_map]
  induction List.finRange n with
  | nil => simp [G.fixVacuum]
  | cons j l ih =>
    have := ((G.e.comp (row j)).differentiableAt.comp s h).clm_apply ih
    refine this.congr_of_eventuallyEq (.of_forall fun t => ?_)
    rw [List.map_cons, List.prod_cons]
    exact DFunLike.congr_fun (G.conj4 (A t) (coordProj2 j)) _

theorem differentiableAt_section [FiniteDimensional ℂ V] [FiniteDimensional ℂ B] (d2 : BundleChartLaws) (hCompat13 : SectionNormLaws) {G : FormFiberModel n V} {Z : KahlerManifold n}
    (K : SectionHilbertModel G Z) (σ : B → K.S) (s : B) (loc : ∀ x : Z.M, ∃ (D : Set (E n × B)) (c : ComplexChart n Z.M) (R : E n × B → V),
      IsOpen D ∧ IsOrientedSmoothChart c ∧ x ∈ c.source ∧ (c x, s) ∈ D ∧ ContDiffOn ℝ ∞ R D ∧
        (∀ q ∈ D, DifferentiableAt ℂ (fun t => R (q.1, t)) q.2) ∧ ∀ q ∈ D, G.rep (K.ι (σ q.2)) c q.1 = R q) :
    DifferentiableAt ℂ σ s := by
  choose D c R hD hChart16 xs hMemDomain2 hSmooth23 hVolumeBound hAgree12 using loc
  have cd : ∀ x, ∀ q ∈ D x, ContDiffAt ℝ ∞ (R x) q := fun x q h => (hSmooth23 x).contDiffAt ((hD x).mem_nhds h)
  have hOpenT : ∀ x y, (y, s) ∈ D x → ∀ᶠ t in 𝓝 s, (y, t) ∈ D x := fun x y h =>
    ((by fun_prop : Continuous fun t : B => (y, t)).tendsto s).eventually ((hD x).eventually_mem h)
  have hNear : ∀ x, ∀ᶠ y in 𝓝 (c x x), (y, s) ∈ D x := fun x =>
    ((by fun_prop : Continuous fun y : E n => (y, s)).tendsto _).eventually ((hD x).eventually_mem (hMemDomain2 x))
  have hDiff : ∀ x, DifferentiableAt ℂ (fun t => K.ι (σ t) x) s := fun x =>
    ((G.Γ (fromChartDeriv (c x) (c x x))).differentiableAt.comp s (hVolumeBound x _ (hMemDomain2 x))).congr_of_eventuallyEq
      ((hOpenT x _ (hMemDomain2 x)).mono fun t h =>
        (((d2 n V G Z).1 (K.ι (σ t)) x).2 _ (hChart16 x) (xs x)).1.trans (congrArg _ (hAgree12 x _ h)))
  have hFderiv : ∀ x v y, (y, s) ∈ D x →
      G.rep (fun z => fderiv ℂ (fun t => K.ι (σ t) z) s v) (c x) y = fderiv ℝ (R x) (y, s) (0, v) := fun x v y h => by
    have h2 : HasFDerivAt (fun t => R x (y, t)) _ s :=
      ((G.Γ (toP (c x) y)).hasFDerivAt.comp s (hDiff ((c x).symm y)).hasFDerivAt).congr_of_eventuallyEq
        ((hOpenT x y h).mono fun t m => (hAgree12 x _ m).symm)
    rw [← fderiv_partial_eq (cd x _ h) (hVolumeBound x _ h), h2.fderiv]
    rfl
  choose L hL using fun v => (K.range fun z => fderiv ℂ (fun t => K.ι (σ t) z) s v).2 ((d2 n V G Z).2.1 _ fun x =>
    ⟨c x, hChart16 x, xs x, ((contDiffAt_fderiv_prodMk_left (cd x _ (hMemDomain2 x))).clm_apply contDiffAt_const).congr_of_eventuallyEq ((hNear x).mono (hFderiv x v))⟩)
  let L' : B →ₗ[ℂ] K.S :=
    { toFun := L
      map_add' := fun a b => K.inj (by
        rw [map_add, hL, hL, hL]
        exact funext fun x => map_add _ _ _)
      map_smul' := fun a b => K.inj (by
        rw [map_smul, hL, hL]
        exact funext fun x => map_smul _ _ _) }
  have o := ((hCompat13 n V G Z K).2.2.2.2 B (𝓝 s) (fun t => ‖t - s‖) fun _ => norm_nonneg _).2 (fun t => σ t - σ s - L (t - s))
    fun x => ⟨c x, hChart16 x, xs x, fun ε e => by
      rw [← nhds_prod_eq]
      filter_upwards [eventually_partial_remainder_le (cd x _ (hMemDomain2 x)) e, (hD x).eventually_mem (hMemDomain2 x),
        (continuous_fst.tendsto (c x x, s)).eventually (hNear x)] with q a b d
      rw [← hAgree12 x _ b, ← hAgree12 x _ d, ← hFderiv x _ _ d, ← hL] at a
      simpa only [FormFiberModel.rep, map_sub, Pi.sub_apply] using a⟩
  exact (HasFDerivAt.of_isLittleO (f' := LinearMap.toContinuousLinearMap L') o.of_norm_right).differentiableAt

end OperatorExpansion

theorem transported_top_forms_holomorphic : ExtendedLaws → transportedTopFormsHolomorphic := by
  intro H n V _ _ _ G Z₀ K₀ B _ _ _ O Z K Φ μ 𝓢 e e' hEquiv pl Ω hOmegaPos s hs
  refine (OperatorExpansion.differentiableAt_section H.D2 H.PointwiseNormEstimates K₀ _ s fun x => ?_).differentiableWithinAt
  obtain ⟨D, c₀, c, φ, L, xs, hMemDomain2⟩ := hEquiv.loc x s hs
  obtain ⟨F, hFProp, hFSpec, hFBound⟩ := L.top Ω hOmegaPos
  obtain ⟨A1, A2⟩ := H.auxIdentity n B D φ L.isOpen L.smooth L.holo
  have hChart16 := ((H.D1 n Z₀).1 c₀ L.baseHolomorphic).1
  refine ⟨D, c₀, fun q => F q • G.Γ (fderiv ℝ (fun y => φ (y, q.2)) q.1) G.top, L.isOpen, hChart16, xs, hMemDomain2,
    hFProp.smul ((((ContinuousLinearMap.apply ℂ V G.top).contDiff.restrict_scalars ℝ).comp (H.G2 n V G).2.2.1).comp_contDiffOn A1),
    fun q m => (hFSpec q m).smul (OperatorExpansion.holomorphic G (A2 q m).1), ?_⟩
  rintro ⟨y, t⟩ m
  obtain ⟨hSub, hTMemO⟩ := L.sub m
  obtain ⟨t, rfl⟩ : ∃ t' : O, t'.1 = t := ⟨⟨t, hTMemO⟩, rfl⟩
  obtain ⟨e1, e2⟩ := L.eq t y m
  have cs := ((H.D1 n (Z t)).1 _ (L.holomorphic t)).1
  have bs := ((H.seriesInput n Z₀ (Z t) (Φ t)).1 (H.classBound n Z₀ B O Z Φ μ 𝓢 hEquiv t).1).2 _ cs
  have tg : φ (y, t) ∈ (c t).target := e2 ▸ (c t).map_source e1
  have hChartEq : pullbackChart (Φ t) (c t) (c₀.symm y) = φ (y, t) := e2
  have hFderivEq : translateWitt c₀ (pullbackChart (Φ t) (c t)) y = fderiv ℝ (fun y => φ (y, t)) y := EventuallyEq.fderiv_eq
    ((((by fun_prop : Continuous fun y : E n => (y, t.1)).tendsto y).eventually (L.isOpen.eventually_mem m)).mono
      fun y' h => (L.eq t y' h).2)
  have r1 := (((H.D2 n V G Z₀).1 (K₀.ι (e t ((K t).top (Ω t)))) (c₀.symm y)).2 c₀ hChart16 (c₀.map_target hSub)).2 _ bs (by
    rw [pullbackChart, OpenPartialHomeomorph.trans_source]
    exact ⟨Set.mem_univ _, e1⟩)
  rw [c₀.right_inv (show y ∈ c₀.target from hSub), hChartEq, hFderivEq, (pl t).1 _ cs _ _ tg, (H.HolomorphicFrameSmoothness n V G (Z t) (K t) (Ω t) (hEquiv.top Ω hOmegaPos t t.2)).1,
    ((H.auxInput10 n V G (Z t)).2.2.1 _ (L.holomorphic t) _ tg).2.2.2.2.2.2.2.2, hFBound t y m, map_smul] at r1
  exact r1

end ProjectiveVarieties2.OperatorModel
