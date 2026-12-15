/- Reading edition
Shows that a near-optimal form in the relevant operator kernel, with vanishing mass term
and local exactness, is globally exact, first as an explicit lemma then as the packaged
implication.
-/

import P.Varieties.D.DbarContractionAndRepresentativeFacts
set_option autoImplicit false

noncomputable section
open Filter Topology Metric Complex MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel

namespace ProjectiveVarieties2.OperatorModel
open boundedForms

theorem kernel_globally_exact_aux (H : ExtendedLaws) (hMulLe17 : harmonicRegularityLift) {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {G : FormFiberModel n V} {Z : KahlerManifold n} (K : SectionHilbertModel G Z) {r : ℕ} {b : Fin r → Completion K.S}
    (hb : K.P.IsAdaptedBasis2 b) {μ : Z.M → E n →L[ℝ] E n} {Ω : Z.M → ℂ} (hMeasurable7 : IsLocallyHolomorphic (n := n) Ω) (h0 : ∀ x, Ω x ≠ 0)
    (hm : selfOpMatrix b (K.endoAction μ) *ᵥ co b (K.top Ω) = 0)
    (loc : ∀ x, ∃ c W θ, ∃ φ : E n → ℂ, IsLocalRepresentative μ c W x ∧ IsLocalKahlerPrimitive (chartMetric Z.g c) θ (c x) ∧
      ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ φ y ∧ ∀ k, antiholomorphicPartial k φ y = ∑ j, W y j * chartMetric Z.g c y j k) :
    ∃ (w : Z.M → E n) (f : Z.M → ℂ), ∀ c x, IsHolomorphicChart c → x ∈ c.source → IsLocalRepresentative μ c (chartVector w c) x ∧
      ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧ ∀ k, antiholomorphicPartial k (f ∘ c.symm) (c x) = ∑ j, chartVector w c (c x) j * chartMetric Z.g c (c x) j k := by
  have endoAction : IsLocallyDbarExact μ := fun x => let ⟨c, W, _, _, l, _⟩ := loc x; ⟨c, W, l⟩
  obtain ⟨ac, -, cm, -⟩ := H.K1 n V G Z K μ endoAction
  obtain ⟨hIotaEq, -, hProp, -⟩ := H.HolomorphicFrameSmoothness n V G Z K Ω hMeasurable7
  obtain ⟨-, -, hCoords, -, -, -, -, hDegree, -, hMeasurable, -⟩ := H.filtrationModule K.S K.P ((H.modelsExist n V G Z).2 K).1 r b hb
  obtain ⟨hBase, -, -, -, -, -, -, -, -, -, hLin, lin, -⟩ := H.contractionIds n V G
  obtain ⟨-, -, -, hProp3, hStructureData2, hStructureAux, hDerivCriterion, -⟩ := H.ComplexStructure2 n V G
  have conjLinearPart := fun w => (hBase 0 w).2.2.2
  generalize K.top Ω = t at hIotaEq hProp hm
  have hIotaApply : ∀ x, K.ι t x = Ω x • G.top := congrFun hIotaEq
  have nb : ∀ {c : ComplexChart n Z.M} {x}, x ∈ c.source → ∀ᶠ y in 𝓝 (c x), y ∈ c.target := fun {c _} hx =>
    c.open_target.mem_nhds (c.map_source hx)
  have hSmooth2 : ∀ {c : ComplexChart n Z.M}, IsHolomorphicChart c → ∀ {y}, y ∈ c.target →
      G.rep (K.ι (K.endoAction μ t)) c y = G.endoAction (chartEndo μ c y) (G.rep (K.ι t) c y) := fun {c} hc {y} hy => by
    rw [rep_eq_chartOperator_apply K H hc hy _ (ac t), (((H.auxInput10 n V G Z).2.2.1 c hc y hy).2.2.2.2.2.2.1 μ).1]
  have ty1 : ∀ x, prob n 1 (G.N - G.h) (K.ι (K.endoAction μ t) x) = K.ι (K.endoAction μ t) x ∧
      prob n 1 (G.N + G.h) (K.ι (K.endoAction μ t) x) = K.ι (K.endoAction μ t) x := fun x => by
    have : K.ι (K.endoAction μ t) x = Ω x • G.endoAction (μ x) G.top := (ac t x).trans (by rw [hIotaApply]; exact map_smul _ _ _)
    rw [this, map_smul, map_smul, (hDerivCriterion _).1, (hDerivCriterion _).2.1]
    exact ⟨rfl, rfl⟩
  have hLocal : ∀ x, ∃ (c : ComplexChart n Z.M) (f : E n → V), IsHolomorphicChart c ∧ x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ f y ∧
      (∀ j, G.b' j (f y) = 0) ∧ G.zerothOrderOp f y = G.rep (K.ι (K.endoAction μ t)) c y := fun x => by
    obtain ⟨c, W, hc, hx, ev⟩ := endoAction x
    refine ⟨c, fun z => G.conjLinearPart (W z) (G.rep (K.ι t) c z), hc, hx, ?_⟩
    filter_upwards [ev, nb hx] with y ⟨hMem122, hNe59⟩ hy
    refine ⟨contDiffAt_contraction_of_basis G conjLinearPart hMem122 (contDiffAt_rep2 K H hc hy t), fun j => ?_, ?_⟩
    · rw [rep_top_eq_density_smul K H hc hy hIotaEq, map_smul, map_smul, (hStructureAux _ j).2, smul_zero]
    · rw [dbar_contraction_of_closed K H hc hy hProp hMem122, hSmooth2 hc hy, map_eq_of_antilinear_part_eq G hNe59]
  obtain ⟨s, hs, bs, ty⟩ := hMulLe17 n V G Z K 1 (K.endoAction μ t)
    ((hDegree _).2.2.1 (((hMeasurable _ (.tail _ (.tail _ (.head _)))).2.2 _ t cm hProp).trans hm)) ty1 hLocal
  have ex : ∀ x, ∃ w : E n, K.ι s x = G.conjLinearPart w (K.ι t x) := fun x => by
    refine ⟨(Ω x)⁻¹ • fun j => G.q G.top (G.a j (K.ι s x)), (hStructureData2 _ (ty x).1 (ty x).2).trans ?_⟩
    rw [hIotaApply, map_smul, contraction_smul G conjLinearPart]
    exact (smul_inv_smul₀ (h0 x) _).symm
  choose w hw using ex
  have hSmooth : ∀ {c : ComplexChart n Z.M}, IsHolomorphicChart c → ∀ {y}, y ∈ c.target →
      G.rep (K.ι s) c y = G.conjLinearPart (chartVector w c y) (G.rep (K.ι t) c y) := fun {c} hc {y} hy => by
    rw [rep_eq_chartOperator_apply K H hc hy (fun x => G.conjLinearPart (w x)) hw, ((H.auxInput10 n V G Z).2.2.1 c hc y hy).2.2.2.2.2.2.2.1 w]
  have hChartSmooth : ∀ {c : ComplexChart n Z.M}, IsHolomorphicChart c → ∀ {y}, y ∈ c.target → ContDiffAt ℝ ∞ (chartVector w c) y := fun {c} hc {y} hy =>
    contDiffAt_pi.2 fun j => contDiffAt_coeff_of_proportional K H hc hy hIotaEq h0 (G.a j) s fun z hz => by
      rw [hSmooth hc hz, rep_top_eq_density_smul K H hc hz hIotaEq, map_smul, map_smul, (hStructureAux _ j).1, smul_comm]
  have hSmooth3 : ∀ {c : ComplexChart n Z.M}, IsHolomorphicChart c → ∀ {y}, y ∈ c.target →
      complexLinearPart3 (chartEndo μ c y) = complexLinearPart3 (fderiv ℝ (chartVector w c) y) := fun {c} hc {y} hy => by
    have e : G.endoAction (chartEndo μ c y) (G.rep (K.ι t) c y) = G.endoAction (fderiv ℝ (chartVector w c) y) (G.rep (K.ι t) c y) := by
      rw [← dbar_contraction_of_closed K H hc hy hProp (hChartSmooth hc hy), ← hSmooth2 hc hy, ← bs, ← dbar_rep_eq_rep_of_operator K H hc hy]
      exact reduce_congr_of_eventuallyEq2 G (Filter.mem_of_superset (c.open_target.mem_nhds hy) fun z hz => hSmooth hc hz)
    rw [rep_top_eq_density_smul K H hc hy hIotaEq, map_smul, map_smul] at e
    have e' := (Ne.isUnit (chartDensity_ne_zero H hc hy h0)).smul_left_cancel.1 e
    have := (hDerivCriterion (chartEndo μ c y - fderiv ℝ (chartVector w c) y)).2.2 (by rw [antilinearAction_sub]; exact sub_eq_zero.2 e')
    rwa [antilinear_part_sub, sub_eq_zero] at this
  have hComp : K.IntertwinesPointwise K.P.L fun x => G.L (Z.g x) :=
    (H.PointwiseActionOperators n V G Z K).1 _ ((H.auxInput10 n V G Z).2.2.2.1 _ (.tail _ (.tail _ (.head _))))
  have ι2 : ∀ x, K.ι (I • K.P.L s) x = ∑ k, (∑ j, w x j * Z.g x j k) • G.b k (Ω x • G.top) := fun x => by
    rw [map_smul, ← lefschetz_contraction_top G H.ComplexStructure2, ← hIotaApply, ← hw]
    exact congrArg (I • ·) (hComp s x)
  have r2 : ∀ {c : ComplexChart n Z.M}, IsHolomorphicChart c → ∀ {y}, y ∈ c.target → G.rep (K.ι (I • K.P.L s)) c y =
      ∑ k, (∑ j, chartVector w c y j * chartMetric Z.g c y j k) • G.b k (G.rep (K.ι t) c y) := fun {c} hc {y} hy => by
    have e : G.rep (K.ι (I • K.P.L s)) c y = I • G.rep (K.ι (K.P.L s)) c y := by
      rw [map_smul]
      exact map_smul (G.Γ _) I _
    rw [e, rep_eq_chartOperator_apply K H hc hy _ (hComp s), ((H.auxInput10 n V G Z).2.2.1 c hc y hy).2.2.2.1, hSmooth hc hy, rep_top_eq_density_smul K H hc hy hIotaEq, lefschetz_contraction_top G H.ComplexStructure2]
  have H2 : ((I • K.P.L s : K.S) : Completion K.S) ∈ K.P.harmonicSubspaceᗮ := by
    rw [Completion.coe_smul]
    refine Submodule.smul_mem _ _ ((hDegree _).2.2.1 ?_)
    have := (hCoords K.P.L (Algebra.subset_adjoin (Or.inr (Or.inl rfl)))).2 s
    rw [(hDegree _).2.2.2 hs, mulVec_zero] at this
    simpa using this
  have hLocal2 : ∀ x, ∃ (c : ComplexChart n Z.M) (f : E n → V), IsHolomorphicChart c ∧ x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ f y ∧
      (∀ j, G.b' j (f y) = 0) ∧ G.zerothOrderOp f y = G.rep (K.ι (I • K.P.L s)) c y := fun x => by
    obtain ⟨c, W, θ, φ, ⟨hc, hx, ev⟩, pt, hProp2⟩ := loc x
    unfold IsLocalKahlerPrimitive at pt
    refine ⟨c, fun z => (φ z - ∑ j, θ z j * (W z - chartVector w c z) j) • G.rep (K.ι t) c z, hc, hx, ?_⟩
    filter_upwards [ev, nb hx, pt, hProp2] with y ⟨hMem122, hNe59⟩ hy ⟨hSmooth21, hPoint5⟩ ⟨hSmooth22, hEq65⟩
    have hDiffSmooth : ContDiffAt ℝ ∞ (fun z => W z - chartVector w c z) y := hMem122.sub (hChartSmooth hc hy)
    have du : DifferentiableAt ℂ (fun z => W z - chartVector w c z) y := by
      refine ((H.E8 n V G).2.2 _ y (hDiffSmooth.differentiableAt (by simp))).1.2 ?_
      have : fderiv ℝ (fun z => W z - chartVector w c z) y = fderiv ℝ W y - fderiv ℝ (chartVector w c) y :=
        ((hMem122.differentiableAt (by simp)).hasFDerivAt.sub ((hChartSmooth hc hy).differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [this, antilinear_part_sub, ← hNe59, ← hSmooth3 hc hy, sub_self]
    have hSumSmooth : ContDiffAt ℝ ∞ (fun z => φ z - ∑ j, θ z j * (W z - chartVector w c z) j) y :=
      hSmooth22.sub (ContDiffAt.sum fun j _ => (contDiffAt_pi.1 hSmooth21 j).mul (contDiffAt_pi.1 hDiffSmooth j))
    refine ⟨hSumSmooth.smul (contDiffAt_rep2 K H hc hy t), fun j => ?_, (dbar_smul_of_closed K H hc hy hProp hSumSmooth).trans ?_⟩
    · rw [rep_top_eq_density_smul K H hc hy hIotaEq, map_smul, map_smul, (hLin j).2, smul_zero, smul_zero]
    rw [r2 hc hy]
    refine Finset.sum_congr rfl fun k _ => congrArg (· • _) ?_
    refine (dbar_sub_sum_mul_holomorphic (hSmooth22.differentiableAt (by simp)) (hSmooth21.differentiableAt (by simp)) du k).trans ?_
    rw [hEq65, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hPoint5 j k).1, Pi.sub_apply]
    ring
  obtain ⟨s₂, -, bs₂, ty₂⟩ := hMulLe17 n V G Z K 0 _ H2 (fun x => by rw [ι2]; exact weight_projectors_fix_dbar_vectors G H.A1 H.contractionIds H.ComplexStructure2 _ _) hLocal2
  have ex : ∀ x, ∃ a : ℂ, K.ι s₂ x = a • K.ι t x := fun x => by
    obtain ⟨a, ha⟩ := lin _ fun j => ⟨(hProp3 _).1 (ty₂ x).2 j, (ty₂ x).1 j⟩
    exact ⟨a * (Ω x)⁻¹, by rw [ha, hIotaApply, mul_smul, inv_smul_smul₀ (h0 x)]⟩
  choose f hf using ex
  have hRep : ∀ c : ComplexChart n Z.M, G.rep (K.ι s₂) c = fun z => (f ∘ c.symm) z • G.rep (K.ι t) c z := fun c => funext fun z => by
    unfold FormFiberModel.rep
    rw [hf, map_smul]
    rfl
  refine ⟨w, f, fun c x hc hx => ?_⟩
  have hy := c.map_source hx
  have sf : ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) := contDiffAt_coeff_of_proportional K H hc hy hIotaEq h0 1 s₂ fun z _ => congrFun (hRep c) z
  refine ⟨⟨hc, hx, (nb hx).mono fun y hy => ⟨hChartSmooth hc hy, hSmooth3 hc hy⟩⟩, sf, fun k => ?_⟩
  have e := dbar_rep_eq_rep_of_operator K H hc hy s₂
  rw [hRep, dbar_smul_of_closed K H hc hy hProp sf, bs₂, r2 hc hy, rep_top_eq_density_smul K H hc hy hIotaEq] at e
  exact coeff_eq_of_b_sum_eq G H.contractionIds (u := fun k => antiholomorphicPartial k (f ∘ c.symm) (c x)) (v := fun k => ∑ j, chartVector w c (c x) j * chartMetric Z.g c (c x) j k)
    (chartDensity_ne_zero H hc hy h0) e k

theorem kernel_implies_globally_exact : ExtendedLaws → harmonicRegularityLift → KernelImpliesGloballyExact := fun H hMulLe17 _ _ _ _ _ _ _ K _ _ hb _ _ hMeasurable7 h0 hm loc =>
  kernel_globally_exact_aux H hMulLe17 K hb hMeasurable7 h0 (by rw [hm, zero_mulVec]) loc

end ProjectiveVarieties2.OperatorModel
