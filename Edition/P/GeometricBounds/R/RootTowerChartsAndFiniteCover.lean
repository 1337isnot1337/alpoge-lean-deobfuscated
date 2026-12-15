/- Reading edition
Constructs local charts from base sections and differentiable root branches, proves the
tower is a finite cover, and establishes holomorphicity of coordinate functions.
-/

import P.GeometricBounds.A.AnalyticEnumerationOfSimpleRoots
import P.GeometricBounds.L.LocalTrivializationsOfCoverings
import P.GeometricBounds.P.PlanePolynomialSubstitutionKernel

noncomputable section

open Set Filter Topology Metric Polynomial

namespace ArithmeticCore.MilnorWood2.FiltrationDifferentials.PolynomialRootTower
open ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

variable {B : Type} [TopologicalSpace B] {k d : ℕ} {U : BranchedDomain B 1} {u : B → WeightedPlaneAndMonicCoefficients k d} {Δ : MvPolynomial (Fin 2) ℂ}
  {O : Set (ComplexVec 2)} {O₁ : Set (ComplexVec 1)} {σ : Fin U.indexWeight → ComplexVec 1 → B} {g : Fin U.indexWeight → Fin k → ComplexVec 2 → ℂ}

structure RootSheetData (u : B → WeightedPlaneAndMonicCoefficients k d) (Δ : MvPolynomial (Fin 2) ℂ) (O : Set (ComplexVec 2)) (O₁ : Set (ComplexVec 1))
    (σ : Fin U.indexWeight → ComplexVec 1 → B) (g : Fin U.indexWeight → Fin k → ComplexVec 2 → ℂ) : Prop where
  isOpen : IsOpen O
  mapsTo4 : ∀ ζ ∈ O, firstCoordinate ζ ∈ O₁
  eval_ne : ∀ ζ ∈ O, MvPolynomial.eval ζ Δ ≠ 0
  hAddition3 : ∀ i, U.IsLocalSection O₁ (σ i)
  bijOn : ∀ v ∈ O₁, BijOn (fun i => σ i v) univ (U.stableLead v)
  roots : ∀ i, ∀ ζ ∈ O, BijOn (fun j => g i j ζ) univ {Y | ((u (σ i (firstCoordinate ζ))).F (ζ 1)).IsRoot Y}
  differentiableOn : ∀ i j, DifferentiableOn ℂ (g i j) O

def rootSheet (σ : Fin U.indexWeight → ComplexVec 1 → B) (g : Fin U.indexWeight → Fin k → ComplexVec 2 → ℂ) (a : Fin U.indexWeight × Fin k)
    (ζ : ComplexVec 2) : B × ℂ × ℂ := (σ a.1 (firstCoordinate ζ), ζ 1, g a.1 a.2 ζ)

theorem analyticAt_polynomial_along_section (l : BoxEstimates) (hu : ∀ p, U.IsRegularAlong fun x => (u x).1 p) {τ : ComplexVec 1 → B} (hτ : U.IsLocalSection O₁ τ)
    {ξ : ComplexVec 2} (hξ : firstCoordinate ξ ∈ O₁) (Y : ℂ) :
    AnalyticAt ℂ (fun v : ComplexVec 2 × ℂ => ((u (τ (firstCoordinate v.1))).F (v.1 1)).eval v.2) (ξ, Y) := by
  have h1 : AnalyticAt ℂ (fun v : ComplexVec 2 × ℂ => v.1 1) (ξ, Y) :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt ξ).comp_of_eq analyticAt_fst rfl
  have h2 : ∀ p, AnalyticAt ℂ (fun v : ComplexVec 2 × ℂ => (u (τ (firstCoordinate v.1))).1 p) (ξ, Y) := fun p =>
    (((l.hyperbolic_inputs_hold.holomorphicDiscAlgebra 1 O₁ hτ.1).1 _ (hu p O₁ τ hτ)).1 _ hξ).comp_of_eq
      ((analyticAt_base_projection ξ).comp_of_eq analyticAt_fst rfl) rfl
  simp only [WeightedPlaneAndMonicCoefficients.F, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_finsetSum, eval_mul]
  exact ((analyticAt_snd.pow _).sub (h1.pow _)).add (Finset.analyticAt_fun_sum _ fun p _ =>
    ((h2 p).mul (h1.pow _)).mul (analyticAt_snd.pow _))

theorem exists_root_tower_chart (l : BoxEstimates) (hk : 0 < k) (hU : U.IsFiniteCover) (hu : ∀ p, U.IsRegularAlong fun x => (u x).1 p)
    (hΔ : IsAdmissibleTowerPolynomial U u Δ) {ξ : ComplexVec 2} (hξ : MvPolynomial.eval ξ Δ ≠ 0) :
    ∃ O O₁, ∃ (σ : Fin U.indexWeight → ComplexVec 1 → B) (g : Fin U.indexWeight → Fin k → ComplexVec 2 → ℂ), ξ ∈ O ∧ RootSheetData u Δ O O₁ σ g := by
  obtain ⟨h0, hs⟩ := hΔ ξ hξ
  obtain ⟨r, hr, σ, -, h1, h2⟩ := exists_ball_sections_bij_on_fibers l.hAddition3 hU h0
  have hm := mem_ball_self (x := firstCoordinate ξ) hr
  choose g hg hroots using fun i => exists_analytic_root_enumeration2 (P := fun ζ => (u (σ i (firstCoordinate ζ))).F (ζ 1))
    (analyticAt_polynomial_along_section l hu (h1 i) hm) (fun ζ => LaurentBasics.monic_F hk _ _) (fun ζ => LaurentBasics.natDegree_F hk _ _)
    (hs _ ((h2 _ hm).mapsTo (mem_univ i)))
  obtain ⟨O, hO, hopen, hMem158⟩ := _root_.eventually_nhds_iff.1
    ((continuous_base_projection.continuousAt.eventually (ball_mem_nhds _ hr)).and
      (((isOpen_polynomial_nonzero Δ).eventually_mem hξ).and ((eventually_all.2 hroots).and
        (eventually_all.2 fun i => eventually_all.2 fun j => (hg i j).eventually_analyticAt))))
  exact ⟨O, _, σ, g, hMem158, hopen, fun ζ h => (hO ζ h).1, fun ζ h => (hO ζ h).2.1, h1, h2,
    fun i ζ h => (hO ζ h).2.2.1 i, fun i j ζ h => ((hO ζ h).2.2.2 i j).differentiableAt.differentiableWithinAt⟩

omit [TopologicalSpace B] in
theorem base_projection_tower_proj (z : B × ℂ × ℂ) : firstCoordinate ((rootTower U u Δ).p z) = U.p z.1 := base_projection_pair _ _

theorem continuous_on_projection (l : BoxEstimates) (hU : U.IsFiniteCover) : ContinuousOn (rootTower U u Δ).p (rootTower U u Δ).Ω := by
  have h : ContinuousOn (fun z : B × ℂ × ℂ => U.p z.1) (rootTower U u Δ).Ω :=
    (l.hAddition3 1 B U hU).1.comp continuous_fst.continuousOn fun z hz => hz.1
  exact continuousOn_pi.2 (Fin.forall_fin_two.2
    ⟨continuousOn_pi.1 h 0, (continuous_fst.comp continuous_snd).continuousOn⟩)

namespace RootSheetData

theorem projection_chart_section (h : RootSheetData u Δ O O₁ σ g) (a : Fin U.indexWeight × Fin k) {ζ : ComplexVec 2} (hζ : ζ ∈ O) :
    (rootTower U u Δ).p (rootSheet σ g a ζ) = ζ :=
  funext (Fin.forall_fin_two.2 ⟨congrFun ((h.hAddition3 a.1).2.2 _ (h.mapsTo4 ζ hζ)).2 0, rfl⟩)

theorem root_sheet_is_section (h : RootSheetData u Δ O O₁ σ g) (a : Fin U.indexWeight × Fin k) : (rootTower U u Δ).IsLocalSection O (rootSheet σ g a) := by
  refine ⟨h.isOpen, ((h.hAddition3 a.1).2.1.comp continuous_base_projection.continuousOn h.mapsTo4).prodMk
    ((continuous_apply 1).continuousOn.prodMk (h.differentiableOn _ _).continuousOn), fun ζ hζ =>
      ⟨⟨((h.hAddition3 a.1).2.2 _ (h.mapsTo4 ζ hζ)).1, ?_, (h.roots a.1 ζ hζ).mapsTo (mem_univ a.2)⟩, h.projection_chart_section a hζ⟩⟩
  exact (congrArg (MvPolynomial.eval · Δ) (h.projection_chart_section a hζ)).trans_ne (h.eval_ne ζ hζ)

theorem exists_root_index_of_base_section (h : RootSheetData u Δ O O₁ σ g) {z : B × ℂ × ℂ} (hz : z ∈ (rootTower U u Δ).Ω)
    (hO : (rootTower U u Δ).p z ∈ O) {i : Fin U.indexWeight} (hi : σ i (U.p z.1) = z.1) :
    ∃ j, rootSheet σ g (i, j) ((rootTower U u Δ).p z) = z := by
  obtain ⟨j, -, hj⟩ := (h.roots i _ hO).surjOn (show z.2.2 ∈ _ by
    rw [mem_ofPred_eq, base_projection_tower_proj, hi]
    exact hz.2.2)
  exact ⟨j, Prod.ext ((congrArg (σ i) (base_projection_tower_proj z)).trans hi) (Prod.ext rfl hj)⟩

theorem bijOn_chart_sections (h : RootSheetData u Δ O O₁ σ g) {ζ : ComplexVec 2} (hζ : ζ ∈ O) :
    BijOn (fun a => rootSheet σ g a ζ) univ ((rootTower U u Δ).stableLead ζ) := by
  refine ⟨fun a _ => (h.root_sheet_is_section a).2.2 ζ hζ, ?_, ?_⟩
  · rintro ⟨i, j⟩ - ⟨i', j'⟩ - e
    obtain rfl : i = i' := (h.bijOn _ (h.mapsTo4 ζ hζ)).injOn (mem_univ i) (mem_univ i') (congrArg Prod.fst e)
    rw [(h.roots i ζ hζ).injOn (mem_univ j) (mem_univ j') (congrArg (fun z => z.2.2) e)]
  · rintro z ⟨hz, rfl⟩
    have hb := h.mapsTo4 _ hζ
    rw [base_projection_tower_proj] at hb
    obtain ⟨i, -, hi⟩ := (h.bijOn _ hb).surjOn (show z.1 ∈ U.stableLead (U.p z.1) from ⟨hz.1, rfl⟩)
    obtain ⟨j, hj⟩ := h.exists_root_index_of_base_section hz hζ hi
    exact ⟨(i, j), mem_univ _, hj⟩

theorem eventually_section_projection_eq2 (h : RootSheetData u Δ O O₁ σ g) (l : BoxEstimates) (hU : U.IsFiniteCover) (a : Fin U.indexWeight × Fin k)
    {ζ : ComplexVec 2} (hζ : ζ ∈ O) :
    ∀ᶠ z in 𝓝[(rootTower U u Δ).Ω] (rootSheet σ g a ζ), rootSheet σ g a ((rootTower U u Δ).p z) = z := by
  obtain ⟨i, j⟩ := a
  have h1 : Tendsto Prod.fst (𝓝[(rootTower U u Δ).Ω] (rootSheet σ g (i, j) ζ)) (𝓝[U.Ω] (σ i (firstCoordinate ζ))) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun z hz => hz.1
  have h2 : Tendsto (rootTower U u Δ).p (𝓝[(rootTower U u Δ).Ω] (rootSheet σ g (i, j) ζ)) (𝓝 ζ) := by
    have := continuous_on_projection l hU _ ((h.root_sheet_is_section (i, j)).2.2 ζ hζ).1
    rwa [ContinuousWithinAt, h.projection_chart_section _ hζ] at this
  have h3 : ∀ᶠ z in 𝓝[(rootTower U u Δ).Ω] (rootSheet σ g (i, j) ζ), ∀ j', j' ≠ j →
      g i j' ((rootTower U u Δ).p z) ≠ z.2.2 := by
    refine eventually_all.2 fun j' => eventually_imp_distrib_left.2 fun hj => ?_
    refine ((((h.differentiableOn i j').continuousOn.continuousAt (h.isOpen.mem_nhds hζ)).tendsto.comp h2).prodMk_nhds
      (continuous_snd.comp continuous_snd).continuousWithinAt).eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds fun e => hj ?_)
    exact (h.roots i ζ hζ).injOn (mem_univ j') (mem_univ j) e
  filter_upwards [self_mem_nhdsWithin, h1.eventually ((l.hAddition3 1 B U hU).2.2.2.1 O₁ _ (h.hAddition3 i) _ (h.mapsTo4 ζ hζ)),
    h2.eventually (h.isOpen.mem_nhds hζ), h3] with z hz hi hO hNonzero
  obtain ⟨j', hj'⟩ := h.exists_root_index_of_base_section hz hO hi
  obtain rfl : j' = j := by_contra fun hj => hNonzero j' hj (congrArg (fun z => z.2.2) hj')
  exact hj'

end RootSheetData

variable (l : BoxEstimates) (hk : 0 < k) (hU : U.IsFiniteCover) (hu : ∀ p, U.IsRegularAlong fun x => (u x).1 p) (hΔ : IsAdmissibleTowerPolynomial U u Δ)
  (h₀ : Δ ≠ 0)
include l hk hU hu hΔ h₀

theorem root_tower_is_finite_cover : (rootTower U u Δ).IsFiniteCover := by
  refine covering_of_local_sections h₀ (fun z hz => hz.2.1) (continuous_on_projection l hU) fun ξ hξ => ?_
  obtain ⟨O, O₁, σ, g, hMem158, h⟩ := exists_root_tower_chart l hk hU hu hΔ hξ
  exact ⟨_, inferInstance, O, rootSheet σ g, h.isOpen, hMem158, h.root_sheet_is_section, fun a ζ hζ => h.eventually_section_projection_eq2 l hU a hζ,
    fun ζ hζ => h.bijOn_chart_sections hζ⟩

theorem holomorphic_of_chart_differentiable {F : B × ℂ × ℂ → ℂ} (hF : ∀ O O₁ (σ : Fin U.indexWeight → ComplexVec 1 → B) g a, RootSheetData u Δ O O₁ σ g →
    DifferentiableOn ℂ (F ∘ rootSheet σ g a) O) : (rootTower U u Δ).IsRegularAlong F := by
  refine ((l.hAddition3 2 _ _ (root_tower_is_finite_cover l hk hU hu hΔ h₀)).2.2.2.2.1 F).2 fun z hz => ?_
  obtain ⟨O, O₁, σ, g, hO, h⟩ := exists_root_tower_chart l hk hU hu hΔ hz.2.1
  obtain ⟨a, -, ha⟩ := (h.bijOn_chart_sections hO).surjOn (show z ∈ _ from ⟨hz, rfl⟩)
  exact ⟨O, rootSheet σ g a, h.root_sheet_is_section a, hO, ha, hF O O₁ σ g a h⟩

theorem holomorphic_root_coordinate : (rootTower U u Δ).IsRegularAlong fun z => z.2.2 :=
  holomorphic_of_chart_differentiable l hk hU hu hΔ h₀ fun _ _ _ _ a h => h.differentiableOn a.1 a.2

theorem holomorphic_base_pullback {f : B → ℂ} (hf : U.IsRegularAlong f) : (rootTower U u Δ).IsRegularAlong fun z => f z.1 :=
  holomorphic_of_chart_differentiable l hk hU hu hΔ h₀ fun _ _ _ _ a h => (hf _ _ (h.hAddition3 a.1)).comp
    (fun ζ _ => (analyticAt_base_projection ζ).differentiableAt.differentiableWithinAt) h.mapsTo4

end ArithmeticCore.MilnorWood2.FiltrationDifferentials.PolynomialRootTower
