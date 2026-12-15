/- Reading edition
Constructs local sections for fibers and fiber powers, proves the finite covering
properties, and decomposes total and sliced masses into integrals over the base and
fibers.
-/

import P.GeometricBounds.L.LaurentSeriesScalarIdentities
import P.GeometricBounds.D.DifferentialMetricsAndCuspGrowthInputs

noncomputable section

namespace ArithmeticCore.MilnorWood2.FiltrationDifferentials

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open Genus2 LaurentBasics
open Hyperbolic2 (ComplexVec normSq2)
open Genus2 LaurentBasics
open Hyperbolic2 (ComplexVec normSq2)

namespace fiber_power_integration_of_box

open ArithmeticCore.MilnorWood2

section Splitting
variable {E B ι : Type*} [TopologicalSpace E] [TopologicalSpace B] {q : E → B} {O : Set B}
  {σ : ι → B → E}

structure IsSheetFamily (q : E → B) (O : Set B) (σ : ι → B → E) : Prop where
  isOpen : IsOpen O
  continuousOn_proj : ContinuousOn q (q ⁻¹' O)
  continuousOn : ∀ i, ContinuousOn (σ i) O
  isOpen_image : ∀ i, IsOpen (σ i '' O)
  bijOn : ∀ b ∈ O, BijOn (fun i => σ i b) univ (q ⁻¹' {b})

theorem IsSheetFamily.proj_section (h : IsSheetFamily q O σ) (i : ι) {b : B} (hb : b ∈ O) :
    q (σ i b) = b :=
  (h.bijOn b hb).mapsTo (mem_univ i)

theorem IsSheetFamily.preimage_eq_iUnion_images (h : IsSheetFamily q O σ) : q ⁻¹' O = ⋃ i, σ i '' O := by
  ext x
  simp only [mem_preimage, mem_iUnion, mem_image]
  constructor
  · intro hx
    obtain ⟨i, -, hi⟩ := (h.bijOn _ hx).surjOn (show x ∈ q ⁻¹' {q x} from rfl)
    exact ⟨i, q x, hx, hi⟩
  · rintro ⟨i, b, hb, rfl⟩
    rwa [h.proj_section i hb]

theorem IsSheetFamily.isOpen_image_of_open_subset (h : IsSheetFamily q O σ) (i : ι) {O' : Set B}
    (hOpen46 : IsOpen O') (hs : O' ⊆ O) : IsOpen (σ i '' O') := by
  have e : σ i '' O' = σ i '' O ∩ q ⁻¹' O' := by
    ext x
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨⟨b, hs hb, rfl⟩, by rwa [mem_preimage, h.proj_section i (hs hb)]⟩
    · rintro ⟨⟨b, hb, rfl⟩, hx⟩
      exact ⟨b, by rwa [mem_preimage, h.proj_section i hb] at hx, rfl⟩
  rw [e]
  refine (h.continuousOn_proj.mono ?_).isOpen_inter_preimage (h.isOpen_image i) hOpen46
  rw [h.preimage_eq_iUnion_images]
  exact subset_iUnion (fun i => σ i '' O) i

theorem IsSheetFamily.isEvenlyCovered (h : IsSheetFamily q O σ) {b : B} (hb : b ∈ O) :
    IsEvenlyCovered q b (q ⁻¹' {b}) := by
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have hmem (z : O × ι) : σ z.2 z.1 ∈ q ⁻¹' O := by
    rw [mem_preimage, h.proj_section z.2 z.1.2]
    exact z.1.2
  let G : O × ι → q ⁻¹' O := fun z => ⟨σ z.2 z.1, hmem z⟩
  have hbij : Function.Bijective G := by
    constructor
    · rintro ⟨⟨c, hc⟩, i⟩ ⟨⟨c', hc'⟩, j⟩ e
      have e' : σ i c = σ j c' := congrArg Subtype.val e
      obtain rfl : c = c' := by rw [← h.proj_section i hc, e', h.proj_section j hc']
      rw [(h.bijOn c hc).injOn (mem_univ i) (mem_univ j) e']
    · rintro ⟨x, hx⟩
      obtain ⟨i, -, hi⟩ := (h.bijOn _ hx).surjOn (show x ∈ q ⁻¹' {q x} from rfl)
      exact ⟨(⟨q x, hx⟩, i), Subtype.ext hi⟩
  have hcont : Continuous G := by
    refine Continuous.subtype_mk (continuous_prod_of_discrete_right.mpr fun i => ?_) _
    exact continuousOn_iff_continuous_domRestrict.mp (h.continuousOn i)
  have hopen : IsOpenMap G := by
    refine isOpenMap_prod_of_discrete_right.mpr fun i V hV => ?_
    have e : (fun c : O => G (c, i)) '' V = Subtype.val ⁻¹' (σ i '' (Subtype.val '' V)) := by
      ext x
      simp only [mem_image, mem_preimage, exists_exists_and_eq_and, G, Subtype.ext_iff]
    rw [e]
    exact (h.isOpen_image_of_open_subset i (h.isOpen.isOpenMap_subtype_val V hV)
      (Subtype.coe_image_subset O V)).preimage continuous_subtype_val
  let H : O × ι ≃ₜ q ⁻¹' O := (Equiv.ofBijective G hbij).toHomeomorphOfContinuousOpen hcont hopen
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := ι)
    ⟨inferInstance, O, hb, h.isOpen, ?_, H.symm, fun x => ?_⟩
  · rw [h.preimage_eq_iUnion_images]
    exact isOpen_iUnion h.isOpen_image
  · obtain ⟨z, rfl⟩ := H.surjective x
    rw [H.symm_apply_apply]
    exact (h.proj_section z.2 z.1.2).symm

end Splitting


theorem finite_cover_of_local_sections {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n} (hΔ : U.Δ ≠ 0)
    (hDiscrNe2 : ∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0) (hp : ContinuousOn U.p U.Ω)
    (h : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → ∃ (ι : Type) (_ : Finite ι) (O : Set (ComplexVec n))
      (σ : ι → ComplexVec n → X), IsOpen O ∧ ξ ∈ O ∧ (∀ i, U.IsLocalSection O (σ i)) ∧
        (∀ i, ∀ ζ ∈ O, ∀ᶠ x in 𝓝[U.Ω] (σ i ζ), σ i (U.p x) = x) ∧
        ∀ ζ ∈ O, BijOn (fun i => σ i ζ) univ (U.stableLead ζ)) : U.IsFiniteCover := by
  classical
  have hc : Continuous (U.Ω.domRestrict U.p) := continuousOn_iff_continuous_domRestrict.mp hp
  refine ⟨hΔ, hDiscrNe2, fun ξ hξ => ?_, fun ξ => ?_⟩
  · obtain ⟨ι, -, O, σ, hO, hMem158, hs, hinv, hb⟩ := h ξ hξ
    let τ : ι → ComplexVec n → U.Ω := fun i ζ =>
      if hζ : ζ ∈ O then ⟨σ i ζ, ((hs i).2.2 ζ hζ).1⟩ else ⟨σ i ξ, ((hs i).2.2 ξ hMem158).1⟩
    have hτ (i : ι) {ζ : ComplexVec n} (hζ : ζ ∈ O) : (τ i ζ : X) = σ i ζ :=
      congrArg Subtype.val (dite_eq_left hζ)
    refine IsSheetFamily.isEvenlyCovered (σ := τ) ⟨hO, hc.continuousOn, fun i => ?_, fun i => ?_,
      fun ζ hζ => ⟨fun i _ => ?_, fun i _ k _ e => ?_, fun x hx => ?_⟩⟩ hMem158
    · exact IsInducing.subtypeVal.continuousOn_iff.mpr ((hs i).2.1.congr fun ζ hζ => hτ i hζ)
    · rw [isOpen_iff_mem_nhds]
      rintro _ ⟨ζ, hζ, rfl⟩
      have h₁ := hinv i ζ hζ
      rw [← hτ i hζ, nhdsWithin_eq_map_subtype_coe (τ i ζ).2, eventually_map] at h₁
      have h₂ : U.Ω.domRestrict U.p (τ i ζ) ∈ O := by
        change U.p (τ i ζ) ∈ O
        rwa [hτ i hζ, ((hs i).2.2 ζ hζ).2]
      filter_upwards [h₁, hc.continuousAt.preimage_mem_nhds (hO.mem_nhds h₂)] with x e hx
      exact ⟨U.p x, hx, Subtype.ext ((hτ i hx).trans e)⟩
    · change U.p (τ i ζ) = ζ
      rw [hτ i hζ, ((hs i).2.2 ζ hζ).2]
    · exact (hb ζ hζ).injOn (mem_univ i) (mem_univ k)
        ((hτ i hζ).symm.trans ((congrArg Subtype.val e).trans (hτ k hζ)))
    · obtain ⟨i, -, hi⟩ := (hb ζ hζ).surjOn (show x.1 ∈ U.stableLead ζ from ⟨x.2, hx⟩)
      exact ⟨i, mem_univ i, Subtype.ext ((hτ i hζ).trans hi)⟩
  · by_cases hξ : MvPolynomial.eval ξ U.Δ = 0
    · refine (finite_empty).subset fun x hx => hDiscrNe2 x hx.1 ?_
      rwa [(hx.2 : U.p x = ξ)]
    · obtain ⟨ι, _, O, σ, -, hMem158, -, -, hb⟩ := h ξ hξ
      rw [← (hb ξ hMem158).image_eq]
      exact finite_univ.image _

theorem eval_aeval_eq_eval_comp9 {σ τ : Type} (v : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (P : MvPolynomial σ ℂ) :
    MvPolynomial.eval v (MvPolynomial.aeval f P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval v (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]

theorem exists_ball_eval_ne_zero {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (v : ComplexVec n)
    (hWitness : MvPolynomial.eval v P ≠ 0) : ∃ r > 0, ball v r ⊆ {w | MvPolynomial.eval w P ≠ 0} :=
  Metric.isOpen_iff.mp (isOpen_ne_fun (MvPolynomial.continuous_eval P) continuous_const) v hWitness

theorem fin_one_map_eq_const {X : Type} (f : X → ComplexVec 1) (x : X) : f x = fun _ => f x 0 := by
  funext i
  rw [Subsingleton.elim i 0]

variable {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y] {C : BranchedDomain B 1} {T : BranchedDomain Y 2}
  {q : Y → B}

theorem fibered_cover_proj_eq_pair (hS : IsFiberedCover C T q) {y : Y} (hy : y ∈ T.Ω) : T.p y = ![C.p (q y) 0, T.p y 1] := by
  funext i
  fin_cases i
  · exact (hS.2.2.2.1 y hy).2
  · rfl

theorem eval_fiber_discriminant (x : B) (ζ : ComplexVec 1) :
    MvPolynomial.eval ζ (fiber4 C T q x).Δ = MvPolynomial.eval ![C.p x 0, ζ 0] T.Δ := by
  simp only [fiber4]
  rw [eval_aeval_eq_eval_comp9]
  refine congrArg (fun w => MvPolynomial.eval w _) (funext fun i => ?_)
  fin_cases i <;> simp

theorem eval_power_discriminant (F : BranchedDomain Y 1) (N : ℕ) (ζ : ComplexVec N) :
    MvPolynomial.eval ζ (power2 F N).Δ = ∏ j, MvPolynomial.eval (fun _ => ζ j) F.Δ := by
  simp only [power2, MvPolynomial.eval_prod, MvPolynomial.eval_rename]
  rfl

theorem eval_fiber_power_discriminant (N : ℕ) (ξ : ComplexVec (N + 1)) :
    MvPolynomial.eval ξ (fiberPower C T q N).Δ = MvPolynomial.eval (fun _ => ξ 0) C.Δ *
      ∏ j : Fin N, MvPolynomial.eval ![ξ 0, ξ j.succ] T.Δ := by
  simp only [fiberPower, map_mul, MvPolynomial.eval_prod, MvPolynomial.eval_rename]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  refine congrArg (fun w => MvPolynomial.eval w _) (funext fun i => ?_)
  fin_cases i <;> rfl

theorem eval_slice_delta_eq_eval_cons {X : Type} {n : ℕ} (U : BranchedDomain X (n + 1)) (c : ℂ) (v : ComplexVec n) :
    MvPolynomial.eval v (U.slice (Pi.single 0 c)).Δ = MvPolynomial.eval (Fin.cons c v) U.Δ := by
  simp only [BranchedDomain.slice]
  rw [eval_aeval_eq_eval_comp9]
  refine congrArg (fun w => MvPolynomial.eval w _) (funext fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp [Fin.succ_ne_zero]


theorem eventually_eq_projected_branch (l : BoxEstimates) (hS : IsFiberedCover C T q) {domain7 : Set (ComplexVec 1)}
    {sectionValue4 : Fin C.indexWeight → ComplexVec 1 → B} (hLocalSec2 : ∀ a, C.IsLocalSection domain7 (sectionValue4 a))
    (hBij3 : ∀ η ∈ domain7, BijOn (fun a => sectionValue4 a η) univ (C.stableLead η)) {openSet2 : Set (ComplexVec 2)}
    {τ : ComplexVec 2 → Y} (hτ : T.IsLocalSection openSet2 τ) {w : ComplexVec 2} (hw : w ∈ openSet2)
    (hw0 : (fun _ => w 0) ∈ domain7) : ∃ a, ∀ᶠ v in 𝓝 w, q (τ v) = sectionValue4 a (fun _ => v 0) := by
  obtain ⟨-, -, -, hOpenMap2, -⟩ := l.hAddition3 1 B C hS.1
  have hy := hτ.2.2 w hw
  have hqMem : q (τ w) ∈ C.stableLead (fun _ => w 0) := by
    refine ⟨(hS.2.2.2.1 _ hy.1).1, ?_⟩
    rw [mem_preimage, mem_singleton_iff, fin_one_map_eq_const C.p (q (τ w)), ← (hS.2.2.2.1 _ hy.1).2, hy.2]
  obtain ⟨a, -, ha⟩ := (hBij3 _ hw0).surjOn hqMem
  refine ⟨a, ?_⟩
  have h1 := hOpenMap2 domain7 (sectionValue4 a) (hLocalSec2 a) _ hw0
  have ha' : sectionValue4 a (fun _ => w 0) = q (τ w) := ha
  rw [ha'] at h1
  have hNhds : openSet2 ∈ 𝓝 w := hτ.1.mem_nhds hw
  have hTendsto : Tendsto τ (𝓝 w) (𝓝[T.Ω] (τ w)) :=
    tendsto_nhdsWithin_iff.2 ⟨hτ.2.1.continuousAt hNhds, Filter.mem_of_superset hNhds
      fun v hWitness => (hτ.2.2 v hWitness).1⟩
  have hqc : Tendsto (fun v => q (τ v)) (𝓝 w) (𝓝[C.Ω] (q (τ w))) :=
    tendsto_nhdsWithin_iff.2 ⟨((hS.2.2.1 _ hy.1).tendsto).comp hTendsto, Filter.mem_of_superset hNhds
      fun v hWitness => (hS.2.2.2.1 _ (hτ.2.2 v hWitness).1).1⟩
  filter_upwards [hqc.eventually h1, hNhds] with v hWitness hValuation7
  rw [fin_one_map_eq_const C.p (q (τ v)), ← (hS.2.2.2.1 _ (hτ.2.2 v hValuation7).1).2, (hτ.2.2 v hValuation7).2] at hWitness
  exact hWitness.symm

theorem continuous_head_projection (N : ℕ) : Continuous fun ζ : ComplexVec (N + 1) => (fun _ : Fin 1 => ζ 0) :=
  continuous_pi fun _ => continuous_apply 0

theorem continuous_head_succ_pair {N : ℕ} (j : Fin N) : Continuous fun ζ : ComplexVec (N + 1) => ![ζ 0, ζ j.succ] := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_apply j.succ

theorem injective_zero_succ_pair {N : ℕ} (j : Fin N) : Function.Injective ![(0 : Fin (N + 1)), j.succ] := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all
  exact absurd h.symm (Fin.succ_ne_zero j)


theorem finite_cover_fiber_power (l : BoxEstimates) (hS : IsFiberedCover C T q) (N : ℕ) :
    (fiberPower C T q N).IsFiniteCover := by
  classical
  obtain ⟨hCBasic, -, hCs, hOpenMap2, -⟩ := l.hAddition3 1 B C hS.1
  obtain ⟨hTOpen, -, hTs, hTi, -⟩ := l.hAddition3 2 Y T hS.2.1
  refine finite_cover_of_local_sections ?_ (fun z hz => ?_) ?_ (fun ξ hξ => ?_)
  · simp only [fiberPower]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    · exact fun h => hS.1.1 (MvPolynomial.rename_injective _
        (Function.injective_of_subsingleton _) (by rw [h, map_zero]))
    · exact fun h => hS.2.1.1 (MvPolynomial.rename_injective _ (injective_zero_succ_pair j)
        (by rw [h, map_zero]))
  · rw [eval_fiber_power_discriminant]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    · have h := hS.1.2.1 _ hz.1
      rwa [fin_one_map_eq_const C.p z.1] at h
    · have h := hS.2.1.2.1 _ (hz.2 j).1
      rw [fibered_cover_proj_eq_pair hS (hz.2 j).1, (hz.2 j).2] at h
      exact h
  · refine continuousOn_pi.2 fun i => ?_
    induction i using Fin.cases with
    | zero =>
      show ContinuousOn (fun z : B × (Fin N → Y) => C.p z.1 0) (fiberPower C T q N).Ω
      exact (continuous_apply 0).comp_continuousOn
        (hCBasic.comp continuous_fst.continuousOn fun z hz => hz.1)
    | succ j =>
      show ContinuousOn (fun z : B × (Fin N → Y) => T.p (z.2 j) 1) (fiberPower C T q N).Ω
      exact (continuous_apply 1).comp_continuousOn
        (hTOpen.comp ((continuous_apply j).comp continuous_snd).continuousOn fun z hz => (hz.2 j).1)
  rw [eval_fiber_power_discriminant] at hξ
  have hDeltaNe : MvPolynomial.eval (fun _ => ξ 0) C.Δ ≠ 0 := left_ne_zero_of_mul hξ
  have hTDeltaNe (j : Fin N) : MvPolynomial.eval ![ξ 0, ξ j.succ] T.Δ ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hξ) j (Finset.mem_univ j)
  obtain ⟨radius25, hRadPos3, hNatCast3⟩ := exists_ball_eval_ne_zero C.Δ _ hDeltaNe
  obtain ⟨sectionValue4, hLocalSec2, hBij3⟩ := hCs _ isOpen_ball (convex_ball _ _) hNatCast3
  choose hTopAux2 hRadPos4 hScaleSpec14 using fun j => exists_ball_eval_ne_zero T.Δ _ (hTDeltaNe j)
  choose sigmaTorsion hSecSpec hSections10 using fun j => hTs _ isOpen_ball (convex_ball _ _) (hScaleSpec14 j)
  choose A hA using fun j k => eventually_eq_projected_branch l hS hLocalSec2 hBij3 (hSecSpec j k) (mem_ball_self (hRadPos4 j))
    (by simp only [Matrix.cons_val_zero]; exact mem_ball_self hRadPos3)
  have hEventually64 : ∀ᶠ ζ in 𝓝 ξ, (fun _ : Fin 1 => ζ 0) ∈ ball (fun _ : Fin 1 => ξ 0) radius25 ∧
      ∀ j, ![ζ 0, ζ j.succ] ∈ ball ![ξ 0, ξ j.succ] (hTopAux2 j) ∧
        ∀ k, q (sigmaTorsion j k ![ζ 0, ζ j.succ]) = sectionValue4 (A j k) (fun _ => ζ 0) := by
    have h0 : ∀ᶠ ζ in 𝓝 ξ, (fun _ : Fin 1 => ζ 0) ∈ ball (fun _ : Fin 1 => ξ 0) radius25 :=
      (continuous_head_projection N).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hRadPos3))
    have hj : ∀ j, ∀ᶠ ζ in 𝓝 ξ, ![ζ 0, ζ j.succ] ∈ ball ![ξ 0, ξ j.succ] (hTopAux2 j) := fun j =>
      (continuous_head_succ_pair j).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self (hRadPos4 j)))
    have hk : ∀ j k, ∀ᶠ ζ in 𝓝 ξ, q (sigmaTorsion j k ![ζ 0, ζ j.succ]) = sectionValue4 (A j k) (fun _ => ζ 0) :=
      fun j k => by
        have h := ((continuous_head_succ_pair j).tendsto ξ).eventually (hA j k)
        simp only [Matrix.cons_val_zero] at h
        exact h
    exact h0.and (eventually_all.2 fun j => (hj j).and (eventually_all.2 (hk j)))
  obtain ⟨O, hSub26, hO, hMem158⟩ := _root_.mem_nhds_iff.mp hEventually64
  let σ : {x : Fin C.indexWeight × (Fin N → Fin T.indexWeight) // ∀ j, A j (x.2 j) = x.1} →
      ComplexVec (N + 1) → B × (Fin N → Y) := fun i ζ =>
    (sectionValue4 i.1.1 (fun _ => ζ 0), fun j => sigmaTorsion j (i.1.2 j) ![ζ 0, ζ j.succ])
  have hLocalSec : ∀ i, (fiberPower C T q N).IsLocalSection O (σ i) := by
    intro i
    refine ⟨hO, ?_, fun ζ hζ => ?_⟩
    · exact ((hLocalSec2 i.1.1).2.1.comp (continuous_head_projection N).continuousOn fun ζ hζ => (hSub26 hζ).1).prodMk
        (continuousOn_pi.2 fun j => (hSecSpec j (i.1.2 j)).2.1.comp (continuous_head_succ_pair j).continuousOn
          fun ζ hζ => ((hSub26 hζ).2 j).1)
    · obtain ⟨h0, hj⟩ := hSub26 hζ
      refine ⟨⟨((hLocalSec2 _).2.2 _ h0).1, fun j => ⟨((hSecSpec j _).2.2 _ (hj j).1).1, ?_⟩⟩, ?_⟩
      · change q (sigmaTorsion j (i.1.2 j) ![ζ 0, ζ j.succ]) = sectionValue4 i.1.1 (fun _ => ζ 0)
        rw [(hj j).2 (i.1.2 j), i.2 j]
      · have hCpEq : C.p (sectionValue4 i.1.1 (fun _ => ζ 0)) = fun _ => ζ 0 := ((hLocalSec2 _).2.2 _ h0).2
        have hTpEq : ∀ j, T.p (sigmaTorsion j (i.1.2 j) ![ζ 0, ζ j.succ]) = ![ζ 0, ζ j.succ] :=
          fun j => ((hSecSpec j _).2.2 _ (hj j).1).2
        change Fin.cons (C.p (sectionValue4 i.1.1 (fun _ => ζ 0)) 0)
          (fun j => T.p (sigmaTorsion j (i.1.2 j) ![ζ 0, ζ j.succ]) 1) = ζ
        simp only [hCpEq, hTpEq]
        exact Fin.cons_self_tail ζ
  refine ⟨_, inferInstance, O, σ, hO, hMem158, hLocalSec, fun i ζ hζ => ?_, fun ζ hζ => ?_⟩
  · obtain ⟨h0, hj⟩ := hSub26 hζ
    have e1 := hOpenMap2 _ _ (hLocalSec2 i.1.1) _ h0
    have e2 := fun j => hTi _ _ (hSecSpec j (i.1.2 j)) _ (hj j).1
    have t1 : Tendsto Prod.fst (𝓝[(fiberPower C T q N).Ω] (σ i ζ)) (𝓝[C.Ω] (σ i ζ).1) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun z hz => hz.1⟩
    have t2 (j : Fin N) : Tendsto (fun z : B × (Fin N → Y) => z.2 j)
        (𝓝[(fiberPower C T q N).Ω] (σ i ζ)) (𝓝[T.Ω] ((σ i ζ).2 j)) :=
      tendsto_nhdsWithin_iff.2 ⟨(((continuous_apply j).comp continuous_snd).tendsto _).mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun z hz => (hz.2 j).1⟩
    filter_upwards [t1.eventually e1, eventually_all.2 fun j => (t2 j).eventually (e2 j),
      eventually_mem_nhdsWithin] with z h1 h2 hz
    have hFunEq : (fun _ : Fin 1 => (fiberPower C T q N).p z 0) = C.p z.1 := (fin_one_map_eq_const C.p z.1).symm
    have hVecEq (j : Fin N) : ![(fiberPower C T q N).p z 0, (fiberPower C T q N).p z j.succ] =
        T.p (z.2 j) := by
      rw [fibered_cover_proj_eq_pair hS (hz.2 j).1, (hz.2 j).2]
      rfl
    refine Prod.ext ?_ (funext fun j => ?_)
    · change sectionValue4 i.1.1 (fun _ => (fiberPower C T q N).p z 0) = z.1
      rw [hFunEq]
      exact h1
    · change sigmaTorsion j (i.1.2 j) ![(fiberPower C T q N).p z 0, (fiberPower C T q N).p z j.succ] = z.2 j
      rw [hVecEq j]
      exact h2 j
  · obtain ⟨h0, hj⟩ := hSub26 hζ
    refine ⟨fun i _ => ((hLocalSec i).2.2 ζ hζ), fun i _ i' _ e => ?_, fun z hz => ?_⟩
    · have hFstEq : i.1.1 = i'.1.1 :=
        (hBij3 _ h0).injOn (mem_univ _) (mem_univ _) (congrArg Prod.fst e)
      have hSndEq : ∀ j, i.1.2 j = i'.1.2 j := fun j =>
        (hSections10 j _ (hj j).1).injOn (mem_univ _) (mem_univ _) (congrFun (congrArg Prod.snd e) j)
      exact Subtype.ext (Prod.ext hFstEq (funext hSndEq))
    · have hzP : (fiberPower C T q N).p z = ζ := hz.2
      have hp0 : C.p z.1 = fun _ => ζ 0 := by
        rw [fin_one_map_eq_const C.p z.1, ← hzP]
        rfl
      have hpj : ∀ j, T.p (z.2 j) = ![ζ 0, ζ j.succ] := fun j => by
        rw [fibered_cover_proj_eq_pair hS (hz.1.2 j).1, (hz.1.2 j).2, ← hzP]
        rfl
      obtain ⟨a, -, ha⟩ := (hBij3 _ h0).surjOn ⟨hz.1.1, hp0⟩
      choose k _ hk using fun j => (hSections10 j _ (hj j).1).surjOn ⟨(hz.1.2 j).1, hpj j⟩
      have hcomp : ∀ j, A j (k j) = a := fun j => (hBij3 _ h0).injOn (mem_univ _) (mem_univ _)
        (((hj j).2 (k j)).symm.trans ((congrArg q (hk j)).trans ((hz.1.2 j).2.trans ha.symm)))
      exact ⟨⟨(a, k), hcomp⟩, mem_univ _, Prod.ext ha (funext hk)⟩


theorem finite_cover_fiber (l : BoxEstimates) (hS : IsFiberedCover C T q) {x : B} (hx : x ∈ C.Ω) :
    (fiber4 C T q x).IsFiniteCover := by
  classical
  obtain ⟨-, -, hCs, -, -⟩ := l.hAddition3 1 B C hS.1
  obtain ⟨hTOpen, -, hTs, hTi, -⟩ := l.hAddition3 2 Y T hS.2.1
  have hcx : C.p x = fun _ => C.p x 0 := fin_one_map_eq_const C.p x
  refine finite_cover_of_local_sections (hS.2.2.2.2 x hx) (fun y hy => ?_) ?_ (fun η hη => ?_)
  · rw [eval_fiber_discriminant]
    have h := hS.2.1.2.1 y hy.1
    rw [fibered_cover_proj_eq_pair hS hy.1, hy.2] at h
    exact h
  · exact continuousOn_pi.2 fun _ =>
      (continuous_apply 1).comp_continuousOn (hTOpen.mono fun y hy => hy.1)
  · rw [eval_fiber_discriminant] at hη
    obtain ⟨radius25, hRadPos3, hNatCast3⟩ := exists_ball_eval_ne_zero C.Δ (fun _ => C.p x 0)
      (by rw [← hcx]; exact hS.1.2.1 x hx)
    obtain ⟨sectionValue4, hLocalSec2, hBij3⟩ := hCs _ isOpen_ball (convex_ball _ _) hNatCast3
    obtain ⟨hTopAux2, hRadPos4, hScaleSpec14⟩ := exists_ball_eval_ne_zero T.Δ ![C.p x 0, η 0] hη
    obtain ⟨sigmaTorsion, hSecSpec, hSections10⟩ := hTs _ isOpen_ball (convex_ball _ _) hScaleSpec14
    have hc0 : (fun _ : Fin 1 => C.p x 0) ∈ ball (fun _ : Fin 1 => C.p x 0) radius25 := mem_ball_self hRadPos3
    obtain ⟨a0, -, ha0⟩ := (hBij3 _ hc0).surjOn (show x ∈ C.stableLead (fun _ => C.p x 0) from ⟨hx, hcx⟩)
    choose A hA using fun k =>
      eventually_eq_projected_branch l hS hLocalSec2 hBij3 (hSecSpec k) (mem_ball_self hRadPos4) (by simpa using hc0)
    have hρ : Continuous fun ζ : ComplexVec 1 => ![C.p x 0, ζ 0] := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const
      · exact continuous_apply 0
    have hEventually64 : ∀ᶠ ζ in 𝓝 η, ![C.p x 0, ζ 0] ∈ ball ![C.p x 0, η 0] hTopAux2 ∧
        ∀ k, q (sigmaTorsion k ![C.p x 0, ζ 0]) = sectionValue4 (A k) (fun _ => C.p x 0) := by
      have h1 : ∀ᶠ ζ in 𝓝 η, ![C.p x 0, ζ 0] ∈ ball ![C.p x 0, η 0] hTopAux2 :=
        hρ.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hRadPos4))
      refine h1.and (eventually_all.2 fun k => ?_)
      simpa using (hρ.tendsto η).eventually (hA k)
    obtain ⟨O, hSub26, hO, hMemO⟩ := _root_.mem_nhds_iff.mp hEventually64
    have hLocalSec : ∀ k : {k : Fin T.indexWeight // A k = a0},
        (fiber4 C T q x).IsLocalSection O (fun ζ => sigmaTorsion k.1 ![C.p x 0, ζ 0]) := by
      intro k
      refine ⟨hO, (hSecSpec k.1).2.1.comp hρ.continuousOn fun ζ hζ => (hSub26 hζ).1, fun ζ hζ => ?_⟩
      have hm := (hSecSpec k.1).2.2 _ (hSub26 hζ).1
      refine ⟨⟨hm.1, ?_⟩, ?_⟩
      · rw [(hSub26 hζ).2 k.1, k.2]
        exact ha0
      · funext i
        rw [Subsingleton.elim i 0]
        show T.p (sigmaTorsion k.1 ![C.p x 0, ζ 0]) 1 = ζ 0
        rw [hm.2]
        rfl
    refine ⟨{k : Fin T.indexWeight // A k = a0}, inferInstance, O, fun k ζ => sigmaTorsion k.1 ![C.p x 0, ζ 0], hO,
      hMemO, hLocalSec, fun k ζ hζ => ?_, fun ζ hζ => ?_⟩
    · have e := hTi _ _ (hSecSpec k.1) _ (hSub26 hζ).1
      filter_upwards [nhdsWithin_mono _ (fun y hy => hy.1) e, eventually_mem_nhdsWithin]
        with y h1 hy
      have hpy : T.p y = ![C.p x 0, T.p y 1] := by
        have h := fibered_cover_proj_eq_pair hS hy.1
        rwa [hy.2] at h
      show sigmaTorsion k.1 ![C.p x 0, T.p y 1] = y
      rw [← hpy]
      exact h1
    · refine ⟨fun k _ => ⟨((hLocalSec k).2.2 ζ hζ).1, ((hLocalSec k).2.2 ζ hζ).2⟩,
        fun k _ k' _ e => Subtype.ext ((hSections10 _ (hSub26 hζ).1).injOn (mem_univ _) (mem_univ _) e),
        fun y hy => ?_⟩
      have hp : (fiber4 C T q x).p y = ζ := hy.2
      have hyp : T.p y = ![C.p x 0, ζ 0] := by
        rw [fibered_cover_proj_eq_pair hS hy.1.1, hy.1.2, ← hp]
        rfl
      obtain ⟨k, -, hk⟩ := (hSections10 _ (hSub26 hζ).1).surjOn ⟨hy.1.1, hyp⟩
      have hAk : A k = a0 := (hBij3 _ hc0).injOn (mem_univ _) (mem_univ _)
        (((hSub26 hζ).2 k).symm.trans ((congrArg q hk).trans (hy.1.2.trans ha0.symm)))
      exact ⟨⟨k, hAk⟩, mem_univ _, hk⟩

theorem finite_cover_power (l : BoxEstimates) {F : BranchedDomain Y 1} (hF : F.IsFiniteCover) (N : ℕ) :
    (power2 F N).IsFiniteCover := by
  classical
  obtain ⟨hFBasic, -, hFs, hFi, -⟩ := l.hAddition3 1 Y F hF
  refine finite_cover_of_local_sections ?_ (fun y hy => ?_) ?_ (fun ζ hζ => ?_)
  · simp only [power2]
    exact Finset.prod_ne_zero_iff.mpr fun j _ h => hF.1 (MvPolynomial.rename_injective _
      (Function.injective_of_subsingleton _) (by rw [h, map_zero]))
  · rw [eval_power_discriminant]
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    have h := hF.2.1 _ (hy j)
    rw [fin_one_map_eq_const F.p (y j)] at h
    exact h
  · exact continuousOn_pi.2 fun j => (continuous_apply 0).comp_continuousOn
      (hFBasic.comp (continuous_apply j).continuousOn fun y hy => hy j)
  · rw [eval_power_discriminant] at hζ
    have hFDeltaNe : ∀ j, MvPolynomial.eval (fun _ => ζ j) F.Δ ≠ 0 := fun j =>
      Finset.prod_ne_zero_iff.mp hζ j (Finset.mem_univ j)
    choose r hr hr' using fun j => exists_ball_eval_ne_zero F.Δ _ (hFDeltaNe j)
    choose sections4 hFSpec17 hbF using fun j => hFs _ isOpen_ball (convex_ball _ _) (hr' j)
    have hcj : ∀ j : Fin N, Continuous fun ζ' : ComplexVec N => (fun _ : Fin 1 => ζ' j) := fun j =>
      continuous_pi fun _ => continuous_apply j
    have hEventually64 : ∀ᶠ ζ' in 𝓝 ζ, ∀ j, (fun _ : Fin 1 => ζ' j) ∈ ball (fun _ : Fin 1 => ζ j) (r j) :=
      eventually_all.2 fun j =>
        (hcj j).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self (hr j)))
    obtain ⟨O, hSub26, hO, hMemO2⟩ := _root_.mem_nhds_iff.mp hEventually64
    have hLocalSec : ∀ k : Fin N → Fin F.indexWeight,
        (power2 F N).IsLocalSection O (fun ζ' j => sections4 j (k j) (fun _ => ζ' j)) := by
      intro k
      refine ⟨hO, continuousOn_pi.2 fun j => (hFSpec17 j (k j)).2.1.comp (hcj j).continuousOn
        fun ζ' h => hSub26 h j, fun ζ' h => ⟨fun j => ((hFSpec17 j (k j)).2.2 _ (hSub26 h j)).1,
        funext fun j => ?_⟩⟩
      show F.p (sections4 j (k j) (fun _ => ζ' j)) 0 = ζ' j
      rw [((hFSpec17 j (k j)).2.2 _ (hSub26 h j)).2]
    refine ⟨Fin N → Fin F.indexWeight, inferInstance, O, fun k ζ' j => sections4 j (k j) (fun _ => ζ' j), hO,
      hMemO2, hLocalSec, fun k ζ' h => ?_, fun ζ' h => ?_⟩
    · have e : ∀ j, ∀ᶠ y in 𝓝[(power2 F N).Ω] (fun j => sections4 j (k j) (fun _ => ζ' j)),
          sections4 j (k j) (F.p (y j)) = y j := by
        intro j
        have t : Tendsto (fun y : Fin N → Y => y j)
            (𝓝[(power2 F N).Ω] (fun j => sections4 j (k j) (fun _ => ζ' j)))
            (𝓝[F.Ω] (sections4 j (k j) (fun _ => ζ' j))) :=
          tendsto_nhdsWithin_iff.2 ⟨((continuous_apply j).tendsto _).mono_left nhdsWithin_le_nhds,
            eventually_mem_nhdsWithin.mono fun y hy => hy j⟩
        exact t.eventually (hFi _ _ (hFSpec17 j (k j)) _ (hSub26 h j))
      filter_upwards [eventually_all.2 e] with y hy
      funext j
      show sections4 j (k j) (fun _ => F.p (y j) 0) = y j
      rw [← fin_one_map_eq_const F.p (y j)]
      exact hy j
    · refine ⟨fun k _ => (hLocalSec k).2.2 ζ' h, fun k _ k' _ e => funext fun j =>
        (hbF j _ (hSub26 h j)).injOn (mem_univ _) (mem_univ _) (congrFun e j), fun y hy => ?_⟩
      have hp : (power2 F N).p y = ζ' := hy.2
      have hyMem : ∀ j, y j ∈ F.stableLead (fun _ => ζ' j) := fun j => by
        refine ⟨hy.1 j, ?_⟩
        show F.p (y j) = fun _ => ζ' j
        rw [fin_one_map_eq_const F.p (y j), ← hp]
        rfl
      choose k _ hk using fun j => (hbF j _ (hSub26 h j)).surjOn (hyMem j)
      exact ⟨k, mem_univ _, funext hk⟩


theorem measurable_fiber_tsum2 (l : BoxEstimates) {n : ℕ} {X : Type} [TopologicalSpace X] {U : BranchedDomain X n}
    (hU : U.IsFiniteCover) {G : X → ℝ≥0∞} (hG : ContinuousOn G U.Ω) :
    Measurable fun ξ => ∑' x : U.stableLead ξ, G x := by
  let : MeasurableSpace U.Ω := borel U.Ω
  have : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, h⟩ := (l.mass n X U hU).1.2.2.2
  exact (h G (continuousOn_iff_continuous_domRestrict.mp hG).measurable).1

theorem mem_fiber_power_fiber_iff {N : ℕ} (t : ℂ) (ζ : ComplexVec N) (z : B × (Fin N → Y)) :
    z ∈ (fiberPower C T q N).stableLead (Fin.cons t ζ) ↔
      z.1 ∈ C.stableLead (fun _ => t) ∧ z.2 ∈ (power2 (fiber4 C T q z.1) N).stableLead ζ := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hConsEq : Fin.cons (C.p z.1 0) (fun j => T.p (z.2 j) 1) = (Fin.cons t ζ : ComplexVec (N + 1)) := h3
    rw [Fin.cons_inj] at hConsEq
    exact ⟨⟨h1, show C.p z.1 = fun _ => t by rw [fin_one_map_eq_const C.p z.1, hConsEq.1]⟩, fun j => h2 j, hConsEq.2⟩
  · rintro ⟨⟨h1, h3⟩, h2, h4⟩
    refine ⟨⟨h1, fun j => h2 j⟩, ?_⟩
    show Fin.cons (C.p z.1 0) (fun j => T.p (z.2 j) 1) = (Fin.cons t ζ : ComplexVec (N + 1))
    rw [Fin.cons_inj]
    exact ⟨congrFun h3 0, h4⟩

theorem fiber_power_tsum_eq_iterated {N : ℕ} (t : ℂ) (ζ : ComplexVec N) (G : B × (Fin N → Y) → ℝ≥0∞) :
    ∑' z : (fiberPower C T q N).stableLead (Fin.cons t ζ), G z =
      ∑' x : C.stableLead (fun _ => t), ∑' y : (power2 (fiber4 C T q x) N).stableLead ζ, G (x, y) := by
  let e : (fiberPower C T q N).stableLead (Fin.cons t ζ) ≃
      Σ x : C.stableLead (fun _ => t), (power2 (fiber4 C T q x) N).stableLead ζ :=
    { toFun := fun z => ⟨⟨z.1.1, ((mem_fiber_power_fiber_iff t ζ z.1).1 z.2).1⟩,
        ⟨z.1.2, ((mem_fiber_power_fiber_iff t ζ z.1).1 z.2).2⟩⟩
      invFun := fun w => ⟨(w.1.1, w.2.1), (mem_fiber_power_fiber_iff t ζ _).2 ⟨w.1.2, w.2.2⟩⟩
      left_inv := fun z => rfl
      right_inv := fun w => rfl }
  exact (e.symm.tsum_eq (fun z => G z)).symm.trans (ENNReal.tsum_sigma'
    (fun w : Σ x : C.stableLead (fun _ => t), (power2 (fiber4 C T q x) N).stableLead ζ => G (w.1.1, w.2.1)))

theorem lintegral_fiber_power_tsum (l : BoxEstimates) (hS : IsFiberedCover C T q) {N : ℕ}
    {G : B × (Fin N → Y) → ℝ≥0∞} (hG : ContinuousOn G (fiberPower C T q N).Ω) (t : ℂ) :
    ∫⁻ ζ, ∑' z : (fiberPower C T q N).stableLead (Fin.cons t ζ), G z =
      ∑' x : C.stableLead (fun _ => t), (power2 (fiber4 C T q x) N).mass2 fun y => G (x, y) := by
  have : Countable (C.stableLead fun _ => t) := (hS.1.2.2.2 _).countable.to_subtype
  have hm : ∀ x : C.stableLead (fun _ => t),
      AEMeasurable (fun ζ => ∑' y : (power2 (fiber4 C T q x) N).stableLead ζ, G (x, y)) := fun x =>
    (measurable_fiber_tsum2 l (finite_cover_power l (finite_cover_fiber l hS x.2.1) N)
      (hG.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy => ⟨x.2.1, fun j => hy j⟩)).aemeasurable
  calc ∫⁻ ζ, ∑' z : (fiberPower C T q N).stableLead (Fin.cons t ζ), G z
      = ∫⁻ ζ, ∑' x : C.stableLead (fun _ => t),
          ∑' y : (power2 (fiber4 C T q x) N).stableLead ζ, G (x, y) :=
        lintegral_congr fun ζ => fiber_power_tsum_eq_iterated t ζ G
    _ = _ := lintegral_tsum hm


theorem fiber_power_mass_eq_iterated (l : BoxEstimates) (hS : IsFiberedCover C T q) (N : ℕ) {G : B × (Fin N → Y) → ℝ≥0∞}
    (hG : ContinuousOn G (fiberPower C T q N).Ω) :
    (fiberPower C T q N).mass2 G =
      C.mass2 fun x => (power2 (fiber4 C T q x) N).mass2 fun y => G (x, y) := by
  set S : ComplexVec (N + 1) → ℝ≥0∞ := fun ξ => ∑' z : (fiberPower C T q N).stableLead ξ, G z with hS4
  have hmeas : Measurable S := measurable_fiber_tsum2 l (finite_cover_fiber_power l hS N) hG
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℂ) 0
  have he : MeasurePreserving e (volume : Measure (ComplexVec (N + 1)))
      (volume : Measure (ℂ × ComplexVec N)) := volume_preserving_piFinSuccAbove (fun _ => ℂ) 0
  have hsymm : ∀ w : ℂ × ComplexVec N, e.symm w = Fin.cons w.1 w.2 := fun w => by
    simp [e, MeasurableEquiv.piFinSuccAbove]
    rfl
  let e1 := MeasurableEquiv.funUnique (Fin 1) ℂ
  have he1 : MeasurePreserving e1 (volume : Measure (ComplexVec 1)) (volume : Measure ℂ) :=
    volume_preserving_funUnique (Fin 1) ℂ
  have h1 : (fiberPower C T q N).mass2 G = ∫⁻ w : ℂ × ComplexVec N, S (e.symm w) :=
    (he.symm.lintegral_comp_emb e.symm.measurableEmbedding S).symm
  rw [h1, Measure.volume_eq_prod, lintegral_prod (fun w : ℂ × ComplexVec N => S (e.symm w))
    (hmeas.comp e.symm.measurable).aemeasurable]
  rw [BranchedDomain.mass2, ← he1.symm.lintegral_comp_emb e1.symm.measurableEmbedding]
  refine lintegral_congr fun t => ?_
  simp only [hsymm, hS4]
  exact lintegral_fiber_power_tsum l hS hG t

theorem fiber_power_slice_fiber_eq {N : ℕ} (c : ℂ) (ζ : ComplexVec N) :
    ((fiberPower C T q N).slice (Pi.single 0 c)).stableLead ζ =
      (fiberPower C T q N).stableLead (Fin.cons c ζ) := by
  have key : ∀ v : ComplexVec (N + 1), v = Fin.cons c ζ ↔ v 0 = c ∧ Fin.tail v = ζ := fun v => by
    constructor
    · rintro rfl
      simp
    · rintro ⟨h0, ht⟩
      rw [← Fin.cons_self_tail v, h0, ht]
  ext z
  simp only [BranchedDomain.stableLead, BranchedDomain.slice, mem_inter_iff, mem_preimage, mem_singleton_iff,
    mem_ofPred_eq, key]
  simp [Fin.succ_ne_zero, and_assoc]

theorem fiber_power_slice_mass_eq_tsum (l : BoxEstimates) (hS : IsFiberedCover C T q) {N : ℕ} {G : B × (Fin N → Y) → ℝ≥0∞}
    (hG : ContinuousOn G (fiberPower C T q N).Ω) (x : B) :
    ((fiberPower C T q N).slice (Pi.single 0 (C.p x 0))).mass2 G =
      ∑' x' : C.stableLead (C.p x), (power2 (fiber4 C T q x') N).mass2 fun y => G (x', y) := by
  have hf : C.stableLead (C.p x) = C.stableLead (fun _ => C.p x 0) := congrArg C.stableLead (fin_one_map_eq_const C.p x)
  rw [hf]
  calc ((fiberPower C T q N).slice (Pi.single 0 (C.p x 0))).mass2 G
      = ∫⁻ ζ, ∑' z : (fiberPower C T q N).stableLead (Fin.cons (C.p x 0) ζ), G z :=
        lintegral_congr fun ζ => by rw [fiber_power_slice_fiber_eq]
    _ = _ := lintegral_fiber_power_tsum l hS hG (C.p x 0)

theorem fiber_power_slice_discriminant_ne_zero (hS : IsFiberedCover C T q) {N : ℕ} {x : B} (hx : x ∈ C.Ω) :
    ((fiberPower C T q N).slice (Pi.single 0 (C.p x 0))).Δ ≠ 0 := by
  obtain ⟨v, hWitness⟩ : ∃ v : ComplexVec 1, MvPolynomial.eval v (fiber4 C T q x).Δ ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hS.2.2.2.2 x hx (MvPolynomial.funext fun v => by rw [h v, map_zero])
  intro h0
  have h1 := congrArg (MvPolynomial.eval (fun _ : Fin N => v 0)) h0
  rw [eval_slice_delta_eq_eval_cons, map_zero, eval_fiber_power_discriminant] at h1
  rw [eval_fiber_discriminant] at hWitness
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => ?_) h1
  · simp only [Fin.cons_zero]
    rw [← fin_one_map_eq_const C.p x]
    exact hS.1.2.1 x hx
  · simpa using hWitness

theorem holomorphic_restrict_fiber_power (l : BoxEstimates) (hS : IsFiberedCover C T q) {N : ℕ} {x : B} (hx : x ∈ C.Ω)
    {F : B × (Fin N → Y) → ℂ} (hF : (fiberPower C T q N).IsRegularAlong F) :
    (power2 (fiber4 C T q x) N).IsRegularAlong fun y => F (x, y) := by
  have hSlice := ((l.slice N _ (fiberPower C T q N) (finite_cover_fiber_power l hS N)).2 _
    (fiber_power_slice_discriminant_ne_zero hS hx)).2.2.1 F hF
  intro O σ hσ
  refine hSlice O (fun ζ => (x, σ ζ)) ⟨hσ.1, continuousOn_const.prodMk hσ.2.1, fun ζ hζ => ?_⟩
  refine ⟨⟨⟨hx, fun j => (hσ.2.2 ζ hζ).1 j⟩, ?_⟩, (hσ.2.2 ζ hζ).2⟩
  simp [fiberPower, Fin.succ_ne_zero]

theorem box_estimates_of_compatible_projection : FiberPowerIntegrationOfBoxEstimates := by
  intro l N B Y _ _ C T q hS
  exact ⟨finite_cover_fiber_power l hS N, fun G hG => fiber_power_mass_eq_iterated l hS N hG, fun x hx =>
    ⟨finite_cover_fiber l hS hx, finite_cover_power l (finite_cover_fiber l hS hx) N, fiber_power_slice_discriminant_ne_zero hS hx,
      fun F hF => holomorphic_restrict_fiber_power l hS hx hF, fun G hG => fiber_power_slice_mass_eq_tsum l hS hG x⟩⟩

end fiber_power_integration_of_box

theorem fiber_power_integration_of_box : FiberPowerIntegrationOfBoxEstimates := by
  exact fiber_power_integration_of_box.box_estimates_of_compatible_projection

end ArithmeticCore.MilnorWood2.FiltrationDifferentials
