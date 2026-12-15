/- Reading edition
Proves complex differentiability for determinants, local fiber lifts, and antisymmetrized
sections on fiber products of branched covers, relating product antisymmetrizations to
determinant powers to establish a family-level regularity result.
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

namespace fibered_antisym_det_regularity

theorem mass_congr3 {X : Type} {n : ℕ} (U : BranchedDomain X n) {g g' : X → ℝ≥0∞}
    (hg : ∀ x ∈ U.Ω, g x = g' x) : U.mass2 g = U.mass2 g' := by
  unfold BranchedDomain.mass2
  congr 1
  funext ξ
  exact tsum_congr fun x => hg x.1 x.2.1

theorem mass_mono {X : Type} {n : ℕ} (U : BranchedDomain X n) {g g' : X → ℝ≥0∞}
    (hg : ∀ x ∈ U.Ω, g x ≤ g' x) : U.mass2 g ≤ U.mass2 g' := by
  unfold BranchedDomain.mass2
  exact lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => hg x.1 x.2.1

theorem mass_const_mul {X : Type} {n : ℕ} (U : BranchedDomain X n) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (g : X → ℝ≥0∞) : U.mass2 (fun x => c * g x) = c * U.mass2 g := by
  unfold BranchedDomain.mass2
  simp_rw [ENNReal.tsum_mul_left]
  exact lintegral_const_mul' c _ hc

theorem mass_mul_const {X : Type} {n : ℕ} (U : BranchedDomain X n) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (g : X → ℝ≥0∞) : U.mass2 (fun x => g x * c) = U.mass2 g * c := by
  rw [mul_comm, ← mass_const_mul U c hc]
  congr 1
  funext x
  exact mul_comm _ _

theorem differentiableAt_finset_prod {m : ℕ} {ι : Type} (s : Finset ι) {f : ι → ComplexVec m → ℂ} {w₀ : ComplexVec m}
    (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) w₀) :
    DifferentiableAt ℂ (fun w => ∏ i ∈ s, f i w) w₀ := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp
  · intro a s ha ih hf
    simp only [Finset.prod_insert ha]
    exact (hf a (by simp)).mul (ih fun i hi => hf i (by simp [hi]))

theorem differentiableAt_finset_sum {m : ℕ} {ι : Type} (s : Finset ι) {f : ι → ComplexVec m → ℂ} {w₀ : ComplexVec m}
    (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) w₀) :
    DifferentiableAt ℂ (fun w => ∑ i ∈ s, f i w) w₀ :=
  DifferentiableAt.fun_sum hf

theorem differentiableAt_pair_coords {m : ℕ} (a b : Fin m) (w₀ : ComplexVec m) :
    DifferentiableAt ℂ (fun w : ComplexVec m => (![w a, w b] : ComplexVec 2)) w₀ := by
  refine differentiableAt_pi.2 fun i => ?_
  fin_cases i
  · exact differentiableAt_apply (𝕜 := ℂ) a w₀
  · exact differentiableAt_apply (𝕜 := ℂ) b w₀

theorem differentiableAt_pair_const (c : ℂ) (w₀ : ComplexVec 1) :
    DifferentiableAt ℂ (fun w : ComplexVec 1 => (![w 0, c] : ComplexVec 2)) w₀ := by
  refine differentiableAt_pi.2 fun i => ?_
  fin_cases i
  · exact differentiableAt_apply (𝕜 := ℂ) (0 : Fin 1) w₀
  · exact differentiableAt_const c

theorem differentiableAt_matrix_det {g : ℕ} {M : ComplexVec 1 → Matrix (Fin g) (Fin g) ℂ} {w₀ : ComplexVec 1}
    (hM : ∀ i j, DifferentiableAt ℂ (fun w => M w i j) w₀) :
    DifferentiableAt ℂ (fun w => (M w).det) w₀ := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact differentiableAt_finset_sum _ fun s _ =>
    (differentiableAt_const _).mul (differentiableAt_finset_prod _ fun i _ => hM _ _)

def evalMatrixDet {Y : Type} {g : ℕ} (h : Fin g → Y → ℂ) (y : Fin g → Y) : ℂ :=
  (Matrix.of fun i j => h i (y j)).det

theorem continuousOn_enorm_sq_mul_ofReal {X : Type} [TopologicalSpace X] {s : Set X} {F : X → ℂ} {r : X → ℝ}
    (hF : ContinuousOn F s) (hr : ContinuousOn r s) :
    ContinuousOn (fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal (r z)) s := by
  have he : (fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal (r z)) =
      fun z => ((‖F z‖₊ ^ 2 * (r z).toNNReal : NNReal) : ℝ≥0∞) := by
    funext z
    simp [ENNReal.ofReal, enorm_eq_nnnorm]
  rw [he]
  exact ENNReal.continuous_coe.comp_continuousOn
    (((continuous_nnnorm.comp_continuousOn hF).pow 2).mul
      (continuous_real_toNNReal.comp_continuousOn hr))

theorem exists_local_section_at (hLocalSections : BranchedDomainBasicProperties) {X : Type} [TopologicalSpace X] {n : ℕ}
    {U : BranchedDomain X n} (hU : U.IsFiniteCover) {x : X} (hx : x ∈ U.Ω) :
    ∃ O σ, U.IsLocalSection O σ ∧ U.p x ∈ O ∧ σ (U.p x) = x := by
  obtain ⟨-, -, -, -, h5, -, -, -⟩ := hLocalSections n X U hU
  have h0 : U.IsRegularAlong fun _ => 0 := fun O σ _ => differentiableOn_const (0 : ℂ)
  obtain ⟨O, σ, h1, h2, h3, -⟩ := (h5 _).1 h0 x hx
  exact ⟨O, σ, h1, h2, h3⟩

theorem differentiableAt_comp_lift (hLocalSections : BranchedDomainBasicProperties) {X : Type} [TopologicalSpace X] {n m : ℕ} {U : BranchedDomain X n}
    (hU : U.IsFiniteCover) {f : X → ℂ} (hf : U.IsRegularAlong f) {ρ : ComplexVec m → X} {A : ComplexVec m → ComplexVec n}
    {w₀ : ComplexVec m} (hρ : ContinuousAt ρ w₀) (hA : DifferentiableAt ℂ A w₀)
    (hEventually61 : ∀ᶠ w in 𝓝 w₀, ρ w ∈ U.Ω ∧ U.p (ρ w) = A w) :
    DifferentiableAt ℂ (fun w => f (ρ w)) w₀ := by
  obtain ⟨-, -, -, h4, h5, -, -, -⟩ := hLocalSections n X U hU
  have hx : ρ w₀ ∈ U.Ω := hEventually61.self_of_nhds.1
  obtain ⟨O, σ, hσ, hxMemO, hSectionEq5, hd⟩ := (h5 f).1 hf (ρ w₀) hx
  have hAEq : A w₀ = U.p (ρ w₀) := hEventually61.self_of_nhds.2.symm
  have ht : Tendsto ρ (𝓝 w₀) (𝓝[U.Ω] (ρ w₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨hρ, hEventually61.mono fun w hw => hw.1⟩
  have hSigmaLeftInv : ∀ᶠ x in 𝓝[U.Ω] (ρ w₀), σ (U.p x) = x := by
    have := h4 O σ hσ _ hxMemO
    rwa [hSectionEq5] at this
  have hDiffComp : DifferentiableAt ℂ (f ∘ σ) (A w₀) := by
    rw [hAEq]
    exact hd.differentiableAt (hσ.1.mem_nhds hxMemO)
  refine (hDiffComp.comp w₀ hA).congr_of_eventuallyEq ?_
  filter_upwards [ht.eventually hSigmaLeftInv, hEventually61] with w h1 h2
  simp only [Function.comp_apply]
  rw [← h2.2, h1]

theorem exists_local_lift_fixed_second_coord (hLocalSections : BranchedDomainBasicProperties) {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    {C : BranchedDomain B 1} {T : BranchedDomain Y 2} {q : Y → B} (hS : IsFiberedCover C T q)
    {O : Set (ComplexVec 1)} {σ : ComplexVec 1 → B} (hσ : C.IsLocalSection O σ) {w₀ : ComplexVec 1} (hw₀ : w₀ ∈ O)
    {y₁ : Y} (hy₁ : y₁ ∈ T.Ω) (hq : q y₁ = σ w₀) :
    ∃ τ : ComplexVec 1 → Y, τ w₀ = y₁ ∧ ContinuousAt τ w₀ ∧
      ∀ᶠ w in 𝓝 w₀, τ w ∈ T.Ω ∧ q (τ w) = σ w ∧ T.p (τ w) = ![w 0, T.p y₁ 1] := by
  obtain ⟨hC, hT, hqc, hSliceProp2, -⟩ := hS
  obtain ⟨O', τ', hτ', hSectionLocal, hTauEq⟩ := exists_local_section_at hLocalSections hT hy₁
  obtain ⟨-, -, -, h4, -, -, -, -⟩ := hLocalSections 1 B C hC
  have hProjSigma : C.p (σ w₀) = w₀ := (hσ.2.2 w₀ hw₀).2
  let L : ComplexVec 1 → ComplexVec 2 := fun w => ![w 0, T.p y₁ 1]
  have hLc : Continuous L := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_apply 0
    · exact continuous_const
  have hLEq : L w₀ = T.p y₁ := by
    funext i
    fin_cases i
    · show w₀ 0 = T.p y₁ 0
      rw [(hSliceProp2 y₁ hy₁).2, hq, hProjSigma]
    · rfl
  have hOMemNhds : O' ∈ 𝓝 (L w₀) := hτ'.1.mem_nhds (hLEq ▸ hSectionLocal)
  have hEventually61 : ∀ᶠ w in 𝓝 w₀, L w ∈ O' := hLc.continuousAt.preimage_mem_nhds hOMemNhds
  have hTauLCont : ContinuousAt (fun w => τ' (L w)) w₀ :=
    (hτ'.2.1.continuousAt hOMemNhds).comp hLc.continuousAt
  have hTauLEq : τ' (L w₀) = y₁ := by rw [hLEq, hTauEq]
  have hEventuallySection : ∀ᶠ w in 𝓝 w₀, τ' (L w) ∈ T.Ω ∧ T.p (τ' (L w)) = L w :=
    hEventually61.mono fun w hw => hτ'.2.2 _ hw
  have hTendsto : Tendsto (fun w => τ' (L w)) (𝓝 w₀) (𝓝 y₁) := by
    rw [← hTauLEq]
    exact hTauLCont
  have h1 : Tendsto (fun w => τ' (L w)) (𝓝 w₀) (𝓝[T.Ω] y₁) :=
    tendsto_nhdsWithin_iff.2 ⟨hTendsto, hEventuallySection.mono fun w hw => hw.1⟩
  have ht : Tendsto (fun w => q (τ' (L w))) (𝓝 w₀) (𝓝[C.Ω] (σ w₀)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hEventuallySection.mono fun w hw => (hSliceProp2 _ hw.1).1⟩
    rw [← hq]
    exact (hqc y₁ hy₁).tendsto.comp h1
  refine ⟨fun w => τ' (L w), hTauLEq, hTauLCont, ?_⟩
  filter_upwards [hEventuallySection, ht.eventually (h4 O σ hσ w₀ hw₀)] with w hw hw'
  refine ⟨hw.1, ?_, hw.2⟩
  have hp : C.p (q (τ' (L w))) = w := by
    funext i
    rw [Fin.fin_one_eq_zero i, ← (hSliceProp2 _ hw.1).2, hw.2]
    rfl
  rw [← hw', hp]

theorem exists_tuple_fiber_lift (hLocalSections : BranchedDomainBasicProperties) {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    {C : BranchedDomain B 1} {T : BranchedDomain Y 2} {q : Y → B} (hS : IsFiberedCover C T q)
    {O : Set (ComplexVec 1)} {σ : ComplexVec 1 → B} (hσ : C.IsLocalSection O σ) {w₀ : ComplexVec 1} (hw₀ : w₀ ∈ O)
    {ι : Type} [Finite ι] {y : ι → Y} (hy : ∀ j, y j ∈ T.Ω ∧ q (y j) = σ w₀) :
    ∃ fiberMap2 : ComplexVec 1 → ι → Y, fiberMap2 w₀ = y ∧ ContinuousAt fiberMap2 w₀ ∧ ∀ᶠ w in 𝓝 w₀, ∀ j,
      fiberMap2 w j ∈ T.Ω ∧ q (fiberMap2 w j) = σ w ∧ T.p (fiberMap2 w j) = ![w 0, T.p (y j) 1] := by
  choose τ h1 h2 h3 using fun j => exists_local_lift_fixed_second_coord hLocalSections hS hσ hw₀ (hy j).1 (hy j).2
  exact ⟨fun w j => τ j w, funext h1, continuousAt_pi.2 h2, eventually_all.2 h3⟩

theorem differentiableAt_fiberProd_comp (hLocalSections : BranchedDomainBasicProperties) {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    {C : BranchedDomain B 1} {T : BranchedDomain Y 2} {q : Y → B} {N : ℕ}
    (hP : (fiberPower C T q N).IsFiniteCover) {F : B × (Fin N → Y) → ℂ}
    (hF : (fiberPower C T q N).IsRegularAlong F) {O : Set (ComplexVec 1)} {σ : ComplexVec 1 → B}
    (hσ : C.IsLocalSection O σ) {w₀ : ComplexVec 1} (hw₀ : w₀ ∈ O) {fiberMap2 : ComplexVec 1 → Fin N → Y}
    {c : Fin N → ℂ} (hc : ContinuousAt fiberMap2 w₀)
    (hEventually61 : ∀ᶠ w in 𝓝 w₀, ∀ j, fiberMap2 w j ∈ T.Ω ∧ q (fiberMap2 w j) = σ w ∧ T.p (fiberMap2 w j) 1 = c j) :
    DifferentiableAt ℂ (fun w => F (σ w, fiberMap2 w)) w₀ := by
  have hO : O ∈ 𝓝 w₀ := hσ.1.mem_nhds hw₀
  refine differentiableAt_comp_lift hLocalSections hP hF (ρ := fun w => (σ w, fiberMap2 w))
    (A := fun w => (Fin.cons (w 0) c : ComplexVec (N + 1)))
    ((hσ.2.1.continuousAt hO).prodMk hc) ?_ ?_
  · refine differentiableAt_pi.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using differentiableAt_apply (𝕜 := ℂ) (0 : Fin 1) w₀
    · simpa using differentiableAt_const (c j)
  · filter_upwards [hEventually61, hO] with w h1 h2
    obtain ⟨h3, h4⟩ := hσ.2.2 w h2
    refine ⟨⟨h3, fun j => ⟨(h1 j).1, (h1 j).2.1⟩⟩, ?_⟩
    show (Fin.cons (C.p (σ w) 0) fun j => T.p (fiberMap2 w j) 1 : ComplexVec (N + 1)) = Fin.cons (w 0) c
    rw [h4]
    congr 1
    funext j
    exact (h1 j).2.2

theorem differentiableAt_antisym_fiberProd (hLocalSections : BranchedDomainBasicProperties) {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    {C : BranchedDomain B 1} {T : BranchedDomain Y 2} {q : Y → B} {g l : ℕ}
    (hP : (fiberPower C T q (l * g)).IsFiniteCover) {F : B × (Fin (l * g) → Y) → ℂ}
    (hF : (fiberPower C T q (l * g)).IsRegularAlong F) {O : Set (ComplexVec 1)} {σ : ComplexVec 1 → B}
    (hσ : C.IsLocalSection O σ) {w₀ : ComplexVec 1} (hw₀ : w₀ ∈ O) {fiberMap2 : ComplexVec 1 → Fin g → Y}
    {c : Fin g → ℂ} (hc : ContinuousAt fiberMap2 w₀)
    (hEventually61 : ∀ᶠ w in 𝓝 w₀, ∀ j, fiberMap2 w j ∈ T.Ω ∧ q (fiberMap2 w j) = σ w ∧ T.p (fiberMap2 w j) 1 = c j) :
    DifferentiableAt ℂ (fun w => blockAlternation (l := l) (fun z => F (σ w, z)) (fiberMap2 w)) w₀ := by
  unfold blockAlternation
  refine differentiableAt_finset_sum _ fun s _ => DifferentiableAt.const_mul ?_ _
  exact differentiableAt_fiberProd_comp hLocalSections hP hF hσ hw₀
    (fiberMap2 := fun w j => fiberMap2 w (s (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))
    (c := fun j => c (s (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))
    (continuousAt_pi.2 fun j => continuousAt_pi.1 hc _) (hEventually61.mono fun w hw j => hw _)

theorem differentiableAt_evalMatrixDet_comp (hLocalSections : BranchedDomainBasicProperties) {Y : Type} [TopologicalSpace Y] {T : BranchedDomain Y 2}
    (hT : T.IsFiniteCover) {g : ℕ} {h : Fin g → Y → ℂ} (hh : ∀ i, T.IsRegularAlong (h i))
    {fiberMap2 : ComplexVec 1 → Fin g → Y} {c : Fin g → ℂ} {w₀ : ComplexVec 1} (hc : ContinuousAt fiberMap2 w₀)
    (hEventually61 : ∀ᶠ w in 𝓝 w₀, ∀ j, fiberMap2 w j ∈ T.Ω ∧ T.p (fiberMap2 w j) = ![w 0, c j]) :
    DifferentiableAt ℂ (fun w => evalMatrixDet h (fiberMap2 w)) w₀ :=
  differentiableAt_matrix_det (M := fun w => Matrix.of fun i j => h i (fiberMap2 w j)) fun i j =>
    differentiableAt_comp_lift hLocalSections hT (hh i) (continuousAt_pi.1 hc j) (differentiableAt_pair_const (c j) w₀)
      (hEventually61.mono fun w hw => hw j)

theorem antisym_prod_eq_evalMatrixDet_pow {Y : Type} {g l : ℕ} (h : Fin g → Y → ℂ) (y : Fin g → Y) :
    blockAlternation (l := l) (fun z : Fin (l * g) → Y => ∏ j, h (finProdFinEquiv.symm j).2 (z j)) y =
      evalMatrixDet h y ^ l := by
  unfold blockAlternation evalMatrixDet
  have key : ∀ s : Fin l → Equiv.Perm (Fin g),
      (∏ j : Fin (l * g), h (finProdFinEquiv.symm j).2
        (y (s (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))) =
        ∏ m, ∏ i, h i (y (s m i)) := by
    intro s
    rw [Equiv.prod_comp finProdFinEquiv.symm (fun p => h p.2 (y (s p.1 p.2))),
      Fintype.prod_prod_type]
  simp_rw [key, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (m : Fin l) (τ : Equiv.Perm (Fin g)) =>
    (Equiv.Perm.sign τ : ℂ) * ∏ i, h i (y (τ i)))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Matrix.det_transpose,
    Matrix.det_apply]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

end fibered_antisym_det_regularity

theorem fibered_antisym_det_regularity : DeterminantExtensionOfAlternation := by
  intro hL hLAux hPL hAB g l B Y _ _ C T q h H hS hh hbasis t
  classical
  have hLocalSections := hL.hAddition3
  have hSlice := hL.slice
  have hC := hS.1
  have hT := hS.2.1
  have hSliceProp2 := hS.2.2.2.1
  obtain ⟨hP, hPLAux, hPx⟩ := hPL (l * g) B Y C T q hS
  by_cases hNonzero : (C.stableLead t).Nonempty
  swap
  · refine ⟨fun _ => 0, fun O σ _ => differentiableOn_const (0 : ℂ),
      fun x hx => absurd ⟨x, hx⟩ hNonzero, ?_⟩
    simp [BranchedDomain.mass2]
  obtain ⟨x₀, hxZeroMem, hxZeroSpec⟩ := hNonzero
  obtain ⟨-, -, hPointAux, -, hLogSum⟩ := hPx x₀ hxZeroMem
  set P := fiberPower C T q (l * g) with hPDef12
  set S := P.slice (Pi.single 0 (C.p x₀ 0)) with hS4
  let prodFunction : B × (Fin (l * g) → Y) → ℂ := fun z => ∏ j, h (finProdFinEquiv.symm j).2 (z.2 j)
  let f : B × (Fin (l * g) → Y) → ℂ := fun z => if z ∈ S.Ω then prodFunction z else 0
  have hHolo : P.IsRegularAlong prodFunction := by
    intro O σ hσ w hw
    have hO : O ∈ 𝓝 w := hσ.1.mem_nhds hw
    refine DifferentiableAt.differentiableWithinAt ?_
    show DifferentiableAt ℂ (fun w => ∏ j, h (finProdFinEquiv.symm j).2 ((σ w).2 j)) w
    refine fibered_antisym_det_regularity.differentiableAt_finset_prod _ fun j _ => ?_
    refine fibered_antisym_det_regularity.differentiableAt_comp_lift hLocalSections hT (hh _) (ρ := fun w => (σ w).2 j)
      (A := fun w => ![w 0, w j.succ])
      ((continuous_apply j).continuousAt.comp
        (continuous_snd.continuousAt.comp (hσ.2.1.continuousAt hO)))
      (fibered_antisym_det_regularity.differentiableAt_pair_coords 0 j.succ w) ?_
    filter_upwards [hO] with v hWitness
    obtain ⟨⟨-, h2⟩, h3⟩ := hσ.2.2 v hWitness
    have hFirstCoord : C.p (σ v).1 0 = v 0 := by simpa [hPDef12, fiberPower] using congrFun h3 0
    have h3s : T.p ((σ v).2 j) 1 = v j.succ := by
      simpa [hPDef12, fiberPower] using congrFun h3 j.succ
    refine ⟨(h2 j).1, ?_⟩
    funext i
    fin_cases i
    · show T.p ((σ v).2 j) 0 = v 0
      rw [(hSliceProp2 _ (h2 j).1).2, (h2 j).2, hFirstCoord]
    · exact h3s
  have hCont : ContinuousOn prodFunction P.Ω := (hLocalSections _ _ P hP).2.2.2.2.2.1 prodFunction hHolo
  have hHoloF : S.IsRegularAlong f := by
    intro O σ hσ
    refine (((hSlice _ _ P hP).2 _ hPointAux).2.2.1 prodFunction hHolo O σ hσ).congr fun w hw => ?_
    have hm : σ w ∈ S.Ω := (hσ.2.2 w hw).1
    simp only [Function.comp_apply, f, if_pos hm]
  have hfm : S.mass2 (fun z => ‖f z‖ₑ ^ 2) < ⊤ := by
    rw [fibered_antisym_det_regularity.mass_congr3 S (g' := fun z => ‖prodFunction z‖ₑ ^ 2)
      fun z hz => by simp only [f, if_pos hz]]
    rw [hLogSum (fun z => ‖prodFunction z‖ₑ ^ 2) ((ENNReal.continuous_pow 2).comp_continuousOn
      (continuous_enorm.comp_continuousOn hCont))]
    have hfin : (C.stableLead (C.p x₀)).Finite := hC.2.2.2 _
    have := hfin.to_subtype
    have := Fintype.ofFinite (C.stableLead (C.p x₀))
    rw [tsum_fintype]
    refine ENNReal.sum_lt_top.2 fun x' _ => ?_
    exact (hAB g l Y (fiber4 C T q x'.1) h (H x'.1) (hPx x'.1 x'.2.1).1
      (hbasis x'.1 x'.2.1)).2.1
  have hfMem3 : f ∈ S.bergmanSpaceWithPotential 0 := by
    refine ⟨hHoloF, fun z hz => by simp only [f, if_neg hz], ?_⟩
    simpa using hfm
  obtain ⟨F, hFMem2, hFf⟩ := hLAux (l * g) _ P (C.p x₀ 0) hP hPointAux f hfMem3
  obtain ⟨hFMem, -, hFEq⟩ := hFMem2
  have hFc : ContinuousOn F P.Ω := (hLocalSections _ _ P hP).2.2.2.2.2.1 F hFMem
  let wt : B → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (Real.exp (-(2 * Real.log (1 + ‖C.p x 0‖ ^ 2))))
  let m : B → ℝ≥0∞ := fun x =>
    (power2 (fiber4 C T q x) (l * g)).mass2 fun y => ‖F (x, y)‖ₑ ^ 2
  have hWtNe : ∀ x, wt x ≠ 0 := fun x => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hWeightNeTop : ∀ x, wt x ≠ ⊤ := fun x => ENNReal.ofReal_ne_top
  have hk : C.mass2 (fun x => m x * wt x) < ⊤ := by
    have hG : ContinuousOn (fun z => ‖F z‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-(2 * Real.log (1 + ‖P.p z 0‖ ^ 2))))) P.Ω := by
      refine fibered_antisym_det_regularity.continuousOn_enorm_sq_mul_ofReal hFc ?_
      have hp : ContinuousOn (fun z => P.p z 0) P.Ω :=
        (continuous_apply 0).comp_continuousOn (hLocalSections _ _ P hP).1
      refine Real.continuous_exp.comp_continuousOn (ContinuousOn.neg (continuousOn_const.mul ?_))
      refine ContinuousOn.log
        (continuousOn_const.add ((continuous_norm.comp_continuousOn hp).pow 2)) ?_
      intro z _
      positivity
    have h1 := hPLAux _ hG
    calc C.mass2 (fun x => m x * wt x) = P.mass2 (fun z => ‖F z‖ₑ ^ 2 *
          ENNReal.ofReal (Real.exp (-(2 * Real.log (1 + ‖P.p z 0‖ ^ 2))))) := by
          rw [h1]
          congr 1
          funext x
          rw [← fibered_antisym_det_regularity.mass_mul_const _ _ (hWeightNeTop x)]
          congr 1
      _ < ⊤ := hFEq
  have K1 : ∀ x ∈ C.Ω, m x < ⊤ → ∃ limitValue2 : ℂ, (∀ y : Fin g → Y,
      (∀ j, y j ∈ (fiber4 C T q x).Ω) →
        blockAlternation (l := l) (fun z => F (x, z)) y = limitValue2 * fibered_antisym_det_regularity.evalMatrixDet h y ^ l) ∧
      ENNReal.ofReal (‖limitValue2‖ ^ 2 * (H x).det.re ^ l) ≤ g.factorial ^ l * m x := by
    intro x hx hm
    obtain ⟨hFs, -, -, hFiberAux, -⟩ := hPx x hx
    obtain ⟨-, -, h3⟩ := hAB g l Y (fiber4 C T q x) h (H x) hFs (hbasis x hx)
    obtain ⟨limitValue2, h4, h5⟩ := h3 (fun z => F (x, z)) (hFiberAux F hFMem) hm
    exact ⟨limitValue2, h4, h5⟩
  have hFiberInj : ∀ x ∈ C.Ω, ∀ y y' : Fin g → Y, (∀ j, y j ∈ (fiber4 C T q x).Ω) →
      (∀ j, y' j ∈ (fiber4 C T q x).Ω) →
      blockAlternation (l := l) (fun z => F (x, z)) y * fibered_antisym_det_regularity.evalMatrixDet h y' ^ l =
        blockAlternation (l := l) (fun z => F (x, z)) y' * fibered_antisym_det_regularity.evalMatrixDet h y ^ l := by
    intro x hx y y' hy hy'
    obtain ⟨O, σ, hσ, hxMemO2, hSectionEq5⟩ := fibered_antisym_det_regularity.exists_local_section_at hLocalSections hC hx
    obtain ⟨fiberMap2, hCoordMem8, hCoordAux10, hCoordSpec8⟩ := fibered_antisym_det_regularity.exists_tuple_fiber_lift hLocalSections hS hσ hxMemO2 (y := y)
      fun j => ⟨(hy j).1, (hy j).2.trans hSectionEq5.symm⟩
    obtain ⟨coordFunctionPrime, hCoordPrimeMem, hCoordPrimeAux, hCoordPrimeSpec⟩ := fibered_antisym_det_regularity.exists_tuple_fiber_lift hLocalSections hS hσ hxMemO2 (y := y')
      fun j => ⟨(hy' j).1, (hy' j).2.trans hSectionEq5.symm⟩
    have e1 : ∀ᶠ w in 𝓝 (C.p x), ∀ j, fiberMap2 w j ∈ T.Ω ∧ q (fiberMap2 w j) = σ w ∧
        T.p (fiberMap2 w j) 1 = T.p (y j) 1 :=
      hCoordSpec8.mono fun w hw j => ⟨(hw j).1, (hw j).2.1, by simp [(hw j).2.2]⟩
    have hCoordEventually : ∀ᶠ w in 𝓝 (C.p x), ∀ j, coordFunctionPrime w j ∈ T.Ω ∧ q (coordFunctionPrime w j) = σ w ∧
        T.p (coordFunctionPrime w j) 1 = T.p (y' j) 1 :=
      hCoordPrimeSpec.mono fun w hw j => ⟨(hw j).1, (hw j).2.1, by simp [(hw j).2.2]⟩
    have d1 := fibered_antisym_det_regularity.differentiableAt_antisym_fiberProd hLocalSections hP hFMem hσ hxMemO2 hCoordAux10 e1
    have hPolyAux := fibered_antisym_det_regularity.differentiableAt_antisym_fiberProd hLocalSections hP hFMem hσ hxMemO2 hCoordPrimeAux hCoordEventually
    have d2 := fibered_antisym_det_regularity.differentiableAt_evalMatrixDet_comp hLocalSections hT hh hCoordAux10
      (hCoordSpec8.mono fun w hw j => ⟨(hw j).1, (hw j).2.2⟩)
    have hCoordAux := fibered_antisym_det_regularity.differentiableAt_evalMatrixDet_comp hLocalSections hT hh hCoordPrimeAux
      (hCoordPrimeSpec.mono fun w hw j => ⟨(hw j).1, (hw j).2.2⟩)
    have hΦ := (d1.mul (hCoordAux.pow l)).sub (hPolyAux.mul (d2.pow l))
    by_contra hNonzero
    have h0 : blockAlternation (l := l) (fun z => F (σ (C.p x), z)) (fiberMap2 (C.p x)) *
        fibered_antisym_det_regularity.evalMatrixDet h (coordFunctionPrime (C.p x)) ^ l -
        blockAlternation (l := l) (fun z => F (σ (C.p x), z)) (coordFunctionPrime (C.p x)) *
        fibered_antisym_det_regularity.evalMatrixDet h (fiberMap2 (C.p x)) ^ l ≠ 0 := by
      rw [hSectionEq5, hCoordMem8, hCoordPrimeMem]
      exact sub_ne_zero.2 hNonzero
    have hEventually61 := hΦ.continuousAt.eventually_ne h0
    have hSumTop : ∀ᶠ w in 𝓝 (C.p x), ∑' x' : C.stableLead w, m x' * wt x' = ⊤ := by
      filter_upwards [hEventually61, hCoordSpec8, hCoordPrimeSpec, hσ.1.mem_nhds hxMemO2] with w hw h1 h2 h3
      obtain ⟨h4, h5⟩ := hσ.2.2 w h3
      have hmem : σ w ∈ C.stableLead w := ⟨h4, h5⟩
      refine eq_top_iff.2 (le_trans ?_ (ENNReal.le_tsum (⟨σ w, hmem⟩ : C.stableLead w)))
      show ⊤ ≤ m (σ w) * wt (σ w)
      by_cases hm : m (σ w) = ⊤
      · rw [hm, ENNReal.top_mul (hWtNe _)]
      · exfalso
        obtain ⟨limitValue2, hLimitEq3, -⟩ := K1 (σ w) h4 (lt_top_iff_ne_top.2 hm)
        apply hw
        simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
        rw [hLimitEq3 _ fun j => ⟨(h1 j).1, (h1 j).2.1⟩, hLimitEq3 _ fun j => ⟨(h2 j).1, (h2 j).2.1⟩]
        ring
    obtain ⟨V, hVSub, hVo, hxV⟩ := _root_.mem_nhds_iff.1 hSumTop
    have hpos : 0 < volume V := hVo.measure_pos volume ⟨_, hxV⟩
    have htop : C.mass2 (fun x => m x * wt x) = ⊤ := by
      refine eq_top_iff.2 ?_
      calc (⊤ : ℝ≥0∞) = ∫⁻ w, V.indicator (fun _ => ⊤) w := by
            rw [lintegral_indicator_const hVo.measurableSet, ENNReal.top_mul hpos.ne']
        _ ≤ C.mass2 (fun x => m x * wt x) := by
            unfold BranchedDomain.mass2
            refine lintegral_mono fun w => ?_
            by_cases hw : w ∈ V
            · rw [Set.indicator_of_mem hw]
              exact (hVSub hw).ge
            · rw [Set.indicator_of_notMem hw]
              exact bot_le
    exact hk.ne htop
  have hFiberExists : ∀ x ∈ C.Ω, ∃ y : Fin g → Y, (∀ j, y j ∈ (fiber4 C T q x).Ω) ∧
      fibered_antisym_det_regularity.evalMatrixDet h y ≠ 0 := fun x hx =>
    (hAB g l Y (fiber4 C T q x) h (H x) (hPx x hx).1 (hbasis x hx)).1
  have hExistsXi : ∃ ξ : B → ℂ, ∀ x ∈ C.Ω, ∀ y : Fin g → Y, (∀ j, y j ∈ (fiber4 C T q x).Ω) →
      fibered_antisym_det_regularity.evalMatrixDet h y ≠ 0 →
        ξ x = blockAlternation (l := l) (fun z => F (x, z)) y / fibered_antisym_det_regularity.evalMatrixDet h y ^ l := by
    refine ⟨fun x => if hx : ∃ y : Fin g → Y, (∀ j, y j ∈ (fiber4 C T q x).Ω) ∧
      fibered_antisym_det_regularity.evalMatrixDet h y ≠ 0 then blockAlternation (l := l) (fun z => F (x, z)) hx.choose /
        fibered_antisym_det_regularity.evalMatrixDet h hx.choose ^ l else 0, fun x hx y hy hd => ?_⟩
    have he : ∃ y : Fin g → Y, (∀ j, y j ∈ (fiber4 C T q x).Ω) ∧
        fibered_antisym_det_regularity.evalMatrixDet h y ≠ 0 := ⟨y, hy, hd⟩
    simp only [dif_pos he]
    obtain ⟨h1, h2⟩ := he.choose_spec
    rw [div_eq_div_iff (pow_ne_zero _ h2) (pow_ne_zero _ hd)]
    exact hFiberInj x hx _ _ h1 hy
  obtain ⟨ξ, hξ⟩ := hExistsXi
  refine ⟨ξ, ?_, ?_, ?_⟩
  ·
    intro O σ hσ w₀ hw₀
    have hO : O ∈ 𝓝 w₀ := hσ.1.mem_nhds hw₀
    obtain ⟨hx, -⟩ := hσ.2.2 w₀ hw₀
    obtain ⟨y, hy, hd⟩ := hFiberExists _ hx
    obtain ⟨fiberMap2, hCoordMem8, hCoordAux10, hCoordSpec8⟩ := fibered_antisym_det_regularity.exists_tuple_fiber_lift hLocalSections hS hσ hw₀ (y := y)
      fun j => ⟨(hy j).1, (hy j).2⟩
    have e1 : ∀ᶠ w in 𝓝 w₀, ∀ j, fiberMap2 w j ∈ T.Ω ∧ q (fiberMap2 w j) = σ w ∧
        T.p (fiberMap2 w j) 1 = T.p (y j) 1 :=
      hCoordSpec8.mono fun w hw j => ⟨(hw j).1, (hw j).2.1, by simp [(hw j).2.2]⟩
    have hA := fibered_antisym_det_regularity.differentiableAt_antisym_fiberProd hLocalSections hP hFMem hσ hw₀ hCoordAux10 e1
    have hD := fibered_antisym_det_regularity.differentiableAt_evalMatrixDet_comp hLocalSections hT hh hCoordAux10
      (hCoordSpec8.mono fun w hw j => ⟨(hw j).1, (hw j).2.2⟩)
    have hDetNe : fibered_antisym_det_regularity.evalMatrixDet h (fiberMap2 w₀) ≠ 0 := by rw [hCoordMem8]; exact hd
    have hDiffPow : DifferentiableAt ℂ (fun w => fibered_antisym_det_regularity.evalMatrixDet h (fiberMap2 w) ^ l) w₀ :=
      hD.pow l
    have hx0 : fibered_antisym_det_regularity.evalMatrixDet h (fiberMap2 w₀) ^ l ≠ 0 := pow_ne_zero _ hDetNe
    have hR : DifferentiableAt ℂ (fun w => blockAlternation (l := l) (fun z => F (σ w, z)) (fiberMap2 w) /
        fibered_antisym_det_regularity.evalMatrixDet h (fiberMap2 w) ^ l) w₀ := by
      simp only [div_eq_mul_inv]
      exact hA.mul (hDiffPow.fun_inv hx0)
    refine (hR.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hO, hCoordSpec8, hD.continuousAt.eventually_ne hDetNe] with w hw h1 h2
    exact hξ _ (hσ.2.2 w hw).1 _ (fun j => ⟨(h1 j).1, (h1 j).2.1⟩) h2
  ·
    intro x hxt
    obtain ⟨hx, hxp⟩ := hxt
    obtain ⟨y, hy, hd⟩ := hFiberExists x hx
    rw [hξ x hx y hy hd]
    have hpx : C.p x = C.p x₀ := hxp.trans hxZeroSpec.symm
    have halt : blockAlternation (l := l) (fun z => F (x, z)) y = fibered_antisym_det_regularity.evalMatrixDet h y ^ l := by
      rw [← fibered_antisym_det_regularity.antisym_prod_eq_evalMatrixDet_pow h y]
      unfold blockAlternation
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      have hmem : (x, fun j => y (s (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))
          ∈ S.Ω := by
        refine ⟨⟨hx, fun j => ⟨(hy _).1, (hy _).2⟩⟩, ?_⟩
        simp [hPDef12, fiberPower, hpx]
      beta_reduce
      rw [hFf hmem]
      simp only [f, prodFunction, if_pos hmem]
    rw [halt, div_self (pow_ne_zero _ hd)]
  ·
    refine lt_of_le_of_lt (fibered_antisym_det_regularity.mass_mono C
      (g' := fun x => (g.factorial ^ l : ℝ≥0∞) * (m x * wt x)) ?_) ?_
    · intro x hx
      by_cases hm : m x = ⊤
      · rw [hm, ENNReal.top_mul (hWtNe x), ENNReal.mul_top (pow_ne_zero _ (by
          exact_mod_cast (Nat.factorial_pos g).ne'))]
        exact le_top
      · obtain ⟨limitValue2, hLimitEq3, hb⟩ := K1 x hx (lt_top_iff_ne_top.2 hm)
        obtain ⟨y, hy, hd⟩ := hFiberExists x hx
        have he : ξ x = limitValue2 := by
          rw [hξ x hx y hy hd, hLimitEq3 y hy, mul_div_assoc, div_self (pow_ne_zero _ hd), mul_one]
        rw [he, div_eq_mul_inv, ENNReal.ofReal_mul' (by positivity), ← mul_assoc]
        refine mul_le_mul' hb (le_of_eq ?_)
        have hb1 : 0 < 1 + ‖C.p x 0‖ ^ 2 := by positivity
        show ENNReal.ofReal ((1 + normSq2 (C.p x)) ^ 2)⁻¹ =
          ENNReal.ofReal (Real.exp (-(2 * Real.log (1 + ‖C.p x 0‖ ^ 2))))
        congr 1
        have hn : normSq2 (C.p x) = ‖C.p x 0‖ ^ 2 := by simp [normSq2]
        rw [hn, Real.exp_neg, show 2 * Real.log (1 + ‖C.p x 0‖ ^ 2) =
          Real.log ((1 + ‖C.p x 0‖ ^ 2) ^ 2) by rw [Real.log_pow]; norm_num,
          Real.exp_log (by positivity)]
    · rw [fibered_antisym_det_regularity.mass_const_mul C _ (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))]
      exact ENNReal.mul_lt_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)).lt_top hk

end ArithmeticCore.MilnorWood2.FiltrationDifferentials
