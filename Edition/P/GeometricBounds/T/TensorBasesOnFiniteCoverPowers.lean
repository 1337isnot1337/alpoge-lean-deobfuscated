/- Reading edition
Uses iterated integration and induction to show that tensor products of an orthonormal
fiber basis form an orthonormal spanning family for square-integrable holomorphic
functions on cover powers.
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

namespace tensor_basis_of_box_estimates

variable {Y : Type} [TopologicalSpace Y] {g : ℕ}

theorem mem_power_fiber_iff {F : BranchedDomain Y 1} {N : ℕ} {ξ : ComplexVec N} {y : Fin N → Y} :
    y ∈ (power2 F N).stableLead ξ ↔ ∀ j, y j ∈ F.Ω ∧ F.p (y j) 0 = ξ j := by
  simp only [BranchedDomain.stableLead, power2, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
    Set.mem_singleton_iff, funext_iff]
  exact ⟨fun h j => ⟨h.1 j, h.2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩

theorem const_fin_one_eq (ξ : ComplexVec 1) : (fun _ : Fin 1 => ξ 0) = ξ :=
  funext fun i => by rw [Subsingleton.elim i 0]

theorem mem_one_dim_fiber_iff {F : BranchedDomain Y 1} {t : ℂ} {x : Y} :
    x ∈ F.stableLead (fun _ => t) ↔ x ∈ F.Ω ∧ F.p x 0 = t := by
  simp only [BranchedDomain.stableLead, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, congrFun h2 0⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← const_fin_one_eq (F.p x), h2]⟩

theorem exists_local_inverse_section (l : BoxEstimates) {F : BranchedDomain Y 1} (hF : F.IsFiniteCover) {x : Y} (hx : x ∈ F.Ω) :
    ∃ O τ, F.IsLocalSection O τ ∧ F.p x ∈ O ∧ τ (F.p x) = x ∧
      ∀ᶠ x' in 𝓝[F.Ω] x, τ (F.p x') = x' := by
  obtain ⟨-, -, -, hRegular50, hEval, -⟩ := l.hAddition3 1 Y F hF
  obtain ⟨O, τ, hs, hO, hτ, -⟩ := (hEval 0).1 (fun O σ _ => differentiableOn_const 0) x hx
  refine ⟨O, τ, hs, hO, hτ, ?_⟩
  have := hRegular50 O τ hs (F.p x) hO
  rwa [hτ] at this

theorem local_section_cons {F : BranchedDomain Y 1} {N : ℕ} {domain6 : Set (ComplexVec 1)} {τ : ComplexVec 1 → Y}
    {O : Set (ComplexVec N)} {σ : ComplexVec N → Fin N → Y} (h₀ : F.IsLocalSection domain6 τ)
    (h : (power2 F N).IsLocalSection O σ) :
    (power2 F (N + 1)).IsLocalSection {ξ | (fun _ => ξ 0) ∈ domain6 ∧ Fin.tail ξ ∈ O}
      (fun ξ => Fin.cons (τ fun _ => ξ 0) (σ (Fin.tail ξ))) := by
  have hc0 : Continuous fun ξ : ComplexVec (N + 1) => (fun _ : Fin 1 => ξ 0) :=
    continuous_pi fun _ => continuous_apply 0
  have hct : Continuous fun ξ : ComplexVec (N + 1) => Fin.tail ξ :=
    continuous_pi fun j => continuous_apply j.succ
  refine ⟨(h₀.1.preimage hc0).inter (h.1.preimage hct), ?_, ?_⟩
  · refine continuousOn_pi.2 fun j => ?_
    refine Fin.cases ?_ (fun k => ?_) j
    · have := h₀.2.1.comp hc0.continuousOn
        (s := {ξ : ComplexVec (N + 1) | (fun _ => ξ 0) ∈ domain6 ∧ Fin.tail ξ ∈ O}) (fun ξ hξ => hξ.1)
      simpa [Function.comp_def] using this
    · simpa using (continuousOn_pi.1 (h.2.1.comp hct.continuousOn (fun ξ hξ => hξ.2))) k
  · intro ξ hξ
    have h0 := h₀.2.2 _ hξ.1
    have h1 := h.2.2 _ hξ.2
    simp only [power2, Set.mem_ofPred_eq] at h1 ⊢
    refine ⟨fun j => Fin.cases h0.1 (fun k => h1.1 k) j,
      funext fun j => Fin.cases ?_ (fun k => ?_) j⟩
    · simp [h0.2]
    · simpa [Fin.tail] using congrFun h1.2 k


theorem const_proj_zero_eq_proj (F : BranchedDomain Y 1) (x : Y) : (fun _ : Fin 1 => F.p x 0) = F.p x := const_fin_one_eq _

theorem continuousOn_power_proj (l : BoxEstimates) {F : BranchedDomain Y 1} (hF : F.IsFiniteCover) (N : ℕ) :
    ContinuousOn (power2 F N).p (power2 F N).Ω := by
  obtain ⟨hpc, -⟩ := l.hAddition3 1 Y F hF
  refine continuousOn_pi.2 fun j => ?_
  exact (continuous_apply 0).comp_continuousOn
    (hpc.comp (continuous_apply j).continuousOn fun y hy => hy j)

theorem exists_power_local_inverse_section (l : BoxEstimates) {F : BranchedDomain Y 1} (hF : F.IsFiniteCover) :
    ∀ (N : ℕ) (y : Fin N → Y), y ∈ (power2 F N).Ω → ∃ O σ, (power2 F N).IsLocalSection O σ ∧
      (power2 F N).p y ∈ O ∧ σ ((power2 F N).p y) = y ∧
      ∀ᶠ y' in 𝓝[(power2 F N).Ω] y, σ ((power2 F N).p y') = y'
  | 0, y, _ => ⟨univ, fun _ => y, ⟨isOpen_univ, continuousOn_const,
      fun _ _ => ⟨fun j => j.elim0, Subsingleton.elim _ _⟩⟩, trivial, rfl,
      Eventually.of_forall fun _ => Subsingleton.elim _ _⟩
  | N + 1, y, hy => by
    obtain ⟨domain6, τ, h₀, hOpen40, hτ, hChartSpec⟩ := exists_local_inverse_section l hF (hy 0)
    obtain ⟨O, σ, h, hO, hσ, hRegular50⟩ := exists_power_local_inverse_section l hF N (Fin.tail y) (fun j => hy j.succ)
    have hp0 : ∀ y' : Fin (N + 1) → Y, (fun _ : Fin 1 => (power2 F (N + 1)).p y' 0) = F.p (y' 0) :=
      fun y' => const_proj_zero_eq_proj F (y' 0)
    have hTailEq : ∀ y' : Fin (N + 1) → Y, Fin.tail ((power2 F (N + 1)).p y') =
      (power2 F N).p (Fin.tail y') := fun _ => rfl
    refine ⟨_, _, local_section_cons h₀ h, ⟨by rw [hp0]; exact hOpen40, by rw [hTailEq]; exact hO⟩, ?_, ?_⟩
    · simp only [hp0, hTailEq, hτ, hσ, Fin.cons_self_tail]
    · have t0 : Tendsto (fun y' : Fin (N + 1) → Y => y' 0) (𝓝[(power2 F (N + 1)).Ω] y)
          (𝓝[F.Ω] (y 0)) :=
        (continuous_apply 0).continuousWithinAt.tendsto_nhdsWithin fun y' hy' => hy' 0
      have tt : Tendsto (fun y' : Fin (N + 1) → Y => Fin.tail y') (𝓝[(power2 F (N + 1)).Ω] y)
          (𝓝[(power2 F N).Ω] (Fin.tail y)) :=
        (continuous_pi fun j => continuous_apply j.succ).continuousWithinAt.tendsto_nhdsWithin
          fun y' hy' j => hy' j.succ
      filter_upwards [t0.eventually hChartSpec, tt.eventually hRegular50] with y' h1 h2
      simp only [hp0, hTailEq, h1, h2, Fin.cons_self_tail]

theorem continuousOn_of_power_holomorphic (l : BoxEstimates) {F : BranchedDomain Y 1} (hF : F.IsFiniteCover) {N : ℕ}
    {G : (Fin N → Y) → ℂ} (hG : (power2 F N).IsRegularAlong G) : ContinuousOn G (power2 F N).Ω := by
  intro y hy
  obtain ⟨O, σ, hs, hO, hσ, hRegular50⟩ := exists_power_local_inverse_section l hF N y hy
  have hc : ContinuousAt (G ∘ σ) ((power2 F N).p y) :=
    (hG O σ hs).continuousOn.continuousAt (hs.1.mem_nhds hO)
  have := hc.comp_continuousWithinAt (continuousOn_power_proj l hF N y hy)
  refine this.congr_of_eventuallyEq (hRegular50.mono fun y' h => ?_) ?_
  · simp [h]
  · simp [hσ]

theorem holomorphic_finset_sum4 {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n} {ι : Type}
    (s : Finset ι) {f : ι → X → ℂ} (hf : ∀ i, U.IsRegularAlong (f i)) : U.IsRegularAlong fun x => ∑ i ∈ s, f i x :=
  fun O σ h => by
    have : (fun x => ∑ i ∈ s, f i x) ∘ σ = fun ξ => ∑ i ∈ s, (f i ∘ σ) ξ := rfl
    rw [this]; exact DifferentiableOn.fun_sum fun i _ => hf i O σ h

theorem holomorphic_mul {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n} {f g : X → ℂ}
    (hf : U.IsRegularAlong f) (hg : U.IsRegularAlong g) : U.IsRegularAlong fun x => f x * g x :=
  fun O σ h => (hf O σ h).mul (hg O σ h)

theorem holomorphic_const {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n} (c : ℂ) :
    U.IsRegularAlong fun _ => c := fun _ _ _ => differentiableOn_const c

theorem holomorphic_sub {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n} {f g : X → ℂ}
    (hf : U.IsRegularAlong f) (hg : U.IsRegularAlong g) : U.IsRegularAlong fun x => f x - g x :=
  fun O σ h => (hf O σ h).sub (hg O σ h)

theorem holomorphic_cons_fixed_tail (l : BoxEstimates) {F : BranchedDomain Y 1} (hF : F.IsFiniteCover) {N : ℕ}
    {G : (Fin (N + 1) → Y) → ℂ} (hG : (power2 F (N + 1)).IsRegularAlong G) {y' : Fin N → Y}
    (hy' : y' ∈ (power2 F N).Ω) : F.IsRegularAlong fun head2 => G (Fin.cons head2 y') := by
  intro domain6 τ h₀
  obtain ⟨O, σ, h, hO, hσ, -⟩ := exists_power_local_inverse_section l hF N y' hy'
  have hd := hG _ _ (local_section_cons h₀ h)
  let L : ComplexVec 1 → ComplexVec (N + 1) := fun ξ => Fin.cons (ξ 0) ((power2 F N).p y')
  have hL : Differentiable ℂ L := by
    refine differentiable_pi.2 fun j => Fin.cases ?_ (fun k => ?_) j
    · simpa [L] using differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin 1 => ℂ) 0
    · simp [L]
  refine (hd.comp hL.differentiableOn fun ξ hξ => ?_).congr fun ξ hξ => ?_
  · simp only [L, Set.mem_ofPred_eq, Fin.cons_zero, Fin.tail_cons, const_fin_one_eq]
    exact ⟨hξ, hO⟩
  · simp [L, const_fin_one_eq, hσ]

theorem holomorphic_cons_fixed_head (l : BoxEstimates) {F : BranchedDomain Y 1} (hF : F.IsFiniteCover) {N : ℕ}
    {G : (Fin (N + 1) → Y) → ℂ} (hG : (power2 F (N + 1)).IsRegularAlong G) {z : Y} (hz : z ∈ F.Ω) :
    (power2 F N).IsRegularAlong fun y' => G (Fin.cons z y') := by
  intro O σ h
  obtain ⟨domain6, τ, h₀, hOpen40, hτ, -⟩ := exists_local_inverse_section l hF hz
  have hd := hG _ _ (local_section_cons h₀ h)
  let L : ComplexVec N → ComplexVec (N + 1) := fun ξ => Fin.cons (F.p z 0) ξ
  have hL : Differentiable ℂ L := by
    refine differentiable_pi.2 fun j => Fin.cases ?_ (fun k => ?_) j
    · simp [L]
    · simpa [L] using differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin N => ℂ) k
  refine (hd.comp hL.differentiableOn fun ξ hξ => ?_).congr fun ξ hξ => ?_
  · simp only [L, Set.mem_ofPred_eq, Fin.cons_zero, Fin.tail_cons, const_proj_zero_eq_proj]
    exact ⟨hOpen40, hξ⟩
  · simp [L, const_proj_zero_eq_proj, hτ]


theorem finite_power_fiber {F : BranchedDomain Y 1} (hF : F.IsFiniteCover) (N : ℕ) (ξ : ComplexVec N) :
    ((power2 F N).stableLead ξ).Finite := by
  refine (Set.Finite.pi (t := fun j => F.stableLead (fun _ => ξ j)) fun j => hF.2.2.2 _).subset ?_
  intro y hy
  simp only [Set.mem_pi, Set.mem_univ, true_implies]
  intro j
  exact mem_one_dim_fiber_iff.2 (mem_power_fiber_iff.1 hy j)

theorem measurable_fiber_tsum3 (l : BoxEstimates) {F : BranchedDomain Y 1} (hF : F.IsFiniteCover) {f : Y → ℝ≥0∞}
    (hf : ContinuousOn f F.Ω) : Measurable fun ξ : ComplexVec 1 => ∑' x : F.stableLead ξ, f x := by
  obtain ⟨⟨-, -, -, hμ⟩, -⟩ := l.mass 1 Y F hF
  let _ : MeasurableSpace F.Ω := borel F.Ω
  have _ : BorelSpace F.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, h⟩ := hμ
  exact (h f hf.domRestrict.measurable).1

theorem measurable_power_fiber_tsum (l : BoxEstimates) {F : BranchedDomain Y 1} (hF : F.IsFiniteCover) (N : ℕ)
    {g : (Fin N → Y) → ℝ≥0∞} (hg : ContinuousOn g (power2 F N).Ω) :
    Measurable fun ξ : ComplexVec N => ∑' y : (power2 F N).stableLead ξ, g y := by
  classical
  obtain ⟨-, -, hconv, -⟩ := l.hAddition3 1 Y F hF
  set V : Set (ComplexVec N) := {ξ | ∀ j, MvPolynomial.eval (fun _ => ξ j) F.Δ ≠ 0} with hVDef
  have hD : IsOpen {η : ComplexVec 1 | MvPolynomial.eval η F.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval F.Δ) continuous_const
  have hcj : ∀ j : Fin N, Continuous fun ξ : ComplexVec N => (fun _ : Fin 1 => ξ j) :=
    fun j => continuous_pi fun _ => continuous_apply j
  have hV : IsOpen V := by
    have : V = ⋂ j, (fun ξ : ComplexVec N => (fun _ : Fin 1 => ξ j)) ⁻¹'
        {η : ComplexVec 1 | MvPolynomial.eval η F.Δ ≠ 0} := by
      ext ξ; simp [hVDef]
    rw [this]; exact isOpen_iInter_of_finite fun j => hD.preimage (hcj j)
  set Φ := fun ξ : ComplexVec N => ∑' y : (power2 F N).stableLead ξ, g y
  have hoff : ∀ ξ ∉ V, Φ ξ = 0 := by
    intro ξ hξ
    simp only [hVDef, Set.mem_ofPred_eq, not_forall, not_not] at hξ
    obtain ⟨j, hj⟩ := hξ
    refine ENNReal.tsum_eq_zero.2 fun y => absurd hj ?_
    have := mem_power_fiber_iff.1 y.2 j
    rw [← this.2, const_proj_zero_eq_proj]
    exact hF.2.1 _ this.1
  have hon : ContinuousOn Φ V := by
    refine continuousOn_of_locally_continuousOn fun ξ hξ => ?_
    have hr : ∀ j, ∃ r > 0, ball (fun _ : Fin 1 => ξ j) r ⊆
        {η : ComplexVec 1 | MvPolynomial.eval η F.Δ ≠ 0} :=
      fun j => Metric.isOpen_iff.1 hD _ (hξ j)
    choose r hr0 hBall7 using hr
    have hs : ∀ j, ∃ σ : Fin F.indexWeight → ComplexVec 1 → Y,
        (∀ i, F.IsLocalSection (ball (fun _ => ξ j) (r j)) (σ i)) ∧
        ∀ η ∈ ball (fun _ : Fin 1 => ξ j) (r j), BijOn (fun i => σ i η) univ (F.stableLead η) :=
      fun j => hconv _ isOpen_ball (convex_ball _ _) fun η hη => hBall7 j hη
    choose σ hσ hbij using hs
    set t : Set (ComplexVec N) := {η | ∀ j, (fun _ : Fin 1 => η j) ∈ ball (fun _ : Fin 1 => ξ j) (r j)}
      with htDef2
    have ht : IsOpen t := by
      have : t = ⋂ j, (fun η : ComplexVec N => (fun _ : Fin 1 => η j)) ⁻¹'
          ball (fun _ : Fin 1 => ξ j) (r j) := by
        ext η; simp [htDef2]
      rw [this]; exact isOpen_iInter_of_finite fun j => isOpen_ball.preimage (hcj j)
    have hMemBall : ξ ∈ t := fun j => mem_ball_self (hr0 j)
    refine ⟨t, ht, hMemBall, ?_⟩
    have heq : ∀ η ∈ t, Φ η = ∑ K : Fin N → Fin F.indexWeight,
        g (fun j => σ j (K j) (fun _ => η j)) := by
      intro η hη
      have hmem : ∀ K : Fin N → Fin F.indexWeight,
          (fun j => σ j (K j) (fun _ => η j)) ∈ (power2 F N).stableLead η := by
        intro K
        refine mem_power_fiber_iff.2 fun j => ?_
        exact mem_one_dim_fiber_iff.1 ((hbij j _ (hη j)).mapsTo (Set.mem_univ (K j)))
      let e : (Fin N → Fin F.indexWeight) → (power2 F N).stableLead η := fun K => ⟨_, hmem K⟩
      have he : Function.Bijective e := by
        constructor
        · intro K K' hK
          funext j
          exact (hbij j _ (hη j)).injOn (Set.mem_univ _) (Set.mem_univ _)
            (congrFun (congrArg Subtype.val hK) j)
        · intro y
          have : ∀ j, ∃ k, σ j k (fun _ => η j) = y.1 j := by
            intro j
            obtain ⟨k, -, hk⟩ := (hbij j _ (hη j)).surjOn (mem_one_dim_fiber_iff.2 (mem_power_fiber_iff.1 y.2 j))
            exact ⟨k, hk⟩
          choose K hK using this
          exact ⟨K, Subtype.ext (funext hK)⟩
      show ∑' y : (power2 F N).stableLead η, g y = _
      rw [← (Equiv.ofBijective e he).tsum_eq, tsum_fintype]
      rfl
    refine ContinuousOn.congr ?_ fun η hη => heq η hη.2
    refine (continuousOn_finsetSum _ fun K _ => ?_).mono Set.inter_subset_right
    refine hg.comp (continuousOn_pi.2 fun j => ?_) ?_
    · exact (hσ j (K j)).2.1.comp (hcj j).continuousOn (s := t) fun η hη => hη j
    · intro η hη j
      exact ((hσ j (K j)).2.2 _ (hη j)).1
  have : Φ = V.piecewise Φ 0 := by
    funext ξ
    by_cases h : ξ ∈ V
    · simp [Set.piecewise, h]
    · simp [Set.piecewise, h, hoff ξ h]
  show Measurable Φ
  rw [this]
  exact hon.measurable_piecewise continuousOn_const hV.measurableSet


theorem power_fiber_tsum_cons (F : BranchedDomain Y 1) (N : ℕ) (t : ℂ) (ξ : ComplexVec N)
    (g : (Fin (N + 1) → Y) → ℝ≥0∞) :
    ∑' y : (power2 F (N + 1)).stableLead (Fin.cons t ξ), g y =
      ∑' y' : (power2 F N).stableLead ξ, ∑' head2 : F.stableLead (fun _ => t), g (Fin.cons head2 y') := by
  let e : F.stableLead (fun _ => t) × (power2 F N).stableLead ξ ≃ (power2 F (N + 1)).stableLead (Fin.cons t ξ) :=
    { toFun := fun p => ⟨Fin.cons p.1.1 p.2.1, mem_power_fiber_iff.2 fun j => Fin.cases
        (by simpa using mem_one_dim_fiber_iff.1 p.1.2) (fun k => by simpa using mem_power_fiber_iff.1 p.2.2 k) j⟩
      invFun := fun y => (⟨y.1 0, mem_one_dim_fiber_iff.2 (by simpa using mem_power_fiber_iff.1 y.2 0)⟩,
        ⟨Fin.tail y.1, mem_power_fiber_iff.2 fun k => by simpa [Fin.tail] using mem_power_fiber_iff.1 y.2 k.succ⟩)
      left_inv := fun p => by ext <;> simp
      right_inv := fun y => by ext1; simp }
  rw [← e.tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
  rfl

theorem power_mass_succ_and_measurable (l : BoxEstimates) {F : BranchedDomain Y 1} (hF : F.IsFiniteCover) (N : ℕ)
    {g : (Fin (N + 1) → Y) → ℝ≥0∞} (hg : ContinuousOn g (power2 F (N + 1)).Ω) :
    Measurable (fun ξ : ComplexVec N => ∑' y' : (power2 F N).stableLead ξ,
      F.mass2 fun head2 => g (Fin.cons head2 y')) ∧
    (power2 F (N + 1)).mass2 g =
      ∫⁻ ξ, ∑' y' : (power2 F N).stableLead ξ, F.mass2 fun head2 => g (Fin.cons head2 y') := by
  have hΦ := measurable_power_fiber_tsum l hF (N + 1) hg
  set Φ := fun ξ : ComplexVec (N + 1) => ∑' y : (power2 F (N + 1)).stableLead ξ, g y with hPhiDef
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℂ) 0
  have hmp : MeasurePreserving e.symm ((volume : Measure ℂ).prod (volume : Measure (ComplexVec N)))
      volume := (volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℂ) 0).symm
  have he : ∀ t tail7, e.symm (t, tail7) = Fin.cons t tail7 := fun t tail7 => by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
  have hfu := volume_preserving_funUnique (Fin 1) ℂ
  have hFiberSum3 : ∀ tail7, ∫⁻ t, Φ (e.symm (t, tail7)) =
      ∑' y' : (power2 F N).stableLead tail7, F.mass2 fun head2 => g (Fin.cons head2 y') := by
    intro tail7
    have : Countable ((power2 F N).stableLead tail7) := (finite_power_fiber hF N tail7).countable.to_subtype
    simp_rw [he, hPhiDef, power_fiber_tsum_cons]
    have hmeas : ∀ y' : (power2 F N).stableLead tail7,
        Measurable fun ξ : ComplexVec 1 => ∑' head2 : F.stableLead ξ, g (Fin.cons head2 y'.1) := by
      intro y'
      have hcons : Continuous fun head2 : Y => (Fin.cons head2 y'.1 : Fin (N + 1) → Y) :=
        continuous_pi fun j =>
          Fin.cases (by simpa using continuous_id') (fun k => by simpa using continuous_const) j
      exact measurable_fiber_tsum3 l hF (f := fun head2 => g (Fin.cons head2 y'.1)) (hg.comp hcons.continuousOn
        fun head2 hy0 => show ∀ j, _ ∈ F.Ω from fun j =>
          Fin.cases (by simpa using hy0) (fun k => by simpa using (mem_power_fiber_iff.1 y'.2 k).1) j)
    have hc : Measurable fun t : ℂ => (fun _ : Fin 1 => t) :=
      (continuous_pi fun _ => continuous_id).measurable
    rw [lintegral_tsum (f := fun (y' : (power2 F N).stableLead tail7) (t : ℂ) =>
      ∑' head2 : F.stableLead (fun _ => t), g (Fin.cons head2 y'.1))
      fun y' => ((hmeas y').comp hc).aemeasurable]
    congr 1; funext y'
    unfold BranchedDomain.mass2
    rw [← hfu.lintegral_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding]
    congr 1; funext ξ
    rw [show (fun _ : Fin 1 => (MeasurableEquiv.funUnique (Fin 1) ℂ) ξ) = ξ from const_fin_one_eq ξ]
  refine ⟨?_, ?_⟩
  · have := (hΦ.comp e.symm.measurable).lintegral_prod_left' (μ := (volume : Measure ℂ))
    simpa only [Function.comp_def, hFiberSum3] using this
  · have h1 : (power2 F (N + 1)).mass2 g = ∫⁻ ξ, Φ ξ := rfl
    rw [h1, ← hmp.lintegral_comp_emb e.symm.measurableEmbedding Φ,
      lintegral_prod_symm' (fun z => Φ (e.symm z)) (hΦ.comp e.symm.measurable)]
    congr 1; funext tail7
    exact hFiberSum3 tail7


theorem power_mass_zero (F : BranchedDomain Y 1) (f : (Fin 0 → Y) → ℝ≥0∞) :
    (power2 F 0).mass2 f = f default := by
  have hs : ∀ ξ : ComplexVec 0, (power2 F 0).stableLead ξ = univ := fun ξ => by
    ext y; simp [mem_power_fiber_iff]
  unfold BranchedDomain.mass2
  simp only [tsum_subtype, hs, Set.indicator_univ, tsum_fintype, Fintype.sum_unique]
  rw [lintegral_const]
  simp [volume_pi]

theorem mass_congr2 {X : Type} {n : ℕ} {U : BranchedDomain X n} {f f' : X → ℝ≥0∞}
    (h : ∀ x ∈ U.Ω, f x = f' x) : U.mass2 f = U.mass2 f' := by
  unfold BranchedDomain.mass2
  congr 1; funext ξ; congr 1; funext x; exact h x.1 x.2.1

theorem ofReal_sq_norm_eq_sum_enorm_sq {ι : Type} [Fintype ι] (c : ι → ℂ) :
    ENNReal.ofReal (normSq2 c) = ∑ i, ‖c i‖ₑ ^ 2 := by
  unfold normSq2
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
  congr 1; funext i
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem re_dotProduct_one_mulVec (c : Fin g → ℂ) :
    (star c ⬝ᵥ (1 : Matrix (Fin g) (Fin g) ℂ).mulVec c).re = normSq2 c := by
  rw [Matrix.one_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, normSq2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

theorem mass_sq_of_orthonormal_basis {F : BranchedDomain Y 1} {h : Fin g → Y → ℂ} (hb : IsFiberGramBasis F h 1) (c : Fin g → ℂ) :
    F.mass2 (fun y => ‖∑ i, c i * h i y‖ₑ ^ 2) = ENNReal.ofReal (normSq2 c) := by
  rw [hb.2.2.2 c, re_dotProduct_one_mulVec]

theorem continuousOn_enorm_sq {X : Type} [TopologicalSpace X] {s : Set X} {f : X → ℂ} (hf : ContinuousOn f s) :
    ContinuousOn (fun x => ‖f x‖ₑ ^ 2) s :=
  (ENNReal.continuous_pow 2).comp_continuousOn hf.enorm

theorem continuousOn_tensor_sum {F : BranchedDomain Y 1} {h : Fin g → Y → ℂ} (hh : ∀ i, ContinuousOn (h i) F.Ω)
    (N : ℕ) (d : (Fin N → Fin g) → ℂ) :
    ContinuousOn (fun y : Fin N → Y => ∑ I, d I * ∏ j, h (I j) (y j)) (power2 F N).Ω :=
  continuousOn_finsetSum _ fun I _ => continuousOn_const.mul (continuousOn_finsetProd _ fun j _ =>
    (hh (I j)).comp (continuous_apply j).continuousOn fun _ hy => hy j)

theorem sum_fin_succ_fun_eq_sum_cons {M : Type} [AddCommMonoid M] {N : ℕ} (f : (Fin (N + 1) → Fin g) → M) :
    ∑ I, f I = ∑ i, ∑ I' : Fin N → Fin g, f (Fin.cons i I') := by
  rw [← (Fin.consEquiv fun _ => Fin g).sum_comp, Fintype.sum_prod_type]; rfl

theorem sum_prod_eval_cons {N : ℕ} (h : Fin g → Y → ℂ) (d : (Fin (N + 1) → Fin g) → ℂ) (head2 : Y)
    (y' : Fin N → Y) :
    ∑ I, d I * ∏ j, h (I j) ((Fin.cons head2 y' : Fin (N + 1) → Y) j) =
      ∑ i, (∑ I' : Fin N → Fin g, d (Fin.cons i I') * ∏ j, h (I' j) (y' j)) * h i head2 := by
  rw [sum_fin_succ_fun_eq_sum_cons]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun I' _ => ?_
  rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring

theorem tensor_sum_mass_eq_sq_norm (l : BoxEstimates) {F : BranchedDomain Y 1} (hF : F.IsFiniteCover) {h : Fin g → Y → ℂ}
    (hb : IsFiberGramBasis F h 1) : ∀ (N : ℕ) (d : (Fin N → Fin g) → ℂ),
    (power2 F N).mass2 (fun y => ‖∑ I, d I * ∏ j, h (I j) (y j)‖ₑ ^ 2) = ENNReal.ofReal (normSq2 d)
  | 0, d => by
    rw [power_mass_zero, ofReal_sq_norm_eq_sum_enorm_sq]
    simp
  | N + 1, d => by
    have hh : ∀ i, ContinuousOn (h i) F.Ω := fun i =>
      (l.hAddition3 1 Y F hF).2.2.2.2.2.1 (h i) (hb.2.1 i)
    rw [(power_mass_succ_and_measurable l hF N (continuousOn_enorm_sq (continuousOn_tensor_sum hh (N + 1) d))).2]
    set c : Fin g → (Fin N → Y) → ℂ := fun i y' =>
      ∑ I' : Fin N → Fin g, d (Fin.cons i I') * ∏ j, h (I' j) (y' j) with hcEq
    have hFiberSum3 : ∀ y' : Fin N → Y,
        F.mass2 (fun head2 => ‖∑ I, d I * ∏ j, h (I j) ((Fin.cons head2 y' : Fin (N + 1) → Y) j)‖ₑ ^ 2)
          = ∑ i, ‖c i y'‖ₑ ^ 2 := by
      intro y'
      simp only [sum_prod_eval_cons]
      rw [← ofReal_sq_norm_eq_sum_enorm_sq, ← mass_sq_of_orthonormal_basis hb]
    simp only [hFiberSum3]
    have hswap : ∀ ξ : ComplexVec N, ∑' y' : (power2 F N).stableLead ξ, ∑ i, ‖c i y'‖ₑ ^ 2 =
        ∑ i, ∑' y' : (power2 F N).stableLead ξ, ‖c i y'‖ₑ ^ 2 := fun ξ =>
      Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    simp only [hswap]
    rw [lintegral_finsetSum _ fun i _ =>
      measurable_power_fiber_tsum l hF N (continuousOn_enorm_sq (continuousOn_tensor_sum hh N fun I' => d (Fin.cons i I')))]
    have hi : ∀ i, ∫⁻ ξ, ∑' y' : (power2 F N).stableLead ξ, ‖c i y'‖ₑ ^ 2 =
        ENNReal.ofReal (normSq2 fun I' => d (Fin.cons i I')) := fun i =>
      tensor_sum_mass_eq_sq_norm l hF hb N fun I' => d (Fin.cons i I')
    refine (Finset.sum_congr rfl fun i _ => hi i).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (f := fun i => normSq2 fun I' => d (Fin.cons i I'))
      fun i _ => by unfold normSq2; positivity]
    congr 1
    unfold normSq2
    rw [sum_fin_succ_fun_eq_sum_cons]


theorem coeff_eq_zero_of_linear_combination_zero {F : BranchedDomain Y 1} {h : Fin g → Y → ℂ} (hb : IsFiberGramBasis F h 1) (c : Fin g → ℂ)
    (hc : ∀ y ∈ F.Ω, ∑ i, c i * h i y = 0) : c = 0 := by
  have h0 : F.mass2 (fun y => ‖∑ i, c i * h i y‖ₑ ^ 2) = 0 := by
    rw [mass_congr2 (f' := fun _ => 0) fun y hy => by simp [hc y hy]]
    simp [BranchedDomain.mass2]
  rw [mass_sq_of_orthonormal_basis hb, ENNReal.ofReal_eq_zero] at h0
  unfold normSq2 at h0
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖c i‖)).1
    (le_antisymm h0 (Finset.sum_nonneg fun i _ => sq_nonneg _))
  funext i
  simpa using h1 i (Finset.mem_univ i)

theorem exists_finite_separating_evaluations {F : BranchedDomain Y 1} {h : Fin g → Y → ℂ} (hb : IsFiberGramBasis F h 1) :
    ∃ (k : ℕ) (z : Fin k → Y), (∀ m, z m ∈ F.Ω) ∧
      ∀ c : Fin g → ℂ, (∀ m, ∑ i, c i * h i (z m) = 0) → c = 0 := by
  classical
  let φ : F.Ω → (Fin g → ℂ) := fun y i => h i y
  obtain ⟨b, hSubset, hSpan, hli⟩ := exists_linearIndependent ℂ (Set.range φ)
  have : Finite b := hli.finite
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin b
  have hy : ∀ m : Fin k, ∃ y : F.Ω, φ y = (e.symm m).1 := fun m => hSubset (e.symm m).2
  choose y hy using hy
  refine ⟨k, fun m => (y m).1, fun m => (y m).2, fun c hc => coeff_eq_zero_of_linear_combination_zero hb c fun x hx => ?_⟩
  have hOrthogonal : ∀ v ∈ b, c ⬝ᵥ v = 0 := by
    intro v hWitness
    have h1 := hc (e ⟨v, hWitness⟩)
    have h2 := hy (e ⟨v, hWitness⟩)
    rw [Equiv.symm_apply_apply] at h2
    have h2' : φ (y (e ⟨v, hWitness⟩)) = v := h2
    rw [← h2']
    exact h1
  have hOrthSpan : ∀ v ∈ Submodule.span ℂ b, c ⬝ᵥ v = 0 := by
    intro v hWitness
    induction hWitness using Submodule.span_induction with
    | mem x hx => exact hOrthogonal x hx
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]
  have hφ : φ ⟨x, hx⟩ ∈ Submodule.span ℂ b := by
    rw [hSpan]; exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
  exact hOrthSpan _ hφ

theorem exists_tensor_expansion (l : BoxEstimates) {F : BranchedDomain Y 1} (hF : F.IsFiniteCover) {h : Fin g → Y → ℂ}
    (hb : IsFiberGramBasis F h 1) : ∀ (N : ℕ) (G : (Fin N → Y) → ℂ), (power2 F N).IsRegularAlong G →
    (power2 F N).mass2 (fun y => ‖G y‖ₑ ^ 2) < ⊤ →
    ∃ d : (Fin N → Fin g) → ℂ, ∀ y ∈ (power2 F N).Ω, G y = ∑ I, d I * ∏ j, h (I j) (y j)
  | 0, G, _, _ => ⟨fun _ => G default, fun y _ => by simp [Subsingleton.elim y default]⟩
  | N + 1, G, hG, hm => by
    classical
    obtain ⟨k, z, hz, hzi⟩ := exists_finite_separating_evaluations hb
    let E : (Fin g → ℂ) →ₗ[ℂ] (Fin k → ℂ) := Matrix.mulVecLin (Matrix.of fun m i => h i (z m))
    have hExpand : ∀ c m, E c m = ∑ i, c i * h i (z m) := fun c m => by
      simp [E, Matrix.mulVec, dotProduct, mul_comm]
    have hE : LinearMap.ker E = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro c hc
      exact hzi c fun m => by rw [← hExpand, hc]; rfl
    obtain ⟨L, hL⟩ := E.exists_leftInverse_of_injective hE
    let A : Fin g → Fin k → ℂ := fun i m => L (fun j => if m = j then 1 else 0) i
    have hLinear : ∀ w i, L w i = ∑ m, A i m * w m := by
      intro w i
      rw [LinearMap.pi_apply_eq_sum_univ L w]
      simp [A, Finset.sum_apply, mul_comm]
    let c : Fin g → (Fin N → Y) → ℂ := fun i y' => ∑ m, A i m * G (Fin.cons (z m) y')
    have hCoeffEq : ∀ y', (fun i => c i y') = L (fun m => G (Fin.cons (z m) y')) :=
      fun y' => funext fun i => (hLinear _ i).symm
    have hCoeffSpec2 : ∀ i, (power2 F N).IsRegularAlong (c i) := fun i =>
      holomorphic_finset_sum4 _ fun m => holomorphic_mul (holomorphic_const _) (holomorphic_cons_fixed_head l hF hG (hz m))
    have hContinuous : ContinuousOn (fun y => ‖G y‖ₑ ^ 2) (power2 F (N + 1)).Ω :=
      continuousOn_enorm_sq (continuousOn_of_power_holomorphic l hF hG)
    obtain ⟨hmeas, hIntegral⟩ := power_mass_succ_and_measurable l hF N hContinuous
    rw [hIntegral] at hm
    have hae := ae_lt_top' hmeas.aemeasurable hm.ne
    have hFiberMem : ∀ y' : Fin N → Y, y' ∈ (power2 F N).Ω →
        F.mass2 (fun head2 => ‖G (Fin.cons head2 y')‖ₑ ^ 2) < ⊤ →
        ∀ head2 ∈ F.Ω, G (Fin.cons head2 y') = ∑ i, c i y' * h i head2 := by
      intro y' hy' hfin
      let f : Y → ℂ := fun head2 => if head2 ∈ F.Ω then G (Fin.cons head2 y') else 0
      have hf : f ∈ F.bergmanSpaceWithPotential 0 := by
        refine ⟨fun O τ hτ => ?_, fun head2 hy0 => by simp [f, hy0], ?_⟩
        · refine (holomorphic_cons_fixed_tail l hF hG hy' O τ hτ).congr fun ξ hξ => ?_
          simp [f, (hτ.2.2 ξ hξ).1]
        · simp only [Pi.zero_apply, neg_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one]
          refine lt_of_le_of_lt (le_of_eq ?_) hfin
          exact mass_congr2 fun x hx => by simp [f, hx]
      obtain ⟨c', hc'⟩ := hb.2.2.1 f hf
      have hSliceFunEq : (fun m => G (Fin.cons (z m) y')) = E c' := by
        funext m
        have := hc' (z m) (hz m)
        simp only [f, hz m, ite_true] at this
        rw [this, hExpand]
      have hcc : (fun i => c i y') = c' := by
        rw [hCoeffEq, hSliceFunEq, ← LinearMap.comp_apply, hL, LinearMap.id_apply]
      intro head2 hy0
      have := hc' head2 hy0
      simp only [f, hy0, ite_true] at this
      rw [this]
      exact Finset.sum_congr rfl fun i _ => by rw [← congrFun hcc i]
    have hGExpansion : ∀ y' ∈ (power2 F N).Ω, ∀ head2 ∈ F.Ω, G (Fin.cons head2 y') = ∑ i, c i y' * h i head2 := by
      intro y' hy' head2 hy0
      let D : (Fin N → Y) → ℂ := fun y' => G (Fin.cons head2 y') - ∑ i, c i y' * h i head2
      have hD : (power2 F N).IsRegularAlong D :=
        holomorphic_sub (holomorphic_cons_fixed_head l hF hG hy0) (holomorphic_finset_sum4 _ fun i => holomorphic_mul (hCoeffSpec2 i) (holomorphic_const _))
      obtain ⟨O, σ, hs, hO, hσ, -⟩ := exists_power_local_inverse_section l hF N y' hy'
      have hcont : ContinuousOn (D ∘ σ) O := (hD O σ hs).continuousOn
      set S := {ξ : ComplexVec N | ∑' y' : (power2 F N).stableLead ξ,
        F.mass2 (fun head2 => ‖G (Fin.cons head2 y')‖ₑ ^ 2) < ⊤} with hS4
      have hDCompZero : ∀ ξ ∈ O ∩ S, (D ∘ σ) ξ = 0 := by
        rintro ξ ⟨hXiMemO, hξ⟩
        have hmem : σ ξ ∈ (power2 F N).stableLead ξ := ⟨(hs.2.2 ξ hXiMemO).1, (hs.2.2 ξ hXiMemO).2⟩
        have hfin : F.mass2 (fun head2 => ‖G (Fin.cons head2 (σ ξ))‖ₑ ^ 2) < ⊤ :=
          lt_of_le_of_lt (ENNReal.le_tsum (f := fun y' : (power2 F N).stableLead ξ =>
            F.mass2 fun head2 => ‖G (Fin.cons head2 y'.1)‖ₑ ^ 2) ⟨σ ξ, hmem⟩) hξ
        simp [D, hFiberMem (σ ξ) (hs.2.2 ξ hXiMemO).1 hfin head2 hy0]
      have hDenseS : Dense S := Measure.dense_of_ae hae
      have hMemClosure : (power2 F N).p y' ∈ closure (O ∩ S) := hDenseS.open_subset_closure_inter hs.1 hO
      have h1 := ((hcont _ hO).mono Set.inter_subset_left).mem_closure_image hMemClosure
      have h2 : (D ∘ σ) '' (O ∩ S) ⊆ {0} := by
        rintro _ ⟨ξ, hξ, rfl⟩; exact hDCompZero ξ hξ
      have h3 := closure_mono h2 h1
      rw [closure_singleton, Set.mem_singleton_iff, Function.comp_apply, hσ] at h3
      exact sub_eq_zero.1 h3
    have hSqIntegrable : ∀ i, (power2 F N).mass2 (fun y' => ‖c i y'‖ₑ ^ 2) < ⊤ := by
      intro i
      refine lt_of_le_of_lt ?_ hm
      show ∫⁻ ξ, ∑' y' : (power2 F N).stableLead ξ, ‖c i y'‖ₑ ^ 2 ≤ _
      refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun y' => ?_
      have hy' : y'.1 ∈ (power2 F N).Ω := fun j => (mem_power_fiber_iff.1 y'.2 j).1
      rw [mass_congr2 (f' := fun head2 => ‖∑ i, c i y'.1 * h i head2‖ₑ ^ 2)
        fun head2 hy0 => by rw [hGExpansion _ hy' _ hy0], mass_sq_of_orthonormal_basis hb, ofReal_sq_norm_eq_sum_enorm_sq]
      exact Finset.single_le_sum (f := fun i => ‖c i y'.1‖ₑ ^ 2) (fun _ _ => bot_le)
        (Finset.mem_univ i)
    choose chartMaps hDegreeLe using fun i => exists_tensor_expansion l hF hb N (c i) (hCoeffSpec2 i) (hSqIntegrable i)
    refine ⟨fun I => chartMaps (I 0) (Fin.tail I), fun y hy => ?_⟩
    have hy' : Fin.tail y ∈ (power2 F N).Ω := fun j => hy j.succ
    rw [← Fin.cons_self_tail y, hGExpansion _ hy' _ (hy 0), sum_prod_eval_cons]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hDegreeLe i _ hy']
    simp

end tensor_basis_of_box_estimates

theorem tensor_basis_of_box_estimates : TensorBasisOfBoxEstimates := by
  intro l g N Y _ F h hF hb
  exact ⟨tensor_basis_of_box_estimates.tensor_sum_mass_eq_sq_norm l hF hb N,
    fun G hG hm => tensor_basis_of_box_estimates.exists_tensor_expansion l hF hb N G hG hm⟩

end ArithmeticCore.MilnorWood2.FiltrationDifferentials
