/- Reading edition
Develops local sections of finite covers, including existence through points, uniqueness
by continuation on preconnected sets, and continuity or holomorphy of fiber sums and
products, which become polynomials under growth bounds.
-/

import P.GeometricBounds.H.HolomorphicRegularClosureLemmas

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

section LocalTheory3
variable {X ι : Type*} [Fintype ι] {τ : ι → X} {F : Set X}

theorem finsum_mem_eq_sum_of_bijOn {M : Type*} [AddCommMonoid M] (h : BijOn τ univ F) (g : X → M) :
    ∑ᶠ x ∈ F, g x = ∑ i, g (τ i) := by
  rw [← finsum_mem_eq_of_bijOn (f := fun i => g (τ i)) τ h fun _ _ => rfl, finsum_mem_univ, finsum_eq_sum_of_fintype]

theorem finprod_eq_prod_of_bij_on {M : Type*} [CommMonoid M] (h : BijOn τ univ F) (g : X → M) :
    ∏ᶠ x ∈ F, g x = ∏ i, g (τ i) := by
  rw [← finprod_mem_eq_of_bijOn (f := fun i => g (τ i)) τ h fun _ _ => rfl, finprod_mem_univ,
    finprod_eq_prod_of_fintype]

theorem tsum_eq_sum_of_bijOn (h : BijOn τ univ F) (g : X → ℝ≥0∞) : ∑' x : F, g x = ∑ i, g (τ i) := by
  rw [← h.image_eq, tsum_image g h.injOn, tsum_univ (fun i => g (τ i)), tsum_fintype]

end LocalTheory3

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n}

theorem fiber_eq_empty_of_discriminant_zero (hU : U.IsFiniteCover) {ξ : ComplexVec n} (h : MvPolynomial.eval ξ U.Δ = 0) : U.stableLead ξ = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => hU.2.1 x hx.1 ?_
  rw [show U.p x = ξ from hx.2, h]

theorem exists_ball_sections_bij_on_fibers (sh : BranchedDomainBasicProperties) (hU : U.IsFiniteCover) {ξ : ComplexVec n} (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) :
    ∃ r > (0 : ℝ), ∃ σ : Fin U.indexWeight → ComplexVec n → X, (∀ ζ ∈ ball ξ r, MvPolynomial.eval ζ U.Δ ≠ 0) ∧
      (∀ i, U.IsLocalSection (ball ξ r) (σ i)) ∧ ∀ ζ ∈ ball ξ r, BijOn (fun i => σ i ζ) univ (U.stableLead ζ) := by
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.1 (isOpen_polynomial_nonzero U.Δ) ξ hξ
  obtain ⟨σ, h1, h2⟩ := (sh n X U hU).2.2.1 (ball ξ r) isOpen_ball (convex_ball ξ r) hs
  exact ⟨r, hr, σ, hs, h1, h2⟩

theorem exists_section_through_point_convex (sh : BranchedDomainBasicProperties) (hU : U.IsFiniteCover) {O : Set (ComplexVec n)} (hO : IsOpen O) (hc : Convex ℝ O)
    (hΔ : ∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) {x : X} (hx : x ∈ U.Ω) (hp : U.p x ∈ O) :
    ∃ σ, U.IsLocalSection O σ ∧ σ (U.p x) = x := by
  obtain ⟨σ, h1, h2⟩ := (sh n X U hU).2.2.1 O hO hc hΔ
  obtain ⟨i, -, hi⟩ := (h2 _ hp).surjOn (show x ∈ U.stableLead (U.p x) from ⟨hx, rfl⟩)
  exact ⟨σ i, h1 i, hi⟩

theorem exists_local_section_ball (sh : BranchedDomainBasicProperties) (hU : U.IsFiniteCover) {x : X} (hx : x ∈ U.Ω) :
    ∃ r > (0 : ℝ), ∃ σ, U.IsLocalSection (ball (U.p x) r) σ ∧ σ (U.p x) = x := by
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.1 (isOpen_polynomial_nonzero U.Δ) _ (hU.2.1 x hx)
  exact ⟨r, hr, exists_section_through_point_convex sh hU isOpen_ball (convex_ball _ r) hs hx (mem_ball_self hr)⟩

theorem sections_eventuallyEq_of_eq (sh : BranchedDomainBasicProperties) (hU : U.IsFiniteCover) {O O' : Set (ComplexVec n)} {σ σ' : ComplexVec n → X}
    (h : U.IsLocalSection O σ) (h' : U.IsLocalSection O' σ') {ξ : ComplexVec n} (hξ : ξ ∈ O) (hXiMem14 : ξ ∈ O') (e : σ ξ = σ' ξ) :
    σ =ᶠ[𝓝 ξ] σ' := by
  have h1 := (sh n X U hU).2.2.2.1 O σ h ξ hξ
  rw [e] at h1
  filter_upwards [(tendsto_section_nhds_within h' hXiMem14).eventually h1, h'.1.mem_nhds hXiMem14] with ζ h2 h3
  rwa [(h'.2.2 ζ h3).2] at h2

theorem sections_eqOn_of_preconnected (sh : BranchedDomainBasicProperties) (hU : U.IsFiniteCover) {O : Set (ComplexVec n)} {σ σ' : ComplexVec n → X} (h : U.IsLocalSection O σ)
    (h' : U.IsLocalSection O σ') (hO : IsPreconnected O) {ξ : ComplexVec n} (hξ : ξ ∈ O) (e : σ ξ = σ' ξ) : EqOn σ σ' O := by
  have key : O ⊆ {ζ | σ =ᶠ[𝓝 ζ] σ'} := by
    refine hO.subset_left_of_subset_union (v := {ζ | ∀ᶠ η in 𝓝 ζ, σ η ≠ σ' η})
      isOpen_setOfPred_eventually_nhds isOpen_setOfPred_eventually_nhds ?_ ?_
      ⟨ξ, hξ, sections_eventuallyEq_of_eq sh hU h h' hξ hξ e⟩
    · exact Set.disjoint_left.2 fun ζ h1 h2 => h2.self_of_nhds (Filter.EventuallyEq.eq_of_nhds h1)
    · intro ζ hζ
      by_cases hc : σ ζ = σ' ζ
      · exact Or.inl (sections_eventuallyEq_of_eq sh hU h h' hζ hζ hc)
      · right
        have hΔ : MvPolynomial.eval ζ U.Δ ≠ 0 := by
          have := hU.2.1 _ (h.2.2 ζ hζ).1
          rwa [(h.2.2 ζ hζ).2] at this
        obtain ⟨r, hr, τ, -, h1, h2⟩ := exists_ball_sections_bij_on_fibers sh hU hΔ
        have hm := mem_ball_self (x := ζ) hr
        obtain ⟨i, -, hi⟩ := (h2 ζ hm).surjOn (show σ ζ ∈ U.stableLead ζ from h.2.2 ζ hζ)
        obtain ⟨j, -, hj⟩ := (h2 ζ hm).surjOn (show σ' ζ ∈ U.stableLead ζ from h'.2.2 ζ hζ)
        have hij : i ≠ j := fun hij => hc (by rw [← hi, ← hj, hij])
        filter_upwards [sections_eventuallyEq_of_eq sh hU (h1 i) h hm hζ hi, sections_eventuallyEq_of_eq sh hU (h1 j) h' hm hζ hj,
          ball_mem_nhds ζ hr] with η e1 e2 hEtaMem14 hEstimate12
        exact hij ((h2 η hEtaMem14).injOn (mem_univ i) (mem_univ j) (e1.trans (hEstimate12.trans e2.symm)))
  exact fun ζ hζ => Filter.EventuallyEq.eq_of_nhds (key hζ)

theorem map_section_nhds_eq (sh : BranchedDomainBasicProperties) (hU : U.IsFiniteCover) {O : Set (ComplexVec n)} {σ : ComplexVec n → X} (h : U.IsLocalSection O σ)
    {ξ : ComplexVec n} (hξ : ξ ∈ O) : map σ (𝓝 ξ) = 𝓝[U.Ω] (σ ξ) := by
  refine le_antisymm (tendsto_section_nhds_within h hξ) ?_
  have h1 := (sh n X U hU).2.2.2.1 O σ h ξ hξ
  have h2 : Tendsto U.p (𝓝[U.Ω] (σ ξ)) (𝓝 ξ) := by
    have := (sh n X U hU).1 _ (h.2.2 ξ hξ).1
    rwa [ContinuousWithinAt, (h.2.2 ξ hξ).2] at this
  intro s hs
  filter_upwards [h1, h2 hs] with x e1 e2
  rwa [mem_preimage, mem_preimage, e1] at e2

theorem continuousOn_fiber_finsum (sh : BranchedDomainBasicProperties) (hU : U.IsFiniteCover) {φ : X → ℝ} (hφ : ContinuousOn φ U.Ω) :
    ContinuousOn (fun ξ => ∑ᶠ x ∈ U.stableLead ξ, φ x) {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} := by
  intro ξ hξ
  obtain ⟨r, hr, σ, -, h1, h2⟩ := exists_ball_sections_bij_on_fibers sh hU hξ
  have hm := mem_ball_self (x := ξ) hr
  have : ContinuousAt (fun ζ => ∑ i, φ (σ i ζ)) ξ :=
    tendsto_finsetSum _ fun i _ => (hφ _ ((h1 i).2.2 ξ hm).1).tendsto.comp (tendsto_section_nhds_within (h1 i) hm)
  refine (this.congr ?_).continuousWithinAt
  filter_upwards [ball_mem_nhds ξ hr] with ζ hζ using (finsum_mem_eq_sum_of_bijOn (h2 ζ hζ) φ).symm

theorem differentiable_on_fiber_finprod (sh : BranchedDomainBasicProperties) (hU : U.IsFiniteCover) {f : X → ℂ} (hf : U.IsRegularAlong f) :
    DifferentiableOn ℂ (fun ξ => ∏ᶠ x ∈ U.stableLead ξ, f x) {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} := by
  intro ξ hξ
  obtain ⟨r, hr, σ, -, h1, h2⟩ := exists_ball_sections_bij_on_fibers sh hU hξ
  have : DifferentiableAt ℂ (fun ζ => ∏ i, f (σ i ζ)) ξ :=
    (HasFDerivAt.finsetProd fun i _ =>
      ((hf _ _ (h1 i)).differentiableAt (ball_mem_nhds ξ hr)).hasFDerivAt).differentiableAt
  refine (this.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [ball_mem_nhds ξ hr] with ζ hζ using finprod_eq_prod_of_bij_on (h2 ζ hζ) f

theorem fiber_prod_eq_polynomial (sh : BranchedDomainBasicProperties) (li : Liouville) (hU : U.IsFiniteCover) {f : X → ℂ} (hf : U.IsRegularAlong f)
    {m : ℕ} {C : ℝ} (h : ∀ x ∈ U.Ω, ‖f x‖ ≤ C * (1 + normSq2 (U.p x)) ^ m) : ∃ Q : MvPolynomial (Fin n) ℂ,
      ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → ∏ᶠ x ∈ U.stableLead ξ, f x = MvPolynomial.eval ξ Q := by
  obtain ⟨Q, -, hQ⟩ := li n (2 * m * U.indexWeight) U.Δ _ ((C ^ 2) ^ U.indexWeight) hU.1 (differentiable_on_fiber_finprod sh hU hf) (by
    intro ξ hξ
    obtain ⟨r, hr, σ, -, h1, h2⟩ := exists_ball_sections_bij_on_fibers sh hU hξ
    have hm := mem_ball_self (x := ξ) hr
    rw [finprod_eq_prod_of_bij_on (h2 ξ hm) f, norm_prod, ← Finset.prod_pow, pow_mul, ← mul_pow]
    calc ∏ i, ‖f (σ i ξ)‖ ^ 2 ≤ ∏ _i : Fin U.indexWeight, C ^ 2 * (1 + normSq2 ξ) ^ (2 * m) := by
          refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
          have h3 := h _ ((h1 i).2.2 ξ hm).1
          rw [((h1 i).2.2 ξ hm).2] at h3
          rw [mul_comm 2 m, pow_mul, ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) h3 2
      _ = _ := by simp)
  exact ⟨Q, hQ⟩

end ArithmeticCore.MilnorWood2.ChartCover2
