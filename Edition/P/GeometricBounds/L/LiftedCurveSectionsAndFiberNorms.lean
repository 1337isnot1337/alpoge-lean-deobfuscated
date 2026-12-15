/- Reading edition
Specializes principal cover sections to complex curves, proves finiteness of branch points
and expresses squared fiber norms as sums over the acting group.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

noncomputable section

open Set Filter Topology

namespace ArithmeticCore.MilnorWood2.Order
open Hyperbolic2 (ComplexVec)

variable {X Z G : Type}

private lemma pointToModel_apply_zero2 (ξ : ComplexVec 1) : point2 (ξ 0) = ξ := by
  funext i
  fin_cases i
  rfl

private lemma continuous_pointToModel : Continuous point2 := continuous_pi fun _ => continuous_id

private lemma differentiable_pointToModel : Differentiable ℂ point2 := differentiable_pi.2 fun _ => differentiable_id

private lemma exists_univariate_discriminant {C : BranchedDomain X 1} (hΔ : C.Δ ≠ 0) :
    ∃ Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ t, Q.eval t = MvPolynomial.eval (point2 t) C.Δ := by
  have hEval77 : ∀ t, ((MvPolynomial.aeval fun _ => Polynomial.X : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] Polynomial ℂ)
      C.Δ).eval t = MvPolynomial.eval (point2 t) C.Δ := by
    intro t
    rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp only [Polynomial.aeval_X]
    rfl
  refine ⟨_, fun hQ => hΔ (MvPolynomial.funext fun ξ => ?_), hEval77⟩
  rw [← pointToModel_apply_zero2 ξ, ← hEval77, hQ, Polynomial.eval_zero, map_zero]

private lemma finite_branchPoints_of_polynomial {C : BranchedDomain X 1} {Q : Polynomial ℂ} (hQ : Q ≠ 0)
    (hEval77 : ∀ t, Q.eval t = MvPolynomial.eval (point2 t) C.Δ) : (discriminantZeros C).Finite := by
  convert Polynomial.finite_setOfPred_isRoot hQ using 1
  ext t
  simp [discriminantZeros, hEval77]

variable [TopologicalSpace X] [TopologicalSpace Z]

private lemma curve_section_of_local_section {R : BranchedDomain X 1} {O : Set (ComplexVec 1)} {σ : ComplexVec 1 → X} (h : R.IsLocalSection O σ) :
    IsLocalSection2 R (point2 ⁻¹' O) (σ ∘ point2) :=
  ⟨h.1.preimage continuous_pointToModel, h.2.1.comp continuous_pointToModel.continuousOn (mapsTo_preimage _ _), fun _ ht => h.2.2 _ ht⟩

private lemma local_section_of_curve_section {R : BranchedDomain X 1} {O : Set ℂ} {τ : ℂ → X} (h : IsLocalSection2 R O τ) :
    R.IsLocalSection ((fun ξ : ComplexVec 1 => ξ 0) ⁻¹' O) (fun ξ => τ (ξ 0)) :=
  ⟨h.1.preimage (continuous_apply 0), h.2.1.comp (continuous_apply 0).continuousOn (mapsTo_preimage _ _),
    fun ξ hξ => ⟨(h.2.2 _ hξ).1, (h.2.2 _ hξ).2.trans (pointToModel_apply_zero2 ξ)⟩⟩

variable [Group G] [MulAction G Z]

private lemma orbit_sum_le_of_fiber_bound {π : Z → X} {Ω : Set X} (h : IsPrincipalCoverOn G π Ω) {s : Z → ℂ} {b : ℝ} {z : Z}
    (hz : π z ∈ Ω) (hb : ∀ A : Finset Z, (∀ w ∈ A, π w = π z) → ∑ w ∈ A, ‖s w‖ ^ 2 ≤ b) (A : Finset G) :
    ∑ g ∈ A, ‖s (g⁻¹ • z)‖ ^ 2 ≤ b := by
  classical
  have hinj : Set.InjOn (fun g : G => g⁻¹ • z) A := by
    intro g _ k _ hgk
    exact inv_injective ((h.trans z _ hz (h.inv _ _)).unique rfl hgk.symm)
  rw [← Finset.sum_image (f := fun w => ‖s w‖ ^ 2) hinj]
  refine hb _ fun w hw => ?_
  obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hw
  exact h.inv _ _

private lemma fiber_norm_sq_eq_orbit_tsum {π : Z → X} {Ω : Set X} (h : IsPrincipalCoverOn G π Ω) (s : Z → ℂ) {z : Z}
    (hz : π z ∈ Ω) : fiberNormSq π s (π z) = ∑' g : G, ‖s (g⁻¹ • z)‖ ^ 2 := by
  have hbij : Function.Bijective fun g : G => (⟨g⁻¹ • z, h.inv _ _⟩ : π ⁻¹' {π z}) := by
    refine ⟨fun g k hgk => inv_injective ((h.trans z _ hz (h.inv _ _)).unique rfl (Subtype.ext_iff.1 hgk).symm),
      fun w => ?_⟩
    obtain ⟨u, hu, -⟩ := h.trans z w hz w.2
    exact ⟨u⁻¹, Subtype.ext (by simpa using hu)⟩
  exact ((Equiv.ofBijective _ hbij).tsum_eq fun w : π ⁻¹' {π z} => ‖s w‖ ^ 2).symm

theorem curve_sections_from_local_sections : CurveSectionsFromLocalSections := by
  intro hBaseAxiom frame X Z G _ _ _ _ C π hC hπ
  obtain ⟨hsplit, hProper, hcover, hlocal⟩ := frame 1 X Z G C π hC hπ
  obtain ⟨Q, hQ, hEval77⟩ := exists_univariate_discriminant hC.1
  refine ⟨⟨Q, hQ, hEval77⟩, finite_branchPoints_of_polynomial hQ hEval77, ?_, ?_, ?_⟩
  · intro O hO hconv hroots
    obtain ⟨τ, hτ, hbij⟩ := hsplit ((fun ξ : ComplexVec 1 => ξ 0) ⁻¹' O) (hO.preimage (continuous_apply 0))
      (hconv.linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0))
      (fun ξ hξ => by simpa [discriminantZeros, pointToModel_apply_zero2] using hroots hξ)
    exact ⟨fun i => τ i ∘ point2, fun i => curve_section_of_local_section (hτ i), fun t ht => hbij (point2 t) ht⟩
  · intro z hz
    obtain ⟨O, σ, hσ, hO, hSectionCompat⟩ := hcover z hz
    refine ⟨point2 ⁻¹' O, σ ∘ point2, curve_section_of_local_section hσ, ?_, ?_⟩
    · show point2 (C.p (π z) 0) ∈ O
      rw [pointToModel_apply_zero2]
      exact hO
    · show σ (point2 (C.p (π z) 0)) = z
      rw [pointToModel_apply_zero2]
      exact hSectionCompat
  · intro O τ hτ
    have hσ := local_section_of_curve_section hτ
    obtain ⟨hbase, hg, hloc⟩ := hProper _ _ hσ
    have hmem : ∀ w ∈ O, π (τ w) ∈ C.Ω := fun w hw => (hτ.2.2 w hw).1
    refine ⟨fun g => curve_section_of_local_section (hg g),
      fun t ht => ⟨hloc (point2 t) ht, (hBaseAxiom.hAddition3 1 X C hC).2.2.2.1 _ _ hbase (point2 t) ht⟩, ?_, ?_⟩
    · intro O' τ' t hτ' ht ht' heq
      obtain ⟨g, hgt⟩ := hlocal _ _ _ _ (point2 t) hσ (local_section_of_curve_section hτ') ht ht' heq
      exact ⟨g, (continuous_pointToModel.tendsto t).eventually hgt⟩
    · intro s L hs hL
      obtain ⟨hOpen, K, hK⟩ := hs
      have hcont : ContinuousOn (fun w => π (τ w)) O :=
        hbase.2.1.comp continuous_pointToModel.continuousOn fun w hw => hw
      refine ⟨⟨hτ.1, fun g => ?_, fun t ht => ?_⟩, fun t ht => fiber_norm_sq_eq_orbit_tsum hπ s (hmem t ht)⟩
      · exact (hOpen _ _ (hg g⁻¹)).comp differentiable_pointToModel.differentiableOn fun w hw => hw
      · have hLc : ContinuousAt (fun w => L (π (τ w))) t :=
          (hL.comp hcont fun w hw => hmem w hw).continuousAt (hτ.1.mem_nhds ht)
        refine ⟨|K| * Real.exp (L (π (τ t)) + 1), ?_⟩
        filter_upwards [hτ.1.mem_nhds ht, Filter.Tendsto.eventually hLc (gt_mem_nhds (lt_add_one (L (π (τ t)))))]
          with w hw hlt A
        exact (orbit_sum_le_of_fiber_bound hπ (hmem w hw) (fun A hA => hK _ (hmem w hw) A hA) A).trans
          ((mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hlt.le) (abs_nonneg K)))

end ArithmeticCore.MilnorWood2.Order
