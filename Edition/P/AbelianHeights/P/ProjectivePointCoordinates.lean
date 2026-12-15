/- Reading edition
Proves every field-valued point of a projective hypersurface model has homogeneous
coordinates, and that any two coordinate vectors for the same point differ by a scalar.
-/

import P.AbelianHeights.P.ProjectiveHypersurfaceChartModels

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2.chartMorphismFromPolys
open CategoryTheory AlgebraicGeometry MvPolynomial PeriodLatticeRealization

variable {O ι : Type} [CommRing O] {f : MvPolynomial ι O} {d₀ : ℕ} (M : ProjectiveChartModel (Ideal.span {f}))
  {F : Type} [Field F]

private theorem homogeneous_vanishes_at_scaled_chart (hf : f.IsHomogeneous d₀) {k : ι} (a : M.ring k →+* F) (c : F) :
    eval₂ (a.comp ((M.chartEval8 k).comp C)) (c • fun i => a (M.chartEval8 k (X i))) f = 0 := by
  have h := RingHom.congr_fun (show a.comp (M.chartEval8 k) =
      eval₂Hom (a.comp ((M.chartEval8 k).comp C)) (fun i => a (M.chartEval8 k (X i))) from
    MvPolynomial.ringHom_ext (fun o => by simp) (fun i => by simp)) f
  simp only [RingHom.comp_apply, coe_eval₂Hom, M.eq_zero_of_vanishing_at_finite_set k f (Ideal.mem_span_singleton_self f), map_zero] at h
  rw [Torsion5.eval2_smul_of_homogeneous hf, ← h, mul_zero]

private theorem exists_projCoords (Q : Spec (.of F) ⟶ M.space.left) : ∃ e y, hasChartCoords M Q e y := by
  have : Subsingleton (Spec (.of F)) := (inferInstance : Subsingleton (PrimeSpectrum F))
  let x : Spec (.of F) := (default : PrimeSpectrum F)
  obtain ⟨k, z, hz⟩ := M.cover (Q x)
  have hr : Set.range Q ⊆ Set.range (M.chart2 k) := by
    rintro _ ⟨x', rfl⟩
    exact ⟨z, by rw [hz, Subsingleton.elim x' x]⟩
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift (M.chart2 k) Q hr)
  refine ⟨a.hom.comp ((M.chartEval8 k).comp C), fun i => a.hom (M.chartEval8 k (X i)), k, 1, a.hom, ?_, fun o => rfl,
    fun i => by simp⟩
  rw [CommRingCat.ofHom_hom, ha, IsOpenImmersion.lift_fac]

private theorem exists_scalar_of_chart_point_eq (hf : f.IsHomogeneous d₀) {k l : ι} (a : M.ring k →+* F) (b : M.ring l →+* F)
    (h : Spec.map (CommRingCat.ofHom a) ≫ M.chart2 k = Spec.map (CommRingCat.ofHom b) ≫ M.chart2 l) :
    ∃ t : F, ∀ i, a (M.chartEval8 k (X i)) = t * b (M.chartEval8 l (X i)) := by
  let x : Spec (.of F) := (default : PrimeSpectrum F)
  have hw : b (M.chartEval8 l (X k)) ≠ 0 := by
    have hmem : Spec.map (CommRingCat.ofHom b) x ∈ M.chart2 l ⁻¹ᵁ (M.chart2 k).opensRange := by
      show M.chart2 l (Spec.map (CommRingCat.ofHom b) x) ∈ (M.chart2 k).opensRange
      rw [← Scheme.Hom.comp_apply, ← h, Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩
    rw [M.preimage] at hmem
    have hNotMem : M.chartEval8 l (X k) ∉ (Spec.map (CommRingCat.ofHom b) x).asIdeal := hmem
    intro h0
    exact hNotMem (by rw [Spec.map_apply, PrimeSpectrum.comap_asIdeal]; exact Ideal.mem_comap.2 (by
      rw [CommRingCat.hom_ofHom, h0]; exact zero_mem _))
  let ψ : MvPolynomial ι O →+* F :=
    eval₂Hom (b.comp ((M.chartEval8 l).comp C)) ((b (M.chartEval8 l (X k)))⁻¹ • fun i => b (M.chartEval8 l (X i)))
  have hPsiX : ∀ i, ψ (X i) = (b (M.chartEval8 l (X k)))⁻¹ * b (M.chartEval8 l (X i)) := fun i => by simp [ψ]
  have hPsiSpan : ∀ p ∈ Ideal.span {f}, ψ p = 0 := by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
    rw [map_mul, show ψ f = 0 from homogeneous_vanishes_at_scaled_chart M hf b _, mul_zero]
  obtain ⟨a', ha'⟩ := M.lift k F ψ (by rw [hPsiX]; exact inv_mul_cancel₀ hw) hPsiSpan
  have hg := M.glue k l F a' b _ (isUnit_iff_ne_zero.2 (inv_ne_zero hw))
    (fun o => by rw [← RingHom.comp_apply a', ha']; simp [ψ])
    (fun i => by rw [← RingHom.comp_apply a', ha', hPsiX])
  have heq : a' = a := congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono (M.chart2 k)).1 (hg.trans h.symm)))
  exact ⟨_, fun i => by rw [← heq, ← RingHom.comp_apply a', ha', hPsiX]⟩

theorem points2 : HomogeneousHypersurfacePointDescription := by
  intro O ι _ f d₀ M hf F _ Q
  refine ⟨exists_projCoords M Q, fun e y hMem => ?_⟩
  obtain ⟨k, u, a, hQ, hc, hy⟩ := hMem
  have hy' : y = (u : F) • fun i => a (M.chartEval8 k (X i)) := funext fun i => by rw [hy]; rfl
  have he : e = a.comp ((M.chartEval8 k).comp C) := RingHom.ext fun o => (hc o).symm
  refine ⟨fun h0 => u.ne_zero ?_, ?_, ?_, fun Q' y' h' => ?_⟩
  · have := congrFun h0 k
    rw [hy, M.evalSelf, map_one, mul_one] at this
    exact this
  · rw [hy', he]
    exact homogeneous_vanishes_at_scaled_chart M hf a u
  · rw [hQ, Category.assoc, M.chartComp, he, CommRingCat.ofHom_comp, Spec.map_comp]
  · obtain ⟨k', u', a', hQ', hc', hPrimeSpec8⟩ := h'
    constructor
    · intro hEq
      obtain ⟨t, ht⟩ := exists_scalar_of_chart_point_eq M hf a' a (hQ'.symm.trans (hEq.trans hQ))
      refine ⟨u' * t * (u : F)⁻¹, funext fun i => ?_⟩
      rw [hPrimeSpec8, ht, Pi.smul_apply, hy, smul_eq_mul, mul_assoc (_ * t), inv_mul_cancel_left₀ u.ne_zero, mul_assoc]
    · rintro ⟨t, rfl⟩
      have ht : t ≠ 0 := by
        rintro rfl
        have := hPrimeSpec8 k'
        rw [zero_smul, Pi.zero_apply, M.evalSelf, map_one, mul_one] at this
        exact u'.ne_zero this.symm
      have e1 : ∀ i, (u' : F) * a' (M.chartEval8 k' (X i)) = t * (u * a (M.chartEval8 k (X i))) := fun i =>
        (hPrimeSpec8 i).symm.trans (by rw [Pi.smul_apply, hy, smul_eq_mul])
      have hg := M.glue k' k F a' a ((u' : F)⁻¹ * t * u)
        (isUnit_iff_ne_zero.2 (mul_ne_zero (mul_ne_zero (inv_ne_zero u'.ne_zero) ht) u.ne_zero))
        (fun o => (hc' o).trans (hc o).symm)
        (fun i => by rw [mul_assoc, mul_assoc, ← e1 i, ← mul_assoc, inv_mul_cancel₀ u'.ne_zero, one_mul])
      rw [hQ', hQ]
      exact hg

end ArithmeticCore.AbelianHeights2.Semistable2.chartMorphismFromPolys
