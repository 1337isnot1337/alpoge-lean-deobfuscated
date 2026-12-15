/- Reading edition
Proves that a nonzero complex polynomial has a null zero set and a dense nonvanishing
locus that remains preconnected inside convex open sets.
-/

import P.GeometricBounds.C.CanonicalWeightFromLocalEstimates

open MeasureTheory Set

namespace ArithmeticCore.MilnorWood2.ArithmeticModel
open Hyperbolic2 (ComplexVec)

private lemma volume_zero_set_mv_polynomial_eq_zero (n : ℕ) (Δ : MvPolynomial (Fin n) ℂ) (hΔ : Δ ≠ 0) :
    volume {ζ : Fin n → ℂ | MvPolynomial.eval ζ Δ = 0} = 0 := by
  induction n with
  | zero =>
    have hempty : {ζ : Fin 0 → ℂ | MvPolynomial.eval ζ Δ = 0} = ∅ := by
      ext ζ
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h
      apply hΔ
      apply MvPolynomial.funext
      intro x
      rw [Subsingleton.elim x ζ, h, map_zero]
    rw [hempty, measure_empty]
  | succ n ih =>
    set P := MvPolynomial.finSuccEquiv ℂ n Δ with hP
    have hP0 : P ≠ 0 := by
      rw [hP, ne_eq, map_eq_zero_iff _ (MvPolynomial.finSuccEquiv ℂ n).injective]
      exact hΔ
    obtain ⟨k, hk⟩ : ∃ k, P.coeff k ≠ 0 := by
      by_contra h
      push Not at h
      exact hP0 (Polynomial.ext (by simpa using h))
    have hRec3 := ih (P.coeff k) hk
    set Z := {ζ : Fin (n + 1) → ℂ | MvPolynomial.eval ζ Δ = 0} with hDataZ
    have hZMeasurable : MeasurableSet Z :=
      (isClosed_eq (MvPolynomial.continuous_eval Δ) continuous_const).measurableSet
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0 with he
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℂ)) 0
    have h1 : volume Z = ((volume : Measure ℂ).prod (Measure.pi fun _ : Fin n => (volume : Measure ℂ)))
        (e.symm ⁻¹' Z) := by
      rw [← hmp.measure_preimage_equiv]
      congr 1
      ext ζ
      show ζ ∈ Z ↔ e.symm (e ζ) ∈ Z
      rw [e.symm_apply_apply]
    rw [h1, Measure.prod_apply_symm (e.symm.measurable hZMeasurable)]
    have hae : ∀ᵐ s ∂(Measure.pi fun _ : Fin n => (volume : Measure ℂ)),
        MvPolynomial.eval s (P.coeff k) ≠ 0 := by
      rw [ae_iff]
      simp only [ne_eq, not_not]
      rw [← volume_pi]
      exact hRec3
    have : (fun s => (volume : Measure ℂ) ((fun y => (y, s)) ⁻¹' (e.symm ⁻¹' Z)))
        =ᵐ[Measure.pi fun _ : Fin n => (volume : Measure ℂ)] 0 := by
      filter_upwards [hae] with s hs
      have hq : P.map (MvPolynomial.eval s) ≠ 0 := by
        intro h
        apply hs
        rw [← Polynomial.coeff_map, h, Polynomial.coeff_zero]
      apply Set.Finite.measure_zero
      refine (Polynomial.finite_setOfPred_isRoot hq).subset ?_
      intro y hy
      simp only [mem_preimage, hDataZ, mem_ofPred_eq] at hy
      simp only [mem_ofPred_eq, Polynomial.IsRoot.def]
      rw [← MvPolynomial.eval_eq_eval_mv_eval']
      convert hy using 2
      simp [he, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rfl
    rw [lintegral_congr_ae this]
    simp

private lemma isPreconnected_diff_finite {W F : Set ℂ} (hW : Convex ℝ W) (hOpen43 : IsOpen W)
    (hF : F.Finite) : IsPreconnected (W \ F) := by
  have hLineNull : ∀ x f : ℂ, volume (AffineSubspace.mk' f (ℝ ∙ (f - x)) : Set ℂ) = 0 := by
    intro x f
    apply Measure.addHaar_affineSubspace
    intro htop
    have h := congrArg AffineSubspace.direction htop
    rw [AffineSubspace.direction_mk', AffineSubspace.direction_top] at h
    have h1 := finrank_span_le_card (R := ℝ) ({f - x} : Set ℂ)
    rw [h, finrank_top, Complex.finrank_real_complex] at h1
    simp at h1
  refine isPreconnected_of_forall_pair ?_
  intro x hx y hy
  set B : Set ℂ := ⋃ f ∈ F, ((AffineSubspace.mk' f (ℝ ∙ (f - x)) : Set ℂ) ∪
    (AffineSubspace.mk' f (ℝ ∙ (f - y)) : Set ℂ)) with hBDef
  have hB : volume B = 0 :=
    (measure_biUnion_null_iff hF.countable).2 fun f _ => measure_union_null (hLineNull x f) (hLineNull y f)
  obtain ⟨m, hmMemW, hmNotMemB⟩ : (W \ B).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
    exact (hOpen43.measure_pos volume ⟨x, hx.1⟩).ne' (measure_mono_null h hB)
  have hLineAvoid : ∀ z ∈ W \ F, (∀ f ∈ F, m ∉ (AffineSubspace.mk' f (ℝ ∙ (f - z)) : Set ℂ)) →
      segment ℝ z m ⊆ W \ F := by
    intro z hz hAvoid w hw
    refine ⟨hW.segment_subset hz.1 hmMemW hw, fun hwMem => hAvoid w hwMem ?_⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
    have hBNeZero : b ≠ 0 := by
      rintro rfl
      have haEqOne : a = 1 := by linarith
      subst haEqOne
      exact hz.2 (by simpa using hwMem)
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
    refine ⟨a / b, ?_⟩
    have hab' : (a : ℂ) = 1 - b := by rw [eq_sub_iff_add_eq]; exact_mod_cast hab
    have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hBNeZero
    simp only [Complex.real_smul, vsub_eq_sub, Complex.ofReal_div, hab']
    field_simp
    ring
  refine ⟨segment ℝ x m ∪ segment ℝ m y, ?_, ?_, ?_, ?_⟩
  · refine union_subset (hLineAvoid x hx fun f hf hm => hmNotMemB ?_) ?_
    · exact mem_biUnion hf (Or.inl hm)
    · rw [segment_symm]
      exact hLineAvoid y hy fun f hf hm => hmNotMemB (mem_biUnion hf (Or.inr hm))
  · exact Or.inl (left_mem_segment ℝ x m)
  · exact Or.inr (right_mem_segment ℝ m y)
  · exact (convex_segment x m).isPreconnected.union m (right_mem_segment ℝ x m)
      (left_mem_segment ℝ m y) (convex_segment m y).isPreconnected

private lemma isPreconnected_polynomial_nonzero {n : ℕ} {O : Set (ComplexVec n)} {Δ : MvPolynomial (Fin n) ℂ}
    (hO : IsOpen O) (hc : Convex ℝ O) : IsPreconnected {ζ ∈ O | MvPolynomial.eval ζ Δ ≠ 0} := by
  refine isPreconnected_of_forall_pair ?_
  intro a ha b hb
  set L : ℂ → ComplexVec n := fun t => a + t • (b - a)
  have hLc : Continuous L := by fun_prop
  set q : Polynomial ℂ :=
    MvPolynomial.aeval (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i - a i)) Δ with hqDef2
  have hq : ∀ t, q.eval t = MvPolynomial.eval (L t) Δ := by
    intro t
    have h := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := ℂ)
      (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i - a i)) (Polynomial.aeval t)) Δ
    simp only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] at h
    rw [hqDef2, h, MvPolynomial.aeval_eq_eval]
    congr 2
    funext i
    simp [L]
  have hqNeZero : q ≠ 0 := by
    intro h
    have h0 := hq 0
    rw [h] at h0
    simp [L] at h0
    exact ha.2 h0.symm
  have hOpen43 : IsOpen (L ⁻¹' O) := hO.preimage hLc
  have hConvex : Convex ℝ (L ⁻¹' O) := by
    intro s hs u hu c d hc0 hd hcd
    have h := hc hs hu hc0 hd hcd
    have hSumOne : (c : ℂ) + d = 1 := by exact_mod_cast hcd
    show L (c • s + d • u) ∈ O
    convert h using 1
    funext i
    simp only [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul, Pi.sub_apply]
    linear_combination (-(a i)) * hSumOne
  refine ⟨L '' (L ⁻¹' O \ {t | q.IsRoot t}), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨ht.1, fun h0 => ht.2 (by simp only [mem_ofPred_eq, Polynomial.IsRoot, hq, h0])⟩
  · refine ⟨0, ⟨by simpa [L] using ha.1, fun h0 => ha.2 ?_⟩, by simp [L]⟩
    simpa [Polynomial.IsRoot, hq, L] using h0
  · refine ⟨1, ⟨by simpa [L] using hb.1, fun h0 => hb.2 ?_⟩, by simp [L]⟩
    simpa [Polynomial.IsRoot, hq, L] using h0
  · exact (isPreconnected_diff_finite hConvex hOpen43 (Polynomial.finite_setOfPred_isRoot hqNeZero)).image L
      hLc.continuousOn

theorem polynomial_complement_facts : PolynomialComplementFacts := by
  intro n O Δ hO hΔ
  have hRec3 := volume_zero_set_mv_polynomial_eq_zero n Δ hΔ
  refine ⟨?_, hRec3, fun hc => isPreconnected_polynomial_nonzero hO hc⟩
  intro ζ hζ
  rw [mem_closure_iff_nhds]
  intro t ht
  by_contra hNonzero
  rw [not_nonempty_iff_eq_empty] at hNonzero
  have hsub : interior t ∩ O ⊆ {ζ : ComplexVec n | MvPolynomial.eval ζ Δ = 0} := by
    intro x hx
    by_contra hx'
    have : x ∈ t ∩ {ζ ∈ O | MvPolynomial.eval ζ Δ ≠ 0} := ⟨interior_subset hx.1, hx.2, hx'⟩
    rw [hNonzero] at this
    exact this
  have hpos : 0 < volume (interior t ∩ O) :=
    (isOpen_interior.inter hO).measure_pos volume ⟨ζ, mem_interior_iff_mem_nhds.2 ht, hζ⟩
  exact hpos.ne' (measure_mono_null hsub hRec3)

end ArithmeticCore.MilnorWood2.ArithmeticModel
