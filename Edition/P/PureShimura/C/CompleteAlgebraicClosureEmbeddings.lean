/- Reading edition
Constructs complete algebraically closed normed fields isomorphic to ℂ containing densely
embedded valued fields, and shows isometric dense embeddings extend uniquely to isometric
isomorphisms, with Cauchy limits transported back.
-/

import P.PureShimura.W.WittVectorAbsoluteValues

set_option autoImplicit false
noncomputable section
namespace PureShimura2.AdicBranch.U
open Cardinal Polynomial Filter Function Topology UniformSpace
def algebraicElements {K C : Type} [Field K] [Field C] (f : K →+* C) : Set C := {a | ∃ q : K[X], q ≠ 0 ∧ q.eval₂ f a = 0}
theorem algebraicElements.map {K C C' : Type} [Field K] [Field C] [Field C'] {f : K →+* C} {a : C} (h : a ∈ algebraicElements f) (g : C →+* C') :
    g a ∈ algebraicElements (g.comp f) := h.imp fun q c => ⟨c.1, by rw [← hom_eval₂, c.2, map_zero]⟩
theorem algebraicElements.to {K C : Type} [Field K] [Field C] {f : K →+* C} {a : C} (h : a ∈ algebraicElements f) {E : Subfield C} (m : ∀ b, f b ∈ E) :
    IsAlgebraic E a := h.elim fun q c => ⟨q.map (f.codRestrict E m), map_ne_zero c.1, by rw [aeval_def, eval₂_map]; exact c.2⟩
theorem algebraicElements.of_dist_le2 {K C : Type} [Field K] [Field C] {f : K →+* C} {a : C} {E : Subfield C} (h : IsAlgebraic E a)
    (m : ∀ b ∈ E, ∃ c, f c = b) : a ∈ algebraicElements f := by
  obtain ⟨q, q0, e⟩ := h
  obtain ⟨q', w⟩ := (mem_lifts (f := f) (q.map (algebraMap E C))).1 ((lifts_iff_coeff_lifts _).2 fun n => by
    rw [coeff_map]; exact m _ (q.coeff n).2)
  exact ⟨q', fun z => map_ne_zero q0 (w.symm.trans (by rw [z, Polynomial.map_zero])), by rwa [← eval_map, w, eval_map_algebraMap]⟩
variable {C C' : Type} [NormedField C] [CompleteSpace C] [NormedField C'] [CompleteSpace C']
theorem exists_isometric_extension_of_dense {L : Type} [NormedField L] (F : L →+* C) (G : L →+* C') (f : ∀ x, ‖F x‖ = ‖x‖) (g : ∀ x, ‖G x‖ = ‖x‖)
    (hDense5 : DenseRange F) (dg : DenseRange G) : ∃ τ : C ≃+* C', (∀ a, ‖τ a‖ = ‖a‖) ∧ ∀ x, τ (F x) = G x := by
  have hUnifContG := (AddMonoidHomClass.isometry_of_norm G g).uniformContinuous
  have hUnifIndF := (AddMonoidHomClass.isometry_of_norm F f).isUniformInducing
  obtain ⟨T, t1, t2⟩ : ∃ T : C →+* C', Continuous T ∧ ∀ x, T (F x) = G x := ⟨IsDenseInducing.extendRingHom hUnifIndF hDense5 hUnifContG,
    (uniformContinuous_uniformly_extend hUnifIndF hDense5 hUnifContG).continuous, (hUnifIndF.isDenseInducing hDense5).extend_eq hUnifContG.continuous⟩
  have n : ∀ a, ‖T a‖ = ‖a‖ := fun a => hDense5.induction_on a (isClosed_eq t1.norm continuous_norm) fun b => by rw [t2, f, g]
  exact ⟨RingEquiv.ofBijective T ⟨T.injective, fun a => dg.induction_on (p := (· ∈ Set.range T)) a
    (AddMonoidHomClass.isometry_of_norm T n).isClosedEmbedding.isClosed_range fun b => ⟨_, t2 b⟩⟩, n, t2⟩
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed C] [IsAlgClosed C']
theorem up (f : K →+* C) (h : ∀ a, ‖f a‖ = ‖a‖) (d : Dense (algebraicElements f)) : ∃ F : AlgebraicClosure K →+* C,
    (∀ a, F (algebraMap K _ a) = f a) ∧ (∀ x, ‖F x‖ = spectralNorm K (AlgebraicClosure K) x) ∧ DenseRange F := by
  obtain ⟨F, e⟩ : ∃ F : AlgebraicClosure K →+* C, F.comp (algebraMap K _) = f :=
    letI := f.toAlgebra
    ⟨_, (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] C).comp_algebraMap⟩
  exact ⟨F, RingHom.congr_fun e, spectralNorm_unique_field_norm_ext (f := (normAbsoluteValue C).comp F.injective) fun x =>
    (congrArg norm (RingHom.congr_fun e x)).trans (h x), d.mono (by
      rintro a ⟨q, q0, c⟩
      exact (IsAlgClosed.splits (q.map (algebraMap K (AlgebraicClosure K)))).mem_range_of_isRoot (map_ne_zero q0) (i := F) (by
        rwa [IsRoot, Polynomial.map_map, eval_map, e]))⟩
theorem ext (f : K →+* C) (g : K →+* C') (hf : ∀ a, ‖f a‖ = ‖a‖) (hg : ∀ a, ‖g a‖ = ‖a‖) (hDense5 : Dense (algebraicElements f))
    (dg : Dense (algebraicElements g)) : ∃ τ : C ≃+* C', (∀ a, ‖τ a‖ = ‖a‖) ∧ ∀ a, τ (f a) = g a := by
  obtain ⟨F, f1, f2, hFSpec⟩ := up f hf hDense5
  obtain ⟨G, g1, g2, hGSpec⟩ := up g hg dg
  obtain ⟨τ, a, b⟩ := @exists_isometric_extension_of_dense C C' _ _ _ _ _ (spectralNorm.normedField K (AlgebraicClosure K)) F G f2 g2 hFSpec hGSpec
  exact ⟨τ, a, fun x => (congrArg τ (f1 x)).symm.trans ((b _).trans (g1 x))⟩
theorem exists_complete_algClosed_embedding (L : Type) [NontriviallyNormedField L] [IsUltrametricDist L] [IsAlgClosed L] [CharZero L] (c : #L ≤ 𝔠) :
    ∃ (C : Type) (_ : NormedField C) (_ : IsUltrametricDist C) (_ : CompleteSpace C) (_ : IsAlgClosed C) (_ : ℂ ≃+* C)
      (F : L →+* C), (∀ x, ‖F x‖ = ‖x‖) ∧ DenseRange F := by
  have : IsUltrametricDist (Completion L) := .of_normedAlgebra L
  have : CharZero (Completion L) := charZero_of_injective_algebraMap (algebraMap L (Completion L)).injective
  let _ : NontriviallyNormedField (Completion L) := ⟨(NontriviallyNormedField.non_trivial (α := L)).elim fun x h =>
    ⟨x, h.trans_eq (Completion.norm_coe x).symm⟩⟩
  have a : IsAlgClosed (Completion L) := IsAlgClosed.of_denseRange (K := L) Completion.denseRange_coe
  obtain ⟨J⟩ : Nonempty (ℂ ≃+* Completion L) := IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (aleph0_lt_continuum.trans_eq mk_complex.symm) (Cardinal.eq.1 (mk_complex.trans
      ((continuum_le_cardinal_of_nontriviallyNormedField _).antisymm ((mk_le_of_surjective
        (f := fun u : ℕ → L => limUnder atTop fun n => (u n : Completion L)) fun x => by
          obtain ⟨u, u1, hSeqTendsto⟩ := mem_closure_iff_seq_limit.1 (Completion.denseRange_coe x)
          choose y hy using u1
          exact ⟨y, by simp only [hy]; exact hSeqTendsto.limUnder_eq⟩).trans (card_seq_le_continuum c)))))
  exact ⟨Completion L, inferInstance, inferInstance, inferInstance, a, J, Completion.coeRingHom, Completion.norm_coe,
    Completion.denseRange_coe⟩
theorem composeLeft [CharZero K] (c : #K ≤ 𝔠) : ∃ (C : Type) (_ : NormedField C) (_ : IsUltrametricDist C) (_ : CompleteSpace C)
    (_ : IsAlgClosed C) (_ : ℂ ≃+* C) (f : K →+* C), (∀ a, ‖f a‖ = ‖a‖) ∧
      Dense {a | ∃ q : K[X], q.Monic ∧ q.eval₂ f a = 0 ∧ (‖a‖ ≤ 1 → ∀ n, ‖q.coeff n‖ ≤ 1)} := by
  let _ := spectralNorm.nontriviallyNormedField K (AlgebraicClosure K)
  have : IsUltrametricDist (AlgebraicClosure K) := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    (isNonarchimedean_spectralNorm (K := K) (L := AlgebraicClosure K))
  obtain ⟨C, a1, a2, a3, hCSpec, J, F, f, d⟩ := exists_complete_algClosed_embedding (AlgebraicClosure K) (cardinal_algebraicClosure_le_continuum c)
  refine ⟨C, a1, a2, a3, hCSpec, J, F.comp (algebraMap K _), fun a => (f _).trans (spectralNorm_extends a), d.mono ?_⟩
  rintro _ ⟨x, rfl⟩
  have m := minpoly.monic (Algebra.IsIntegral.isIntegral (R := K) x)
  exact ⟨_, m, (hom_eval₂ _ _ F x).symm.trans ((congrArg F (minpoly.aeval K x)).trans F.map_zero), fun l =>
    (spectralValue_le_one_iff m).1 ((f x).symm.trans_le l)⟩
theorem transportModel {Ω : Type} [Field Ω] [IsAlgClosed Ω] (ν : AbsoluteValue Ω ℝ) (torsion_bound_of_projection_inputs : ∀ x : ℕ → Ω,
    Tendsto (fun i => ν (x (i + 1) - x i)) atTop (𝓝 0) → ∃ a, Tendsto (fun i => ν (x i - a)) atTop (𝓝 0)) :
    ∃ (C : Type) (_ : NormedField C) (_ : CompleteSpace C) (_ : IsAlgClosed C) (J : Ω ≃+* C), ∀ a, ‖J a‖ = ν a := by
  let n := ν.toNormedField
  refine ⟨Ω, n, Metric.complete_of_cauchySeq_tendsto fun u c => (torsion_bound_of_projection_inputs u ?_).imp fun a h =>
    tendsto_iff_norm_sub_tendsto_zero.2 h, ‹_›, RingEquiv.refl Ω, fun _ => rfl⟩
  exact ((cauchySeq_iff_tendsto_dist_atTop_0.1 c).comp (tendsto_atTop_mono (f := fun i => (i, i)) (g := fun i => (i + 1, i))
    (fun i => ⟨i.le_succ, le_rfl⟩) tendsto_atTop_diagonal)).congr fun i => dist_eq_norm _ _
omit [IsAlgClosed C] in
theorem exists_limit_of_cauchy_transport [IsUltrametricDist C] (J : ℂ ≃+* C) {x : ℕ → ℂ} (h : Tendsto (fun i => ‖J (x (i + 1) - x i)‖) atTop (𝓝 0)) :
    ∃ a, Tendsto (fun i => ‖J (x i - a)‖) atTop (𝓝 0) ∧ Tendsto (fun i => J (x i)) atTop (𝓝 (J a)) := by
  simp only [map_sub] at h ⊢
  obtain ⟨a, c⟩ := cauchySeq_tendsto_of_complete (NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero
    (f := fun i => J (x i)) (tendsto_zero_iff_norm_tendsto_zero.2 h))
  obtain ⟨a, rfl⟩ := J.surjective a
  exact ⟨a, tendsto_iff_norm_sub_tendsto_zero.1 c, c⟩

end PureShimura2.AdicBranch.U
