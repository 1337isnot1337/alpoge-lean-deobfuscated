/- Reading edition
Proves the gap change, monotone subadditivity, scaling invariance, and shift compatibility
steps, plus extremal selection and filling lemmas for admissible index families.
-/

import P.SurfaceInequalities.S.ScaledSpanMembership
import P.SurfaceInequalities.G.GaloisActionTransport
import P.SurfaceInequalities.F.FamilyEnlargementMonotonicity
import P.SurfaceInequalities.S.ScalingInvarianceOfFamilies
import P.SurfaceInequalities.S.ShiftCompatibilityUnderBasisChange

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.IsAdmissible9

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

open labelSymmetryTransport in
theorem gap_change_proof : GapChangeCriterionOfInputs := by
  intro o L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE j hj b b' n N d d' y hm ⟨hF, z, μ, 𝒱, h2, h3⟩
  have hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f) := (o.k.form.commutesD Ω F E.X j hj.x).1
  have h : ∀ a, b'.1 a = b.1 (j.τ a) := hm
  have hT : ∀ (a : F) w, tensorConjugation j ρ (a • w) = (j.σ : F →+* F) a • tensorConjugation j ρ w := fun a w => by ext <;> simp [tensorConjugation]
  have hu : ∀ e, tensorConjugation j ρ (up F e) = up F (j.τ ∘ e) := fun e => by simpa using tensorConj_smul_up (j := j) 1 e
  obtain ⟨μ', hMuSpec, hMuBound, -⟩ := o.boundData L Ω F t hb hg ρ r E η ξ hE j hj b b' n d μ 𝒱 _ hm h3
  have fl : ∀ e : Finset (GeneratorDatum Ω F ρ), ContainsScaledCoordinateLifts d e → ContainsScaledCoordinateLifts (d.image (GeneratorDatum.mapEmbedding2 j)) (e.image (GeneratorDatum.mapEmbedding2 j)) := by
    intro e he V hV _ hi' v
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
    have := semilinear_map_mem_of_mem_span (j.σ : F →+* F) (fun _ h => h) _ hT (U := unitSubmodule (auxiliaryImage (e.image (GeneratorDatum.mapEmbedding2 j))) V)
      (fun s hs => Submodule.subset_span (by rw [tensors_image_action]; exact ⟨s, hs, rfl⟩))
      (he (V.comap (j.σ : F →+* F)) (fun a => by
        rw [ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, j.comm]
        exact hV _) i hi (j.τ.symm ∘ v))
    rwa [tensorConj_smul_up, show j.τ ∘ j.τ.symm ∘ v = v from funext fun _ => by simp] at this
  refine ⟨⟨isAdmissible_image_modularAction hj hF.adm, ⟨fl _ hF.fill.1, fl _ hF.fill.2⟩, fun V hV => ?_, ?_⟩, z, μ', hMuSpec, detBound_action hj hm h2, hMuBound⟩
  · obtain ⟨u, x, z, m, _, l, hu0, hx, hvu, heq, hp, ⟨c, p₀, hp₀, rfl⟩, hl⟩ := hF.span5 _ (gradeExposed_comap h hV)
    refine ⟨1 * j.σ u, j.σ x, j.σ z, j.σ m, j.τ ∘ (c • p₀), tensorConjugation j ρ l, by simpa using hu0, by simpa using hx,
      by rw [one_mul, ← transport_valuation_apply, hvu, sMax_action_eq], ?_, (mem_lattice_action_iff h d _).2 hp,
      ⟨j.τ c, j.τ ∘ p₀, by rw [← Finset.mem_coe, directions_image_action]; exact ⟨p₀, hp₀, rfl⟩, by ext; simp⟩, ?_⟩
    · have := congrArg (valueGroupTransport j.σ V) heq
      rwa [transport_mul, transport_mul, transport_pow, transport_pow, transport_valuation_apply, ← slotDegree_comap_conj hj, ← sup_l_action_eq hj, ← secondSup_action_eq, map_mul,
        ← one_mul (j.σ u)] at this
    · rw [← hu]
      refine hl.map (j.σ : F →+* F) (fun _ h => h) _ hT (fun _ => rfl) (rho_tensorConj hj) 1 ?_ ?_
        (fun g hg => by rw [scaled_span_one, ← tensors_image_action]; exact Submodule.subset_span hg) (by rw [scaled_span_one, tensors_image_action])
      · rintro _ ⟨e, he, rfl⟩
        exact ⟨_, (mem_lattice_action_iff h d _).2 he, (hu e).symm⟩
      · rintro _ ⟨i, hi, rfl⟩
        exact ⟨_, Finset.mem_image_of_mem _ hi, by simpa [conjProdAddHom, GeneratorDatum.mapEmbedding2, Prod.map] using pairConj_generatorPencil hj hD 1 i.φ⟩
  · obtain ⟨c, hc⟩ := hF.hPreserved3
    refine ⟨c, ?_⟩
    rw [lattice_action_eq h]
    rintro _ ⟨v, hvMem, rfl⟩
    have := hc v hvMem
    rwa [h, map_mul, map_sub, hj.base, hj.const, ← dotProduct_conj_fixed j.τ _ _ hj.κ] at this

theorem exists_sup_scalar_valuation_eq {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {ρ r n : ℕ} {E : Ext Ω F ρ r}
    {d : Finset (GeneratorDatum Ω F ρ)} (h : PreservesConstantsAndValuation E n d) (V : ValuationSubring F) : ∃ i ∈ d, supScalarValuation d V = V.valuation i.s :=
  Finset.exists_mem_eq_sup d (h.base.1.imp fun _ h => h.1) _

theorem ContainsScaledCoordinateLifts.le {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {ρ r n : ℕ} {E : Ext Ω F ρ r}
    {d d' : Finset (GeneratorDatum Ω F ρ)} (hf : ContainsScaledCoordinateLifts d d') (h : PreservesConstantsAndValuation E n d) {V : ValuationSubring F}
    (hV : ∀ a, algebraMap Ω F a ∈ V) {s : F} (hs : V.valuation s ≤ supScalarValuation d V) (e : Fin ρ → Ω) :
    s • up F e ∈ unitSubmodule (auxiliaryImage d') V := by
  obtain ⟨i, hi, e1⟩ := exists_sup_scalar_valuation_eq h V
  by_cases h0 : i.s = 0
  · rw [e1, h0, map_zero, le_zero_iff, map_eq_zero] at hs
    simp [hs]
  · exact smul_mem_of_div_mem h0 ((valuation_le_iff_div_mem5 V h0).1 (e1 ▸ hs)) (hf V hV i hi e)

open LocalDropAssembly.GrowthFunctionBoundedEnlargement in
theorem monotonicity_proof : monotoneSubadditiveReduction := by
  intro o L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE b n N d d' e e' y ⟨hF, z, μ, 𝒱, h2, h3⟩ hs hs' hd hd'
  have fl : ∀ f f' : Finset (GeneratorDatum Ω F ρ), f ⊆ f' → ContainsScaledCoordinateLifts d f → ContainsScaledCoordinateLifts e f' := fun f f' hf h V hV i hi v =>
    Submodule.span_mono (generator_image_mono hf) (h.le hF.adm hV
      (sMax_eq_of_cover hs hd (fun a _ => hV a) ▸ Finset.le_sup (f := fun i => V.valuation i.s) hi) v)
  refine ⟨⟨admissible_mono8 hs hd E n hF.adm, ⟨fl _ _ hs hF.fill.1, fl _ _ hs' hF.fill.2⟩, fun V hV => ?_,
    lattice_action_eq hs hd ▸ hF.hPreserved3⟩, z, μ, 𝒱, detBound_mono hs hd E h2, count_of_bounded_enlargement hs hd E n o.k.saturated_of_lift_base t h3⟩
  obtain ⟨u, x, z, m, p, l, hu0, hx, hvu, heq, hp, ⟨c, p₀, hp₀, e1⟩, hl⟩ := hF.span5 _ hV
  refine ⟨1 * u, x, z, m, p, l, by simpa using hu0, hx, by rw [one_mul, hvu, sMax_eq_of_cover hs hd hV],
    by rw [one_mul, sup_second_valuation_eq_of_enlargement hs hd hV, heq], lattice_action_eq hs hd ▸ hp, ⟨c, p₀, directions_mono hs hp₀, e1⟩,
    hl.map (RingHom.id F) (fun _ h => h) (AddMonoidHom.id _) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) 1
      (fun _ h => lattice_action_eq hs hd ▸ h) (fun _ ⟨i, hi, h⟩ => ⟨i, hs hi, h⟩) (fun g hg => ?_) ?_⟩
  · simpa [scaled_span_one, ← span_tensors_eq_of_cover hs hd hV] using Submodule.subset_span hg
  · simp only [scaled_span_one, AddMonoidHom.id_apply, Set.image_id']
    refine le_antisymm (Submodule.span_le.2 fun g hg => ?_) (Submodule.span_mono (generator_image_mono hs'))
    obtain ⟨i, hi, rfl⟩ := exists_of_mem_tensors hg
    exact hd' i hi V hV

open LocalDropAssembly.InfiniteDepthScaling in
theorem scaling_invariance_proof : InfiniteDepthScalingOfInputs := by
  intro o L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE b n N d d' y c hc ⟨hF, z, μ, 𝒱, h2, h3⟩
  have hc' : algebraMap Ω F c ≠ 0 := by simpa using hc
  have fl : ∀ e : Finset (GeneratorDatum Ω F ρ), ContainsScaledCoordinateLifts d e → ContainsScaledCoordinateLifts (d.image (GeneratorDatum.scale15 c)) (e.image (GeneratorDatum.scale15 c)) := by
    intro e he V hV _ hi' v
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
    rw [unitSubmodule, tensors_image_scale_eq, mem_span_smul_image_iff hc', show (i.scale15 c).s = _ from Algebra.smul_def c i.s, mul_smul,
      inv_smul_smul₀ hc']
    exact he V hV i hi v
  refine ⟨⟨admissible_scale hc hF.adm, ⟨fl _ hF.fill.1, fl _ hF.fill.2⟩, fun V hV => ?_,
    (lattice_scale_eq (d := d) b.1 hc).symm ▸ hF.hPreserved3⟩, z, μ, 𝒱, detBound_scale hc h2, count_scale o.k.saturated_of_lift_base.existence3 o.k.saturated_of_lift_base.valZero hc h3⟩
  obtain ⟨u, x, z, m, p, l, hu0, hx, hvu, heq, hp, ⟨c₀, p₀, hp₀, e1⟩, hl⟩ := hF.span5 _ hV
  refine ⟨algebraMap Ω F c * u, x, z, m, p, l, mul_ne_zero hc' hu0, hx, by rw [map_mul, hvu, sMax_scale_eq], ?_,
    (lattice_scale_eq (d := d) b.1 hc).symm ▸ hp, ⟨c₀ / c, c • p₀, by rw [← Finset.mem_coe, directions_image_scale_eq]; exact ⟨p₀, hp₀, rfl⟩,
      by rw [smul_smul, div_mul_cancel₀ _ hc, e1]⟩,
    hl.map (RingHom.id F) (fun _ h => h) (AddMonoidHom.id _) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) _
      (fun _ h => (lattice_scale_eq (d := d) b.1 hc).symm ▸ h) (fun _ ⟨i, hi, h⟩ => ⟨_, Finset.mem_image_of_mem _ hi, h⟩)
      (fun g hg => ?_) (by simp [scaledSpan, tensors_image_scale_eq])⟩
  · rw [secondSup_scale_eq, mul_pow, mul_assoc, heq, mul_left_comm x, map_mul _ _ (x * u), mul_pow, mul_assoc]
  · rw [tensors_image_scale_eq] at hg
    exact Submodule.subset_span (by simpa using hg)

open LocalDropAssembly.GrowthFunctionChangeOfBasis in
theorem shift_compatible_holds : ShiftCompatibleStep := by
  intro o L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE m hm n N b d d' y ⟨hF, z, μ, 𝒱, h2, h3⟩
  let T : SubFamily F ρ →ₗ[F] SubFamily F ρ := (m.map (algebraMap Ω F)).vecMulLinear.prodMap LinearMap.id
  have hg' : ∀ e : Finset (GeneratorDatum Ω F ρ), (auxiliaryImage (e.image (GeneratorDatum.changeBasis m)) : Set (SubFamily F ρ)) = T '' auxiliaryImage e := fun e => by
    rw [equalityExponent_image_select, Finset.coe_image]
    rfl
  have hu : ∀ e, T (up F e) = up F (e ᵥ* m) := fun e => by
    ext <;> simp [T, up, Matrix.vecMul, dotProduct]
  have fl : ∀ e : Finset (GeneratorDatum Ω F ρ), ContainsScaledCoordinateLifts d e → ContainsScaledCoordinateLifts (d.image (GeneratorDatum.changeBasis m)) (e.image (GeneratorDatum.changeBasis m)) := by
    intro e he V hV _ hi' v
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
    obtain ⟨v, rfl⟩ := (vecMulLinearEquiv m hm).surjective v
    have := linear_map_mem_of_mem_span T (U := unitSubmodule (auxiliaryImage (e.image (GeneratorDatum.changeBasis m))) V)
      (fun s hs => Submodule.subset_span (by rw [hg']; exact ⟨s, hs, rfl⟩)) (he V hV i hi v)
    rwa [map_smul, hu] at this
  refine ⟨⟨admissible_image_select E m hm n d hF.adm, ⟨fl _ hF.fill.1, fl _ hF.fill.2⟩, fun V hV => ?_,
    uniform_drop_image_select t E m hm _ d hF.hPreserved3⟩, z, μ, 𝒱, drop_bound_image_select E m hm _ d z y h2, count_image_select t E m n _ d μ 𝒱 _ h3⟩
  obtain ⟨u, x, z, m', p, l, hu0, hx, hvu, heq, hp, ⟨c₀, p₀, hp₀, e1⟩, hl⟩ := hF.span5 _ hV
  refine ⟨1 * u, x, z, m', p ᵥ* m, T l, by simpa using hu0, hx, by rw [one_mul, hvu, scalarPart_image_select],
    by rw [one_mul, signMatrix_image_select]; exact heq, by rw [integralSet_image_select _ m hm]; exact ⟨p, hp, rfl⟩,
    ⟨c₀, p₀ ᵥ* m, by rw [vectors_image_select]; exact Finset.mem_image_of_mem _ hp₀, by rw [e1, Matrix.smul_vecMul]⟩, ?_⟩
  rw [← hu]
  refine hl.map (RingHom.id F) (fun _ h => h) T.toAddMonoidHom T.map_smul (fun _ => rfl) (rho_vecMul_map E.κ m) 1 ?_
    (fun _ ⟨i, hi, h⟩ => ⟨_, Finset.mem_image_of_mem _ hi, h⟩)
    (fun g hg => by rw [scaled_span_one]; exact Submodule.subset_span (hg' d ▸ hg)) (by rw [scaled_span_one, hg']; rfl)
  rintro _ ⟨e, he, rfl⟩
  exact ⟨_, by rw [integralSet_image_select _ m hm]; exact ⟨e, he, rfl⟩, (hu e).symm⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.IsAdmissible9
