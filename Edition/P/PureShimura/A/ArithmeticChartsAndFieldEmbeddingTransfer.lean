/- Reading edition
Lifts points between chart algebras along compatible morphisms and combines étale,
lifting, projection and chart existence inputs to establish the field embedding transfer
statement.
-/

import P.PureShimura.C.ChartAlgebraLiftingProperties

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.ArithmeticComputability
open Matrix MvPolynomial NumberField PureShimura2.normProduct CompatibleTransport IsLocalRing
open Subring (inclusion)
open matrixSubring2 (EquivariantBasisChanges natSmulCancels)
variable {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} {W : CompatibleTransport D C s K} {l N : ℕ} {H : Transfer4.WeightedLieData s.N l} {p : ℕ} [hp : Fact p.Prime] {v : Place2 p}
  {M M' d : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {δ : W.GaussianFiltrationData v M R} {δ' : W.GaussianFiltrationData v M' R'} {a : GaussianRayAgreement v C s M} {b : GaussianRayAgreement v C s M'}
  {ι : R →+* a.R} {ι' : R' →+* b.R} {y : Vec2 D.n ℝ} {α : SquareMatrix D.n ℚ} {j : Fin W.n} {i : Fin (C.r 3)} {E : Matrix (Fin s.N) (Fin D.n) ℂ}

theorem height_properties_of_number_field_eq (A : W.FieldOfDefinition H N) (P : W.GoodPrimeData N v) (etale_coordinate_ring_properties : EtaleCoordinateProperties) (hProjection13 : LiftingStatement5) (torsion_bound_of_projection_inputs : UniversalLiftExists) (hElim2 : HenselianLifting) (assemble_translate_framework : lowRankChartStability) (fib : RelativeScaledBasisBound) (new : exists_canonical_frobenius_evaluation) (residue_agreement_statement_of_inputs : chartAlgebraExistence)
    (exists_congruence_elt_of_activity : chartMorphismUniqueness) {𝒢} (ok : W.isFiniteChartCover N 𝒢) (h' : Has2 b δ' ι') (hα : IsBoundedIsogeny D D d α) (hDvd27 : M' * d ^ 2 ∣ M) (cp : M.Coprime p) (m : y ∈ D.X) {x'}
    (t : b.On2 x' (translateWitt α y) E) : ∃ a ∈ W.chartAlgebraFamily v M, ∃ x η c, (∃ E, a.On2 x y E) ∧ RingHom.comp x η = x' ∧ Over a b η c α := by
  have hPStep := P.rowSchedule d α⁻¹ _ (rationalAut_inv hα) (b.fr _ _ _ t).1
  rw [← translate_mul, rationalAut_inv_mul hα, translate_one] at hPStep
  obtain ⟨n1, hN1Spec, -⟩ := new _ _ _ _ W _ H _ A p v P
  obtain ⟨j, ε₀, t₀⟩ := n1 y hPStep
  obtain ⟨S, hModLoc, cs, le⟩ := ((assemble_translate_framework _ _ _ _ W _ H _ A p v P j).2.2 δ'.j d α M hα cp).1 ((mul_dvd_mul_right δ'.hModLoc.exists_finite_valuation_conditions.1.2 _).trans hDvd27)
  have t' := heightBound_of h' t
  have pl : ∀ a : W.S δ'.j, W.consistentBlockSum y (W.π α a) (x' (ι' (δ'.φ a))) := fun a => (A.pull d α hα y m _ _).2 (t'.upper_companion δ'.hModLoc.le a)
  obtain ⟨ε, hEpsProp⟩ := exists_evalHom_to_valuation v fun s u => (mem_preimageSubring_iff m).1 (le_of_le_intClosure_chart hModLoc.exists_finite_valuation_conditions (intClosure_chart_le_preimage A (A.selectCoordinateBlock t₀)) (le.trans (intClosure_mono (sup_le (sup_le (le_preimageSubring_of_evalHom t₀)
    fun _ ⟨a, u, e⟩ => (mem_preimageSubring_iff m).2 ⟨_, (x' _).2, e ▸ pl ⟨a, u⟩⟩) (constantLift_le_preimage A m)))) u)
  obtain ⟨R₀, _, φ, g, x₀, hX0Prop, is, e₀⟩ := exists_etale_chart_lift hElim2 ok (ε.comp (inclusion hModLoc.le))
  obtain ⟨Q₀, _, δ₀, -, x₁, rfl, rfl, -, -, -, t₁, -⟩ := hN1Spec M j S hModLoc ε y R₀ φ g x₀ cp hEpsProp hX0Prop is e₀
  obtain ⟨Q, _, η, η', ζ, inducedMap, cm, rfl, e, -⟩ := hProjection13 _ Q₀ _ δ₀.inducedMap.1 p _ R' v.V (δ₀.lam.comp
    (((W.π α : W.F →+* W.F).comp (W.S δ'.j).subtype).codRestrict δ₀.S fun a => cs.1 ⟨a, a.2, rfl⟩)) δ'.φ (maximalIdeal v.V) x₁ (x'.comp ι')
    hp.out (phi_etale A etale_coordinate_ring_properties δ') inferInstance (natCast_mem_maximalIdeal v) isUnit_one_add_of_mem_maximal (RingHom.ext fun a => Subtype.ext ((t₁ ⟨W.π α a, _⟩).model_hom_ext_of_projection (pl a)))
  obtain ⟨δ₁, normExponent, t₂, -⟩ := (fib _ _ _ _ W _ H _ A p v P M Q (push δ₀ η inducedMap ζ t₁) M' R' δ').2 d α η' ζ y hα hDvd27 cs
    (fun a c u => (RingHom.congr_fun cm a).symm.trans (congrArg (η.comp δ₀.lam) (Subtype.ext u))) t₁ (e ▸ t')
  obtain ⟨a, ι, h⟩ := mk A P torsion_bound_of_projection_inputs residue_agreement_statement_of_inputs δ₁
  obtain ⟨x, rfl, o⟩ := on torsion_bound_of_projection_inputs P h t₂
  obtain ⟨θ, c, k⟩ := exists_over_of_morphism A P torsion_bound_of_projection_inputs exists_congruence_elt_of_activity h h' normExponent e
  exact ⟨a, mem_hom_iff_intertwines h, x, θ, c, o, k⟩

theorem finiteness_branch_of_auxiliary_results (etale_coordinate_ring_properties : EtaleCoordinateProperties) (hProjection13 : LiftingStatement5) (torsion_bound_of_projection_inputs : UniversalLiftExists) (hElim2 : HenselianLifting) (reg : GramDeterminantAndGenerationBounds) (assemble_translate_framework : lowRankChartStability) (fib : RelativeScaledBasisBound) (new : exists_canonical_frobenius_evaluation) (residue_agreement_statement_of_inputs : chartAlgebraExistence) (exists_congruence_elt_of_activity : chartMorphismUniqueness) : FieldEmbeddingTransfer := by
  intro D C s K W l H N A p hp v P 𝒢 ok
  have fin : ∀ M : ℕ, M.Coprime p → ∃ 𝓕 ⊆ W.chartAlgebraFamily v (3 * M), 𝓕.Finite ∧ ∀ y, inSomeLocalChart v C y → ∃ a ∈ 𝓕, ∃ x E, a.On2 x y E := fun M c => by
    obtain ⟨n, R, _, δ, k, -⟩ := (new _ _ _ _ W _ H _ A p v P).2.2 𝒢 ok _ (wittAdditionPullback P c).1 (wittAdditionPullback P c).2
    choose a ι h using fun i => mk A P torsion_bound_of_projection_inputs residue_agreement_statement_of_inputs (δ i)
    refine ⟨Set.range a, Set.range_subset_iff.2 fun i => mem_hom_iff_intertwines (h i), Set.finite_range a, fun y u => ?_⟩
    obtain ⟨i, x, t⟩ := k y u
    obtain ⟨x, -, o⟩ := on torsion_bound_of_projection_inputs P (h i) t
    exact ⟨_, ⟨i, rfl⟩, x, o⟩
  refine ⟨fun M y c u => ?_, fin, ?_, ?_, ?_⟩
  · obtain ⟨𝓕, w, -, k⟩ := fin M c
    exact (k y u).imp fun a h => ⟨w h.1, h.2⟩
  · rintro M d α y b ⟨R, _, δ, ι, h⟩ x' E c c' hα m t
    exact height_properties_of_number_field_eq A P etale_coordinate_ring_properties hProjection13 torsion_bound_of_projection_inputs hElim2 assemble_translate_framework fib new residue_agreement_statement_of_inputs exists_congruence_elt_of_activity ok h hα dvd_rfl ((wittAdditionPullback P c).2.mul_left (c'.pow_left 2)) m t
  · rintro L M u c b ⟨R, _, δ, ι, h⟩ x' y E t
    exact height_properties_of_number_field_eq A P etale_coordinate_ring_properties hProjection13 torsion_bound_of_projection_inputs hElim2 assemble_translate_framework fib new residue_agreement_statement_of_inputs exists_congruence_elt_of_activity ok h absoluteHeight_self (by simpa using u) (wittAdditionPullback P c).2 (heightBound_of h t).mem_hom_iff_intertwines ((translate_one y).symm ▸ t)
  · rintro M a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ x x' y E E' t t'
    have F := fib _ _ _ _ W _ H _ A p v P M
    have t := heightBound_of h t
    have t' := heightBound_of h' t'
    obtain ⟨Q, _, δ₁, η, η', ζ, normExponent, hQAux, hQSup, cm, e, e'⟩ := (F R δ M R' δ').1 v.V (maximalIdeal v.V) (x.comp ι) (x'.comp ι') inferInstance
      (natCast_mem_maximalIdeal v) isUnit_one_add_of_mem_maximal P.pr.2.2.1.toIsHausdorff fun l l' a b a' b' h1 h2 h3 h4 => Subtype.ext <|
        (congrArg₂ (· * ·) (hMapVal A (t.upper_companion δ.hModLoc.le) h1) (hMapVal A (t'.upper_companion δ'.hModLoc.le) h4)).trans
          (Eq.trans (by ring) (congrArg₂ (· * ·) (hMapVal A (t.upper_companion δ.hModLoc.le) h2) (hMapVal A (t'.upper_companion δ'.hModLoc.le) h3)).symm)
    have hSLe : W.S δ'.j ≤ δ₁.S := hQSup ▸ le_sup_right
    have t₁ : δ₁.FieldInequalityAt ζ y := CoordinateFamily.upper_companion (ε := ((flattenMatrix v ζ).comp δ₁.lam).comp (inclusion hQSup.ge)) (CoordinateFamily.wittFamily_sup (fun r => by
      obtain ⟨u, w⟩ := normExponent.2.1 r
      have := t r
      rw [← e] at this
      exact (congrArg (fun z => W.consistentBlockSum y r (ζ z : ℂ)) (w.trans (congrArg δ₁.lam (Subtype.ext (A.action_one_apply2 _))))).mp this) fun r => by
      have := t'.upper_companion δ'.hModLoc.le r
      rw [← e'] at this
      exact (congrArg (fun z => W.consistentBlockSum y r (ζ z : ℂ)) (cm r ⟨r.1, hSLe r.2⟩ rfl)).mp this) hQSup.le
    obtain ⟨δ₂, hDelta2, t₂, k⟩ := (F Q δ₁ M R' δ').2 1 1 η' ζ y absoluteHeight_self (by simp) ⟨A.pullSubring_one.le.trans hSLe, fun r r' => by
      have := (reg _ _ _ _ W _ H _ A δ₁.j δ'.j).2.1 1 (one_mem _) r r'
      rw [Units.val_one, cast_one2] at this
      exact this.imp (sup_le δ₁.hModLoc.le hSLe ·) (sup_le δ₁.hModLoc.le hSLe ·)⟩ (fun r r' u => cm r r' ((A.action_one_apply2 _).symm.trans u)) t₁
      (by rw [translate_one, e']; exact t')
    obtain ⟨c, ι₂, h₂⟩ := mk A P torsion_bound_of_projection_inputs residue_agreement_statement_of_inputs δ₂
    obtain ⟨z, rfl, o⟩ := on torsion_bound_of_projection_inputs P h₂ t₂
    obtain ⟨θ, g, hAdjoint, hKAddTwo⟩ := exists_over_of_morphism A P torsion_bound_of_projection_inputs exists_congruence_elt_of_activity h₂ h (k _ _ δ _ _ normExponent) e
    obtain ⟨θ', g', hLower, hUpper⟩ := exists_over_of_morphism A P torsion_bound_of_projection_inputs exists_congruence_elt_of_activity h₂ h' hDelta2 e'
    exact ⟨c, mem_hom_iff_intertwines h₂, θ, θ', g, g', z, hKAddTwo, hUpper, hAdjoint, hLower, o⟩

end PureShimura2.extendLie.ArithmeticComputability
