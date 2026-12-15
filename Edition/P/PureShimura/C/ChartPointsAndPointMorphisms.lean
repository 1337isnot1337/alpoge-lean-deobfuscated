/- Reading edition
Shows every chart algebra has a point, relates point matrices to a base matrix, finds
level-three comparison charts, and assembles inputs into the point morphisms statement.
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

theorem exists_point5 (torsion_bound_of_projection_inputs : UniversalLiftExists) (P : W.GoodPrimeData N v) (h : Has2 a δ ι) : ∃ x y E, a.On2 x y E :=
  let ⟨_, y, t⟩ := δ.pt; let ⟨x, _, E, u⟩ := on torsion_bound_of_projection_inputs P h t; ⟨x, y, E, u⟩
theorem reduction_step3 (A : W.FieldOfDefinition H N) (h : Has2 a δ ι) {x} (t : a.On2 x y E) : ∃ k ∈ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring ℂ), E = k * W.E₀ := by
  obtain ⟨u, rfl⟩ := (h.on _ _ _).1 t
  exact ((A.fr δ.j y _ (CoordinateFamily.upper_companion u δ.hModLoc.le)).2.1 _ (matrixSubring2.equivariantFrame_map δ.iso (flattenMatrix v (x.comp ι)))).2
theorem dropUnit (A : W.FieldOfDefinition H N) (P : W.GoodPrimeData N v) (valuation_point_comparison_holds : chartDataProperties) (residue_agreement_statement_of_inputs : chartAlgebraExistence) (exists_congruence_elt_of_activity : chartMorphismUniqueness) (h : Has2 a δ ι) : ∃ c ∈ W.chartAlgebraFamily v 3, ∃ j : c.R ≃+* a.R,
    ∀ M' (δ' : W.GaussianFiltrationData v M' R) b ι' (e : a.R →+* GaussianRayAgreement.R b), Has2 b δ' ι' → δ'.Condition δ (.id R) → e.comp ι = ι' → RestrictsAlong b c (e.comp j.toRingHom) := by
  obtain ⟨δ₃, ⟨e, g, u⟩, -, k⟩ := (valuation_point_comparison_holds _ _ _ _ W _ H _ A p v P M R δ).1
  obtain ⟨c, j, h₃⟩ := residue_agreement_statement_of_inputs _ _ _ _ W _ H _ A p v P 3 R δ₃ _ ι h.cp
  refine ⟨c, mem_hom_iff_intertwines h₃, j.symm, ?_⟩
  rintro M' δ' b _ η h' ⟨e', g', u'⟩ rfl
  refine mutuallyComparable_of_hom A P exists_congruence_elt_of_activity h' h₃ (baseHom3 := .id R) ⟨e.trans e', g.trans g', fun r => (u r).trans (u' _)⟩ (fun x y t => (k _ y).2 fun r => ?_)
    (RingHom.ext fun r => congrArg η (j.symm_apply_apply _))
  exact (congrArg (fun z => W.consistentBlockSum y r (x z : ℂ)) (u' r)).mpr (t ⟨r.1, _⟩)

theorem pre_finiteness_statement_holds (torsion_bound_of_projection_inputs : UniversalLiftExists) (hGalois6 : SpecializationStatement2) (pt : MixedArithmeticStatement) (commute_conj_iff : galoisConjugationCompatibility) (valuation_point_comparison_holds : chartDataProperties) (residue_agreement_statement_of_inputs : chartAlgebraExistence) (exists_congruence_elt_of_activity : chartMorphismUniqueness) : PointMorphisms := by
  intro D C s K W l H N A p hp v P 𝒢 _
  have T := valuation_point_comparison_holds _ _ _ _ W _ H _ A p v P
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro a ⟨R, _, δ, ι, h⟩ x
    exact (((T 3 R δ).2.1 (x.comp ι)).1 rfl).imp fun _ => exists_on_of_bound h
  · rintro M a ⟨R, _, δ, ι, h⟩
    haveI := δ.inducedMap.2.2
    exact ⟨(RingEquiv.ofBijective _ ((torsion_bound_of_projection_inputs p _ R _ hp.out δ.inducedMap).2 _ ι h.cp).2.2.1).symm.toMulEquiv.isDomain _, exists_point5 torsion_bound_of_projection_inputs P h⟩
  · rintro M a ⟨R, _, δ, ι, h⟩
    obtain ⟨c, m, j, k⟩ := dropUnit A P valuation_point_comparison_holds residue_agreement_statement_of_inputs exists_congruence_elt_of_activity h
    exact ⟨δ.hModLoc.exists_finite_valuation_conditions.1.2.imp fun M' e => ⟨e, δ.wittAdditionPullback.coprime_dvd_left ⟨3, e.trans (mul_comm _ _)⟩⟩, c, m, j,
      k M δ a ι (.id _) h ⟨rfl, rfl, fun _ => rfl⟩ rfl⟩
  · rintro σ σ' M y₀ hy0 u₀ f e m₀ a ⟨R, _, δ, ι, h⟩
    obtain ⟨δ', hDelta, k'⟩ := (T M R δ).2.2.1 σ _ _ _ (preservesValuation_of_or f e) m₀
    obtain ⟨b, j', h'⟩ := residue_agreement_statement_of_inputs _ _ _ _ W _ H _ A p v P M R δ' _ ι h.cp
    obtain ⟨c, m, j, k⟩ := dropUnit A P valuation_point_comparison_holds residue_agreement_statement_of_inputs exists_congruence_elt_of_activity h'
    exact ⟨b, mem_hom_iff_intertwines h', j'.symm, ⟨c, m, j, k M δ' b _ (.id _) h' ⟨rfl, rfl, fun _ => rfl⟩ rfl,
      k M δ a ι j'.symm.toRingHom h hDelta (RingHom.ext fun r => j'.symm_apply_apply _)⟩, fun x y E y' u t m c => exists_on_of_bound h'
        (k' _ _ y y' u (heightBound_of h t) (fun r => (e _).trans (congrArg (fun z => σ (x z)) (j'.symm_apply_apply _))) m c)⟩
  · rintro M M' a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ x y E x' y' E' t t'
    obtain ⟨k, m, rfl⟩ := reduction_step3 A h t
    obtain ⟨k', m', rfl⟩ := reduction_step3 A h' t'
    obtain ⟨g, u, e⟩ := exists_right_inv_mem m
    exact ⟨_, mul_mem m' u, by rw [← Matrix.mul_assoc, mul_assoc, mul_eq_one_comm.1 e, mul_one]⟩
  · rintro σ σ' f e a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ d α β x x₁ y y' u u₁ E E₁ E' E₁' k hk t t₁ m m₁ hm r r₁ w
    have c : ∀ {T : Type} [CommRing T] (g : SquareMatrix s.N T) (z : T →+* v.V), g.map (flattenMatrix v (σ'.comp z)) = (g.map (flattenMatrix v z)).map σ :=
      fun g z => Matrix.ext fun _ _ => e _
    rw [((h.on _ _ _).1 t).2, ((h'.on _ _ _).1 t₁).2] at w
    rw [((h.on _ _ _).1 r).2, ((h'.on _ _ _).1 r₁).2, RingHom.comp_assoc ι, RingHom.comp_assoc ι', c, c]
    exact (commute_conj_iff _ _ _ _ W _ H _ A δ.j δ'.j σ d α β y y' u u₁ (perm_apply_eq_of_fixes_torsion A.fin.1 hp.out.ne_zero P.pr.2.2.1 P.pr.2.2.2 (preservesValuation_of_or f e)) hk m m₁ hm).2.2.2 _ _ k
      (δ.hModLoc.le.trans (heightBound_of h t).le) (δ'.hModLoc.le.trans (heightBound_of h' t₁).le) w
  · rintro M a ⟨R, _, δ, ι, h⟩ c ⟨R', _, δ', ι', h'⟩ η g x y E o t
    have hCompat : ∀ x y, (∃ E, c.On2 x y E) → δ.FieldInequalityAt ((x.comp η).comp ι) y := fun x y ⟨E, u⟩ => by
      obtain ⟨_, _, -, w, -⟩ := o.2.2.2 x y E u
      exact heightBound_of h (translate_one y ▸ w)
    obtain ⟨x₀, y₀, E₀, t₀⟩ := exists_point5 torsion_bound_of_projection_inputs P h'
    obtain ⟨σ, preservesValuation_of_or, e⟩ := (hGalois6 p v.V _ R' _ hp.out v.lt P.pr.2.2.1 δ'.inducedMap (x.comp ι')).2 _ ι' x₀ x h'.cp
    have k : ∀ (S : Subring W.F) (μ : S →+* c.R) (b : S) (q : AlgNumbers), b.1 = algebraMap _ _ q → W.CoordinateFamily y₀ ((flattenMatrix v x₀).comp μ) →
        (x (μ b) : ℂ) = σ q := fun S μ b q hb u => (e _ (isAlgebraic_int_of_algebraic_number hb μ)).trans (congrArg σ ((u b).model_hom_ext_of_projection (hb ▸ A.eval_apply2 u.mem_hom_iff_intertwines q)))
    have t := heightBound_of h t
    obtain ⟨y₁, hy1, u, mk, cg⟩ := (δ.hModLoc.preserves_pairing_of_additivity σ).1 fun q m => (k _ ((η.comp ι).comp δ.lam) ⟨_, m⟩ q rfl (hCompat _ _ ⟨_, t₀⟩)).symm.trans
      ((t ⟨_, m⟩).model_hom_ext_of_projection (A.eval_apply2 t.mem_hom_iff_intertwines q))
    have pt := fun j => (pt _ _ _ _ W _ H _ A j).2.2 v.V M
    obtain ⟨y', t'⟩ := (pt _ _ ((flattenMatrix v (x.comp ι')).comp δ'.lam) δ'.hModLoc).1 fun b q hb =>
      have := (δ'.hModLoc.preserves_pairing_of_additivity σ).2 (.inr preservesValuation_of_or) _ b.2 _ _ _ q mk cg (hb ▸ A.eval_apply2 (C.wf _ _ _ _ mk).1 q)
      (k _ (ι'.comp δ'.lam) b q hb (heightBound_of h' t₀)).trans (this.model_hom_ext_of_projection (hb ▸ A.eval_apply2 this.1 q))
    exact exists_on_of_bound h' (((pt _ _ _ δ'.hModLoc).2 _ _ t').2 (((pt _ _ _ δ.hModLoc).2 _ _ (hCompat x y' (exists_on_of_bound h' t'))).1 t))

end PureShimura2.extendLie.ArithmeticComputability
