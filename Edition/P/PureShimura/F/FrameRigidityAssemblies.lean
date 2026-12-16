/- Reading edition
Combines the large-prime torus parametrization with frame rigidity, and optionally
derivation compatibility, to deduce several downstream statements, including the final
implication from the full list of hypotheses.
-/

import P.PureShimura.P.PadicCurveLiftsAndTaylorExpansions
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.H.HeightBoundStatementInterfaces
import P.PureShimura.L.LargePrimeTorusParametrizationConsequences
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.T
open Matrix PureShimura2.LatticeModel PureShimura2.LatticeModel.TriBits Witness K A MvPowerSeries Filter Topology
open Transfer4 (CoordDual)
section
variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D C p} {Λ : FiniteGrowthAlgebra.AuxVar2 e.l} {P U : CoordinateFamily e} {Δ : IsUniformizerLike Λ P} {ρ : ℝ}
  {ev altEval : MvPowerSeries (Fin Δ.m) e.W →+* e.w.V} {g : SquareMatrix e.s.N ℂ}
end
variable (ty : ParallelTransportUnique) (nat : TransportCompatibleWithPullback) (hgZero2 : GaugeNormalFormUnique) (fb : FrobeniusStructureUnique) (idealUnit : FiniteGrowthAlgebra.automorphismDecompStatement) (output : boundedFiberWitnesses) (red : LatticeModel.IsogenyRelationAxioms)
include ty nat hgZero2 fb idealUnit output red
theorem consequence_of_rigidity_and_derivations (lx : FrameRigidityStatement) (delta5 : DerivationCompatibility2) : approximationRegionStmt := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := torus_parametrization_large_primes ty nat hgZero2 fb idealUnit output red lx D C g s
  obtain ⟨c2, -, h2⟩ := delta5 _ _ g.H g.hH.1
  refine ⟨c1 + c2, by omega, ?_⟩
  rintro p _ e rfl l Λ P Δ
  have E : CompatibleModelSystem e := h1 p e rfl (by omega)
  have K := E.K Λ
  have w := output.2 p e.toLoc
  obtain ⟨o, hOCondition, pc⟩ := Δ.ok
  obtain ⟨f1, f2, φ, G, f, hIsoCondition, hIsoConstraint⟩ := Δ.iso
  obtain ⟨i, P₀, hPolyCondition, u⟩ := Δ.properties_of_route
  have hTopCond : isLatticeAutomorphism e.H ⊤ Δ.k := ⟨f1, fun _ _ _ => trivial⟩
  have N : idealNorm e.toLoc Δ.a (selectCoordinateBlock Δ.c) Δ.F Δ.k⁻¹ := fun A _ => K.nat _ _ _ o A _ _ _ ⊤ _ _ (bounded_descent_of_flatness u.1) fun i =>
    h2 Λ p _ fact_prime (by omega) (Witness.coe_add_le_add2 e.toTaggedSlotIndex) _ _ _ o _ _ _ _ ⊤ _ e.frobeniusOnValuationRing Δ.a.φ (.id _) Δ.F Δ.a.G G _ (selectedChart_withinBounds e u.1 f)
      ⟨w.2.1, w.2.2.2.1, fun i => (hOCondition i).2, pc⟩ ⟨1, K.one2 o (dividedPowerCond_span_prime fact_prime E.monic_relation_bound o.pad.1) _, (one_mul _).symm⟩ hIsoCondition
      (commutesWithCalc_symm_of_isUnit_det hIsoConstraint (bounded_det2 hTopCond)) _ (derivation_map_eq_zero o.pad.1 w.2.2.2.1 w.2.2.2.2.1.2 MvPowerSeries.C (Δ.a.d i))
  clear h1 h2 w
  refine ⟨fun hInput => ?_, fun ρ U ev g v => ⟨⟨(E.isAut_unipotent_real (e.K.subtype.comp e.W.subtype) v.2.2.2.2.1).1.1.1, _, _, _, (map_ringHom2 hTopCond ev).1, isWeightTriangular_map f2 _,
    v.2.2.2.2.2⟩, fun r1 => ⟨fun z Q s hOrderAux m => ?_, fun B altEval hBCondition hWidthBound hGeodesic => ?_⟩⟩⟩
  · have := eq_symm (E.eq hPolyCondition hInput ⟨hInput.1, _, _, _, (map_ringHom2 hTopCond (e.ι.comp constantCoeff)).1, isWeightTriangular_map f2 _, u⟩)
    exact ⟨e.ι.comp constantCoeff, trans_eq3 hPolyCondition.1 this, fun x => congrArg e.ι (constantCoeff_C x), fun j => by simp, zero_lt_one,
      (E.isAut_unipotent_real e.W.subtype i).2.2 e.K.subtype, eq_of_heightBound u this⟩
  · obtain ⟨Z, rfl, t⟩ := exists_nilpotent_of_block s
    rw [pow_one] at hOrderAux m
    have t := scheme_bound_of_valuation_and_height t p
    obtain ⟨altEval, Y, -, y, -, f'⟩ := exists_lift_weightTriangular_mul_inv K o E.isChartPlace_span_prime ev (bounded_mul4 (adExp_preserves_of_irreducibleClosed E.hRelation3 (ad_cube_zero_neg t) (IsIrreducibleClosed.neg2 fun i z => m i fun q => z (Subtype.ext q))) isLatticeAutomorphism_one)
      (pi_dvd_exp_neg_mul_of_weight_lt isWeightTriangular_one)
    exact ⟨altEval, _, (E.on N r1 v y t f').2 Q hOrderAux⟩
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_one.2 hBCondition
  have pd := isChartPlace_span_prime_pow fact_prime E.monic_relation_bound E.v B
  obtain ⟨⟨Y, y, -⟩, y'⟩ := K.ty _ _ _ o _ _ _ ev altEval pd (congruence_eval_of_divisible E.monic_relation_bound v (pow_ne_zero _ projection_zero_of_neg_eigenvector) hWidthBound fun i => dvd_iff_valuation_le4.2 ((hGeodesic i).trans (val_p_pow _).ge))
  obtain ⟨Z, ⟨z, fl⟩, -⟩ := (K.hgZero2 _ _ _ o _ _ _ ev pd).2 Y (y' Y y).1 fun i j l => by
    simpa [isWeightTriangular_one i j l] using Ideal.mem_span_singleton.1 ((y' Y y).2.1 i j)
  have t := (pow_three _).trans (E.hRelation3.degree_blockSum_ge z z z)
  have q := exp_neg_mul_exp_eq_one E.hRelation3 (scheme_bound_of_valuation_and_height t (p ^ (B + 1)))
  obtain ⟨⟨Q, s⟩, m⟩ := E.on N r1 v y (scheme_bound_of_valuation_and_height t _) (weightLowerTriangular_mul_inv (by rw [mul_one, q]; exact isWeightTriangular_one) fl (bounded_det2 (y' Y y).1) (isUnit_det_of_left_inverse q))
  exact ⟨_, Q, _, fun i v => z i fun q => v (by simp [q]), block_statements_of_torsion_inputs t, s, m Q s⟩
theorem consequence_of_frame_rigidity (lx : FrameRigidityStatement) : thetaQuotientExpansionStmt := fun D C g s => (torus_parametrization_large_primes ty nat hgZero2 fb idealUnit output red lx D C g s).imp_of_const fun _ H => ⟨H.1, by
  rintro p _ e q l P h ⟨i, c, x, j, a, f, u⟩
  have E := H.2 p e q l
  have K := E.K ⊤
  have a : isLatticeAutomorphism e.H ⊤ j := ⟨a, fun _ _ _ => trivial⟩
  have pa := regular_complete_mvPowerSeries (σ := Fin e.s.m) E.v
  have G := K.hRelation3 _ _ pa.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨i', f₀, co, -⟩ := e.approxData.fn _ c u.1
  obtain ⟨Z, hZEqSum⟩ : ∃ Z : Vec2 e.s.N (MvPowerSeries (Fin e.s.m) e.w.V), Z = ∑ k, Pi.single (e.s.low k).1 (X k) := ⟨_, rfl⟩
  have z : ActiveKeysBounded e.H e.μ ⊤ Z := fun r v => ⟨by
    rw [hZEqSum, Finset.sum_apply] at v
    obtain ⟨k, -, v⟩ := Finset.exists_ne_zero_of_sum_ne_zero v
    obtain rfl : r = e.s.low k := by_contra fun q => v (Pi.single_eq_of_ne q _)
    have := e.hH.2.2 (e.s.low k); rw [(e.s.low k).2] at this; omega, trivial⟩
  have t := (pow_three _).trans (G.degree_blockSum_ge z z z)
  obtain ⟨ψ, Y, -, y, ay, fl⟩ := exists_lift_weightTriangular_mul_inv K (bounded_descent_of_flatness u.1) (dividedPowerCond_span_prime fact_prime E.monic_relation_bound pa) (MvPowerSeries.C.comp x)
    (bounded_mul4 (adExp_preserves_of_irreducibleClosed G (ad_cube_zero_neg (scheme_bound_of_valuation_and_height t p)) fun _ _ => trivial) (map_ringHom2 a MvPowerSeries.C)) (pi_dvd_exp_neg_mul_of_weight_lt (isWeightTriangular_map f _))
  have key : ∀ {A : Type} [CommRing A] (τ : _ →+* A) (ι : e.w.V →+* A), τ.comp MvPowerSeries.C = ι →
      IsPrimrecBoundedIndex e.H (selectCoordinateBlock c) (Ideal.span {(p : A)}) (ι.comp x) (τ.comp ψ) (Y.map τ) ∧
      isWeightTriangular e.H e.μ (ex e.H (-((p : A) • τ ∘ Z)) * j.map ι * (Y.map τ)⁻¹) := by
    rintro A _ τ _ rfl
    have := isWeightTriangular_map fl τ
    rw [Matrix.map_mul, Matrix.map_mul, inv_map (bounded_det2 ay), G.map_ex, show τ ∘ (-(_ • Z)) = -((p : A) • τ ∘ Z) by funext i; simp] at this
    exact ⟨map24 τ y (map_span_p_le τ), this⟩
  refine ⟨i', fun r => ψ (f₀ r), (injective_iff_map_eq_zero (mulVecLin _)).2 fun w hw => ?_, fun ev Q y' F hOrderAux r => ?_⟩
  · obtain ⟨hConstantCoeffCondition, hConstantCoeffConclusion⟩ := key constantCoeff (.id _) constantCoeff_comp_C
    rw [show constantCoeff ∘ Z = 0 by funext i; simp [hZEqSum, Pi.single_apply, apply_ite constantCoeff], smul_zero, neg_zero, TaggedIndex.ex_zero,
      one_mul, show j.map (RingHom.id _) = j from rfl] at hConstantCoeffConclusion
    have a0 := map_ringHom2 ay constantCoeff
    have := isWeightTriangular_mul (inv10 hConstantCoeffConclusion (bounded_det2 (bounded_mul4 a (nonsing_inv a0)))) f
    rw [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ (bounded_det2 a0), nonsing_inv_mul_cancel_right _ _ (bounded_det2 a)] at this
    have x0 := K.torsion_card_eq_of_base_change (bounded_descent_of_flatness u.1) E.isChartPlace_span_prime hConstantCoeffCondition.1 hConstantCoeffCondition this
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors e.w.V) w
    choose v hWitness using hb
    let d : MvPowerSeries (Fin e.s.m) e.w.V →+ e.w.V := .mk' (fun G => ∑ k, constantCoeff (pderiv k G) * v k) fun _ _ => by
      simp only [map_add, add_mul, Finset.sum_add_distrib]
    have L : IsLeibniz constantCoeff d := fun _ _ => by
      simp only [d, AddMonoidHom.mk'_apply, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum, mul_assoc]
    obtain ⟨s, s1, s2⟩ := e.approxData.eta _ c u.1 i' f₀ co
    have d0 := exists_poly_derivation_extends (x := constantCoeff.comp ψ) E.v s s1 s2 (d := d.comp ψ.toAddMonoidHom)
      (fun a b => (congrArg d (map_mul ψ a b)).trans (L _ _)) fun r => Subtype.val_injective (by
        have := congrArg (b.1 • ·) (congrFun hw r)
        simp only [mulVecLin_apply, mulVec, dotProduct, of_apply, Finset.smul_sum, ← mul_smul_comm, ← hWitness] at this
        simpa [d, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, -coeff_zero_eq_constantCoeff] using this)
    obtain ⟨theta_mem_projective_cone, f1⟩ := key L.toDualNumberHom (TrivSqZeroExt.inlHom _ _) (RingHom.ext fun r => TrivSqZeroExt.ext (constantCoeff_C r)
      (show d _ = 0 by simp [d]))
    have pd := dividedPowerCond_span_prime fact_prime E.monic_relation_bound (regular_complete_dualNumber E.v)
    rw [show L.toDualNumberHom.comp ψ = (TrivSqZeroExt.inlHom _ _).comp x from RingHom.ext fun r => TrivSqZeroExt.ext
      (DFunLike.congr_fun x0 r).symm (d0 r)] at theta_mem_projective_cone
    rw [(K.ty _ _ _ (bounded_descent_of_flatness u.1) _ _ _ _ _ pd theta_mem_projective_cone.1).1.unique theta_mem_projective_cone (K.one2 (bounded_descent_of_flatness u.1) pd _), inv_one, mul_one, ← smul_neg] at f1
    have := ((K.hgZero2 _ _ _ (bounded_descent_of_flatness u.1) _ _ _ ((TrivSqZeroExt.inlHom _ _).comp x) pd).2 1 isLatticeAutomorphism_one fun i j l => by
      rw [isWeightTriangular_one i j l]; exact dvd_zero _).unique (y₁ := -(L.toDualNumberHom ∘ Z)) (y₂ := 0) ⟨fun i q => z i fun v => q (by simp [v]), by
        rw [one_mul]; exact weightLowerTriangular_of_mul_right (isWeightTriangular_map f _) (bounded_det2 (map_ringHom2 a _)).isRegular f1⟩ ⟨fun _ q => (q rfl).elim, by
        rw [smul_zero, TaggedIndex.ex_zero, one_mul]; exact isWeightTriangular_one⟩
    refine funext fun k => (smul_eq_zero.1 ((hWitness k).symm.trans ?_)).resolve_left (nonZeroDivisors.coe_ne_zero b)
    have : d (Z (e.s.low k)) = 0 := congrArg TrivSqZeroExt.snd (neg_eq_zero.1 (congrFun this (e.s.low k)))
    simpa [d, hZEqSum, Pi.single_apply, Subtype.val_inj, pderiv_X, apply_ite constantCoeff] using this
  · obtain ⟨theta_mem_projective_cone, f1⟩ := key ev.toRingHom (.id _) (RingHom.ext ev.commutes)
    obtain ⟨F₀, o, -⟩ := frame_factor_of_conductor_bound E.monic_relation_bound dvd_rfl r ((E.mk' (scheme_bound_of_valuation_and_height (by rw [ad_cube_map_ringHom, t, Matrix.map_zero _ (map_zero _)]) _) i a f u theta_mem_projective_cone f1).2 Q (by
        convert hOrderAux using 1; funext i; simp [hZEqSum, Pi.single_apply, apply_ite ev, Finset.mul_sum, apply_ite Subtype.val]))
    exact ⟨(co _ _ _ o).1.2.1, fun r => ((co _ _ _ o).2 r).symm⟩⟩
theorem main_assembly_from_inputs : expansionChainImplication := fun _ _ _ lx hConjBound exists_separating_form hAuxLemma hApproxLemma hFinalLemma _ _ _ D C g s => by
  obtain ⟨c1, c0, h1⟩ := torus_parametrization_large_primes ty nat hgZero2 fb idealUnit output red lx D C g s
  obtain ⟨c2, -, h2⟩ := hFinalLemma g.toTaggedSlotIndex
  refine ⟨c1 + c2, by omega, ?_⟩
  rintro p _ e rfl l M k P h y F z w L ⟨i, c₀, x₀, j₀, a₀, f₀, u₀⟩ r hRCondition ln
  have E : CompatibleModelSystem e := h1 p e rfl (by omega)
  replace h2 := h2 p e.toLoc rfl (by omega)
  clear h1 hFinalLemma l c0
  have h3 := E.monic_relation_bound
  have bs := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨F₁, hFieldCondition, rfl⟩ := frame_factor_of_conductor_bound h3 L.2.1 r u₀
  obtain ⟨g, hGCondition, ξ, F₀, hFieldSpec, hξ⟩ := e.local_spec_transfer.2.2.2.cast_val_of_dvd p fact_prime e.fix.1 e.w y (inChart_of_onChart hFieldCondition)
  obtain ⟨c, hCCondition, ι, x, hx, ht, -, on⟩ := e.approxData.hGlb g hGCondition (ξ.codRestrict e.w.V hξ) y F₀ hFieldSpec
  have o : c.On2 x y F₀ := (on _ _ _).2 (hx ▸ hFieldSpec)
  have lo := lx D _ _ _ (product_coeff_of_chart2 o)
  obtain ⟨q, -, rfl⟩ := exists_lower_triangular_frame_ratio lx (product_coeff_of_chart2 o) (product_coeff_of_chart2 hFieldCondition)
  rw [← Matrix.mul_assoc _ q] at r ln
  have u := r.2.elim fun _ v => heightBound_of_chart hCCondition v.2 (levelSet_mul_mem (mem_level_three_of_dvd L.2.1 v.1) r.1) o
  obtain ⟨j, a, f, v⟩ := E.composeLeft u u₀
  rw [v, mul_assoc, show j₀.map _ * intCast_mulVec_eq e j = _ from (map_mul (intCast_mulVec_eq e) _ _).symm] at r ln u
  replace a := bounded_mul4 (Λ := ⊤) ⟨a₀, fun _ _ _ => trivial⟩ a
  replace f := isWeightTriangular_mul f₀ f
  generalize j₀ * j = j at r ln u a f
  obtain ⟨Z, rfl, t⟩ := exists_nilpotent_of_block hRCondition
  have t' := ad_mulVec_pow_three_eq_zero (nonsing_inv a) t
  replace ln : IsNilpotentFrameCurve e.toTaggedSlotIndex F₀ (lowerUnit e ((p : e.w.V) ^ 1 • j⁻¹ *ᵥ Z)) w := ⟨(block_statements_of_torsion_inputs t').1, ln.2.mono fun ζ m => product_coeff_exp_neg_iff.1 (by
    have := product_coeff_mul_auto lx (product_coeff_exp_neg_iff.2 m) (map_ringHom2 (nonsing_inv a) e.w.V.subtype).1 (isWeightTriangular_map (inv10 f (bounded_det2 a)) _)
    rwa [← Matrix.mul_assoc h⁻¹, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i), ← Matrix.mul_assoc,
      automorphism_mul_exp_comm (map_ringHom2 (nonsing_inv a) _), mulVec_neg, mulVec_smul, map_mulVec_comp3, mulVec_smul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ F₀,
      show j⁻¹.map _ * intCast_mulVec_eq e j = _ from (map_mul (intCast_mulVec_eq e) _ _).symm, nonsing_inv_mul _ (bounded_det2 a), map_one, Matrix.one_mul] at this)⟩
  rw [pow_one] at ln ⊢
  obtain ⟨ψ, rfl, -, hPsiCondition, hPsiConclusion⟩ := h2 c.R (selectCoordinateBlock c) x _ (bounded_descent_of_flatness hCCondition) t'
  clear h2 u₀ hFieldCondition v
  obtain ⟨ψ', a1, a2, hPsiAux, hPsiSpec⟩ := hApproxLemma D C e.toTaggedSlotIndex _ _ g ξ y F₀ _ w hFieldSpec ln
  have a0 : ∀ r, ((ψ (ι r)).map e.w.V.subtype).constantCoeff = ξ r := fun r => congrArg Subtype.val (DFunLike.congr_fun hx r)
  obtain rfl := hAuxLemma D C e.toTaggedSlotIndex _ _ g _ ψ' _ (fun r => (a0 r).trans (a1 r).symm) (fun b => (constantLift _ (map_isIntegral_int g.o
    (NumberField.RingOfIntegers.isIntegral b))).trans ((congrArg _ (a0 _)).trans (a2 b).symm)) (matchedBasic_map2 E.hRelation3 _ ι ht hPsiCondition) hPsiAux
  have co : normProduct.ThetaRatioCoordinates c g.i (ι ∘ g.f) := fun x y F o => by
    obtain ⟨m, -, v, -⟩ := g.fr _ _ _ ((on _ _ _).1 o)
    have z : C.θ 3 y g.i ≠ 0 := fun z => bs.model.ne y m (funext fun j => (v j).symm.trans (mul_eq_zero_of_right _ z))
    have v : ∀ j, (x (ι (g.f j)) : ℂ) = _ := fun j => eq_div_of_mul_eq z (v j)
    exact ⟨⟨m, z, fun j => v j ▸ Subtype.property _, g.ratIndicator.imp fun T b => ⟨b.1, fun j m => v j ▸
      (e.w.V.valuation_eq_one_iff _).1 ((b.2 j m).map (x.comp ι))⟩⟩, v⟩
  have nb : ∀ ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V, (∃ Q, SlotIndex P h ((ev .X).1 • lowerUnit e ((p : e.w.V) • Z)) Q) ∧
      ∀ Q, SlotIndex P h ((ev .X).1 • lowerUnit e ((p : e.w.V) • Z)) Q → ∃ h', FieldInequalityAt Q c (ev.toRingHom.comp ψ) h' := fun ev => by
    obtain ⟨Y, y, f'⟩ := hPsiConclusion ev
    rw [show (ev .X).1 • lowerUnit e ((p : e.w.V) • Z) = lowerUnit e ((ev .X * p) • Z) from funext fun _ => (mul_assoc _ _ _).symm]
    exact (E.mk' (scheme_bound_of_valuation_and_height t _) i a f u y (weightLowerTriangular_mul_inv (by
      rwa [mul_assoc, automorphism_mul_exp_comm a, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ (bounded_det2 a), one_mulVec, ← mul_assoc, exp_neg_mul_exp_eq_one E.hRelation3 (scheme_bound_of_valuation_and_height t _),
        one_mul]) f' (bounded_det2 (Witness.T.isAut_unipotent_real E.v (E.K ⊤) (bounded_descent_of_flatness hCCondition) ⟨p, isSmall_prime_of_three_lt h3, y⟩).1) (isUnit_det_of_left_inverse (exp_neg_mul_exp_eq_one E.hRelation3 (scheme_bound_of_valuation_and_height t' _))))).imp_right
      fun m Q s => ⟨_, m Q s⟩
  have val := fun n f => E.tensorEval (k := k) (n := n) (f := f) hConjBound (σ := Unit) L u co
  choose Q hQ using fun ev => (nb ev).1
  choose y' F' hy using fun ev => exists_network_of_change h3 L r (hQ ev).1.1
  choose h' hh using fun ev => (nb ev).2 _ (hQ ev)
  have hElim := fun ev => (frame_factor_of_conductor_bound h3 L.2.1 (hy ev) (hh ev)).elim fun _ o => co _ _ _ o.1
  obtain rfl := lo.1 (w 0) (zero_smul ℂ (lowerUnit e _) ▸ ln.2.self_of_nhds)
  have hAnalytic : ∀ f ∈ D.polynomialGrowthFunctions, AnalyticAt ℂ (fun ζ => f (w ζ)) 0 := fun f ⟨⟨φ, d, v⟩, _⟩ =>
    have n := ((lo.2.2.2.2 _ ln.1).2 w ln).1.eventually_analyticAt.and ln.2
    ((d.comp (fun _ m => m.1.differentiableAt.differentiableWithinAt) fun ζ m => ⟨_, m.2.1, rfl⟩).analyticAt n).congr
      (n.mono fun ζ m => (v _ m.2.1).symm)
  refine ⟨g.i, (co _ _ _ o).1, fun n φ coordForm => ?_⟩
  obtain ⟨S, hS⟩ := val n φ coordForm
  let e0 : PowerSeries e.w.V →ₐ[e.w.V] e.w.V := ⟨PowerSeries.constantCoeff, PowerSeries.constantCoeff_C⟩
  exact ⟨S, taylor_of_modular_quotient hConjBound exists_separating_form s L E.v hAnalytic (ln.2.mono fun _ m => m.1) (co _ _ _ o).1.2.1 (ρ := fun j => ψ (ι (g.f j))) hPsiSpec hElim (fun n f coordForm =>
    (val n f coordForm).imp fun T hT => ⟨(hT e0 P _ _ _ (trans6 h3 (hQ e0).1.1 (rel_symm h3 (hQ e0).1.1)) u r).2, fun ev =>
      (hT ev _ _ _ _ (hQ ev).1.1 (hh ev) (hy ev)).2⟩) coordForm fun ev => (hS ev _ _ _ _ (hQ ev).1.1 (hh ev) (hy ev)).2,
    fun ev Q y F s v => ((nb ev).2 Q s).elim fun _ b => hS ev Q _ y F s.1.1 b v⟩
end PureShimura2.TangentSymplecticCorrespondence.T
