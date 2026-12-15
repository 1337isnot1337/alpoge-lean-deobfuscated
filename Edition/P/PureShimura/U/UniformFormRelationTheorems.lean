/- Reading edition
Combines the uniform Frobenius-lift data with further hypotheses to derive the main
symmetry, transitivity and twist-compatibility properties of the relation between
Frobenius forms, including two strengthened variants.
-/

import P.PureShimura.F.FormRelationEquivalenceProperties
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.R.ReductionStepAssembly
import P.PureShimura.S.SmallElementAndPigeonholeSteps
import P.PureShimura.F.FrobeniusDataFromAnalyticInputs
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Witness
open Matrix TriBits K A MvPowerSeries
open normProduct (GaussianRayAgreement)
section
variable {n l p : ℕ} {H : Transfer4.WeightedLieData n l} {μ : Fin l → ℤ} {A : Type} [CommRing A] {φ : A →+* A} {G G' G'' k k' : SquareMatrix n A}
end
variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D C p} {P Q : CoordinateFamily e} {η : SquareMatrix D.n (HasBoundedProjectiveCoords p)} {Λ : FiniteGrowthAlgebra.AuxVar2 e.l}
  {c c' : GaussianRayAgreement e.w C e.s 3} {h h' b b' g : SquareMatrix e.s.N e.K} {k k' : SquareMatrix e.s.N ℂ} {G G' j : SquareMatrix e.s.N e.W} {Y : SquareMatrix e.s.N e.w.V}
variable (E : StructuralHypotheses e)
include E
omit E
variable (ty : ParallelTransportUnique) (nat : TransportCompatibleWithPullback) (hgZero2 : GaugeNormalFormUnique) (fb : FrobeniusStructureUnique) (idealUnit : FiniteGrowthAlgebra.automorphismDecompStatement) (output : boundedFiberWitnesses) (red : IsogenyRelationAxioms)
include ty nat hgZero2 fb idealUnit output red
theorem formRelation_properties_uniform : FormalNeighborRelationAxioms := fun D C g s => (frobeniusData_of_inputs ty nat hgZero2 fb idealUnit output red D C g s).imp_of_const fun _ h => ⟨h.1, fun p _ e q l => by
  have E := h.2 p e q l
  have K := E.K ⊤
  refine ⟨fun P Q n => ?_, fun P h b m => ?_⟩
  · obtain ⟨c, x, x', k, Y, u, v, t⟩ := formRelated_exists_witness n
    refine ⟨formAlgebra_of_bounds (rel_symm E.monic_relation_bound n.1) ((E.mul_transport_inv_cancel (bounded_descent_of_flatness u.1) t).2.symm ▸ v) u (t.symm E.v K (bounded_descent_of_flatness u.1)), fun S w => w.elim (E.trans n) (formRelated_of_eq_right n),
      fun η i => ?_, fun g => formAlgebra_of_bounds (survives2 n.1 g).2 (by rw [mul_assoc]; exact survives_mul2 u g) (survives_mul2 v g) t, fun c x h c' x' h' a a' i f => ?_⟩
    · obtain ⟨c', z, k', w⟩ := (E.hk Q c _ _ v η i).1
      obtain ⟨z', Z, w', t'⟩ := E.modularAction n w
      exact formAlgebra_of_bounds (E.formLeft P Q n.1 η (mem_auxGenerators_of_mem_admissible i)) w' w t'
    obtain ⟨z, Z, w, t'⟩ := E.exists_bounded_transfer n a'
    obtain ⟨j, hFirstCond, hSecondCond, hThirdCond⟩ := (E.hk P c _ _ a 1 one_mem_admissibleSet).2 _ _ _ ((hkBound5 P).symm ▸ w)
    have r : h⁻¹ * h' * (intCast_mulVec_eq e Z * j) = 1 := by
      rw [mul_assoc, ← mul_assoc h', ← hThirdCond, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 i)]
    have := weightLowerTriangular_of_mul_right hSecondCond (bounded_det2 (E.isAut_unipotent_real (e.K.subtype.comp e.W.subtype) (mem_top4 hFirstCond)).1).isRegular
      (inv_eq_right_inv r ▸ inv10 f (isUnit_det_of_right_inverse r))
    obtain ⟨rfl, rfl⟩ := t'.torsion_card_eq_of_base_change E.v K (bounded_descent_of_flatness w.1) fun i j o => Subtype.ext (this i j o)
    rw [map_one, mul_one] at w
    exact eq_of_rel_same_chart E.monic_relation_bound w n.1 a'
  obtain ⟨c, G, x, m⟩ := E.exists_periodGraph m
  have u := m.2.1
  have o := bounded_descent_of_flatness u.1
  have d := fun {g} (m : g ∈ FiniteGrowthAlgebra.G e.H ⊤ (⊤ : Subring e.K)) => bounded_det2 (E.isAut_unipotent_real e.W.subtype m).1
  refine ⟨formAlgebra_of_bounds ?_ (by rwa [map_one, mul_one]) u (.refl2 E.v K o _), (E.exists_decomposition2 m).elim fun j w => ⟨_, E.levelProduct.2 ⟨j, w.1, rfl⟩, w.2⟩,
    fun η i => ?_, fun g i => periodGraphMatrix.mk (G := G) (x := x) ⟨mul_mem i m.1, by rw [map_mul]; exact survives_mul2 u g, m.2.2.1, ?_⟩,
    fun Q h' b' m' => ?_, fun Z z n => ?_⟩
  · obtain ⟨y, a, F, w, k, o⟩ := chartPoint_exists_witness u
    exact cartan_embedding (related_of_eq w) (related_of_eq w) k (hRNonneg3.refl2 (inChart_of_onChart o))
  · obtain ⟨c', z, k', w⟩ := (E.hk P c _ _ u η i).1
    obtain ⟨z, j, F, -, hFirstCond, w⟩ := E.exists_chart_after_hecke_twist m i w
    exact ⟨_, w.mk, _, E.levelProduct.2 ⟨j, hFirstCond, rfl⟩, rfl⟩
  · rw [map_mul, ← mul_assoc, show g.map e.σ = frobeniusMatrixMap e g from rfl, nonsing_inv_mul_cancel_right _ _ (d ((E.isAut_unipotent_real e.W.subtype i).2.2 _)),
      mul_assoc g, mul_assoc g, m.2.2.2, mul_smul_comm]
  · obtain ⟨c', G', x', m'⟩ := E.exists_periodGraph m'
    refine ⟨fun n => ?_, fun r => ?_⟩
    · obtain ⟨z, j, hFirstCond, F, Y, theta_mem_projective_cone, w, t, q⟩ := E.stabilizer_proj_eq_of_cond_indep m m' n.1
      obtain rfl : h = h' * netParams e j * netParams e Y := injective12 ((E.height_degree_relation n u w.2.1 t).trans (map_mul (complexMatrixEmbedding e) _ (netParams e Y)).symm)
      have s := frobenius_relation_mul w.2.2.2 q
      rw [mul_assoc b'] at s
      have i := E.isAut_unipotent_real (.id _) (mul_mem hFirstCond theta_mem_projective_cone)
      exact ⟨(E.evaluation_eq_and_mem_of_height_bounds m.1 s).2.mul_right_cancel ((mul_assoc _ _ _).symm.trans (m.2.2.2.trans s.symm)), _, E.levelProduct.2 ⟨_, i.2.1, rfl⟩, by
        rw [mul_assoc h', ← map_mul, mul_assoc, ← map_mul, mul_nonsing_inv _ (bounded_det2 i.1), map_one, mul_one]⟩
    obtain ⟨z, j, hFirstCond, F, Y, theta_mem_projective_cone, w, t, -⟩ := E.stabilizer_proj_eq_of_cond_indep m m' r
    have i := mul_mem w.1 ((E.isAut_unipotent_real (.id _) theta_mem_projective_cone).2.2 e.W.subtype)
    have s : ∀ g, complexMatrixEmbedding e g * complexMatrixEmbedding e (h' * netParams e j) * intCast_mulVec_eq e (Y.map e.ι) = complexMatrixEmbedding e (g * (h' * netParams e j * netParams e Y)) := fun g => by
      rw [map_mul _ g, map_mul _ _ (netParams e Y), mul_assoc]; rfl
    exact ⟨_, ⟨mul_mem m.1 (E.isAut_unipotent_real e.W.subtype i).2.1, formAlgebra_of_bounds (survives2 r _).1 (by
      rwa [s, nonsing_inv_mul_cancel_right _ _ (d i)]) (survives_mul2 w.2.1 _) t⟩, fun g n => by
        rw [injective12 ((E.height_degree_relation n.2 u (survives_mul2 w.2.1 g) t).trans (s g)), mul_nonsing_inv_cancel_right _ _ (d i)]⟩
  obtain ⟨x', Y, -, -, -, -, -, t, f⟩ := T.hgZero2 E.v K o (e.ι.comp x) z n
  obtain ⟨Q, r, v⟩ := exists_rel_of_close_reduction E.monic_relation_bound u (close_reductions_iff.1 t.lowerTail) (complexMatrixEmbedding e h * intCast_mulVec_eq e Y⁻¹)
  refine ⟨Q, c, x', _, formAlgebra_of_bounds r ((E.mul_transport_inv_cancel o t).1.symm ▸ u) v t, v, ?_⟩
  rwa [show e.C h = complexMatrixEmbedding e h * intCast_mulVec_eq e Y⁻¹ * intCast_mulVec_eq e Y from (E.mul_transport_inv_cancel o t).1.symm, mul_assoc _ (intCast_mulVec_eq e Y), nonsing_inv_mul_cancel_left _ _
    ((isUnit_iff_isUnit_det _).1 (((E.isAut_unipotent_real e.W.subtype m.1).1.1.1.map (complexMatrixEmbedding e)).mul ((nonsing_inv (t.isAut_unipotent_real E.v K o).1).1.1.map (intCast_mulVec_eq e))))]⟩
theorem formRelation_extended_uniform (exists_frobenius_power_series_model : UniversalDeformationExists) (frobenius_power_series_extension : FrobeniusDeformationUnique) : DisplayLiftExists := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := frobeniusData_of_inputs ty nat hgZero2 fb idealUnit output red D C g s
  obtain ⟨c2, -, h2⟩ := exists_frobenius_power_series_model _ _ g.H g.hH.1
  obtain ⟨c3, -, h3⟩ := frobenius_power_series_extension _ _ g.H g.hH.1
  refine ⟨c1 + c2 + c3, by omega, ?_⟩
  rintro p _ e rfl l Λ P h b _ m ⟨k, hkMem, rfl⟩ i ⟨j, hjMem, q⟩
  have E := h1 p e rfl (by omega)
  obtain ⟨c, G, x, m1, u, hMemExpo, hExpoSpec⟩ := E.exists_periodGraph m
  obtain ⟨k, hkMem2, rfl⟩ := E.levelProduct.1 hkMem
  obtain ⟨j, hFirstCond, rfl⟩ := E.levelProduct.1 hjMem
  have w := output.2 p e.toLoc
  have hIsoData := (E.isAut_unipotent_real (.id _) hkMem2).1
  have hAut := (E.isAut_unipotent_real (.id _) hFirstCond).1
  obtain ⟨n, a, o, scale2, hComponentBound3, hLabelSpec⟩ := h2 Λ p _ fact_prime (by omega) (coe_add_le_add2 e.toTaggedSlotIndex) _ e.frobeniusOnValuationRing _ w.2.1 w.2.2.2.1 w.2.2.2.2.1 ⟨_, nonsing_inv hAut, rfl⟩
  have cm : Intertwining2 e.frobeniusOnValuationRing (a.G.map constantCoeff) G k := Matrix.map_injective (f := e.W.subtype) Subtype.val_injective
    ((E.evaluation_eq_and_mem_of_height_bounds m1 hExpoSpec).1.mul_left_cancel (show _ * netParams e _ = _ * netParams e _ by
      rw [hLabelSpec, map_mul, ← mul_assoc, hExpoSpec, map_mul, show netParams e (k.map e.frobeniusOnValuationRing) = frobeniusMatrixMap e (netParams e k) from rfl, ← mul_assoc, mul_assoc b, ← map_mul,
        ← mul_nonsing_inv_cancel_left _ b (bounded_det2 (E.isAut_unipotent_real e.W.subtype i).1), mul_assoc (h * netParams e k),
        show (h * netParams e k)⁻¹ * b * frobeniusMatrixMap e (h * netParams e k) = _ from q, map_mul, show netParams e (hCofWeight p e.H e.μ e.W) = _ from pScaling_map _,
        mul_assoc (h * netParams e k), mul_assoc (netParams e j), ← mul_assoc (e.H.scale2 _ _), (tensorPow_mul_eq_p_smul_one (coe_add_le_add2 e.toTaggedSlotIndex) e.hϖ).1, smul_one_mul, mul_smul_comm,
        ← map_mul, mul_nonsing_inv _ (bounded_det2 hAut), map_one, mul_smul_one, smul_mul_assoc]))
  obtain ⟨⟨F, κ⟩, ⟨f1, f2, ⟨G₁, hCombined3, hConstraint⟩, Y, y, hYSpec⟩, -⟩ := h3 ⊤ p _ fact_prime (by omega) (coe_add_le_add2 e.toTaggedSlotIndex) _ _ _ (bounded_descent_of_flatness u.1) _ n e.frobeniusOnValuationRing a.φ x G a.G k⁻¹ scale2
    (E.hMax2 ▸ inferInstance) hMemExpo (o.wn.imp fun _ t => ⟨lattice_automorphism_top t.1, t.2⟩) (nonsing_inv hIsoData) (commutesWithCalc_symm_of_isUnit_det cm (bounded_det2 hIsoData))
  obtain ⟨Q, r, v⟩ := exists_rel_of_close_reduction E.monic_relation_bound u (close_reductions_iff.1 (E.t y).lowerTail) (complexMatrixEmbedding e (h * netParams e k) * complexMatrixEmbedding e (netParams e (κ.map constantCoeff)))
  exact ⟨⟨n, a, ⟨o, fun i => ⟨(hComponentBound3 i).1, scale2.2.2.1 i⟩, scale2.2.2.2⟩, c, F, κ, ⟨f1.1, f2, _, G₁, ignoreExtra u.1, hCombined3, hConstraint⟩, _, i, Q, formAlgebra_of_bounds r (by
    rwa [show intCast_mulVec_eq e (Y.map e.ι) = complexMatrixEmbedding e (netParams e Y) from rfl, mul_assoc, ← map_mul, ← map_mul, ← map_mul,
      show κ.map constantCoeff * Y = k⁻¹ from hYSpec, mul_assoc, ← map_mul, mul_nonsing_inv _ (bounded_det2 hIsoData), map_one, mul_one]) v (E.t y), v⟩, rfl⟩
theorem formRelation_delta_variant_uniform (delta5 : DerivationCompatibility2) : SmallLieElementReachesForm := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := frobeniusData_of_inputs ty nat hgZero2 fb idealUnit output red D C g s
  obtain ⟨c2, -, h2⟩ := delta5 _ _ g.H g.hH.1
  refine ⟨c1 + c2, by omega, ?_⟩
  rintro p _ e rfl l Λ Q ⟨n, a, ⟨o, hComponentBound3, pc⟩, c, F, κ, ⟨f1, f2, φ, G, f, hCombined3, hConstraint⟩, h, i, P, hPSpec, u⟩ Z ρ z hZMem r1 r2
  have E := h1 p e rfl (by omega)
  have K := E.K Λ
  have w := output.2 p e.toLoc
  have hIsoData : isLatticeAutomorphism e.H ⊤ κ := ⟨f1, fun _ _ _ => trivial⟩
  obtain ⟨ev, Y, π, I, st, hStSpec, hEvalMem, t, fl⟩ := T.hgZero2 E.v K o (e.ι.comp constantCoeff) z fun i =>
    (pow_le_pow_left₀ (e.v.ν.nonneg _) (hZMem i) _).trans_lt r2
  obtain ⟨Y', t', q⟩ := t.dropUnit E.v (E.K ⊤) (bounded_descent_of_flatness u.1) (η := F) (Γ := κ⁻¹) fun A _ => K.nat _ _ a o A _ _ _ ⊤ F _ (bounded_descent_of_flatness u.1) fun i =>
    h2 Λ p _ fact_prime (by omega) (coe_add_le_add2 e.toTaggedSlotIndex) _ _ a o _ _ _ _ ⊤ n e.frobeniusOnValuationRing a.φ (.id _) F a.G G _ (selectedChart_withinBounds e u.1 f)
      ⟨w.2.1, w.2.2.2.1, fun i => (hComponentBound3 i).2, pc⟩ ⟨1, K.one2 o (dividedPowerCond_span_prime fact_prime E.monic_relation_bound o.pad.1) a.φ, (one_mul _).symm⟩ hCombined3
      (commutesWithCalc_symm_of_isUnit_det hConstraint (bounded_det2 hIsoData)) _ (derivation_map_eq_zero o.pad.1 w.2.2.2.1 w.2.2.2.2.1.2 _ (a.d i))
  obtain ⟨U, r, v⟩ := exists_rel_of_close_reduction E.monic_relation_bound u (close_reductions_iff.1 t'.lowerTail) (complexMatrixEmbedding e h * intCast_mulVec_eq e Y⁻¹ * intCast_mulVec_eq e (κ.map ev))
  have n' : FormAlgebra Q U := E.trans hPSpec (formAlgebra_of_bounds r (by
    rw [inv_map (bounded_det2 hIsoData), inv_map (bounded_det2 hIsoData)] at q
    rwa [mul_assoc, ← map_mul, ← nonsing_inv_mul_cancel_right _ Y' (bounded_det2 (map_ringHom2 hIsoData (e.ι.comp constantCoeff))), q, ← mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (bounded_det2 (map_ringHom2 hIsoData ev)), map_mul, ← mul_assoc, (E.mul_transport_inv_cancel o t).1]) v t')
  obtain ⟨y, b, F', s, hSSpec, -⟩ := chartPoint_exists_witness v
  obtain ⟨_, hGFirst, hGSecond⟩ := E.G
  have ay := t.isAut_unipotent_real E.v K o
  have gi := mul_mem ((E.isAut_unipotent_real e.W.subtype i).2.2 e.K.subtype) ((E.isAut_unipotent_real e.ι (E.isAut_unipotent_real e.ι (hGFirst.controlled_approx_of_same_point (map_natCast e.ι _ ▸ hGSecond.map e.ι) ay.1
    ay.2)).2.1).2.2 e.w.V.subtype)
  have hSpanLe : AsympMonotone I _ ev := fun f => (Ideal.span_singleton_le_iff_mem I).2 st.2.1.2.2.2.2.1 (hEvalMem f)
  refine ⟨_, ev, _, hSSpec, formRelated_of_eq_right n' s, ⟨(formRelated_of_eq_right n' s).1, fun x => ?_, fun j => ?_, not_le.1 fun u =>
    (r2.trans (weight_polynomial_matrix_bound (e := e.toLoc))).not_ge (one_le_pow₀ u), gi, eq_of_heightBound v s⟩, ?_⟩
  · simpa using DFunLike.congr_fun ((o.intervalProjection2 _ I st.2.1.2.2.1 st.2.1.2.2.2.1 (e.ι.comp constantCoeff) _ fun j => congMod_refl _ _).unique
      (y₁ := (ev.comp MvPowerSeries.C).comp constantCoeff) ⟨fun f => by simpa using hSpanLe (.C (constantCoeff f)), fun j => by
        simp [(hComponentBound3 j).1]⟩ ⟨congMod_refl _, fun _ => rfl⟩) (.C x)
  · refine (dvd_iff_valuation_le4.1 (by simpa using Ideal.mem_span_singleton.1 (hEvalMem (X j)))).trans (hStSpec.elim (fun u => ?_) fun ⟨i, u⟩ => u ▸ hZMem i)
    rw [u, valuation_p2]
    exact r1
  rwa [show e.C h = complexMatrixEmbedding e h * intCast_mulVec_eq e Y⁻¹ * intCast_mulVec_eq e Y from (E.mul_transport_inv_cancel o t).1.symm, mul_assoc _ (intCast_mulVec_eq e Y),
    nonsing_inv_mul_cancel_left _ _ (bounded_det2 (E.isAut_unipotent_real (e.K.subtype.comp e.W.subtype) gi).1)]
end PureShimura2.LatticeModel.Witness
