/- Reading edition
Shows that reduction valuations at discrete places transport inertia under compatible
semilinear automorphisms, and uses this to prove that two automorphisms fixing generic
coordinate ratios must coincide.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.G.GaloisInvariantReductionCharts
import P.Varieties.H.HomogeneousCoordinateAlgebraIsomorphism
import P.Varieties.R.ReductionFrameConsequence
import P.Varieties.I.IntegralInputFromDirections
set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.B
open MvPolynomial SmoothHypersurfaces2 ValuationExtension7
theorem ValuationExtension7.mem_and_isInertiaAt_of_irreducible {N : ℕ} {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra L F] {O : ValuationSubring Ω} {π : O.comap (algebraMap L Ω)}
    [IsDiscreteValuationRing (O.comap (algebraMap L Ω))] (ir : Irreducible π) {J : Ideal (Poly2 N (O.comap (algebraMap L Ω)))} {y : Fin N → F} {V : ValuationSubring F} (g : IsReductionValuationRing π J y V)
    {l : Fin N} (one : y l = 1) {σ : Ω → Ω} (i : ActsTriviallyOnResidueField O σ) {A : F ≃+* F} (hy : ∀ i, A (y i) = y i)
    (h : ∀ c, ∃ c', σ (algebraMap L Ω c) = algebraMap L Ω c' ∧ A (algebraMap L F c) = algebraMap L F c') : (∀ c ∈ O.comap (algebraMap L Ω), algebraMap L F c ∈ V) ∧ ActsTriviallyOnResidueField V A := by
  have m : ∀ c ∈ O.comap (algebraMap L Ω), algebraMap L F c ∈ V := fun c hc => by simpa using (g.2.2.1 (C ⟨c, hc⟩) 0 l (isHomogeneous_C _ _)).1
  refine ⟨m, valuation_sub_lt_one_of_fixes hy (fun c hc => ?_) (fun f r hf => by simpa only [one, one_pow, div_one] using g.2.2.1 f r l hf) g.2.2.2⟩
  obtain ⟨c', a, b⟩ := h c
  rw [b, ← map_sub]
  exact valuation_lt_one_of_lt_one2 ir g.2.1.2.1 m (by rw [map_sub, ← a]; exact i _ hc)
theorem semilinear_auto_unique_of_inputs : ImportedFoundations → GenericPointBaseChange → GenericPointExistence → ExistsReductionValuationRing → ReductionValuationUnique → TameInertiaTrivial → SemilinearAutomorphismUnique := by
  intro o hGLConj _ ge hEquiv tt N n d K Ω R _ _ _ _ _ _ _ _ S I I' x x' O σ α β hWeightBound hWeightBoundAlt f f' u i h k
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  rw [Nat.cast_mul, map_mul] at u
  have n1 := fun a : ℕ => (O.valuation_le_one_iff _).2 (natCast_mem O a)
  replace u := And.intro ((valuation_eq_one_iff8 O).1 ((n1 _).antisymm (u.ge.trans (mul_le_of_le_one_right' (n1 _))))) ((valuation_eq_one_iff8 O).1 ((n1 _).antisymm (u.ge.trans (mul_le_of_le_one_left' (n1 _)))))
  rcases (o.heightInput.2 K).1 (O.comap (algebraMap K Ω)) with e | ⟨v, e⟩
  · have s : ∀ c, σ c = c := fun c => (O.mem_or_inv_mem c).elim (fun a => sub_eq_zero.1 (triv e (i c a))) fun a => inv_injective ((map_inv₀ σ c).symm.trans (sub_eq_zero.1 (triv e (i _ a))))
    exact (ValuationExtension7.ext (β := .refl R) f.2 (fun c => (h c).1.trans (congrArg _ (s c))) (by rintro _ ⟨a, b, rfl⟩; exact (k a b).1)).trans
      (ValuationExtension7.ext (β := .refl R) f'.2 (fun c => (h c).2.trans (congrArg _ (s c))) (by rintro _ ⟨a, b, rfl⟩; exact (k a b).2)).symm
  have hVNotMem : v ∉ S := fun m => (o.heightInput.2 K).2 S v m ((valuation_eq_one_iff8 _).2 ⟨Nat.cast_ne_zero.2 (Nat.cast_ne_zero.1 u.2.1), natCast_mem _ _, by
    rw [← e, ValuationSubring.mem_comap, map_inv₀, map_natCast]; exact u.2.2.2⟩)
  obtain ⟨J, z, l, m, hChartSpec, hMatrixSpec, one, fx, t, hz⟩ := exists_invariant_chart_of_good_prime o.move o.hEquationTransfer o.additionLawsExistIff (fun _ _ a => Homogenize3.aeval_smul_of_isHomogeneous22 a) hWeightBound hVNotMem f (α := α) (fun c => (h _).1.trans (congrArg _ (σ.commutes c))) fun a b => (k a b).1
  obtain ⟨J', z', l', m', hChartSpecAlt, -, one', fx', t', hz'⟩ := exists_invariant_chart_of_good_prime o.move o.hEquationTransfer o.additionLawsExistIff (fun _ _ a => Homogenize3.aeval_smul_of_isHomogeneous22 a) hWeightBoundAlt hVNotMem f' (α := β) (fun c => (h _).2.trans (congrArg _ (σ.commutes c))) fun a b => (k a b).2
  rw [← e] at hChartSpec hChartSpecAlt
  obtain ⟨L, F, _, _, _, _, _, _, _, j, y, y', A, B, hj, ⟨rfl, ty, hA⟩, ⟨rfl, ty', hB⟩, hc, hCompat, fin⟩ := exists_compatible_descent_auto t t' h fx fx'
  have : NumberField L := NumberField.of_module_finite K L
  replace one : y l = 1 := j.injective (one.trans (map_one j).symm)
  replace one' : y' l' = 1 := j.injective (one'.trans (map_one j).symm)
  have hDVR : IsDiscreteValuationRing (O.comap (algebraMap L Ω)) := by
    obtain ⟨w, q⟩ := ((o.heightInput.2 L).1 (O.comap (algebraMap L Ω))).resolve_left fun q => (isDiscreteValuationRing_heightOne v).2 (by
      rw [← e, IsScalarTower.algebraMap_eq K L Ω, ← ValuationSubring.comap_comap, q]; rfl)
    rw [q]
    exact (isDiscreteValuationRing_heightOne w).1
  obtain ⟨π, ir⟩ := IsDiscreteValuationRing.exists_irreducible (O.comap (algebraMap L Ω))
  obtain ⟨a1, a2, a3⟩ := exists_reduction_over_field o.sat o.field o.closure o.additionLawsExistIff hj O m hChartSpec one ty hz
  obtain ⟨hScaledLe, hTagCapacity, hIndexCard⟩ := exists_reduction_over_field o.sat o.field o.closure o.additionLawsExistIff hj O m' hChartSpecAlt one' ty' hz'
  obtain ⟨levelBound, hLevelSpec⟩ := ValuationExtension7.trdeg_and_generalType_baseChange o.gen o.field (reduction_frame_consequence o.toDirectionsIncluded o.toUniformBoundInputs o.patchData) (integral_input_of_directions o.toDirectionsIncluded o.toUniformBoundInputs) hGLConj m hMatrixSpec (Function.ne_iff.2 ⟨l, one.trans_ne one_ne_zero⟩) a3
  obtain ⟨V, g⟩ := ge N n d L F _ π _ y hDVR ir a1 a2 a3
  obtain ⟨V', g'⟩ := ge N n d L F _ π _ y' hDVR ir hScaledLe hTagCapacity hIndexCard
  obtain rfl := hEquiv N n d L F _ π _ y hDVR ir a1 a2 a3 d _ y' V V' hScaledLe hTagCapacity hIndexCard levelBound hLevelSpec g g'
  obtain ⟨hRowsIndep, iA⟩ := ValuationExtension7.mem_and_isInertiaAt_of_irreducible ir g one i hA fun c => (hc c).imp fun _ a => ⟨a.1, a.2.1⟩
  obtain ⟨-, hIndepB⟩ := ValuationExtension7.mem_and_isInertiaAt_of_irreducible ir g' one' i hB fun c => (hc c).imp fun _ a => ⟨a.1, a.2.2⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap L F).injective
  refine fin (tt F V _ _ _ g.1 g.2.1 ((hc π).elim fun c a => A.symm_apply_eq.2 (a.2.2.trans a.2.1.symm)) (valuation_trans_symm_sub_lt_one iA hIndepB) hCompat
    ((valuation_eq_one_iff8 V).2 ⟨Nat.cast_ne_zero.2 (Nat.cast_ne_zero.1 u.1.1), natCast_mem _ _, ?_⟩))
  rw [← map_natCast (algebraMap L F), ← map_inv₀]
  exact hRowsIndep _ (by rw [ValuationSubring.mem_comap, map_inv₀, map_natCast]; exact u.1.2.2)
end ProjectiveVarieties2.B
