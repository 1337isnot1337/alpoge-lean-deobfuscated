/- Reading edition
Bundles local axioms, projection bounds, normal-form existence and power-series stability
for Frobenius pairs into one structure. Shows routed gauge matrices are unique and lifts
Frobenius gauges from one to two variables.
-/

import P.PureShimura.F.FrobeniusTwistFunctoriality
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.L.LeveledPairNormalFormStatements
import P.PureShimura.L.LeveledLocalAxiomConsequences
import P.PureShimura.F.FrameMatrixTranslationStability
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.TriBits
open Matrix X MvPowerSeries
section
variable {n l p m N : ℕ} {H : Transfer4.WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {φ : A →+* A} {ψ : B →+* B} {τ : A →+* B} {G G' G₁ Γ c : SquareMatrix n A}
end
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {L N : ℕ} {κ : SquareMatrix D.n (HasBoundedProjectiveCoords p)} {A B : Type} [CommRing A] [CommRing B]
variable (e) in
structure FrobeniusPairAxioms : Prop extends LiftingHypothesesWithPairs e where
  W : AutomorphyHypothesis p e.H e.μ ⊤
  torsion_bound_of_projection_inputs : UniversalLiftExists
  exists_supported_translate_relation : holdsAt (rfl : SplitHeightDescent = LevelledUniform (degree18 := _) (Sₜ := _) _) e
  hLiftPair : ∀ (B : Type) [CommRing B] (φ : B →+* B) N (G G' Γ : SquareMatrix _ B), TorsionApproximation p B → Lift p φ → IsPthRootClosed p B → Pair p e.H e.μ ⊤ φ N G G' Γ →
    IsUnit (weightOneMinor e.H e.μ G) → IsUnit (weightOneMinor e.H e.μ G') → ∃ Z, ActiveKeysBounded e.H e.μ ⊤ Z ∧ isWeightTriangular e.H e.μ (ex e.H ((p : B) • Z) * frobTwist φ G Γ N)
  arithmetic_action_preserves_curve : ∀ (φ : e.W →+* e.W) N G G' γ, Pair p e.H e.μ ⊤ φ N G G' γ → ∀ m (ψ : FormalCoordinateData m e.W →+* FormalCoordinateData m e.W) G₁ subgroupB Γ, isPowerSeriesFrobeniusLift p φ ψ →
    LocalModelGrowth p e.H e.μ ⊤ ψ G G' γ G₁ subgroupB Γ → Pair p e.H e.μ ⊤ ψ N G₁ subgroupB Γ
theorem frobenius_pair_axioms_of_inputs (k : LevelledUniform (degree18 := (PureShimuraBounds2.Y.affineLineGrading 5)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) LiftingHypothesesWithPairs) (W : LeveledLocalAxioms) (hOrderAux : PowerSeriesLiftProperties) (cp : UniversalLiftExists) : LevelledUniform (degree18 := (PureShimuraBounds2.Y.affineLineGrading 11)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) FrobeniusPairAxioms := PureShimura2.LatticeModel.X.LevelledUniform.up ( (k.conj2 (W.conj2 (LevelledUniform.conj2 (split_height_descent_of_axioms W hOrderAux) ((lift_from_weight_family leveled_pair_exp_normal_form).conj2 (lift_from_weight_family (leveled_pair_projection_bound hOrderAux)))))).mono
  fun _ ⟨κ, W, t, ⟨_, o⟩, _, u⟩ => ⟨κ, W, cp, t, o, fun φ N G G' γ a m ψ _ _ _ w b => ((u _ φ N G G' γ κ.hasFrobenius a).2.2 m ψ _ _ _ w b).1⟩)
namespace FrobeniusPairAxioms
open PureShimura2.LatticeModel.TriBits.LiftTransfer
variable (J : FrobeniusPairAxioms e)
include J
theorem routed_gauge_matrix_unique {b h G G'} (w : e.LocalCompatibility2 ⊤ b h G) (w' : e.LocalCompatibility2 ⊤ b h G') : G = G' := Matrix.map_injective e.W.subtype_injective
  (((isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse (B := G.map e.W.subtype * (p : e.K)⁻¹ • h⁻¹) (by
    rw [← mul_assoc, w.2.2, smul_mul_smul_comm, (J.inv_mem4 w.1).1, mul_inv_cancel₀ (Nat.cast_ne_zero.2 J.W.hp.1.ne_zero),
      one_smul]))).mul_left_cancel (w.2.2.trans w'.2.2.symm))
theorem lifted_frobTwist_relation (ok : LocalHypotheses e) (c : L.Coprime p) {a a' : normProduct.GaussianRayAgreement e.w 𝒞 e.s (3 * L)} (ha : a ∈ e.𝒜 _) (ha' : a' ∈ e.𝒜 _)
    (m : κ ∈ levelCongruenceSet D p 3) {j : e.W →+* A} {φ : A →+* A} (t : HasExpGrowthOnReals e j φ) {i : e.W →+* B} {ψ : B →+* B} {β : B →+* PowerSeries A}
    {φ' : PowerSeries A →+* PowerSeries A} (P : TorsionApproximation p B) (l : Lift p ψ) (s : IsSaturated2 p β) (bi : β.comp i = PowerSeries.C.comp j)
    (f1 : φ' .X = .X ^ p) (f2 : ∀ c, φ' (.C c) = .C (φ c)) (hCombined3 : φ'.comp β = β.comp ψ) {G G' Γ x k x' k'}
    (pr : Pair p e.H e.μ ⊤ ψ N G G' Γ) (u : IsUnit (weightOneMinor e.H e.μ G)) (u' : IsUnit (weightOneMinor e.H e.μ G')) (F : isFrobeniusGauge a ψ G x k)
    (F' : isFrobeniusGauge a' ψ (G'.map (ψ ^ N : B →+* B)) x' k') (h : hasSplitHeight a a' N κ j ((PowerSeries.constantCoeff.comp β).comp x)
      ((PowerSeries.constantCoeff.comp β).comp x') ((k'⁻¹ * frobTwist ψ G Γ N * k).map (PowerSeries.constantCoeff.comp β))) :
    hasSplitHeight a a' N κ i x x' (k'⁻¹ * frobTwist ψ G Γ N * k) := by
  obtain ⟨k1_3, hkAddTwo, G₁, b, c₁⟩ := frobeniusGauge_iff.1 F
  obtain ⟨k1', hk1AddTwo, subgroupB, b', c₁'⟩ := frobeniusGauge_iff.1 F'
  have E := J.hRelation3 P
  have q := E.pair_double_level pr
  obtain ⟨Z, z, f⟩ := J.hLiftPair B ψ N G G' Γ P l (fun v d => s v (powerSeries_pRootClosed_of_maximal t.2.2.2 J.W.hp.1.ne_zero _ (by simpa using map_dvd β d))) pr u u'
  obtain ⟨Y, y, g⟩ := E.left (Γ := k'⁻¹ * frobTwist ψ G Γ N * k) P.1 (base_scale_input P) k1' hk1AddTwo z (by
    rw [mul_assoc k'⁻¹, mul_nonsing_inv_cancel_left _ _ (bounded_det2 k1'), ← mul_assoc]; exact isWeightTriangular_mul f hkAddTwo)
  exact J.exists_supported_translate_relation ok L c a ha A j φ t N a' ha' κ m B i ψ β φ' x x' G₁ subgroupB _ Y P l s bi f1 f2 hCombined3 b b'
    (isUnit_weightMinor_of_twist E.w P c₁ (J.lifted_frame_weight_condition ha P l b) (bounded_det2 k1_3) hkAddTwo u) ⟨⟨J.lifted_frame_weight_condition ha P l b, J.lifted_frame_weight_condition ha' P l b'⟩, upper_conj_mul (nonsing_inv k1') q.up k1_3,
      computable_nat_mul c₁ (computable_nat_mul q.stabilizer_proj_eq_of_cond_indep (commutesWithCalc_symm_inv c₁' (bounded_det2 k1')))⟩ y g h
theorem frobenius_gauge_lift_two_vars {a : normProduct.GaussianRayAgreement e.w 𝒞 e.s L} (ha : a ∈ e.𝒜 _) (r : IsRegularCoweight e.toLoc) {φ₂ : FormalCoordinateData 2 e.W →+* FormalCoordinateData 2 e.W} (w : isPowerSeriesFrobeniusLift p e.frobeniusOnValuationRing φ₂)
    {horizontalPoints : FormalCoordinateData 2 e.W →+* FormalCoordinateData 1 e.W} (h1 : r.φ₁.comp horizontalPoints = horizontalPoints.comp φ₂) (h2 : constantCoeff.comp horizontalPoints = constantCoeff) {G f k}
    (wn : HasIndexFactorization p e.H e.μ ⊤ G) (F : isFrobeniusGauge a r.φ₁ (G.map horizontalPoints) f k) : ∃ f₂ k₂, isFrobeniusGauge a φ₂ G f₂ k₂ ∧ horizontalPoints.comp f₂ = f ∧ k₂.map horizontalPoints = k := by
  obtain ⟨φ₀, l₀, F⟩ := F
  have o := Witness.selectedChart_withinBounds e ha l₀
  have hConstCoeff := gauge_data_map F constantCoeff (frobenius_comp_constantCoeff r)
  obtain ⟨⟨f₂, k₂⟩, ⟨F₂, e1, e2⟩, -⟩ := J.W.existsUnique_lift_gradedFamily o J.power_series_lift_properties w wn (by rw [← h2]; exact hConstCoeff)
  rw [← h2] at e1 e2
  exact ⟨f₂, k₂, ⟨φ₀, l₀, F₂⟩, Prod.ext_iff.1 ((J.W.existsUnique_lift_gradedFamily o J.power_series_lift_properties r.scale2.1 (gateInput_map2 wn horizontalPoints) hConstCoeff).unique (y₁ := (horizontalPoints.comp f₂, k₂.map horizontalPoints))
    (y₂ := (f, k)) ⟨gauge_data_map F₂ horizontalPoints h1, e1, e2⟩ ⟨F, rfl, rfl⟩)⟩
end FrobeniusPairAxioms
set_option maxHeartbeats 1000000 in
theorem ring_data_of_pair_axioms (J : LevelledUniform (degree18 := (PureShimuraBounds2.Y.affineLineGrading 11)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) FrobeniusPairAxioms) (two : TwoVariableFrobeniusLiftExists) : PairRelationDependsOnData := PureShimura2.LatticeModel.forAllRingData.up ( (J.conj2 (lift_from_loc_family two)).mono fun {_ _ p _} e ⟨J, _, two⟩ r ok N => by
  rintro ⟨b, h, h', G, G', Γ, k₁⟩ ⟨_, _, _, U, U', V, k₂⟩ P Q rfl rfl rfl ⟨s1, s2, s⟩
  obtain ⟨G₀, G₀', γ, w, w', t, pr, ar, n, n'⟩ := id k₁
  obtain ⟨U₀, hU0, δ, v, v', t', -, hStep, o, o'⟩ := id k₂
  obtain rfl := J.routed_gauge_matrix_unique w v
  obtain rfl := J.routed_gauge_matrix_unique w' v'
  obtain rfl : γ = δ := Matrix.map_injective e.W.subtype_injective
    (((isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse (J.inv_mem4 w'.1).1)).mul_left_cancel (t.trans t'.symm))
  obtain ⟨φ₂, horizontalPoints, pj, β, w₂, st, hTransport, hCompat, hHeight, hx⟩ := two r
  obtain ⟨S, S', T, a₂, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := exists_compatible_matrices_on_horizontal J.hasFrobenius.1 hx ar hStep
  have p₂ := J.arithmetic_action_preserves_curve _ N _ _ _ pr 2 φ₂ _ _ _ w₂ a₂
  obtain ⟨-, l₂, P₂, -⟩ := J.power_series_lift_properties p 2 _ _ J.W.hp.1 J.hasFrobenius J.lift13
  obtain ⟨base, φ', -, f1, f2⟩ := (J.power_series_lift_properties p 0 _ _ J.W.hp.1 r.of_boundedStrip.1 r.of_boundedStrip.2.1).2.2.2.2.2.2.2
  rw [map_det3] at n n' o o'
  obtain ⟨B, _, i, ψ, β₁, β₂, PB, hPullback9, hBetaTwo, u, s₁, rfl, hCombined3, i₂⟩ := exists_common_frobenius_extension J.torsion_bound_of_projection_inputs J.W.hp.1 P₂.1 (l₂ _ w₂) (weightOneMinor e.H e.μ S * weightOneMinor e.H e.μ S')
    base st (hHeight φ' f1 f2) (PowerSeries.isUnit_iff_constantCoeff.2 ((DFunLike.congr_fun hTransport _).symm ▸ (by
      rw [map_mul]; exact (baseSubmodule2 n).mul (baseSubmodule2 n')) : IsUnit (PowerSeries.constantCoeff.comp β _))) r.of_boundedStrip.1 (r.ι.comp (horizontalPoints 1))
    (by rw [map_mul]; exact (baseSubmodule2 o).mul (baseSubmodule2 o'))
  rw [map_mul, IsUnit.mul_iff, ← map_det3, ← map_det3] at u
  refine ⟨s1, s2, fun M c => ?_⟩
  obtain ⟨P', Q', a, a', _, _, e1, e2, ha, ha', m, m', f, k, f', k', rfl, rfl, ⟨F, O⟩, ⟨F', O'⟩, hRel⟩ := s M c
  obtain ⟨f, k, F₂, rfl, rfl⟩ := J.frobenius_gauge_lift_two_vars ha r w₂ (hx 0).1 (hx 0).2.1 p₂.wn.1 F
  obtain ⟨f', k', F₃, rfl, rfl⟩ := J.frobenius_gauge_lift_two_vars ha' r w₂ (hx 0).1 (hx 0).2.1 (gateInput_map2 p₂.wn.2 (φ₂ ^ N)) ((map_frobenius_iterate_comm (hx 0).1 N S').symm ▸ F')
  have cc : constantCoeff.comp (horizontalPoints 1) = constantCoeff.comp (horizontalPoints 0) := (hx 1).2.1.trans (hx 0).2.1.symm
  have g : ∀ (R : Type) [CommRing R] (τ : FormalCoordinateData 2 e.W →+* R) χ, RingHom.comp χ τ = τ.comp φ₂ → (k'.map τ)⁻¹ * frobTwist χ (S.map τ) (T.map τ) N *
      k.map τ = (k'⁻¹ * frobTwist φ₂ S T N * k).map τ := fun R _ τ χ q => by
    rw [Matrix.map_mul, Matrix.map_mul, map_frobTwist_eq q, inv_map (bounded_det2 (frobeniusGauge_iff.1 F₃).1)]
  have hPullback9 := splitHeight_map (J.lifted_frobTwist_relation ok (c.pow_left 2) ha ha' (K.levelSet_mul_mem m' (K.levelSet_inv_mem J.monic_relation_bound m)) (of_boundedStrip r) (i := i.comp C) PB hPullback9 s₁ (RingHom.ext hCompat)
    f1 f2 hCombined3 (pair_map p₂ hBetaTwo) u.1 u.2 (frobeniusGauge_map F₂ i hBetaTwo) (map_frobenius_iterate_comm hBetaTwo N S' ▸ frobeniusGauge_map F₃ i hBetaTwo) (by
      rw [g _ i ψ hBetaTwo]
      have : hasSplitHeight a a' N _ _ ((r.ι.comp (horizontalPoints 0)).comp f) ((r.ι.comp (horizontalPoints 0)).comp f') (Matrix.map _ (r.ι.comp (horizontalPoints 0))) :=
        (congrArg (powerSeriesTransportCongruence a a' r N _ _ _) (g _ _ _ (hx 0).1)).mp hRel
      rw [← hTransport] at this
      exact this)) β₂
  rw [g _ i ψ hBetaTwo] at hPullback9
  replace hPullback9 : hasSplitHeight a a' N _ ((β₂.comp i).comp C) ((β₂.comp i).comp f) ((β₂.comp i).comp f') (Matrix.map _ (β₂.comp i)) := hPullback9
  rw [i₂, RingHom.comp_assoc C, ← (hx 1).2.2.1, ← RingHom.comp_assoc C, (hx 1).2.2.2, ite_eq_left rfl] at hPullback9
  exact ⟨P', Q', a, a', _, _, e1, e2, ha, ha', m, m', (horizontalPoints 1).comp f, k.map (horizontalPoints 1), (horizontalPoints 1).comp f', k'.map (horizontalPoints 1), rfl, rfl,
    ⟨frobeniusGauge_map F₂ _ (hx 1).1, (congrArg (fun τ : FormalCoordinateData 2 e.W →+* e.W => IsFrameFactorization a P' (τ.comp f) _ (k.map τ)) cc).mpr O⟩,
    ⟨map_frobenius_iterate_comm (hx 1).1 N S' ▸ frobeniusGauge_map F₃ _ (hx 1).1, (congrArg (fun τ : FormalCoordinateData 2 e.W →+* e.W => IsFrameFactorization a' Q' (τ.comp f') _ (k'.map τ)) cc).mpr O'⟩,
    (congrArg (powerSeriesTransportCongruence a a' r N _ ((horizontalPoints 1).comp f) ((horizontalPoints 1).comp f')) (g _ _ _ (hx 1).1)).mpr hPullback9⟩)
end PureShimura2.LatticeModel.TriBits
