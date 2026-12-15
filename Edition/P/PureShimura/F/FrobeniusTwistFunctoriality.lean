/- Reading edition
Proves Frobenius iterates and twisted matrices commute with intertwining maps, shows power
series over p-maximal rings are p-root closed, and constructs common Frobenius extensions
for split height data.
-/

import P.PureShimura.F.FullLatticeAxiomPackaging
import P.PureShimura.P.PowerSeriesFrobeniusForwardSteps

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.TriBits
open Matrix X MvPowerSeries
section
variable {n l p m N : ℕ} {H : Transfer4.WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {φ : A →+* A} {ψ : B →+* B} {τ : A →+* B} {G G' G₁ Γ c : SquareMatrix n A}
theorem map_frobenius_iterate_comm (e : ψ.comp τ = τ.comp φ) (N : ℕ) (G : SquareMatrix n A) : (G.map (φ ^ N : A →+* A)).map τ = (G.map τ).map (ψ ^ N : B →+* B) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [← map_pow_map_eq_map_pow_succ, ← map_pow_map_eq_map_pow_succ, ← ih]; exact Matrix.ext fun _ _ => (DFunLike.congr_fun e _).symm
theorem map_frobTwist_eq (e : ψ.comp τ = τ.comp φ) : (frobTwist φ G Γ N).map τ = frobTwist ψ (G.map τ) (Γ.map τ) N := by
  rw [frobTwist, frobTwist, Matrix.map_mul, map_frobenius_iterate_comm e]
  congr 1
  induction N with
  | zero => exact Matrix.map_one _ (map_zero τ) (map_one τ)
  | succ N ih => rw [iterate_succ3, iterate_succ3, Matrix.map_mul, map_frobenius_iterate_comm e, ih]
theorem pair_map (a : Pair p H μ Λ φ N G G' Γ) (e : ψ.comp τ = τ.comp φ) : Pair p H μ Λ ψ N (G.map τ) (G'.map τ) (Γ.map τ) :=
  ⟨⟨gateInput_map2 a.wn.1 τ, gateInput_map2 a.wn.2 τ⟩, upper_map a.up τ, commutesWithCalc_map a.stabilizer_proj_eq_of_cond_indep τ e⟩
theorem frobTwist_mul_right (a : Intertwining2 φ G₁ G c) : frobTwist φ G₁ (Γ * c) N = frobTwist φ G Γ N * c := by
  rw [frobTwist, frobTwist, Matrix.map_mul, mul_assoc, mul_assoc, iterate_conjugation_comm a]
theorem powerSeries_pRootClosed_of_maximal (h : (Ideal.span {(p : A)}).IsMaximal) (p0 : p ≠ 0) : IsPthRootClosed p (PowerSeries A) := fun f ⟨g, e⟩ => by
  have := h.isPrime
  have z := congrArg (PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(p : A)}))) e
  rw [map_pow, map_mul, ← map_natCast PowerSeries.C, PowerSeries.map_C,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero, zero_mul, pow_eq_zero_iff p0] at z
  choose w hw using fun k => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
    ((PowerSeries.coeff_map _ k f).symm.trans ((congrArg _ z).trans (map_zero _))))
  exact ⟨PowerSeries.mk w, PowerSeries.ext fun k => by
    rw [← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hw]⟩
theorem exists_common_frobenius_extension (cp : UniversalLiftExists) (hp : p.Prime) (r : IsRegular (p : A)) (l : Lift p φ) (h : A) (P : TorsionApproximation p B) (s : IsSaturated2 p τ)
    (e : ψ.comp τ = τ.comp φ) (u : IsUnit (τ h)) (Q : TorsionApproximation p R) (ρ : A →+* R) (v : IsUnit (ρ h)) :
    ∃ (T : Type) (_ : CommRing T) (i : A →+* T) (χ : T →+* T) (β : T →+* B) (β' : T →+* R), TorsionApproximation p T ∧ Lift p χ ∧
      χ.comp i = i.comp φ ∧ IsUnit (i h) ∧ IsSaturated2 p β ∧ β.comp i = τ ∧ ψ.comp β = β.comp χ ∧ β'.comp i = ρ := by
  obtain ⟨T, _, i, χ, h1, h2, h3, h4, h5, -, hLast⟩ := cp p A φ h hp r l
  obtain ⟨β, rfl, -⟩ := hLast B τ P.2 u
  obtain ⟨β', h7, -⟩ := hLast R ρ Q.2 v
  refine ⟨T, _, i, χ, β, β', h1, h2, h3, h4, fun b d => ?_, rfl, (hLast B (ψ.comp (β.comp i)) P.2 (u.map ψ)).unique rfl
    (by rw [e, RingHom.comp_assoc, h3]; rfl), h7⟩
  obtain ⟨a, k, d'⟩ := h5 b
  have d1 := map_dvd β d'
  rw [map_natCast, map_sub, map_mul] at d1
  have d2 := map_dvd i (s a ((dvd_sub_right (d.mul_left _)).1 d1))
  rw [map_natCast] at d2
  exact (h4.pow k).dvd_mul_left.1 ((dvd_sub_left d2).1 d')
theorem exists_compatible_matrices_on_horizontal (r : IsRegular (p : A)) {φ₁ : FormalCoordinateData 1 A →+* FormalCoordinateData 1 A} {φ₂ : FormalCoordinateData 2 A →+* FormalCoordinateData 2 A} {horizontalPoints : Fin 2 → FormalCoordinateData 2 A →+* FormalCoordinateData 1 A}
    {pr : Fin 2 → FormalCoordinateData 1 A →+* FormalCoordinateData 2 A} (h : ∀ i, φ₁.comp (horizontalPoints i) = (horizontalPoints i).comp φ₂ ∧ constantCoeff.comp (horizontalPoints i) = constantCoeff ∧
      (pr i).comp C = C ∧ ∀ j, (horizontalPoints i).comp (pr j) = if i = j then RingHom.id _ else C.comp constantCoeff)
    {U U' V U₁ horizontalImageS V₁ : SquareMatrix n (FormalCoordinateData 1 A)} (a : LocalModelGrowth p H μ Λ φ₁ G G' Γ U U' V) (b : LocalModelGrowth p H μ Λ φ₁ G G' Γ U₁ horizontalImageS V₁) :
    ∃ S S' T, LocalModelGrowth p H μ Λ φ₂ G G' Γ S S' T ∧ (S.map (horizontalPoints 0) = U ∧ S'.map (horizontalPoints 0) = U' ∧ T.map (horizontalPoints 0) = V) ∧
      S.map (horizontalPoints 1) = U₁ ∧ S'.map (horizontalPoints 1) = horizontalImageS ∧ T.map (horizontalPoints 1) = V₁ := by
  obtain ⟨g, α, α', β, β', rfl, a, a1, a2, rfl, a3, rfl⟩ := a
  obtain ⟨g', γ, γ', δ, δ', e, b, hScaledLe, hCapacity, rfl, hCardLe, rfl⟩ := b
  obtain rfl := pScaling_mul_left_cancel r e
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton] at a b
  have hMapPr : ∀ i (M : SquareMatrix n A), (M.map C).map (pr i) = M.map C := fun i M => congrArg (fun f : A →+* _ => M.map f) (h i).2.2.1
  have ap : ∀ i j (M : SquareMatrix n (FormalCoordinateData 1 A)), (M.map (pr j)).map (horizontalPoints i) = if i = j then M else (M.map constantCoeff).map C := fun i j M =>
    (congrArg (fun f : FormalCoordinateData 1 A →+* _ => M.map f) ((h i).2.2.2 j)).trans (by split_ifs <;> rfl)
  have hMapProj : ∀ i (M : SquareMatrix n A), (M.map C).map (horizontalPoints i) = M.map C := fun i M => by rw [← hMapPr i M, ap, ite_eq_left rfl]
  have k : ∀ u v : SquareMatrix n (FormalCoordinateData 1 A), isLatticeAutomorphism H Λ u ∧ u.map constantCoeff = 1 → isLatticeAutomorphism H Λ v ∧ v.map constantCoeff = 1 →
      (isLatticeAutomorphism H Λ (u.map (pr 0) * v.map (pr 1)) ∧ (u.map (pr 0) * v.map (pr 1)).map constantCoeff = 1) ∧
      (u.map (pr 0) * v.map (pr 1)).map (horizontalPoints 0) = u ∧ (u.map (pr 0) * v.map (pr 1)).map (horizontalPoints 1) = v := fun u v a b => by
    have e0 : (u.map (pr 0) * v.map (pr 1)).map (horizontalPoints 0) = u := by simp [Matrix.map_mul, ap, b.2, -Matrix.map_map]
    exact ⟨⟨bounded_mul4 (map_ringHom2 a.1 _) (map_ringHom2 b.1 _), by rw [← (h 0).2.1]; exact (congrArg (·.map constantCoeff) e0).trans a.2⟩, e0,
      by simp [Matrix.map_mul, ap, a.2, -Matrix.map_map]⟩
  have q : ∀ (u u' v v' w : SquareMatrix n (FormalCoordinateData 1 A)) (z : SquareMatrix n (FormalCoordinateData 2 A)), (∀ i, w.map (pr i) = z) → u' * w = w * u → v' * w = w * v →
      u'.map (pr 0) * v'.map (pr 1) * z = z * (u.map (pr 0) * v.map (pr 1)) := fun u u' v v' w z e s t => by
    rw [mul_assoc, ← e 1, ← Matrix.map_mul, t, Matrix.map_mul, e, ← mul_assoc, ← e 0, ← Matrix.map_mul, s, Matrix.map_mul, mul_assoc]
  obtain ⟨c1, d1, f1⟩ := k _ _ a.1 b.1
  obtain ⟨c2, d2, f2⟩ := k _ _ a.2.1 b.2.1
  obtain ⟨labelsA, d3, hCombined3⟩ := k _ _ a.2.2.1 b.2.2.1
  obtain ⟨slotLabels, hWidthBound, hConstraint⟩ := k _ _ a.2.2.2 b.2.2.2
  have e1 := q _ _ _ _ _ _ (hMapPr · Γ) a1 hScaledLe
  have e2 := q _ _ _ _ _ (Γ.map C * hCofWeight p H μ _) (fun i => by rw [Matrix.map_mul, hMapPr, pScaling_map]) a2 hCapacity
  generalize α.map (pr 0) * γ.map (pr 1) = x at *
  generalize α'.map (pr 0) * γ'.map (pr 1) = x' at *
  generalize β.map (pr 0) * δ.map (pr 1) = y at *
  generalize β'.map (pr 0) * δ'.map (pr 1) = y' at *
  have t : ∀ i, (y.map φ₂).map (horizontalPoints i) = (y.map (horizontalPoints i)).map φ₁ := fun i => (congrArg (fun f : FormalCoordinateData 2 A →+* _ => y.map f) (h i).1).symm
  refine ⟨_, G'.map C * x' * y'⁻¹, _, ⟨g, x, x', y, y', rfl, by simp [c1, c2, labelsA, slotLabels], e1, e2, rfl,
    nonsing_inv_mul_cancel_right _ _ (bounded_det2 slotLabels.1), rfl⟩, ?_⟩
  simp only [Matrix.map_mul, pScaling_map, inv_map (bounded_det2 slotLabels.1), inv_map (bounded_det2 (map_ringHom2 labelsA.1 φ₂)), t, hMapProj, d1, d2, d3, hWidthBound, f1, f2, hCombined3, hConstraint, true_and,
    and_true]
  exact ⟨by rw [← a3, mul_nonsing_inv_cancel_right _ _ (bounded_det2 a.2.2.2.1)], by rw [← hCardLe, mul_nonsing_inv_cancel_right _ _ (bounded_det2 b.2.2.2.1)]⟩
end

variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {L N : ℕ} {κ : SquareMatrix D.n (HasBoundedProjectiveCoords p)} {A B : Type} [CommRing A] [CommRing B]
theorem splitHeight_map {a a' : normProduct.GaussianRayAgreement e.w 𝒞 e.s L} {j : e.W →+* A} {x x' Γ} (h : hasSplitHeight a a' N κ j x x' Γ) (τ : A →+* B) :
    hasSplitHeight a a' N κ (τ.comp j) (τ.comp x) (τ.comp x') (Γ.map τ) :=
  let ⟨_, _, t, s⟩ := h
  ⟨_, _, transport_map2 t τ (span_natCast_le_comap τ), by rw [← Matrix.map_mul]; exact map13 τ s⟩
variable (e) in
structure LiftTransfer : Prop extends LiftingHypothesesWithPairs e where
  W : AutomorphyHypothesis p e.H e.μ ⊤
  torsion_bound_of_projection_inputs : UniversalLiftExists
  exists_supported_translate_relation : specializeUniform (rfl : ProjectedTransportBound = consistentBlockSum _) e
  hLiftPair : ∀ (B : Type) [CommRing B] (φ : B →+* B) N (G G' Γ : SquareMatrix _ B), TorsionApproximation p B → Lift p φ → IsPthRootClosed p B → Pair p e.H e.μ ⊤ φ N G G' Γ →
    IsUnit (weightOneMinor e.H e.μ G) → IsUnit (weightOneMinor e.H e.μ G') → ∃ Z, ActiveKeysBounded e.H e.μ ⊤ Z ∧ isWeightTriangular e.H e.μ (ex e.H ((p : B) • Z) * frobTwist φ G Γ N)
  arithmetic_action_preserves_curve : ∀ (φ : e.W →+* e.W) N G G' γ, Pair p e.H e.μ ⊤ φ N G G' γ → ∀ m (ψ : FormalCoordinateData m e.W →+* FormalCoordinateData m e.W) G₁ subgroupB Γ, isPowerSeriesFrobeniusLift p φ ψ →
    LocalModelGrowth p e.H e.μ ⊤ ψ G G' γ G₁ subgroupB Γ → Pair p e.H e.μ ⊤ ψ N G₁ subgroupB Γ
theorem consistentBlockSum_of_components (k : consistentBlockSum LiftingHypothesesWithPairs) (W : AxiomsAtFullLattice) (hOrderAux : PowerSeriesLiftProperties) (cp : UniversalLiftExists) : consistentBlockSum LiftTransfer := (k.conj2 (W.conj2 (consistentBlockSum.conj2 (exists_supported_translate_relation W hOrderAux) ((consistent_of_bound ord2).conj2 (consistent_of_bound (transcendenceRank2 hOrderAux)))))).mono
  fun _ ⟨κ, W, t, ⟨_, o⟩, _, u⟩ => ⟨κ, W, cp, t, o, fun φ N G G' γ a m ψ _ _ _ w b => ((u _ φ N G G' γ κ.hasFrobenius a).2.2 m ψ _ _ _ w b).1⟩
namespace LiftTransfer
variable (J : LiftTransfer e)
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
end LiftTransfer

set_option maxHeartbeats 1000000 in
theorem split_height_of_pair_axioms (J : consistentBlockSum LiftTransfer) (two : ProductCompatibility4) : stepDependsOnlyOnData := (J.conj2 (polyEvalAt two)).mono fun {_ _ p _} e ⟨J, _, two⟩ r ok N => by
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
    (congrArg (powerSeriesTransportCongruence a a' r N _ ((horizontalPoints 1).comp f) ((horizontalPoints 1).comp f')) (g _ _ _ (hx 1).1)).mpr hPullback9⟩

end PureShimura2.LatticeModel.TriBits
