/- Reading edition
Shows certain points lie in an open chart of a proper integral model, constructs smooth
curves realizing hyperelliptic function fields with given reduction behaviour, and records
the existence of spread gain examples.
-/

import P.SurfaceInequalities.S.SpreadGainModelsAndFiniteness
import P.SurfaceInequalities.A.AffineOpenMembershipByValuations
import P.SurfaceInequalities.A.ActiveKeysMainAssembly

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.BoundedTensorSublattice

open CategoryTheory SmoothCurveData AlgebraicGeometry Polynomial IntermediateField EquivariantFiltrationPair IsLocalRing KaehlerDifferential
open ActiveKeysBounded (HasHyperellipticDerivationDepth exists_mul_mem_span_derivation_range)

variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}

theorem mem_open_range_of_sq_mem_local_ring (hK : Scheme.SchemeInputs) {𝒳 : Scheme.{0}} [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) [IsProper t] {x : K}
    (j : Spec (.of (integralClosureAdjoin O x)) ⟶ 𝒳) [IsOpenImmersion j] {ι : integralClosureAdjoin O x →+* 𝒳.functionField}
    (g : genericPoint 𝒳 ∈ j.opensRange) (h : spec ι ≫ j = 𝒳.fromSpecStalk (genericPoint 𝒳)) {z : 𝒳} {m}
    (h1 : ι ⟨x, m⟩ ^ 2 ∈ localRing2 z) (h2 : ∀ a, ι (algebraMap O _ a) ∈ localRing2 z) : z ∈ j.opensRange := by
  refine mem_affine_open_of_valuations hK t (isAffineOpen_opensRange j) g fun W hW => ?_
  have int : ∀ f, _root_.IsIntegral W f → f ∈ W := fun f hf => by
    obtain ⟨w, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hf
    exact w.2
  have h3 := int _ (IsIntegral.of_pow two_pos (isIntegral_algebraMap (x := (⟨_, hW _ h1⟩ : W))))
  let χ : integralClosure (Algebra.adjoin O {x}) K →+* 𝒳.functionField := ι
  let χ' := χ.comp (algebraMap (Algebra.adjoin O {x}) _)
  let φ : Algebra.adjoin O {x} →+* W := χ'.codRestrict W
    fun ⟨a, ha⟩ => by
      induction ha using Algebra.adjoin_induction with
      | mem y hy => obtain rfl : y = x := hy; exact h3
      | algebraMap a => exact hW _ (h2 a)
      | add y w h h' hy hw => exact (congrArg (· ∈ W) (map_add χ' ⟨y, h⟩ ⟨w, h'⟩)).mpr (add_mem hy hw)
      | mul y w h h' hy hw => exact (congrArg (· ∈ W) (map_mul χ' ⟨y, h⟩ ⟨w, h'⟩)).mpr (mul_mem hy hw)
  rintro _ ⟨g, a, rfl⟩
  have le : ⊤ ≤ j ⁻¹ᵁ j.opensRange := fun q _ => ⟨q, rfl⟩
  have e : j.appLE _ _ le ≫ (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom ι = 𝒳.presheaf.germ _ _ g := by
    have e1 : ∀ f : Spec _ ⟶ 𝒳, f = 𝒳.fromSpecStalk (genericPoint 𝒳) → ∀ h', f.appLE j.opensRange ⊤ h' ≫
        (Scheme.ΓSpecIso _).hom = 𝒳.presheaf.germ _ _ g := by
      rintro _ rfl h'
      rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app g, Category.assoc, Category.assoc, Category.assoc,
        ← Functor.map_comp_assoc, Subsingleton.elim (_ ≫ _ : _ ⟶ Opposite.op ⊤) (𝟙 _)]
      simp
    rw [← e1 _ h fun q _ => ⟨_, rfl⟩, ← Scheme.ΓSpecIso_naturality, ← Category.assoc, Scheme.Hom.appTop,
      Scheme.Hom.app_eq_appLE]
    exact congrArg (· ≫ _) (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _)
  rw [← e]
  exact int _ ((integralClosure.isIntegral _).map_of_comp_eq φ χ rfl)

theorem exists_curve_of_nodal_closure_charts (hk : Scheme.SchemeInputs) (hB : CurveArithmeticPrerequisites) (hS : DualisingSmoothnessCriterion) (hC : WeightedCopyFamily.BoundedLinearSystemSolution) [PerfectField F] {x y : K}
    {a a' : O[X]} {n : ℕ}
    (hK : IsFunctionField2 F K) (hx : Transcendental F x) (hy : 2 * y ≠ 0) (h1 : NodalClosureChart O x a)
    (h2 : NodalClosureChart O x⁻¹ a') (hc : IsCoprime a' a'.derivative) (h3 : HasHyperellipticDerivationDepth O x y n)
    (h4 : HasHyperellipticDerivationDepth O x⁻¹ (y / x ^ 4) 0) (a0 : a.coeff 0 ∈ maximalIdeal O) (a1 : a.coeff 1 = 0)
    (H : ∀ (k : Type) [Field k] [Algebra O k], {c : k | aeval c a = 0 ∧ aeval c a.derivative = 0}.encard ≤ 1) :
    ∃ C : SmoothCurveData F, Nonempty (C.field ≃ₐ[F] K) ∧ HasSpreadGainModel C O n ∧ HasAmpleSingularMass C O n := by
  classical
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx isAlgebraic_zero
  obtain ⟨G⟩ := hB.hGlobalMatrixApproximationBound O K x hx0
  obtain ⟨G', i, hi⟩ := hB.hLocalBound19 F K O x G hx0
  obtain ⟨C, e, he, ⟨eK⟩, -⟩ := hB.hGroupInput F K x G' hK hx
  have hI := reciprocal_chart_model_reduction2.curve_coordinates_integral_over_x O K x G
  have hProper : IsProper G.t := (hB.hGlobalInput4 O K x G hx0).1 (by
    rintro ψ (rfl | rfl)
    exacts [h1.fin, h2.fin])
  have hGeomReduced : GeometricallyReduced G.t := reciprocal_chart_model_reduction2.geometricallyReduced_of_charts O K x G (by
    rintro ψ (rfl | rfl) k _ _
    exacts [h1.red k, h2.red k])
  have hpb : IsPullback (e.hom ≫ i) C.hom G.t (Spec.map (CommRingCat.ofHom O.subtype)) := by
    have h0 : IsPullback e.hom C.hom G'.t (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp [he]⟩
    simpa using h0.paste_horiz hi
  have hM : IsBoundedNodalModel C O 1 G.t (e.hom ≫ i) := by
    refine ⟨hProper, hGeomReduced, hpb, reciprocal_chart_model_reduction2.toImportedCharts F K O x a a' (sector_piece_of_cramer_bound hC) h1 h2 G, fun k _ s => ?_⟩
    obtain ⟨φ, rfl⟩ := Spec.map_surjective s
    let := φ.hom.toAlgebra
    exact (reciprocal_chart_model_reduction2.encard_nonsmooth_points_eq_multiple_roots F K O x a a' hS h1 h2 hc G k).trans_le (H k)
  have := G.openImmersionLeft
  have := G.openImmersionRight
  obtain ⟨δ, m, d, hD, hN, h3⟩ := h3
  obtain ⟨δ', m', d', hD', hN', -⟩ := h4
  have d0 : δ ⟨x, m⟩ ≠ 0 := fun h => hy (neg_eq_zero.1 (d.symm.trans (congrArg Subtype.val h)))
  have hDeltaRel : (δ' ⟨x⁻¹, m'⟩ : K) * x ^ 4 = δ ⟨x, m⟩ := by rw [d, d']; field_simp
  have h0 : δ ≠ 0 := fun h => d0 (by simp [h])
  obtain ⟨θ, ι, c1, c2, hFinBranch, slotLabels, hGradedAux⟩ := exists_mul_mem_span_derivation_range hC G.t G.a δ G.leftComp h0 hD hN
  obtain ⟨θ', ι', hThetaPrime, -, hPowerMap, hPowerAux, -⟩ := exists_mul_mem_span_derivation_range hC G.t G.b δ' G.rightComp
    (fun h => d0 (Subtype.ext (by simp [← hDeltaRel, h]))) hD' hN'
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (G.meet.lift _ _ (hFinBranch.trans hPowerMap.symm))
  have hLiftFst := G.meet.lift_fst _ _ (hFinBranch.trans hPowerMap.symm)
  have hLiftSnd := G.meet.lift_snd _ _ (hFinBranch.trans hPowerMap.symm)
  rw [← hψ, ← Spec.map_comp, Spec.map_inj] at hLiftFst hLiftSnd
  replace hLiftFst : ∀ b, ι b = ψ.hom (Subalgebra.inclusion le_sup_left b) := fun b => (congrArg (·.hom b) hLiftFst).symm
  replace hLiftSnd : ∀ b, ι' b = ψ.hom (Subalgebra.inclusion le_sup_right b) := fun b => (congrArg (·.hom b) hLiftSnd).symm
  have e1 : ι' ⟨x⁻¹, m'⟩ * ι ⟨x, m⟩ = 1 := by
    rw [hLiftFst, hLiftSnd, ← map_mul, ← map_one ψ.hom]
    exact congrArg _ (Subtype.ext (inv_mul_cancel₀ hx0))
  have e2 : ι' (δ' ⟨x⁻¹, m'⟩) * ι ⟨x, m⟩ ^ 4 = ι (δ ⟨x, m⟩) := by
    rw [hLiftFst, hLiftFst, hLiftSnd, ← map_pow, ← map_mul]
    exact congrArg _ (Subtype.ext hDeltaRel)
  have hThetaRel : θ' = -ι ⟨x, m⟩ ^ 2 • θ := by
    have h := congrArg (D (Base G.t) _) e1
    rw [Derivation.leibniz, (slotLabels _).2, (hPowerAux _).2, Derivation.map_one_eq_zero, smul_smul, smul_smul,
      add_eq_zero_iff_neg_eq] at h
    refine smul_right_injective _ ((map_ne_zero_iff ι c2).2 d0) ?_
    calc ι (δ ⟨x, m⟩) • θ' = ι ⟨x, m⟩ ^ 3 • (ι ⟨x, m⟩ * ι' (δ' ⟨x⁻¹, m'⟩)) • θ' := by
          rw [smul_smul, ← e2]; congr 1; ring
      _ = ι (δ ⟨x, m⟩) • -ι ⟨x, m⟩ ^ 2 • θ := by
          rw [← h, ← neg_smul, smul_smul, smul_smul]
          congr 1
          linear_combination -(ι ⟨x, m⟩ ^ 2 * ι (δ ⟨x, m⟩)) * e1
  obtain ⟨δ₀, hDelta0Pos, hDelta0Bound, -, hDelta0Spec⟩ := h1.exists_dualising_nodal_derivation2
  obtain ⟨E⟩ := hDelta0Spec (ResidueField O)
  obtain ⟨φ, hφ⟩ := E.symm ⟨0, by rw [← coeff_zero_eq_aeval_zero']; exact (residue_eq_zero_iff _).2 a0, by
    rw [← coeff_zero_eq_aeval_zero', coeff_derivative, zero_add, a1, zero_mul, map_zero]⟩
  obtain ⟨q, hq⟩ : ∃ q : PrimeSpectrum (integralClosureAdjoin O x), q = .comap φ.toRingHom (closedPoint _) := ⟨_, rfl⟩
  have hClosedPointEq : (spec φ.toRingHom ≫ G.a) (closedPoint _) = G.a q := by rw [hq]; rfl
  have hNotSmooth : ¬(G.t.stalkMap (G.a q)).hom.FormallySmooth := by
    rw [reciprocal_chart_model_reduction2.stalkMap_formallySmooth_iff G.t G.a G.leftComp q, hS _ _ δ₀ hDelta0Bound hDelta0Pos q.asIdeal]
    rintro ⟨b, hb⟩
    refine hb ?_
    rw [hq]
    exact Ideal.mem_comap.2 ((hφ b).symm ▸ zero_mem _ : φ (δ₀ b) ∈ _)
  have ga := Scheme.height_to_pair_bound_step4.generic_point_mem_of_is_nodal_chart c1
  have gb := Scheme.height_to_pair_bound_step4.generic_point_mem_of_is_nodal_chart hThetaPrime
  have la : ∀ z ∈ G.a.opensRange, ∀ b, ι b ∈ localRing2 z := fun z hz b =>
    ((hk.sections O _ G.t _ ga).2.1 _).1 (slotLabels b).1 z hz
  have lb : ∀ z ∈ G.b.opensRange, ∀ b, ι' b ∈ localRing2 z := fun z hz b =>
    ((hk.sections O _ G.t _ gb).2.1 _).1 (hPowerAux b).1 z hz
  have hMemBOfNotA : ∀ z ∉ G.a.opensRange, z ∈ G.b.opensRange := fun z => (G.cover.ge (Set.mem_univ z)).resolve_left
  have cc : ∀ a, ι' (algebraMap O _ a) = ι (algebraMap O _ a) := fun a => by
    rw [hLiftFst, hLiftSnd, AlgHom.commutes, AlgHom.commutes]
  obtain ⟨u, hu⟩ : ∃ u, u = -ι ⟨x, m⟩ ^ 2 := ⟨_, rfl⟩
  have u0 : u ≠ 0 := hu ▸ neg_ne_zero.2 (pow_ne_zero 2 (right_ne_zero_of_mul_eq_one e1))
  have u1 : u⁻¹ = -ι' ⟨x⁻¹, m'⟩ ^ 2 := by rw [hu, eq_inv_of_mul_eq_one_left e1, inv_neg, inv_pow]
  have hMemAIff : ∀ z, z ∈ G.a.opensRange ↔ u ∈ localRing2 z := fun z => ⟨fun h => hu ▸ neg_mem (pow_mem (la z h _) 2),
    fun h => by_contra fun hz => hz (mem_open_range_of_sq_mem_local_ring hk G.t G.a ga hFinBranch (neg_mem_iff.1 (hu ▸ h)) fun a =>
      cc a ▸ lb z (hMemBOfNotA z hz) _)⟩
  have ub : ∀ z, z ∈ G.b.opensRange ↔ u⁻¹ ∈ localRing2 z := fun z => ⟨fun h => u1 ▸ neg_mem (pow_mem (lb z h _) 2),
    fun h => by_contra fun hz => hz (mem_open_range_of_sq_mem_local_ring hk G.t G.b gb hPowerMap (neg_mem_iff.1 (u1 ▸ h)) fun a =>
      cc a ▸ la z (by_contra fun h' => hz (hMemBOfNotA z h')) _)⟩
  have one : ∀ z : G.X, IsUnitAt2 z 1 := fun z => ⟨one_ne_zero, one_mem _, by simp⟩
  rw [← hu] at hThetaRel
  obtain ⟨c, hcOnA, hcOffA⟩ : ∃ c : G.X → G.X.functionField, (∀ z ∈ G.a.opensRange, c z = 1) ∧ ∀ z ∉ G.a.opensRange, c z = u :=
    ⟨fun z => if z ∈ G.a.opensRange then 1 else u, fun z h => if_pos h, fun z h => if_neg h⟩
  have hcProp : LocallyPrincipalDivisor c := fun y => by
    by_cases hy : y ∈ G.a.opensRange
    · refine ⟨1, one_pos, 1, _, hy, isAffineOpen_opensRange _, fun z => ?_⟩
      by_cases hz : z ∈ G.a.opensRange
      · rw [hcOnA z hz, one_pow, div_one]
        exact ⟨one_mem _, iff_of_true hz (one z)⟩
      · rw [hcOffA z hz, pow_one, one_div]
        exact ⟨(ub z).1 (hMemBOfNotA z hz), iff_of_false hz fun h => hz ((hMemAIff z).2 (inv_inv u ▸ h.2.2))⟩
    · refine ⟨1, one_pos, u, _, hMemBOfNotA y hy, isAffineOpen_opensRange _, fun z => ?_⟩
      by_cases hz : z ∈ G.a.opensRange
      · rw [hcOnA z hz, one_pow, div_one, ub]
        exact ⟨(hMemAIff z).1 hz, fun h => ⟨u0, (hMemAIff z).1 hz, h⟩, fun h => h.2.2⟩
      · rw [hcOffA z hz, pow_one, div_self u0]
        exact ⟨one_mem _, iff_of_true (hMemBOfNotA z hz) (one z)⟩
  obtain ⟨U, hU⟩ : ∃ U : G.X → G.X.Opens, ∀ y, y ∈ U y ∧ IsNodalChart2 G.t (U y) (c y • θ) ∧ ∀ z ∈ U y,
      IsUnitAt2 z (c y / c z) ∧ (¬(G.t.stalkMap z).hom.FormallySmooth → DifferentialDivisibilityBound G.t (U y) (c y • θ) z n) := by
    refine ⟨fun z => if z ∈ G.a.opensRange then G.a.opensRange else G.b.opensRange, fun y => ?_⟩
    dsimp only
    split_ifs with hy
    · rw [hcOnA y hy, one_smul]
      refine ⟨hy, c1, fun z hz => ⟨by rw [hcOnA z hz, div_one]; exact one z, fun h => .inr fun b hb => ?_⟩⟩
      obtain ⟨r : PrimeSpectrum (integralClosureAdjoin O x), rfl⟩ := hz
      rw [reciprocal_chart_model_reduction2.stalkMap_formallySmooth_iff G.t G.a G.leftComp r, hS _ _ δ hD h0 r.asIdeal] at h
      obtain ⟨s, hs, h5⟩ := hGradedAux r b hb
      exact h3 r (by simpa using h) s hs b h5
    · rw [hcOffA y hy, ← hThetaRel]
      refine ⟨hMemBOfNotA y hy, hThetaPrime, fun z hz => ⟨?_, fun h => ?_⟩⟩
      · by_cases h : z ∈ G.a.opensRange
        · rw [hcOnA z h, div_one]
          exact ⟨u0, (hMemAIff z).1 h, (ub z).1 hz⟩
        · rw [hcOffA z h, div_self u0]
          exact one z
      · obtain ⟨r : PrimeSpectrum (integralClosureAdjoin O x⁻¹), rfl⟩ := hz
        obtain ⟨δ₁, hDeltaSpec, hDeltaAux, -, hDeltaShift⟩ := h2.exists_dualising_nodal_derivation2
        rw [reciprocal_chart_model_reduction2.stalkMap_formallySmooth_iff G.t G.b G.rightComp r, hS _ _ δ₁ hDeltaAux hDeltaSpec r.asIdeal] at h
        obtain ⟨E'⟩ := hDeltaShift r.asIdeal.ResidueField
        obtain ⟨w, hwAlg, hwEval⟩ := E' ⟨IsScalarTower.toAlgHom O _ _, fun b =>
          Ideal.algebraMap_residueField_eq_zero.mpr (by_contra fun hb => h ⟨b, hb⟩)⟩
        obtain ⟨v, v', hvEq⟩ := hc
        simpa [hwAlg, hwEval] using congrArg (aeval w) hvEq
  refine ⟨C, ⟨eK⟩, ⟨1, G.X, hI, G.t, _, U, θ, c, hM, hcProp, hU⟩, 1, G.X, hI, G.t, _,
    fun z => if (G.t.stalkMap z).hom.FormallySmooth then 1 else n, U, θ, c, hM, fun y => ⟨(hU y).1, (hU y).2.1, ?_,
      fun z hz => ((hU y).2.2 z hz).1⟩, hcProp, ResidueField O, _, spec (algebraMap O _), {spec φ.toRingHom ≫ G.a},
    fun p hp => Finset.mem_singleton.1 hp ▸ ⟨?_, hClosedPointEq ▸ hNotSmooth⟩, ?_⟩
  · dsimp only
    split_ifs with h
    exacts [.inl rfl, ((hU y).2.2 y (hU y).1).2 h]
  · rw [Category.assoc, G.leftComp, ← Spec.map_comp]
    exact congrArg spec φ.comp_algebraMap
  · rw [Finset.sum_singleton, hClosedPointEq]
    exact (if_neg hNotSmooth).ge

open NumberField Coordinates4 ActiveKeysBounded.OcticCurve in
open EquivariantFiltrationPair.octic_polynomial_input_holds (localizationAtFive is_unit_two isUnit_of_not_dvd_five five_not_isUnit squarefree_of_map_squarefree) in
theorem curve_existence_of_inputs (g : HodgeIndexProperty.ArithmeticPrerequisites) (nodalReduction : ValuedFunctionFields.GluingAndGenusBound.FrameDifferentOrder) (hb : CurveArithmeticPrerequisites) (hj : WeightedCopyFamily.JacobianDerivationExists)
    (hr : WeightedCopyFamily.IndependentDerivationsAtDualisingZero) (hc : WeightedCopyFamily.BoundedLinearSystemSolution) (hs : WeightedCopyFamily.SmoothLocusOfJacobianDerivation) : SpreadGainExamplesExist := by
  intro m m0
  obtain ⟨c, hm⟩ : ∃ c : ℕ, c = 5 ^ m := ⟨_, rfl⟩
  have c0 : c ≠ 0 := hm ▸ pow_ne_zero m (by norm_num)
  obtain ⟨hOcticProp, hOcticCond, hCoeffEightEqOne, hOcticSpec⟩ := octic_coeff_facts (c : localizationAtFive)
  have a1 : (c : localizationAtFive) ∈ maximalIdeal localizationAtFive ^ m := by
    rw [hm, Nat.cast_pow, Nat.cast_ofNat]
    exact Ideal.pow_mem_pow five_not_isUnit m
  have a2 := Ideal.pow_le_self m0.ne' a1
  have u : IsUnit (6 * (1 - (c : localizationAtFive) ^ 3) ^ 2) := .mul (by simpa using isUnit_of_not_dvd_five 6 (by norm_num))
    ((isUnit_one_sub_self_of_mem_nonunits _ (Ideal.pow_mem_of_mem _ a2 3 three_pos)).pow 2)
  have q0 : localizationAtFive.subtype c ≠ 0 := by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr c0
  have sep : Squarefree ((A (c : localizationAtFive)).map localizationAtFive.subtype) := by
    rw [octic_map_subtype]
    exact (octic_separable (by simpa only [map_mul, map_pow, map_sub, map_one, map_ofNat] using u.map localizationAtFive.subtype)
      q0.isUnit).squarefree
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ := octic_hyperelliptic_model_exists hb _ sep (by rw [octic_map_subtype, octic_natDegree])
  have : CharZero K := algebraRat.charZero K
  have hyNeZero : y ≠ 0 := fun h => hd.2.2.2 (h ▸ zero_mem _)
  have huSpec := reversed_isCoprime_derivative u
  have hIsUnitCoeffEight : IsUnit ((A (c : localizationAtFive)).coeff 8) := hCoeffEightEqOne ▸ isUnit_one
  have sq := squarefree_of_map_squarefree _ 8 hIsUnitCoeffEight sep
  rw [reverse_map (f := localizationAtFive.subtype) Subtype.val_injective, octic_reverse_eq] at hdr
  obtain ⟨C, ⟨e⟩, hT, hD⟩ := exists_curve_of_nodal_closure_charts g.scheme_inputs_hold hb (dualising_smoothness_reduction_holds hr hc hs) hc hK hd.1 (mul_ne_zero two_ne_zero hyNeZero)
    (nodal_chart_reduction_holds hj hyperelliptic_integral_closure ℚ K localizationAtFive x y _ is_unit_two hd sq ⟨8, hIsUnitCoeffEight⟩ (formally_unramified_derivative_quotient u))
    (nodal_chart_reduction_holds hj hyperelliptic_integral_closure ℚ K localizationAtFive x⁻¹ (y / x ^ 4) _ is_unit_two hdr (Separable.squarefree huSpec)
      ⟨0, hOcticSpec ▸ isUnit_one⟩ (formallyUnramified_quotient_deriv _ huSpec)) huSpec
    (ActiveKeysBounded.nodal_depth_of_hyperelliptic (n := m) hj hyperelliptic_integral_closure is_unit_two hd sq (formally_unramified_derivative_quotient u)
      (.inr ⟨X_mem_span_polynomial_derivative u, fun h => q0 (by rw [← hOcticProp, h, map_zero]), by rwa [hOcticProp], hOcticCond⟩))
    (ActiveKeysBounded.nodal_depth_of_hyperelliptic hj hyperelliptic_integral_closure is_unit_two hdr (Separable.squarefree huSpec) (formallyUnramified_quotient_deriv _ huSpec) (.inl rfl))
    (by rwa [hOcticProp]) hOcticCond fun k _ _ => Set.encard_le_one_iff.mpr fun a d h h' =>
      (eq_zero_of_aeval_and_derivative_eq_zero u k a h.1 h.2).trans (eq_zero_of_aeval_and_derivative_eq_zero u k d h'.1 h'.2).symm
  obtain ⟨l, hlProp, hl⟩ := errorSubspace.exists_place_five g.place
  have h3 := three_le_genus_of_forms hb C K e hK _ hli hreg
  have h0 : ¬HasBoundedNodalModel C (l.maximalIdeal.valuation ℚ).valuationSubring 0 := fun h => by
    obtain ⟨n, z, G, hG⟩ := HodgeIndexProperty.plane_presentation_step_holds g.scheme_inputs_hold ℚ C
    obtain ⟨K', _, _, _, _, j, P, hPSpec, gen, -, -, rat⟩ :=
      HodgeIndexProperty.base_estimates_of_scheme_inputs g.scheme_inputs_hold g.schemeData2 g.isGalois2 g.varietyBounds g.towerInput3 g.expTower ℚ C n z G hG
    let ι : K →+* K' := j.comp e.symm.toRingEquiv.toRingHom
    have e2 : ι y ^ 2 = ι x ^ 8 - c * ι x ^ 6 - ι x ^ 2 + c := by
      rw [← map_pow, hd.2.2.1, octic_map_subtype, map_natCast]
      simp [A]
    have top : adjoin Qbar {ι x, ι y} = ⊤ := by
      refine top_le_iff.mp (hPSpec.2.ge.trans (adjoin_le_iff.mpr ?_))
      rintro _ ⟨a, rfl⟩
      have h1 : Subfield.closure (Set.range (algebraMap ℚ K) ∪ {x, y}) ≤
          (adjoin Qbar {ι x, ι y}).toSubfield.comap ι := Subfield.closure_le.mpr (by
        rintro _ (⟨q, rfl⟩ | rfl | rfl)
        · simp
        · exact subset_adjoin Qbar {ι _, ι y} (by simp)
        · exact subset_adjoin Qbar {ι x, ι _} (by simp))
      rw [show j a = ι (e a) by simp [ι]]
      exact h1 (hd.2.1.ge (IntermediateField.mem_top (x := e a)))
    obtain ⟨D, hD⟩ := g.saturated_of_lift_base.valMul2 Qbar K' (ι x) fun b hc => by
      obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 8 - c * b ^ 6 - b ^ 2 + c) two_pos
      have h1 : ι y ^ 2 = algebraMap Qbar K' c' ^ 2 := by
        rw [e2, ← map_pow _ c', hc', hc]
        simp
      obtain ⟨w, hw, -⟩ := ValuedFunctionFields.IsCurveFunctionField.exists_transcendental5 (k := Qbar) (F := K')
      have h2 : adjoin Qbar {ι x, ι y} ≤ ⊥ := adjoin_le_iff.mpr (by
        rintro _ (rfl | rfl)
        · exact hc ▸ IntermediateField.algebraMap_mem _ b
        · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h <;> rw [h]
          exacts [IntermediateField.algebraMap_mem _ c', neg_mem (IntermediateField.algebraMap_mem ⊥ c')])
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp (h2 (top.ge (IntermediateField.mem_top (x := w))))
      exact hw (isAlgebraic_algebraMap a)
    have hPRatX : P.IsDefinedOver ℚ (ι x) := (rat _).mpr ⟨_, rfl⟩
    exact not_good_split_of_octic_curve g.saturated_of_lift_base nodalReduction g.val g.place P ⟨ι x, D, hD⟩ l top
      ((map_ne_zero ι).mpr hyNeZero) c0 (hm ▸ dvd_pow_self 5 m0.ne') e2 hPRatX hlProp
      (HodgeIndexProperty.good_split_step_holds g.saturated_of_lift_base g.scheme_inputs_hold g.schemeData2 g.toImportedCharts g.chartData6 ℚ K' C j hPSpec n P _ l 0 (by omega) rat hPRatX h)
  refine ⟨C, l.maximalIdeal, h3, Order.one_le_iff_ne_zero.mp (le_iInf₂ fun ν hν => ?_), hl ▸ hT, hl ▸ hD⟩
  exact Nat.one_le_cast.mpr (Nat.pos_of_ne_zero fun h => h0 (h ▸ hν))

theorem final_consequence (h : SpreadGainExamplesExist) : ExistsGenusThreeAmpleMassTwo :=
  have ⟨C, l, h1, _, _, h2⟩ := h 2 two_pos
  ⟨C, l, h1, h2⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.BoundedTensorSublattice
