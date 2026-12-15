/- Reading edition
Refines the nodal derivation depth condition by fixing the derivation on x to −2y, proves
it for hyperelliptic presentations, and assembles models with independent singular mass n.
-/

import P.SurfaceInequalities.S.SzpiroTypeSingularMassStatements
import P.SurfaceInequalities.D.DerivationToFunctionFieldForms
import P.SurfaceInequalities.H.HyperellipticReductionAssembly

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded

open CategoryTheory SmoothCurveData AlgebraicGeometry Polynomial IntermediateField EquivariantFiltrationPair IsLocalRing KaehlerDifferential

variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}

def HasHyperellipticDerivationDepth (O : ValuationSubring F) (x y : K) (n : ℕ) : Prop := ∃ (δ : Derivation O (integralClosureAdjoin O x) (integralClosureAdjoin O x))
  (h : x ∈ integralClosureAdjoin O x), (δ ⟨x, h⟩ : K) = -(2 * y) ∧ IsDualising2 δ ∧ IsNodal2 δ ∧ ∀ q : PrimeSpectrum (integralClosureAdjoin O x),
    (∀ b, δ b ∈ q.asIdeal) → ∀ s ∉ q.asIdeal,
      ∀ c : O, s * algebraMap O _ c ∈ Ideal.span (Set.range δ) → c ∈ maximalIdeal O ^ n

open nodal_chart_reduction_holds in
theorem nodal_depth_of_hyperelliptic (hIndexJ : WeightedCopyFamily.JacobianDerivationExists) (hR : HyperellipticClosureDescription) [IsDiscreteValuationRing O] {x y : K} {a : O[X]}
    {n : ℕ} (h2 : IsUnit (2 : O)) (hd : HyperellipticPresentation x y (a.map O.subtype)) (hsq : Squarefree a)
    (hU : Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {a, a.derivative}))
    (H : n = 0 ∨ .X ∈ Ideal.span {a, a.derivative} ∧ a.coeff 0 ≠ 0 ∧ a.coeff 0 ∈ maximalIdeal O ^ n ∧ a.coeff 1 = 0) :
    HasHyperellipticDerivationDepth O x y n := by
  have hrep := fun z => hR F K O x y a h2 hd hsq z
  obtain ⟨hx, -, hy2, hy⟩ := hd
  obtain ⟨δ, hδ⟩ := hIndexJ O (integralClosureAdjoin O x) 1 (quadraticPresentation hrep hx hy hy2)
  have hs := span_range_deriv_eq (a := a) hrep hδ h2
  have hGenYMem : genY hrep ∈ Ideal.span (Set.range δ) := hs ▸ Ideal.subset_span (by simp)
  have y2 : aeval (coordinate13 hrep) a.derivative ∈ Ideal.span (Set.range δ) := hs ▸ Ideal.subset_span (by simp)
  refine ⟨δ, (coordinate13 hrep).2, congrArg Subtype.val (deriv_eq2 (a := a) hrep hδ), ⟨1, _, hδ⟩, ?_, fun q hq s hsq c hc => ?_⟩
  · unfold IsNodal2
    rw [hs]
    exact formally_unramified_quotient_of_polynomial hrep hx hy hy2 hU
  obtain rfl | ⟨hX, a0, a1, a2⟩ := H
  · simp
  have le : Ideal.span (Set.range δ) ≤ q.asIdeal := Ideal.span_le.mpr (by rintro _ ⟨b, rfl⟩; exact hq b)
  have hAevalMem8 : aeval (coordinate13 hrep) a ∈ q.asIdeal := genY_sq hrep hy2 ▸ Ideal.pow_mem_of_mem _ (le hGenYMem) 2 two_pos
  have hNotSmooth : coordinate13 hrep ∈ q.asIdeal := by
    obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.mp hX
    rw [← aeval_X (R := O) (coordinate13 hrep), ← e, map_add, map_mul, map_mul]
    exact add_mem (Ideal.mul_mem_left _ _ hAevalMem8) (Ideal.mul_mem_left _ _ (le y2))
  have hMemIff32 (p : O[X]) : aeval (coordinate13 hrep) p ∈ q.asIdeal ↔ p.coeff 0 ∈ q.asIdeal.comap (algebraMap O _) := by
    conv_lhs => rw [← p.X_mul_divX_add, map_add, map_mul, aeval_X, aeval_C]
    exact Ideal.add_mem_iff_right _ (Ideal.mul_mem_right _ _ hNotSmooth)
  have hComapMax : q.asIdeal.comap (algebraMap O _) = maximalIdeal O :=
    eq_maximalIdeal (Ideal.IsPrime.isMaximal inferInstance fun h => a0 (h.le ((hMemIff32 a).mp hAevalMem8)))
  have hφ : (MvPolynomial.aeval 0 : MvPolynomial (Fin 2) O →ₐ[O] O ⧸ maximalIdeal O ^ n) (rel a) = 0 := by
    rw [rel, map_sub, map_pow, ← aeval_algHom_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X, Pi.zero_apply,
      Pi.zero_apply, ← coeff_zero_eq_aeval_zero', Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr a1]
    simp
  have hPhiY : liftOfRelation hrep hx hy hy2 _ hφ (genY hrep) = 0 := by rw [genY_eq_aeval hrep, lift_aeval_val, MvPolynomial.aeval_X]; rfl
  have hPhiX : liftOfRelation hrep hx hy hy2 _ hφ (coordinate13 hrep) = 0 := by rw [genX_eq_aeval hrep, lift_aeval_val, MvPolynomial.aeval_X]; rfl
  generalize liftOfRelation hrep hx hy hy2 _ hφ = φ at hPhiY hPhiX
  have hPhiAeval (p : O[X]) : φ (aeval (coordinate13 hrep) p) = algebraMap O _ (p.coeff 0) := by
    rw [← aeval_algHom_apply, hPhiX, coeff_zero_eq_aeval_zero']
  obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.mp (hs ▸ hc)
  obtain ⟨p, p', rfl⟩ := rep hrep s
  have p0 : IsUnit (p.coeff 0) := by
    by_contra h
    exact hsq (add_mem ((hMemIff32 p).mpr (hComapMax.ge h)) (Ideal.mul_mem_left _ _ (le hGenYMem)))
  have := congrArg φ e
  simp only [map_add, map_mul, hPhiY, hPhiAeval, coeff_derivative, zero_add, a2, map_zero, mul_zero, zero_mul, add_zero,
    AlgHom.commutes] at this
  rw [← map_mul, eq_comm, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] at this
  exact (Ideal.unit_mul_mem_iff_mem _ p0).mp this

theorem exists_curve_of_nodal_closure_charts (hB : CurveArithmeticPrerequisites) (hS : DualisingSmoothnessCriterion) (hC : WeightedCopyFamily.BoundedLinearSystemSolution) [PerfectField F] {x y : K} {a a' : O[X]} {n : ℕ}
    (hK : IsFunctionField2 F K) (hx : Transcendental F x) (hy : 2 * y ≠ 0) (h1 : NodalClosureChart O x a)
    (h2 : NodalClosureChart O x⁻¹ a') (hc : IsCoprime a' a'.derivative) (h3 : HasHyperellipticDerivationDepth O x y n)
    (h4 : HasHyperellipticDerivationDepth O x⁻¹ (y / x ^ 4) 0) (a0 : a.coeff 0 ∈ maximalIdeal O) (a1 : a.coeff 1 = 0)
    (H : ∀ (k : Type) [Field k] [Algebra O k], {c : k | aeval c a = 0 ∧ aeval c a.derivative = 0}.encard ≤ 1) :
    ∃ C : SmoothCurveData F, Nonempty (C.field ≃ₐ[F] K) ∧ (0 < n → HasModelWithSingularMass C O (1 / n)) ∧ HasIndependentSingularMass C O n := by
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
  have hT (hn : 0 < n) : HasModelWithSingularMass C O (1 / n) := by
    refine ⟨1, G.X, hI, G.t, _, fun z => if (G.t.stalkMap z).hom.FormallySmooth then 1 else n, hM,
      fun z => by dsimp only; split_ifs <;> omega, fun y => ?_, fun k _ o T hT => ?_⟩
    · rcases G.cover.ge (Set.mem_univ y) with hy | hy
      · obtain ⟨θ, hθ⟩ := CurveData2.exists_chart_with_depth_weights hS hC ⟨δ, h0, hD, hN, h3⟩ G.t G.a G.leftComp
        exact ⟨_, θ, hy, hθ⟩
      · obtain ⟨θ, hθ⟩ := CurveData2.exists_chart_with_depth_weights hS hC (CurveData2.nodal_depth_of_coprime_derivative h2 hc n) G.t G.b G.rightComp
        exact ⟨_, θ, hy, hθ⟩
    · have h4 : (T.card : ℝ) ≤ 1 := by
        have : (T : Set (Spec (.of k) ⟶ G.X)).encard ≤ (1 : ℕ) :=
          le_trans (Set.encard_le_encard fun p hp => hT p hp) (hM.2.2.2.2 k o)
        rw [Set.encard_coe_eq_coe_finsetCard] at this
        exact_mod_cast this
      dsimp only
      rw [Finset.sum_congr rfl fun p hp => by rw [if_neg (hT p hp).2], Finset.sum_const, nsmul_eq_mul]
      exact mul_le_of_le_one_left (by positivity) h4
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
  have hAevalMem8 : (spec φ.toRingHom ≫ G.a) (closedPoint _) = G.a q := by rw [hq]; rfl
  have hNotSmooth : ¬(G.t.stalkMap (G.a q)).hom.FormallySmooth := by
    rw [reciprocal_chart_model_reduction2.stalkMap_formallySmooth_iff G.t G.a G.leftComp q, hS _ _ δ₀ hDelta0Bound hDelta0Pos q.asIdeal]
    rintro ⟨b, hb⟩
    refine hb ?_
    rw [hq]
    exact Ideal.mem_comap.2 ((hφ b).symm ▸ zero_mem _ : φ (δ₀ b) ∈ _)
  have hMemIff32 : G.a q ∈ G.a.opensRange := ⟨q, rfl⟩
  refine ⟨C, ⟨eK⟩, hT, 1, G.X, hI, G.t, _, fun z => if z = G.a q then n else 1,
    fun z => if z ∈ G.a.opensRange then G.a.opensRange else G.b.opensRange, θ,
    fun z => if z ∈ G.a.opensRange then 1 else -ι ⟨x, m⟩ ^ 2, hM, fun z => ?_, ResidueField O, _,
    spec (algebraMap O _), 1, 1, fun _ => spec φ.toRingHom ≫ G.a, fun _ => 1, fun _ _ => 1,
    fun _ => ⟨?_, hAevalMem8 ▸ hNotSmooth⟩, fun _ z => ?_, fun _ _ => ?_, linearIndependent_unique_iff.2 one_ne_zero, ?_⟩
  · dsimp only
    by_cases hz : z ∈ G.a.opensRange
    · rw [if_pos hz, if_pos hz, one_smul]
      refine ⟨hz, c1, ?_⟩
      split_ifs with h
      · rw [reciprocal_chart_model_reduction2.stalkMap_formallySmooth_iff G.t G.a G.leftComp q, hS _ _ δ hD h0 q.asIdeal] at hNotSmooth
        refine .inr fun c hc => ?_
        obtain ⟨s, hs, h5⟩ := hGradedAux q c (h ▸ hc)
        exact h3 q (by simpa using hNotSmooth) s hs c h5
      · exact .inl rfl
    · rw [if_neg hz, if_neg hz, if_neg fun h : z = G.a q => hz (h ▸ hMemIff32), ← hThetaRel]
      exact ⟨(G.cover.ge (Set.mem_univ z)).resolve_left hz, hThetaPrime, .inl rfl⟩
  · rw [Category.assoc, G.leftComp, ← Spec.map_comp]
    exact congrArg spec φ.comp_algebraMap
  · dsimp only
    split_ifs
    · simpa using (slotLabels 1).1
    · convert (hPowerAux (⟨x⁻¹, m'⟩ ^ 4)).1 using 1
      rw [map_pow, eq_inv_of_mul_eq_one_left e1]
      ring
  · dsimp only
    rw [hAevalMem8, if_pos hMemIff32, one_pow, div_one]
    exact ⟨1, map_one _, map_one _⟩
  · simp only [hAevalMem8, if_true, Finset.univ_unique, Finset.sum_singleton, le_refl]

open EquivariantFiltrationPair.octic_polynomial_input_holds (localizationAtFive is_unit_two five_not_isUnit squarefree_of_map_squarefree) in
theorem exists_rational_curve_local_two (pl : TangentFrame.PlaceProperties) (hb : CurveArithmeticPrerequisites) (hj : WeightedCopyFamily.JacobianDerivationExists) (hr : WeightedCopyFamily.IndependentDerivationsAtDualisingZero)
    (hc : WeightedCopyFamily.BoundedLinearSystemSolution) (hs : WeightedCopyFamily.SmoothLocusOfJacobianDerivation) : ExistsGenusThreeMassTwo := by
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ := octic_hyperelliptic_model_exists hb (CurveData2.A.map localizationAtFive.subtype)
    CurveData2.octic_map_separable.squarefree (by rw [CurveData2.octic_monic.natDegree_map, CurveData2.octic_natDegree])
  have : CharZero K := algebraRat.charZero K
  have hCoprime : IsCoprime CurveData2.A.reverse CurveData2.A.reverse.derivative := CurveData2.octic_reverse_eq ▸ CurveData2.reversed_isCoprime_derivative
  have hLeadUnit : IsUnit (CurveData2.A.coeff 8) := CurveData2.octic_coeff_eight ▸ isUnit_one
  have sq := squarefree_of_map_squarefree _ 8 hLeadUnit CurveData2.octic_map_separable.squarefree
  have a1 : CurveData2.A.coeff 0 ∈ maximalIdeal localizationAtFive ^ 2 := by
    rw [CurveData2.octic_coeff_zero, show (25 : localizationAtFive) = 5 ^ 2 by norm_num]
    exact Ideal.pow_mem_pow five_not_isUnit 2
  have a0 : CurveData2.A.coeff 0 ≠ 0 := fun h => by
    have := congrArg localizationAtFive.subtype (CurveData2.octic_coeff_zero ▸ h)
    rw [map_ofNat, map_zero] at this
    norm_num at this
  rw [reverse_map (f := localizationAtFive.subtype) Subtype.val_injective CurveData2.A] at hdr
  obtain ⟨C, ⟨e⟩, -, hT⟩ := ActiveKeysBounded.exists_curve_of_nodal_closure_charts hb (dualising_smoothness_reduction_holds hr hc hs) hc hK hd.1
    (mul_ne_zero two_ne_zero fun h : y = 0 => hd.2.2.2 (h ▸ zero_mem _))
    (nodal_chart_reduction_holds hj hyperelliptic_integral_closure ℚ K localizationAtFive x y CurveData2.A is_unit_two hd sq ⟨8, hLeadUnit⟩ CurveData2.formally_unramified_derivative_quotient)
    (nodal_chart_reduction_holds hj hyperelliptic_integral_closure ℚ K localizationAtFive x⁻¹ (y / x ^ 4) CurveData2.A.reverse is_unit_two hdr (Separable.squarefree hCoprime)
      ⟨0, by rw [CurveData2.octic_reverse_eq, CurveData2.reversed_coeff_zero]; exact isUnit_one⟩ (formallyUnramified_quotient_deriv _ hCoprime)) hCoprime
    (ActiveKeysBounded.nodal_depth_of_hyperelliptic hj hyperelliptic_integral_closure is_unit_two hd sq CurveData2.formally_unramified_derivative_quotient (.inr ⟨CurveData2.X_mem_span_polynomial_derivative, a0, a1, CurveData2.octic_coeff_one⟩))
    (ActiveKeysBounded.nodal_depth_of_hyperelliptic hj hyperelliptic_integral_closure is_unit_two hdr (Separable.squarefree hCoprime) (formallyUnramified_quotient_deriv _ hCoprime) (.inl rfl))
    (Ideal.pow_le_self two_ne_zero a1) CurveData2.octic_coeff_one fun k _ _ => Set.encard_le_one_iff.mpr fun c d h h' =>
      (CurveData2.eq_zero_of_aeval_and_derivative_eq_zero k c h.1 h.2).trans (CurveData2.eq_zero_of_aeval_and_derivative_eq_zero k d h'.1 h'.2).symm
  obtain ⟨l, -, hl⟩ := errorSubspace.exists_place_five pl
  exact ⟨C, l.maximalIdeal, three_le_genus_of_forms hb C K e hK _ hli hreg, hl ▸ hT⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded
