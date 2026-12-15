/- Reading edition
Defines a depth condition on canonical derivations of integral closures, proves it for
coprime and hyperelliptic nodal presentations, and assembles models with singular mass at
most 1/n for the curve.
-/

import P.SurfaceInequalities.C.ChartDerivationsAndGerms
import P.SurfaceInequalities.R.ReciprocalChartModelReduction
import P.SurfaceInequalities.H.HyperellipticIntegralClosurePresentation

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CurveData2

open CategoryTheory SmoothCurveData AlgebraicGeometry Polynomial IntermediateField EquivariantFiltrationPair IsLocalRing

variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}

def HasNodalDerivationDepth (O : ValuationSubring F) (x : K) (n : ℕ) : Prop := ∃ δ : Derivation O (integralClosureAdjoin O x) (integralClosureAdjoin O x),
  δ ≠ 0 ∧ IsDualising2 δ ∧ IsNodal2 δ ∧ ∀ q : PrimeSpectrum (integralClosureAdjoin O x), (∀ b, δ b ∈ q.asIdeal) → ∀ s ∉ q.asIdeal,
    ∀ c : O, s * algebraMap O _ c ∈ Ideal.span (Set.range δ) → c ∈ maximalIdeal O ^ n

theorem nodal_depth_of_coprime_derivative {x : K} {a : O[X]} (h : NodalClosureChart O x a) (hc : IsCoprime a a.derivative) (n : ℕ) :
    HasNodalDerivationDepth O x n := by
  obtain ⟨δ, h0, hD, hN, hk⟩ := h.exists_dualising_nodal_derivation2
  refine ⟨δ, h0, hD, hN, fun q hq => ?_⟩
  obtain ⟨E⟩ := hk q.asIdeal.ResidueField
  obtain ⟨c, c1, c2⟩ := E ⟨IsScalarTower.toAlgHom O _ _, fun b => Ideal.algebraMap_residueField_eq_zero.mpr (hq b)⟩
  obtain ⟨u, v, huv⟩ := hc
  simpa [c1, c2] using congrArg (aeval c) huv

open nodal_chart_reduction_holds in
theorem nodal_depth_of_hyperelliptic (hIndexJ : WeightedCopyFamily.JacobianDerivationExists) (hR : HyperellipticClosureDescription) [IsDiscreteValuationRing O] {x y : K} {a : O[X]}
    {n : ℕ} (h2 : IsUnit (2 : O)) (hd : HyperellipticPresentation x y (a.map O.subtype)) (hsq : Squarefree a)
    (hU : Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {a, a.derivative}))
    (hX : .X ∈ Ideal.span {a, a.derivative}) (a0 : a.coeff 0 ≠ 0) (a1 : a.coeff 0 ∈ maximalIdeal O ^ n)
    (a2 : a.coeff 1 = 0) : HasNodalDerivationDepth O x n := by
  have hrep := fun z => hR F K O x y a h2 hd hsq z
  obtain ⟨hx, -, hy2, hy⟩ := hd
  obtain ⟨δ, hδ⟩ := hIndexJ O (integralClosureAdjoin O x) 1 (quadraticPresentation hrep hx hy hy2)
  have hs := span_range_deriv_eq (a := a) hrep hδ h2
  have hGenYMem : genY hrep ∈ Ideal.span (Set.range δ) := hs ▸ Ideal.subset_span (by simp)
  have y2 : aeval (coordinate13 hrep) a.derivative ∈ Ideal.span (Set.range δ) := hs ▸ Ideal.subset_span (by simp)
  refine ⟨δ, ?_, ⟨1, _, hδ⟩, ?_, fun q hq s hsq c hc => ?_⟩
  · rintro rfl
    have : Ideal.span (Set.range (0 : Derivation O (integralClosureAdjoin O x) (integralClosureAdjoin O x))) ≤ ⊥ :=
      Ideal.span_le.mpr (by rintro _ ⟨b, rfl⟩; rfl)
    have h0 : y = 0 := congrArg Subtype.val (this hGenYMem)
    exact hy (h0 ▸ zero_mem _)
  · unfold IsNodal2
    rw [hs]
    exact formally_unramified_quotient_of_polynomial hrep hx hy hy2 hU
  have le : Ideal.span (Set.range δ) ≤ q.asIdeal := Ideal.span_le.mpr (by rintro _ ⟨b, rfl⟩; exact hq b)
  have hAevalMem : aeval (coordinate13 hrep) a ∈ q.asIdeal := genY_sq hrep hy2 ▸ Ideal.pow_mem_of_mem _ (le hGenYMem) 2 two_pos
  have hGenXMem : coordinate13 hrep ∈ q.asIdeal := by
    obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.mp hX
    rw [← aeval_X (R := O) (coordinate13 hrep), ← e, map_add, map_mul, map_mul]
    exact add_mem (Ideal.mul_mem_left _ _ hAevalMem) (Ideal.mul_mem_left _ _ (le y2))
  have hAevalMemIff (p : O[X]) : aeval (coordinate13 hrep) p ∈ q.asIdeal ↔ p.coeff 0 ∈ q.asIdeal.comap (algebraMap O _) := by
    conv_lhs => rw [← p.X_mul_divX_add, map_add, map_mul, aeval_X, aeval_C]
    exact Ideal.add_mem_iff_right _ (Ideal.mul_mem_right _ _ hGenXMem)
  have hComapMax : q.asIdeal.comap (algebraMap O _) = maximalIdeal O :=
    eq_maximalIdeal (Ideal.IsPrime.isMaximal inferInstance fun h => a0 (h.le ((hAevalMemIff a).mp hAevalMem)))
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
    exact hsq (add_mem ((hAevalMemIff p).mpr (hComapMax.ge h)) (Ideal.mul_mem_left _ _ (le hGenYMem)))
  have := congrArg φ e
  simp only [map_add, map_mul, hPhiY, hPhiAeval, coeff_derivative, zero_add, a2, map_zero, mul_zero, zero_mul, add_zero,
    AlgHom.commutes] at this
  rw [← map_mul, eq_comm, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] at this
  exact (Ideal.unit_mul_mem_iff_mem _ p0).mp this

open Classical in
theorem exists_chart_with_depth_weights (hS : DualisingSmoothnessCriterion) (hC : WeightedCopyFamily.BoundedLinearSystemSolution) {x : K} {n : ℕ} (h : HasNodalDerivationDepth O x n) {𝒳 : Scheme.{0}}
    [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) (j : Spec (.of (integralClosureAdjoin O x)) ⟶ 𝒳) [IsOpenImmersion j]
    (hj : j ≫ t = spec (algebraMap O _)) : ∃ θ, IsNodalChart2 t j.opensRange θ ∧ ∀ z ∈ j.opensRange,
      DifferentialDivisibilityBound t j.opensRange θ z (if (t.stalkMap z).hom.FormallySmooth then 1 else n) := by
  obtain ⟨δ, h0, hD, hN, h⟩ := h
  obtain ⟨θ, h1, h2⟩ := exists_mul_mem_span_derivation_range hC t j δ hj h0 hD hN
  refine ⟨θ, h1, ?_⟩
  rintro _ ⟨q : PrimeSpectrum (integralClosureAdjoin O x), rfl⟩
  split_ifs with h3
  · exact .inl rfl
  rw [reciprocal_chart_model_reduction2.stalkMap_formallySmooth_iff t j hj q, hS _ _ δ hD h0 q.asIdeal] at h3
  refine .inr fun a ha => ?_
  obtain ⟨s, hs, h4⟩ := h2 q a ha
  exact h q (by simpa using h3) s hs a h4

theorem exists_curve_of_nodal_closure_charts (hB : CurveArithmeticPrerequisites) (hS : DualisingSmoothnessCriterion) (hC : WeightedCopyFamily.BoundedLinearSystemSolution) [PerfectField F] {x : K} {a a' : O[X]} {n : ℕ}
    (hn : 0 < n) (hK : IsFunctionField2 F K) (hx : Transcendental F x) (h1 : NodalClosureChart O x a)
    (h2 : NodalClosureChart O x⁻¹ a') (hc : IsCoprime a' a'.derivative) (h3 : HasNodalDerivationDepth O x n)
    (H : ∀ (k : Type) [Field k] [Algebra O k], {c : k | aeval c a = 0 ∧ aeval c a.derivative = 0}.encard ≤ 1) :
    ∃ C : SmoothCurveData F, Nonempty (C.field ≃ₐ[F] K) ∧ HasModelWithSingularMass C O (1 / n) := by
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
  refine ⟨C, ⟨eK⟩, 1, G.X, hI, G.t, _, fun z => if (G.t.stalkMap z).hom.FormallySmooth then 1 else n, hM,
    fun z => by dsimp only; split_ifs <;> omega, fun y => ?_, fun k _ o T hT => ?_⟩
  · have := G.openImmersionLeft
    have := G.openImmersionRight
    rcases (G.cover.ge (Set.mem_univ y)) with hy | hy
    · obtain ⟨θ, hθ⟩ := exists_chart_with_depth_weights hS hC h3 G.t G.a G.leftComp
      exact ⟨_, θ, hy, hθ⟩
    · obtain ⟨θ, hθ⟩ := exists_chart_with_depth_weights hS hC (nodal_depth_of_coprime_derivative h2 hc n) G.t G.b G.rightComp
      exact ⟨_, θ, hy, hθ⟩
  · have h4 : (T.card : ℝ) ≤ 1 := by
      have : (T : Set (Spec (.of k) ⟶ G.X)).encard ≤ (1 : ℕ) :=
        le_trans (Set.encard_le_encard fun p hp => hT p hp) (hM.2.2.2.2 k o)
      rw [Set.encard_coe_eq_coe_finsetCard] at this
      exact_mod_cast this
    dsimp only
    rw [Finset.sum_congr rfl fun p hp => by rw [if_neg (hT p hp).2], Finset.sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) h4

end ArithmeticCore.BogomolovMiyaokaYauTheory.CurveData2
