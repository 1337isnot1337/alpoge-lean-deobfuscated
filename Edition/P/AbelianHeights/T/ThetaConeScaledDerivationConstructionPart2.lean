/- Reading edition
Combines homogeneity, coefficient ring properties and descent of differential detection to
construct a scaled derivation setup compatible with the theta cone at a positive multiple
of the prescribed level.
-/

module
public import P.AbelianHeights.S.SmoothChartsOfThetaCoordinateRingsPart2
public import P.AbelianHeights.T.ThetaScalingAutomorphisms
public import P.AbelianHeights.G.GradedPieceRankAndLocalizationPart2

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial ArithmeticCore.HeightUnderFieldExtension ArithmeticCore.VarietyChartAndMorphismExistence TensorProduct

variable {g M : ℕ}

theorem exists_sum_weighted_components {σ R : Type} [CommSemiring R] (w : σ → ℕ)
    (φ : MvPolynomial σ R) :
    ∃ D : ℕ, φ = ∑ d ∈ Finset.range D, weightedHomogeneousComponent w d φ := by
  refine ⟨weightedTotalDegree w φ + 1, ?_⟩
  conv_lhs => rw [← sum_weightedHomogeneousComponent w φ]
  refine finsum_eq_sum_of_support_subset _ fun d hd => ?_
  rw [Finset.coe_range, Set.mem_Iio, Nat.lt_succ_iff]
  by_contra h
  exact hd (weightedHomogeneousComponent_eq_zero _ φ (not_le.1 h))

def Derivation.changeBaseOfVanishes {A R K : Type} [CommRing A] [CommRing R] [CommRing K] [Algebra A K] [Algebra R K]
    (D : Derivation A K K) (h : ∀ r, D (algebraMap R K r) = 0) : Derivation R K K where
  toFun := D
  map_add' := D.map_add
  map_smul' r f := by
    show D (r • f) = r • D f
    rw [Algebra.smul_def, D.leibniz, h, smul_zero, add_zero, smul_eq_mul, Algebra.smul_def]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

theorem scale_mul_first_theta_homogeneous (M : ℕ) (e : ThetaCharacteristic g M) (j : Fin g) :
    isHomogeneousInScale 1 (scaleCoordinate2 g * derivedThetaFunction {j} M e) :=
  ⟨fun τ => weightedThetaSeries2 {j} M τ 0 e, fun _ => by
    simp only [pow_one]
    rfl⟩

theorem scale_sq_homogeneous : isHomogeneousInScale 2 (scaleCoordinate2 g ^ 2) :=
  ⟨fun _ => 1, fun _ => by
    simp only [mul_one]
    rfl⟩

theorem ThetaCoefficientRingData.exists_null_not_mem_ideal {c : ℕ} {B : Type} [CommRing B] [Algebra B (ThetaFiberFractionField g)]
    (T : ThetaCoefficientRingData g M c B) (a₀ : ThetaCharacteristic g M) {𝔪 : Ideal B} (hNeTop11 : 𝔪 ≠ ⊤) : ∃ t, T.null t ∉ 𝔪 := by
  by_contra imported_bound_spec
  push Not at imported_bound_spec
  refine hNeTop11 (eq_top_iff.2 (T.nullSpanTop a₀ ▸ Ideal.span_le.2 ?_))
  rintro _ ⟨a, -, rfl⟩
  exact imported_bound_spec a

theorem ThetaCoefficientRingData.exists_fiber_theta_adjoin_element {c : ℕ} {B : Type} [CommRing B] [Algebra B (ThetaFiberFractionField g)] (hM : 0 < M)
    (T : ThetaCoefficientRingData g M c B) (a₀ : ThetaCharacteristic g M) {𝔪 : Ideal B} (hNeTop11 : 𝔪 ≠ ⊤) :
    ∃ s : Algebra.adjoin B (Set.range (fiberTheta (g := g) M)) →ₐ[B] B,
      s ⟨fiberTheta M a₀, Algebra.subset_adjoin ⟨a₀, rfl⟩⟩ ∉ 𝔪 := by
  obtain ⟨t, ht⟩ := T.exists_null_not_mem_ideal a₀ hNeTop11
  obtain ⟨s, u, hs⟩ := T.exists_adjoin_representative hM a₀ t
  refine ⟨s, fun hmem => ht ?_⟩
  rw [hs] at hmem
  simpa using 𝔪.mul_mem_left (↑u⁻¹) hmem

theorem ThetaCoefficientRingData.exists_fiber_theta_chart_element {c : ℕ} {B : Type} [CommRing B] [Algebra B (ThetaFiberFractionField g)] (hM : 0 < M)
    (T : ThetaCoefficientRingData g M c B) (a₀ : ThetaCharacteristic g M) {A : Type} [Field A] (x : B →+* A) :
    ∃ e : chart2 B (fiberTheta (g := g) M) a₀ →+* A, ∀ b, e (algebraMap _ _ b) = x b := by
  obtain ⟨s, hs⟩ := T.exists_fiber_theta_adjoin_element hM a₀ (RingHom.ker_ne_top x)
  exact ArithmeticCore.AbelianHeights2.exists_fiber_theta_chart_element (fiber_theta_ne_zero M) x s a₀ hs
theorem ChartDerivationData.detect_differentials_of_rationalization {B K ι ν : Type} [CommRing B] [Field K] [CharZero K] [Algebra B K]
    (hinj : Function.Injective (algebraMap B K)) {y : ι → K} (P : ChartDerivationData B ν g y)
    (P' : ChartDerivationData (rationalization B K) ν g y) (hd : ∀ j f, P'.deriv j f = P.deriv j f) (c : ι)
    (hs : Algebra.Smooth B (chart2 B y c)) (h : P'.DerivationsDetectDifferentials c) : P.DerivationsDetectDifferentials c :=
  have : FaithfulSMul B K := (faithfulSMul_iff_algebraMap_injective B K).2 hinj
  P.detect_differentials_of_localization (Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)) P' hd c hs h

namespace ThetaConeRealization

variable (T : ThetaConeRealization g M)

structure ThetaFramePresentation (N : ℕ) (F : ScaledDerivationSetup T.cone.CoordinateRing3 (ThetaFiberFractionField g) g) where
  denEquiv : F.Open ≃ Fin T.r
  den_eq : ∀ i, F.den i = T.exists_shift_large_norm_denominator N (denEquiv i)
  minorIndexEquiv : F.Target5 ≃ ThetaCharacteristic g M
  minorEq : ∀ E, F.minor E = T.cone.coordinateClass (T.D (minorIndexEquiv ∘ E))
  frameEquiv2 : F.Frame ≃ {f : T.cone.Φ // T.cone.W f ∉ T.cone.I}
  jacobianEq : ∀ f, F.jacobian f = T.cone.coordinateClass (T.cone.W (frameEquiv2 f))
  final_consequence : F.Frame → F.Member → T.cone.θ
  frame_eq : ∀ f i, F.frame f i = T.cone.coordinateClass (X (.inl (final_consequence f i)))
  bound8 : ∀ (d : ℕ) (G : SiegelChartAlgebra g), isHomogeneousInScale d G → F.scale (baseToFiberField g G) = 2 ^ d * baseToFiberField g G
  hProdPos5 : 0 < F.badLocus
  degreeEq : F.dimension3 = 1
  leftInv : F.rank2 = 2
  rightInv : F.degree6 = thetaFrameExponent g

theorem fiber_deriv_coordinate_algebra_eq_zero (j : Fin g) (r : T.cone.CoordinateRing3) :
    fiberFieldDerivation j (algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) r) = 0 := by
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
  exact fiber_derivation_base_fraction_zero j _

theorem exists_compatible_scaled_derivations (hS : AlgebraicTools.EventualCechLiftOfFlat) (hM : 0 < M) (h2 : 2 ∣ M) (ht : thetaJacobianTrdegBound g M) :
    ∃ (N : ℕ) (F : ScaledDerivationSetup T.cone.CoordinateRing3 (ThetaFiberFractionField g) g),
      0 < N ∧ T.N₀ ∣ N ∧ Nonempty (T.ThetaFramePresentation N F) := by
  classical
  obtain ⟨N, hN, hN2, hNSpec⟩ := T.exists_smooth_chart_level hM h2 ht
  have hN₀ : T.N₀ ∣ N := dvd_trans (dvd_mul_left _ _) hN2
  obtain ⟨σ, hSigmaProp, hSigmaMid, hSigmaLast⟩ := exists_edge_slope_lower_bound g
  choose B hMinorLift hBSpec7 using fun k => T.exists_coefficient_data hN hN2 k
  have B' := fun k => (T.rational_coefficient_data_nonempty hN hN2 k).some
  choose P hDeriv23 hPc hVolume3 hCoordEq23 using fun k => (B k).exists_theta_derivation_frame hM h2
  choose P' hPCoeff hPrimRoot hPEval2 hPPrimeMonic using fun k => (B' k).exists_theta_derivation_frame hM h2
  have hPerK := fun k => T.chart_smooth hM h2 ht hN hN2 k (P' k) (hPCoeff k)
  let c₀ : ThetaCharacteristic g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  let _ : LinearOrder (ThetaCharacteristic g M) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hsum : ∀ r : T.cone.CoordinateRing3, ∃ (D : ℕ) (c : ℕ → T.cone.CoordinateRing3),
      (∀ d, σ (algebraMap _ (ThetaFiberFractionField g) (c d)) = 2 ^ d * algebraMap _ (ThetaFiberFractionField g) (c d)) ∧
        r = ∑ d ∈ Finset.range D, c d := by
    intro r
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨D, hD⟩ := exists_sum_weighted_components T.cone.lossWeight G
    refine ⟨D, fun d => T.cone.coordinateClass (weightedHomogeneousComponent T.cone.lossWeight d G),
      fun d => T.scaling_weighted_homogeneous hSigmaLast (weightedHomogeneousComponent_isWeightedHomogeneous _ _), ?_⟩
    conv_lhs => rw [hD]
    exact map_sum _ _ _
  have hIdealSpan : ∀ k, Ideal.span (Set.range fun a : T.cone.θ =>
      algebraMap T.cone.CoordinateRing3 (T.CharacterLocalization N k) (T.cone.coordinateClass (X (.inl a)))) = ⊤ := by
    intro k
    refine eq_top_iff.2 ((B k).nullSpanTop c₀ ▸ Ideal.span_mono ?_)
    rintro _ ⟨a, -, rfl⟩
    exact ⟨T.thetaEquiv.symm a, (hBSpec7 k a).symm⟩
  obtain ⟨n, rk, L, d, N', v, l, hN', hDecomp, hSplitAux, hrank, hV, hlm, hsplit, hind⟩ :=
    uniform_bound_of_weight_grading (R := T.cone.CoordinateRing3) (K := ThetaFiberFractionField g) (ι := ThetaCharacteristic g M)
      (κ := Fin T.r) (θ := T.cone.θ) hS T.coordinate_subalgebra_map_injective σ hsum (fiberTheta M)
      (fiber_theta_ne_zero M) (hSigmaProp M) c₀ (T.exists_shift_large_norm_denominator N) (T.scaledCharacter_ne_zero hN)
      (fun a => T.cone.coordinateClass (X (.inl a)))
      (fun a => by
        have h := T.scaling_weighted_homogeneous hSigmaLast (isWeightedHomogeneous_X ℤ T.cone.lossWeight (Sum.inl a))
        rwa [show T.cone.lossWeight (Sum.inl a) = 1 from rfl, pow_one] at h)
      hIdealSpan P P' (fun k j f => by rw [hPCoeff, hDeriv23]) (fun k => by rw [hPrimRoot, hPc]) (fun k => by rw [hPEval2, hVolume3])
      (fun k => (hPerK k).2 c₀) hNSpec (fun k => (hPerK k).1) (fun k => (B k).has_homogeneous_relations)
      (fun k => (B' k).has_homogeneous_relations)
      (fun k _ hNeTop11 => (B' k).exists_fiber_theta_adjoin_element hM c₀ hNeTop11.ne_top)
  let F : ScaledDerivationSetup T.cone.CoordinateRing3 (ThetaFiberFractionField g) g :=
    { Source2 := ThetaCharacteristic g M
      Target5 := ThetaCharacteristic g M
      Open := Fin T.r
      CoordDual := Fin L
      Frame := {f : T.cone.Φ // T.cone.W f ∉ T.cone.I}
      Member := ExtendedSymmetricIndex g
      injective := T.coordinate_subalgebra_map_injective
      scale := σ
      exists_sum := hsum
      coord := fiberTheta M
      genericCoord_ne_zero := fiber_theta_ne_zero M
      scaleCoord := hSigmaProp M
      origin := c₀
      den := T.exists_shift_large_norm_denominator N
      den_ne_zero := T.scaledCharacter_ne_zero hN
      scaleDen := fun k => ⟨4 ^ g, T.scaling_weighted_homogeneous hSigmaLast (by
        simpa using (isWeightedHomogeneous_C T.cone.lossWeight (N : ℤ)).mul (T.hChHomogeneous k))⟩
      deriv := fun j => Derivation.changeBaseOfVanishes (fiberFieldDerivation j) (T.fiber_deriv_coordinate_algebra_eq_zero j)
      coordinates2 := scaledThetaGradientEntry M
      volume := scaledBaseCoordinateSquare g T.c
      minor := fun E => T.cone.coordinateClass (T.D E)
      dimension3 := 1
      rank2 := 2
      scaleDeriv := hSigmaMid
      scaleCoordinates2 := fun e j => hSigmaLast 1 _ (scale_mul_first_theta_homogeneous M e j)
      mapIdentity := by
        rw [scaledBaseCoordinateSquare, map_mul, map_natCast, hSigmaLast 2 _ scale_sq_homogeneous]
        ring
      polynomial2 := P
      polynomialDerivEq := hDeriv23
      polynomialCoordinatesEq := hPc
      polynomialVolumeEq := hVolume3
      polynomialMinorEq := fun k E => by rw [hCoordEq23]; exact hMinorLift k E
      smooth := hNSpec
      faithful := fun k a => ChartDerivationData.detect_differentials_of_rationalization Subtype.val_injective (P k) (P' k)
        (fun j f => by rw [hPCoeff, hDeriv23]) a (hNSpec k a) ((hPerK k).2 a)
      blockOfSubmodules := fun k => (B k).has_homogeneous_relations
      order := n
      evalZero4 := hDecomp
      rank := rk
      projective := hSplitAux
      finrank_eq := hrank
      vectorFamily := v
      orderBound4 := d
      formData := hV
      form := l
      mapCompat3 := hlm
      support4 := hsplit
      badLocus := N'
      independent := hind
      exists_point := fun k _ _ x => (B k).exists_fiber_theta_chart_element hM c₀ x
      frame := fun f i => T.cone.coordinateClass (X (.inl (T.thetaEquiv.symm (T.frameEquiv f.1 i))))
      jacobian := fun f => T.cone.coordinateClass (T.cone.W f.1)
      degree6 := thetaFrameExponent g
      scaleFrame := fun f i => by
        have h := T.scaling_weighted_homogeneous hSigmaLast (isWeightedHomogeneous_X ℤ T.cone.lossWeight (Sum.inl (T.thetaEquiv.symm (T.frameEquiv f.1 i))))
        rwa [show T.cone.lossWeight (Sum.inl (T.thetaEquiv.symm (T.frameEquiv f.1 i))) = 1 from rfl, pow_one] at h
      scaleJacobian := fun f => by
        have h := T.scaling_weighted_homogeneous hSigmaLast (T.cone.weightedHomogeneous f.1)
        rwa [T.k₁_eq] at h
      smoothOverBase := fun k => T.characterLocalization_formallySmooth hN hN₀ k
      polynomialJacobianCoords := fun k f => Classical.choice (T.exists_detControlled_frame hN hN₀ k f.2) }
  exact ⟨N, F, hN, hN₀, ⟨{
    denEquiv := Equiv.refl _
    den_eq := fun _ => rfl
    minorIndexEquiv := Equiv.refl _
    minorEq := fun _ => rfl
    frameEquiv2 := Equiv.refl _
    jacobianEq := fun _ => rfl
    final_consequence := fun f i => T.thetaEquiv.symm (T.frameEquiv f.1 i)
    frame_eq := fun _ _ => rfl
    bound8 := hSigmaLast
    hProdPos5 := hN'
    degreeEq := rfl
    leftInv := rfl
    rightInv := rfl }⟩⟩

end ThetaConeRealization

end ArithmeticCore.AbelianHeights2
