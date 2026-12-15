/- Reading edition
Proves growth function inequalities, factorial divisibility and quotient evaluation
lemmas, then uses them to construct a model frame with controlled rank, cutoff and source
size for admissible cone data.
-/

module
public import P.AbelianHeights.I.IndependentSectionsStepProof
public import P.AbelianHeights.C.ConeQuotientEmbeddingIntoThetaField

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem

open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 ArithmeticCore.VarietyChartAndMorphismExistence ArithmeticCore.HeightUnderFieldExtension ArithmeticCore.AbelianHeights2 ArithmeticCore.AbelianHeights2.CyclotomicSpecialization Fintype
open scoped Nat

namespace ModelFrameLift

variable {g M : ℕ}

private theorem add_two_le_growth2 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

private theorem le_growth_iterate2 {G : ℕ → ℕ} (hG : Good G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((Nat.le_add_right _ 2).trans (add_two_le_growth2 hG _))

private theorem growth_iterate_mono {G : ℕ → ℕ} (hG : Good G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact le_growth_iterate2 hG k _

private theorem mul_le_growth_of_le3 {G : ℕ → ℕ} (hG : Good G) {r a : ℕ} (h : r ≤ a) : r * a ≤ G a :=
  calc r * a ≤ (a + 2) ^ 2 := by nlinarith
    _ ≤ (a + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G a := hG.2 a

private theorem pow_le_growth_of_le2 {G : ℕ → ℕ} (hG : Good G) {s n : ℕ} (h : s ≤ n) : s ^ n ≤ G n :=
  calc s ^ n ≤ (n + 2) ^ n := Nat.pow_le_pow_left (by omega) n
    _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G n := hG.2 n

private theorem factorial_pow_dvd_mul_factorial (a r : ℕ) : a ! ^ r ∣ (r * a)! := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mul_dvd_mul_right ih _).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private theorem card_contact_derivation_frame_le_card_frame : card (ThetaCharacteristic g M) ≤ card (Frame g M) := by
  classical
  simp only [Frame, Fintype.card_fun, Fintype.card_option]
  exact Nat.le_self_pow (by omega) _

private theorem aeval_quotient_mk_X {σ : Type} (I : Ideal (MvPolynomial σ ℤ)) (F : MvPolynomial σ ℤ) :
    aeval (fun l => Ideal.Quotient.mk I (X l)) F = Ideal.Quotient.mk I F := by
  have h : (aeval (fun l => Ideal.Quotient.mk I (X l)) : MvPolynomial σ ℤ →ₐ[ℤ] _) = Ideal.Quotient.mkₐ ℤ I :=
    MvPolynomial.algHom_ext fun l => by rw [aeval_X]; rfl
  exact DFunLike.congr_fun h F


end ModelFrameLift

open ModelFrameLift

public theorem model_frame_lift : ModelFrameLift := by
  classical
  intro G G' hGG' hA hV g M s T R U hL hs hR hU
  have hG : Good G := hGG'.1
  obtain ⟨-, hM, h4, -, ht, -⟩ := id hL
  have h2 : 2 ∣ M := dvd_trans (by norm_num) h4
  have hsucc : ∀ i, G^[i + 1] s = G (G^[i] s) := fun i => Function.iterate_succ_apply' G i s
  have hle' : ∀ i ≤ 99, G^[i] s ≤ G' s := fun i hi => (growth_iterate_mono hG hi s).trans (hGG'.2 s)
  have hLevel := hs.level
  set N := (G^[25] s)!
  have hNPos : 0 < N := Nat.factorial_pos _
  have hsG : s + 2 ≤ G^[25] s :=
    (add_two_le_growth2 hG s).trans (by simpa using growth_iterate_mono hG (show 1 ≤ 25 by norm_num) s)
  have hN2 : 2 * T.N₀ ∣ N := by
    have h1 : 2 * T.N₀ ∣ s ! * 2 ! := by
      rw [mul_comm]
      exact mul_dvd_mul hs.baseLe3.2.2.2.2 (by simp [Nat.factorial])
    exact h1.trans ((Nat.factorial_mul_factorial_dvd_factorial_add s 2).trans (Nat.factorial_dvd_factorial hsG))
  have hN₀ : T.N₀ ∣ N := dvd_trans (dvd_mul_left _ _) hN2
  have hFactDvdTen : (G^[10] s)! ∣ N := Nat.factorial_dvd_factorial (growth_iterate_mono hG (by norm_num) s)
  have hFactDvd : (G^[25] s)! ∣ N := dvd_rfl
  have hcDvd : T.c ∣ N := Nat.dvd_factorial T.hCPos9 (hs.baseLe3.1.trans (by omega))
  have hCharLoc : ∀ k, isChartwiseSmooth (T.CharacterLocalization N k) (fiberTheta (g := g) M) :=
    fun k => chart_smooth_after_factorial_scaling hG hA hL hs hNPos hFactDvdTen k
  obtain ⟨σ, hSigmaFirst, hSigmaSecond, hSigmaThird⟩ := exists_edge_slope_lower_bound g
  choose B hMinorLift hBSpec7 using fun k => T.exists_coefficient_data hNPos hN2 k
  have B' := fun k => (T.rational_coefficient_data_nonempty hNPos hN2 k).some
  choose P hDeriv23 hPc hVolume3 hCoordEq23 using fun k => (B k).exists_theta_derivation_frame hM h2
  choose P' hPCoeff hPrimRoot hPEval2 hPPrimeMonic using fun k => (B' k).exists_theta_derivation_frame hM h2
  have hStep := fun k => T.chart_smooth hM h2 ht hNPos hN2 k (P' k) (hPCoeff k)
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
      fun d => T.scaling_weighted_homogeneous hSigmaThird (weightedHomogeneousComponent_isWeightedHomogeneous _ _), ?_⟩
    conv_lhs => rw [hD]
    exact map_sum _ _ _
  have hIdealSpan : ∀ k, Ideal.span (Set.range fun a : T.cone.θ =>
      algebraMap T.cone.CoordinateRing3 (T.CharacterLocalization N k) (T.cone.coordinateClass (X (.inl a)))) = ⊤ := by
    intro k
    refine eq_top_iff.2 ((B k).nullSpanTop c₀ ▸ Ideal.span_mono ?_)
    rintro _ ⟨a, -, rfl⟩
    exact ⟨T.thetaEquiv.symm a, (hBSpec7 k a).symm⟩
  let w : T.cone.θ ⊕ T.cone.η → T.cone.CoordinateRing3 := fun l => T.cone.coordinateClass (X l)
  have hAevalEq : ∀ F, aeval w F = T.cone.coordinateClass F := aeval_quotient_mk_X T.cone.I
  have hw : Function.Surjective (aeval w : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] T.cone.CoordinateRing3) :=
    fun r => by
      obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective r
      exact ⟨F, hAevalEq F⟩
  have hEvalSum : IsSizedOverIndependent s (Sum.elim (fun l => algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (w l))
      (fiberTheta (g := g) M)) := hs.sized
  have hκ : card (Fin T.r) ≤ s := by
    rw [Fintype.card_fin]
    exact hs.baseLe3.2.1
  have hH : ∀ k, Bounded2 s (T.ch k) := hs.forms2.2.2.1
  have hChNeZero : ∀ k, aeval w (T.ch k) ≠ 0 := fun k h =>
    T.hChNonzero k (Ideal.Quotient.eq_zero_iff_mem.1 ((hAevalEq _).symm.trans h))
  have hCoeffEq : ∀ m k, T.exists_shift_large_norm_denominator m k = (m : T.cone.CoordinateRing3) * aeval w (T.ch k) := fun m k => by
    rw [hAevalEq]
    show Ideal.Quotient.mk T.cone.I (C (m : ℤ) * T.ch k) = _
    rw [map_mul, map_natCast C, map_natCast]
  have hD : ∀ k, T.exists_shift_large_norm_denominator N k = (N : T.cone.CoordinateRing3) * aeval w (T.ch k) := hCoeffEq N
  have hInjective := fun k => cech_vanishing_on_localized_pieces T.coordinate_subalgebra_map_injective w hw (fiberTheta (g := g) M)
    (fiber_theta_ne_zero M) hG hA hEvalSum hκ T.ch hH hChNeZero hNPos hFactDvdTen (T.exists_shift_large_norm_denominator N) hD hV
    (fun k => (B k).has_homogeneous_relations) hCharLoc k
  have hNoetherian : ∀ k, IsNoetherianRing (T.CharacterLocalization N k) := fun k => by
    have := T.characterLocalization_isAway hNPos k
    exact IsLocalization.isNoetherianRing (Submonoid.powers (T.exists_shift_large_norm_denominator N k)) _ inferInstance
  have hLarge := fun k m (hm : G^[20] s ≤ m) =>
    haveI := hNoetherian k
    cech_vanishing_noetherian (fiber_theta_ne_zero M) (B k).has_homogeneous_relations (hCharLoc k)
      fun B' _ _ => hInjective k B' 0 m hm
  have : IsDomain T.cone.CoordinateRing3 := Function.Injective.isDomain _ T.coordinate_subalgebra_map_injective
  have hpos := finrank_gradedPiece_pos T.coordinate_subalgebra_map_injective c₀ (fiber_theta_ne_zero M c₀) (G^[20] s)
  have hr := fun k => (finrank_gradedPiece_localization (y := fiberTheta (g := g) M) (m := G^[20] s)
    T.coordinate_subalgebra_map_injective (T.scaledCharacter_ne_zero hNPos k)).trans (Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)).symm
  have hcard : card (ThetaCharacteristic g M) ≤ s := card_contact_derivation_frame_le_card_frame.trans (by omega)
  have hrank : Module.finrank T.cone.CoordinateRing3 (gradedPiece T.cone.CoordinateRing3 (fiberTheta (g := g) M) (G^[20] s)) - 1
      ≤ G' s := by
    have h1 := finrank_gradedPiece_le (B := T.cone.CoordinateRing3) (fiberTheta (g := g) M) (G^[20] s)
    have h2 : card (ThetaCharacteristic g M) ^ G^[20] s ≤ G^[21] s := by
      rw [hsucc 20]
      exact (Nat.pow_le_pow_left hcard _).trans (pow_le_growth_of_le2 hG (le_growth_iterate2 hG 20 s))
    have h3 := hle' 21 (by norm_num)
    omega
  have hwt : ∀ l, T.cone.lossWeight l ≤ s := fun l => by
    cases l with
    | inl a =>
      show 1 ≤ s
      omega
    | inr y => exact hs.weight y
  have hgr : ∀ F : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ, aeval w F = 0 →
      ∀ d, aeval w (weightedHomogeneousComponent T.cone.lossWeight d F) = 0 := fun F hF d => by
    rw [hAevalEq] at hF ⊢
    exact Ideal.Quotient.eq_zero_iff_mem.2 (T.cone.blockOfSubmodules F (Ideal.Quotient.eq_zero_iff_mem.1 hF) d)
  have hIterGap : G^[20] s + 2 ≤ G^[21] s := by
    rw [hsucc 20]
    exact add_two_le_growth2 hG _
  obtain ⟨L, d, V, l, hLSpec, hds, hVSpec, hlSpec, hls⟩ := graded_piece_functionals_and_generators T.coordinate_subalgebra_map_injective w hw
    (fiberTheta (g := g) M) (fiber_theta_ne_zero M) hG hA hEvalSum hκ T.ch hH hChNeZero hNPos hFactDvd (T.exists_shift_large_norm_denominator N) hD
    T.cone.lossWeight hwt hgr σ (fun l => T.scaling_weighted_homogeneous hSigmaThird (isWeightedHomogeneous_X ℤ T.cone.lossWeight l)) (hSigmaFirst M)
    (t := Sum.inl) (fun _ => rfl) hIdealSpan (G^[20] s + 2) hIterGap (fun k => hLarge k (G^[20] s + 2) (by omega))
  have h21 : G^[20] s ≤ G^[21] s := growth_iterate_mono hG (by norm_num) s
  choose badLocus hSumNonneg3 hLocusDvd hIndependent10 using fun k => exists_bounded_localization_data T.coordinate_subalgebra_map_injective w hw
    (fiberTheta (g := g) M) (fiber_theta_ne_zero M) hG hA hEvalSum hκ T.ch hH hChNeZero hNPos hFactDvdTen (T.exists_shift_large_norm_denominator N) hD dvd_rfl k
    (by omega) hcard (P k) (P' k) (fun j f => by rw [hPCoeff, hDeriv23]) (by rw [hPrimRoot, hPc]) (by rw [hPEval2, hVolume3]) c₀ ((hStep k).2 c₀)
    (hStep k).1 (B' k).has_homogeneous_relations (fun _ hIdeal => (B' k).exists_fiber_theta_adjoin_element hM c₀ hIdeal.ne_top) (hInjective k)
    (hLarge k _ le_rfl) (hr k) (l k) V hLSpec (fun j γ => (hVSpec j γ).1) (hlSpec k) (hls k) fun E j β => by
      obtain ⟨C, e, m', hC, he, hm0, hmSpec, hCSpec⟩ := generic_frame_relations_bounded_large_level hG hA hL hs hNPos hFactDvdTen k (P k)
        (hDeriv23 k) (hPc k) (hVolume3 k) c₀ (G^[20] s) h21 E j β
      refine ⟨C, e, m', hC, he, hm0, hmSpec, ?_⟩
      refine (congrArg (fun x : T.cone.CoordinateRing3 => algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) x ^ e *
        (fiberTheta M c₀ ^ (G^[20] s + 2) * (P k).field E j (indexedProduct (fiberTheta (g := g) M) β /
          fiberTheta M c₀ ^ G^[20] s))) (hCoeffEq m' k).symm).trans (hCSpec.trans (Finset.sum_congr rfl fun γ _ => ?_))
      exact congrArg (fun x : T.cone.CoordinateRing3 => algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) x *
        indexedProduct (fiberTheta (g := g) M) γ) (hAevalEq (C γ)).symm
  have hProdDvd : ∏ k, badLocus k ∣ (G' s)! := by
    refine (Finset.prod_dvd_prod_of_dvd _ _ fun k _ => hLocusDvd k).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine (factorial_pow_dvd_mul_factorial _ _).trans (Nat.factorial_dvd_factorial ?_)
    have h1 : T.r ≤ G^[60] s := hs.baseLe3.2.1.trans (le_growth_iterate2 hG 60 s)
    have h2 := hle' 61 (by norm_num)
    rw [hsucc 60] at h2
    exact (mul_le_growth_of_le3 hG h1).trans h2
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
      scaleCoord := hSigmaFirst M
      origin := c₀
      den := T.exists_shift_large_norm_denominator N
      den_ne_zero := T.scaledCharacter_ne_zero hNPos
      scaleDen := fun k => ⟨4 ^ g, T.scaling_weighted_homogeneous hSigmaThird (by
        simpa using (isWeightedHomogeneous_C T.cone.lossWeight (N : ℤ)).mul (T.hChHomogeneous k))⟩
      deriv := fun j => Derivation.changeBaseOfVanishes (fiberFieldDerivation j) (T.fiber_deriv_coordinate_algebra_eq_zero j)
      coordinates2 := scaledThetaGradientEntry M
      volume := scaledBaseCoordinateSquare g T.c
      minor := fun E => T.cone.coordinateClass (T.D E)
      dimension3 := 1
      rank2 := 2
      scaleDeriv := hSigmaSecond
      scaleCoordinates2 := fun e j => hSigmaThird 1 _ (scale_mul_first_theta_homogeneous M e j)
      mapIdentity := by
        rw [scaledBaseCoordinateSquare, map_mul, map_natCast, hSigmaThird 2 _ scale_sq_homogeneous]
        ring
      polynomial2 := P
      polynomialDerivEq := hDeriv23
      polynomialCoordinatesEq := hPc
      polynomialVolumeEq := hVolume3
      polynomialMinorEq := fun k E => by rw [hCoordEq23]; exact hMinorLift k E
      smooth := hCharLoc
      faithful := fun k a => ChartDerivationData.detect_differentials_of_rationalization Subtype.val_injective (P k) (P' k)
        (fun j f => by rw [hPCoeff, hDeriv23]) a (hCharLoc k a) ((hStep k).2 a)
      blockOfSubmodules := fun k => (B k).has_homogeneous_relations
      order := G^[20] s
      evalZero4 := hInjective
      rank := Module.finrank T.cone.CoordinateRing3 (gradedPiece T.cone.CoordinateRing3 (fiberTheta (g := g) M) (G^[20] s)) - 1
      projective := fun k => hLarge k _ le_rfl
      finrank_eq := hr
      vectorFamily := fun j γ => T.cone.coordinateClass (V j γ)
      orderBound4 := d
      formData := fun j γ => T.scaling_weighted_homogeneous hSigmaThird (hVSpec j γ).2
      form := l
      mapCompat3 := fun k j γ => (hlSpec k j γ).trans (congrArg _ (hAevalEq _))
      support4 := hls
      badLocus := ∏ k, badLocus k
      independent := fun k A _ x hx => hIndependent10 k A x fun h0 => hx (by
        rw [Nat.cast_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ k) h0)
      exists_point := fun k _ _ x => (B k).exists_fiber_theta_chart_element hM c₀ x
      frame := fun f i => T.cone.coordinateClass (X (.inl (T.thetaEquiv.symm (T.frameEquiv f.1 i))))
      jacobian := fun f => T.cone.coordinateClass (T.cone.W f.1)
      degree6 := thetaFrameExponent g
      scaleFrame := fun f i => by
        have h := T.scaling_weighted_homogeneous hSigmaThird (isWeightedHomogeneous_X ℤ T.cone.lossWeight (Sum.inl (T.thetaEquiv.symm (T.frameEquiv f.1 i))))
        rwa [show T.cone.lossWeight (Sum.inl (T.thetaEquiv.symm (T.frameEquiv f.1 i))) = 1 from rfl, pow_one] at h
      scaleJacobian := fun f => by
        have h := T.scaling_weighted_homogeneous hSigmaThird (T.cone.weightedHomogeneous f.1)
        rwa [T.k₁_eq] at h
      smoothOverBase := fun k => T.characterLocalization_formallySmooth hNPos hN₀ k
      polynomialJacobianCoords := fun k f => Classical.choice (T.exists_detControlled_frame hNPos hN₀ k f.2) }
  refine ⟨N, F, Subtype.val, hN₀, Nat.factorial_dvd_factorial (hle' 25 (by norm_num)), hProdDvd, hrank,
    hds.trans (hle' 40 (by norm_num)), hcard, fun a => ⟨a, rfl⟩, ⟨{
      denEquiv := Equiv.refl _
      den_eq := fun _ => rfl
      minorIndexEquiv := Equiv.refl _
      minorEq := fun _ => rfl
      frameEquiv2 := Equiv.refl _
      jacobianEq := fun _ => rfl
      final_consequence := fun f i => T.thetaEquiv.symm (T.frameEquiv f.1 i)
      frame_eq := fun _ _ => rfl
      bound8 := hSigmaThird
      hProdPos5 := (Finset.prod_pos fun k _ => hSumNonneg3 k : 0 < ∏ k, badLocus k)
      degreeEq := rfl
      leftInv := rfl
      rightInv := rfl }⟩, rfl, fun _ => rfl, fun f i => ?_⟩
  obtain ⟨v, d, hfr, hch, hdiff, hcov, hri⟩ := ModelFrameLift.exists_derivations_partner_identity T hM h2 hNPos hN2 hcDvd hR U c₀ f.1 i
  exact ⟨v, d, hfr, hch, hdiff, hcov, hri⟩


end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
