/- Reading edition
Uses filtration and eventual Čech lifting inputs to produce cones carrying lattice theta
structure at sufficiently divisible levels with weights p·(g·e−2)+b for a frame exponent
e.
-/

module
public import P.AbelianHeights.G.GradedThetaFiberReduction
public import P.AbelianHeights.C.ConeWittPresentationReductions

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial ArithmeticCore.HeightUnderFieldExtension ArithmeticCore.VarietyChartAndMorphismExistence TensorProduct

variable {g M : ℕ}

namespace ThetaConeRealization

variable (T : ThetaConeRealization g M)

theorem exists_cone_weight_offset (hA : atlasExistenceStatement) (hS : AlgebraicTools.EventualCechLiftOfFlat) (hg : 0 < g) (hM : 0 < M)
    (h2 : 2 ∣ M) (ht : thetaJacobianTrdegBound g M) :
    ∃ b : ℕ, T.cone.hasSeparableRootPresentations g (g * thetaFrameExponent g - 2) b := by
  obtain ⟨N, F, hN, hN₀, ⟨hF⟩⟩ := T.exists_compatible_scaled_derivations hS hM h2 ht
  obtain ⟨p₀, hPZero⟩ := T.exists_frobenius_reduction_for_large_primes hN hN₀ hF
  refine ⟨(g + F.rank) * (F.orderBound4 + 2 + (g - 1)), T.root, T.Φ, max p₀ (max T.N₀ N),
    T.hRootWeightZero, T.hPhiMonic, T.hReduction13, ?_⟩
  intro p _ hp
  have hpp : p.Prime := Fact.out
  have hp₀ : p₀ < p := lt_of_le_of_lt (le_max_left _ _) hp
  have hNotDvdNZero : ¬p ∣ T.N₀ := fun h => by
    have := Nat.le_of_dvd T.hNPos17 h
    have := le_max_left T.N₀ N
    have := le_max_right p₀ (max T.N₀ N)
    omega
  have hNotDvdN : ¬p ∣ N := fun h => by
    have := Nat.le_of_dvd hN h
    have := le_max_right T.N₀ N
    have := le_max_right p₀ (max T.N₀ N)
    omega
  refine ⟨?_, fun ω hω => ?_⟩
  · have := (T.hPhiSeparable p hpp hNotDvdNZero).map (f := algebraMap (ZMod p) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p))
    rwa [Polynomial.map_map, RingHom.ext_int ((algebraMap (ZMod p) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)).comp
      (Int.castRingHom (ZMod p))) (Int.castRingHom _)] at this
  obtain ⟨ρ, π, hPiSurj, hPiPowNe, hPiAux, hAevalEq⟩ := hPZero p hpp hp₀ (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) ω hω
  obtain ⟨𝒜, hcov, hreg⟩ := hA T.cone.CoordinateRing3 (ThetaFiberFractionField g) g hg F _ ρ ⟨hF.denEquiv.symm T.k₁⟩
  have hFibre := T.fibre p hpp hNotDvdNZero (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) ω hω
  have hNCastNe : ((N : ℕ) : AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff _ p]
    exact hNotDvdN
  refine ⟨F.toProductCompatibility2 ρ, 𝒜, ⟨?_⟩, rfl, ?_⟩
  · exact
    { toBase := Ideal.Quotient.mk T.cone.I
      projection2 := π
      quotientSurjective := Ideal.Quotient.mk_surjective
      projectionSurjective := hPiSurj
      kerProjection := Ideal.mk_ker
      mapBot2 := hPiPowNe
      redToBase := hPiAux
      exists_homogeneous_chart_numerator := hAevalEq
      index := hF.frameEquiv2.toEmbedding.trans (Function.Embedding.subtype _)
      final_consequence := hF.final_consequence
      frame_eq := hF.frame_eq
      jacobianEq := hF.jacobianEq
      mapSpec := by
        intro φ hφ
        have hW : T.cone.W φ ∈ T.cone.I := by
          by_contra h
          exact hφ ⟨_, congrArg Subtype.val (hF.frameEquiv2.apply_symm_apply ⟨φ, h⟩)⟩
        have : map (Int.castRingHom (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)) (T.cone.W φ) ∈ RingHom.ker π := by
          rw [hPiPowNe]
          exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hW)
        exact (RingHom.mem_ker).1 this
      covers := by
        intro A _ x α hα
        change IsUnit (x (ρ.red (T.cone.coordinateClass (T.cone.Δ α)))) at hα
        obtain ⟨k', f, E, -, hE, hdvd⟩ := T.hDeltaDivisors α
        let φ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →+* A :=
          x.comp (ρ.red.comp (Ideal.Quotient.mk T.cone.I))
        have hMinorEq : F.minor (hF.minorIndexEquiv.symm ∘ E) = T.cone.coordinateClass (T.D E) := by
          rw [hF.minorEq]
          congr 2
          funext i
          simp
        refine hcov A x (hF.denEquiv.symm k') (hF.minorIndexEquiv.symm ∘ E) ?_ ?_
        · rw [hMinorEq, hF.den_eq, Equiv.apply_symm_apply]
          change IsUnit (φ (C (N : ℤ) * T.ch k' * T.D E))
          rw [mul_assoc, map_mul]
          refine IsUnit.mul ?_ (isUnit_of_dvd_unit (map_dvd φ (dvd_trans (dvd_mul_right _ _) hdvd)) hα)
          have hC : φ (C (N : ℤ)) = (x.comp (algebraMap (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) ρ.Red)) (N : AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) := by
            rw [map_natCast C N]
            simp only [map_natCast]
          rw [hC]
          exact (Ne.isUnit hNCastNe).map _
        · rw [hMinorEq, hPiAux]
          intro h
          exact hFibre.2.2.2.1 E hE (by rw [← hPiPowNe]; exact h)
      regular := by
        intro x α hα
        obtain ⟨k', f, E, hf, -, hdvd⟩ := T.hDeltaDivisors α
        let φ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →+* AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p :=
          (x : (F.toProductCompatibility2 ρ).Red →+* AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p).comp (ρ.red.comp (Ideal.Quotient.mk T.cone.I))
        have hΔ : φ (T.cone.Δ α) ≠ 0 := hα
        refine ⟨hreg _ _ (hF.denEquiv.symm k') ?_, hF.frameEquiv2.symm ⟨f, hf⟩, ?_⟩
        · rw [hF.den_eq, Equiv.apply_symm_apply]
          change φ (C (N : ℤ) * T.ch k') ≠ 0
          rw [map_mul]
          refine mul_ne_zero ?_ (ne_zero_of_dvd_ne_zero hΔ
            (map_dvd φ (dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) hdvd)))
          rw [map_natCast C N, map_natCast]
          exact hNCastNe
        · rw [show (F.toProductCompatibility2 ρ).jacobian = F.jacobian from rfl, hF.jacobianEq, Equiv.apply_symm_apply]
          exact ne_zero_of_dvd_ne_zero hΔ (map_dvd φ (dvd_trans (dvd_mul_left _ _) hdvd)) }
  · have hd : 2 ≤ thetaFrameExponent g := by unfold thetaFrameExponent; omega
    have hgd : 2 ≤ g * thetaFrameExponent g := le_trans hd (Nat.le_mul_of_pos_left _ hg)
    simp only [SlotRelation.ProductCompatibility.lossWeight, ScaledDerivationSetup.toProductCompatibility2, hF.degreeEq, hF.leftInv,
      hF.rightInv]
    push_cast [Nat.cast_sub hgd, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hg.ne')]
    ring

end ThetaConeRealization

theorem exists_lattice_theta_cone (hC : EventualThetaConeRealization) (hF : eventualThetaJacobianProperties) (hA : atlasExistenceStatement)
    (hS : AlgebraicTools.EventualCechLiftOfFlat) : ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
      ∃ (𝒞 : Cone) (b : ℕ), 𝒞.HasThetaFrameRealization g M ∧ 𝒞.hasSeparableRootPresentations g (g * thetaFrameExponent g - 2) b := by
  intro g hg
  obtain ⟨M₁, hM₁⟩ := hC g hg
  obtain ⟨M₂, hM₂⟩ := hF g
  refine ⟨4 * (M₁ + M₂ + 1), by positivity, fun M hM hdvd => ?_⟩
  have hle : 4 * (M₁ + M₂ + 1) ≤ M := Nat.le_of_dvd hM hdvd
  have h4 : 4 ∣ M := dvd_trans (dvd_mul_right 4 _) hdvd
  obtain ⟨T⟩ := hM₁ M hM (by omega) h4
  have ht := (hM₂ M hM (by omega) h4).2.1
  obtain ⟨b, hb⟩ := T.exists_cone_weight_offset hA hS (by omega) hM (dvd_trans (by norm_num) h4) ht
  exact ⟨T.cone, b, T.is_lattice_theta, hb⟩

end ArithmeticCore.AbelianHeights2
