/- Reading edition
Combines a bounded frame lift with growth hypotheses to show the cone satisfies an
explicit bound in terms of rank, elimination bound and level parameters.
-/

module
public import P.AbelianHeights.L.LargePrimeFrobeniusReduction
public import P.AbelianHeights.C.ConeRegularFunctionPrimeBounds
public import P.AbelianHeights.L.LatticeThetaConeExistencePart2
public import P.AbelianHeights.M.MainFlatnessTheoremAssembly

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization

open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 ArithmeticCore.AbelianHeights2 Fintype
open scoped Nat TensorProduct

variable {g M : ℕ}

theorem cone_bound_of_frame_lift {G : ℕ → ℕ} (hG : Good G) (hT : IsAdmissibleGrowth G) {s : ℕ} (T : ThetaConeRealization g M)
    (hs : BoundedConeDatum T s) (hg : 0 < g) {N : ℕ}
    (hN : 0 < N) (hN₀ : T.N₀ ∣ N) (hDvd31 : N ∣ (G s)!) {F : ScaledDerivationSetup T.cone.CoordinateRing3 (ThetaFiberFractionField g) g}
    (hF : T.ThetaFramePresentation N F) (hCoordTheta : ∀ a, ∃ c, F.coord a = fiberTheta M c) (hcard : card F.Source2 ≤ s) :
    T.cone.hasSeparableRootAtlases g (g * thetaFrameExponent g - 2) ((g + F.rank) * (F.orderBound4 + 2 + (g - 1)))
      (max (badLocusFactorialBound G s N F.badLocus) (max T.N₀ N)) := by
  classical
  have hMain := exists_frobenius_reduction_large_prime hG hT T hs hN hN₀ hDvd31 hF hCoordTheta hcard
  refine ⟨T.root, T.Φ, T.hRootWeightZero, T.hPhiMonic, T.hReduction13, ?_⟩
  intro p _ hp
  have hpp : p.Prime := Fact.out
  have hp₀ : badLocusFactorialBound G s N F.badLocus < p := lt_of_le_of_lt (le_max_left _ _) hp
  have hNotDvdNZero : ¬p ∣ T.N₀ := fun h => by
    have := Nat.le_of_dvd T.hNPos17 h
    have := le_max_left T.N₀ N
    have := le_max_right (badLocusFactorialBound G s N F.badLocus) (max T.N₀ N)
    omega
  have hNotDvdN : ¬p ∣ N := fun h => by
    have := Nat.le_of_dvd hN h
    have := le_max_right T.N₀ N
    have := le_max_right (badLocusFactorialBound G s N F.badLocus) (max T.N₀ N)
    omega
  refine ⟨?_, fun ω hω => ?_⟩
  · have := (T.hPhiSeparable p hpp hNotDvdNZero).map (f := algebraMap (ZMod p) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p))
    rwa [Polynomial.map_map, RingHom.ext_int ((algebraMap (ZMod p) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)).comp
      (Int.castRingHom (ZMod p))) (Int.castRingHom _)] at this
  obtain ⟨ρ, π, hPiSurj, hPiPowNe, hPiAux, hAevalEq⟩ := hMain p hpp hp₀ (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) ω hω
  obtain ⟨𝒜, hcov, hreg⟩ :=
    LogChartPatching.main_flatness_holds T.cone.CoordinateRing3 (ThetaFiberFractionField g) g hg F _ ρ ⟨hF.denEquiv.symm T.k₁⟩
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
        intro ψ hψ
        have hW : T.cone.W ψ ∈ T.cone.I := by
          by_contra h
          exact hψ ⟨_, congrArg Subtype.val (hF.frameEquiv2.apply_symm_apply ⟨ψ, h⟩)⟩
        have : map (Int.castRingHom (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)) (T.cone.W ψ) ∈ RingHom.ker π := by
          rw [hPiPowNe]
          exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hW)
        exact (RingHom.mem_ker).1 this
      covers := by
        intro A _ x α hα
        change IsUnit (x (ρ.red (T.cone.coordinateClass (T.cone.Δ α)))) at hα
        obtain ⟨k', f, E, -, hE, hdvd⟩ := T.hDeltaDivisors α
        let ψ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →+* A :=
          x.comp (ρ.red.comp (Ideal.Quotient.mk T.cone.I))
        have hMinorEq : F.minor (hF.minorIndexEquiv.symm ∘ E) = T.cone.coordinateClass (T.D E) := by
          rw [hF.minorEq]
          congr 2
          funext i
          simp
        refine hcov A x (hF.denEquiv.symm k') (hF.minorIndexEquiv.symm ∘ E) ?_ ?_
        · rw [hMinorEq, hF.den_eq, Equiv.apply_symm_apply]
          change IsUnit (ψ (C (N : ℤ) * T.ch k' * T.D E))
          rw [mul_assoc, map_mul]
          refine IsUnit.mul ?_ (isUnit_of_dvd_unit (map_dvd ψ (dvd_trans (dvd_mul_right _ _) hdvd)) hα)
          have hC : ψ (C (N : ℤ)) = (x.comp (algebraMap (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) ρ.Red)) (N : AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) := by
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
        let ψ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →+* AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p :=
          (x : (F.toProductCompatibility2 ρ).Red →+* AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p).comp (ρ.red.comp (Ideal.Quotient.mk T.cone.I))
        have hΔ : ψ (T.cone.Δ α) ≠ 0 := hα
        refine ⟨hreg _ _ (hF.denEquiv.symm k') ?_, hF.frameEquiv2.symm ⟨f, hf⟩, ?_⟩
        · rw [hF.den_eq, Equiv.apply_symm_apply]
          change ψ (C (N : ℤ) * T.ch k') ≠ 0
          rw [map_mul]
          refine mul_ne_zero ?_ (ne_zero_of_dvd_ne_zero hΔ
            (map_dvd ψ (dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) hdvd)))
          rw [map_natCast C N, map_natCast]
          exact hNCastNe
        · rw [show (F.toProductCompatibility2 ρ).jacobian = F.jacobian from rfl, hF.jacobianEq, Equiv.apply_symm_apply]
          exact ne_zero_of_dvd_ne_zero hΔ (map_dvd ψ (dvd_trans (dvd_mul_left _ _) hdvd)) }
  · have hd : 2 ≤ thetaFrameExponent g := by unfold thetaFrameExponent; omega
    have hgd : 2 ≤ g * thetaFrameExponent g := le_trans hd (Nat.le_mul_of_pos_left _ hg)
    simp only [SlotRelation.ProductCompatibility.lossWeight, ScaledDerivationSetup.toProductCompatibility2, hF.degreeEq, hF.leftInv,
      hF.rightInv]
    push_cast [Nat.cast_sub hgd, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hg.ne')]
    ring

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
