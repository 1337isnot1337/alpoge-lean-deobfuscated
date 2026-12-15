/- Reading edition
Combines atlas data, auxiliary constructions and polynomial data existence to prove the
column exchange lift statement under the growth function lifting hypothesis.
-/

module
public import P.AbelianHeights.T.ThetaConeIngredientInterfaces
public import P.AbelianHeights.L.LargePrimeFrobeniusReduction
public import P.AbelianHeights.G.GrowthFunctionElementaryBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.AbelianHeights2 Fintype CyclotomicSpecialization
open scoped Nat

public theorem columnExchangeLift_holds : ColumnExchangeLift := by
  classical
  intro hCoverData hAuxConstruction hPolyData G G' hGLePow hT hProductLe g M s T R U hGood hs hR hU
  obtain ⟨N, F, ι, hN₀, hNBound, hBadCard, hrank, hCorrelation, hcard, hCoord, ⟨hF⟩, hFamilyData⟩ :=
    hProductLe g M s T R U hGood hs hR hU
  obtain ⟨hg2, -⟩ := hGood
  have hg : 0 < g := by omega
  have hN : 0 < N := Nat.pos_of_dvd_of_pos hNBound (Nat.factorial_pos _)
  have hgs : g ≤ s := by have := hs.level; omega
  have hb := CyclotomicSpecialization.lift_bounds_combined hGLePow hgs hNBound hBadCard hrank hCorrelation hN₀
  obtain ⟨b, hBDef⟩ : ∃ b, b = (F.rank + 1) * (F.orderBound4 + 2 + (g - 1)) := ⟨_, rfl⟩
  have hBLe : b ≤ (g + F.rank) * (F.orderBound4 + 2 + (g - 1)) := by
    rw [hBDef]; exact Nat.mul_le_mul_right _ (by omega)
  have hsG : s ≤ G' s := (Nat.le_mul_self s).trans ((Nat.le_add_left _ _).trans ((le_max_right _ _).trans hb.2))
  have hp₁ : max (CyclotomicSpecialization.badLocusFactorialBound G s N F.badLocus) (max T.N₀ N) ≤ G' s := (le_max_left _ _).trans hb.2
  refine ⟨b, hBLe.trans hb.1, hPolyData _ g _ b (G' s) ?_⟩
  refine ⟨T.root, T.Φ, T.hRootWeightZero, T.hPhiMonic, T.hReduction13, ?_⟩
  intro p _ hp
  have hpp : p.Prime := Fact.out
  have hps : s < p := lt_of_le_of_lt hsG hp
  have hp₀ : CyclotomicSpecialization.badLocusFactorialBound G s N F.badLocus < p := lt_of_le_of_lt ((le_max_left _ _).trans hp₁) hp
  have hNotDvdNZero : ¬p ∣ T.N₀ := fun h => by
    have := Nat.le_of_dvd T.hNPos17 h
    have := (le_max_left T.N₀ N).trans ((le_max_right (CyclotomicSpecialization.badLocusFactorialBound G s N F.badLocus) _).trans hp₁)
    omega
  have hNotDvdN : ¬p ∣ N := fun h => by
    have := Nat.le_of_dvd hN h
    have := (le_max_right T.N₀ N).trans ((le_max_right (CyclotomicSpecialization.badLocusFactorialBound G s N F.badLocus) _).trans hp₁)
    omega
  refine ⟨fun α => ?_, ?_, fun ω hω => ?_⟩
  · obtain ⟨-, n, a, hn, hΔ⟩ := hU α
    refine ⟨n, fun hpn => ?_, hΔ⟩
    have := (Nat.Prime.dvd_factorial hpp).1 (hpp.dvd_of_dvd_pow (hpn.trans hn))
    omega
  · have := (T.hPhiSeparable p hpp hNotDvdNZero).map (f := algebraMap (ZMod p) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p))
    rwa [Polynomial.map_map, RingHom.ext_int ((algebraMap (ZMod p) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)).comp
      (Int.castRingHom (ZMod p))) (Int.castRingHom _)] at this
  obtain ⟨ρ, π, hPiSurj, hPiPowNe, hPiAux, hAevalEq⟩ := CyclotomicSpecialization.exists_frobenius_reduction_large_prime hGLePow.1 hT T hs hN hN₀ hNBound hF hCoord
    hcard p hpp hp₀ (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) ω hω
  obtain ⟨𝒜, ⟨hCover⟩, hcov, hreg⟩ := hCoverData T.cone.CoordinateRing3 (ThetaFiberFractionField g) (thetaConeData T R U).E T.cone.θ g hg F ι
    ((thetaConeData T R U).indeterminateValues2 rfl (Ideal.Quotient.mk T.cone.I)) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) ρ
    ⟨hF.denEquiv.symm T.k₁⟩ hFamilyData
  have hFibre := T.fibre p hpp hNotDvdNZero (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) ω hω
  have hNCastNe : ((N : ℕ) : AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff _ p]
    exact hNotDvdN
  let coneDatum : T.cone.ReducedPresentation (T.cone.rootIdeal T.root ω) 𝒜 :=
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
  have hp2 : p ≠ 2 := by omega
  have hRankIdentity : (F.toProductCompatibility2 ρ).rank * (F.toProductCompatibility2 ρ).offset6 + ((F.toProductCompatibility2 ρ).rank + 1) * (F.toProductCompatibility2 ρ).orderBound4 =
      (b : ℤ) := by
    simp only [ScaledDerivationSetup.toProductCompatibility2, hF.degreeEq, hF.leftInv, hBDef]
    push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hg.ne')]
    ring
  obtain ⟨ℒ, P₀, P, hcol⟩ := hAuxConstruction p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) _ _ (F.toProductCompatibility2 ρ) 𝒜 _ b hp2 hCover hRankIdentity
  refine ⟨F.toProductCompatibility2 ρ, 𝒜, coneDatum, rfl, ℒ, P₀, P, ?_, hcol⟩
  change F.degree6 = T.cone.k₁
  rw [hF.rightInv, T.k₁_eq]

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
