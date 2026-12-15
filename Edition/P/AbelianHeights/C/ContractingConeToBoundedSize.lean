/- Reading edition
Shows a reduced cone built from bounded generators keeps the prime-reduction condition,
then proves bounded growth descent by replacing a cone with one of size bounded by an
explicit power of two.
-/

module
public import P.AbelianHeights.C.ConeIdealRefinement
public import P.AbelianHeights.C.ConeEnlargementAndPrimeThresholds

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
open MvPolynomial ArithmeticCore.V.Vojta Fintype

variable {g M s : ℕ} (T : ThetaConeRealization g M) (f : Fin s → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)
  (Δ : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)
  (hf : ∀ j, ∃ d, (f j).IsWeightedHomogeneous T.cone.lossWeight d)
  (hq : ∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f))
  (hEqnMem4 : ∀ α i, T.cone.eqn α i ∈ Set.range f)
  (hΔ : ∀ α, ∃ n : ℕ, n ≠ 0 ∧ T.cone.Δ α = n • Δ α)
  (hDetDvd3 : ∀ α, (Matrix.of fun i j : T.cone.bound α =>
    pderiv (j : T.cone.θ ⊕ T.cone.η) (T.cone.eqn α i)).det ∣ Δ α)
  (hSpanTop7 : ∀ α j, Δ α * f j ∈ Ideal.span (Set.range (T.cone.eqn α)))

theorem reduced_cone_preserves_condition
    (hPowMemSpan2 : ∀ F ∈ T.cone.I, ∃ a : ℕ, s.factorial ^ a • F ∈ Ideal.span (Set.range f))
    (hn : ∀ α, ∃ n a : ℕ, n ∣ s.factorial ^ a ∧ T.cone.Δ α = n • Δ α) {e b p₀ : ℕ} (hs : s ≤ p₀)
    (h : T.cone.RegularFunctionsWithPrimeBound g e b fun _ => p₀) :
    (refinedCone T f Δ hf hq hEqnMem4 hΔ hDetDvd3 hSpanTop7).RegularFunctionsWithPrimeBound g e b fun _ => p₀ := by
  intro d p _ hp x hx
  have hps : ¬ p ∣ s.factorial := fun hdvd =>
    absurd ((Nat.Prime.dvd_factorial (Fact.out : p.Prime)).mp hdvd) (not_le.mpr (hs.trans_lt hp))
  have hAlgebraUniv : ∀ (S : Type) [CommRing S] [Algebra (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) S]
      (y : AuxiliaryTheory.CoordinateModels.WittPolynomials.CoordinateFamily p (T.cone.θ ⊕ T.cone.η) S),
      (refinedCone T f Δ hf hq hEqnMem4 hΔ hDetDvd3 hSpanTop7).IsPoint2 y → T.cone.IsPoint2 y := by
    intro S _ _ y ⟨hy, α, hα⟩
    refine ⟨fun F hF => ?_, α, ?_⟩
    · obtain ⟨a, ha⟩ := hPowMemSpan2 F hF
      refine WittVectors2.witt_aeval_eq_zero_of_pow_mul_mem (N := s.factorial) (n := a) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) hps hy ?_
      show (s.factorial : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) ^ a * F ∈ Ideal.span (Set.range f)
      rwa [← Nat.cast_pow, ← nsmul_eq_mul]
    · obtain ⟨n, a, hna, he⟩ := hn α
      have hpn : ¬ p ∣ n := fun hdvd =>
        hps ((Nat.Prime.prime (Fact.out : p.Prime)).dvd_of_dvd_pow (hdvd.trans hna))
      have hu := (WittVectors2.is_unit_witt_nat_cast_of_not_dvd (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) S hpn).map
        (WittVector.constantCoeff (p := p) (R := S))
      rw [he, nsmul_eq_mul, map_mul, map_natCast, ← WittVector.constantCoeff_apply, map_mul]
      rw [← WittVector.constantCoeff_apply] at hα
      exact hu.mul hα
  obtain ⟨P, hMonicRelation, hPairingNeZero, hDistEq⟩ := h d p hp x fun j => hAlgebraUniv _ _ (hx j)
  exact ⟨P, hMonicRelation, hPairingNeZero, fun S _ _ y hy => hDistEq S y (hAlgebraUniv S y hy)⟩

theorem bounded_growth_parameter_descent : ConeConstruction := by
  intro g M s T e b p₀ hT hs h
  obtain ⟨f, hf, hPowMemSpan2, hqb, hch⟩ := hT.toChartAtlas
  have hRootData := fun α => (hch α).2
  choose n Δ hna hAlphaFact hDeltaBounded2 hDetDvd3 hSpanTop7 using hRootData
  have hq : ∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f) :=
    fun y => (hqb y).imp fun _ h => ⟨h.1, h.2.2⟩
  have hΔ : ∀ α, ∃ n : ℕ, n ≠ 0 ∧ T.cone.Δ α = n • Δ α :=
    fun α => ⟨n α, (hna α).elim fun a ha => ne_zero_of_dvd_ne_zero
      (pow_ne_zero a (Nat.factorial_ne_zero s)) ha, hAlphaFact α⟩
  exact ⟨refinedCone T f Δ (fun j => (hf j).2.2) hq (fun α => (hch α).1) hΔ hDetDvd3 hSpanTop7,
    refinedCone_isLatticeTheta T f Δ _ hq _ hΔ hDetDvd3 hSpanTop7 fun j => (hf j).1,
    refinedCone_bounded T f Δ _ hq _ hΔ hDetDvd3 hSpanTop7 hT (fun j => (hf j).2.1) hDeltaBounded2 hqb,
    reduced_cone_preserves_condition T f Δ _ hq _ hΔ hDetDvd3 hSpanTop7 hPowMemSpan2
      (fun α => (hna α).elim fun a ha => ⟨n α, a, ha, hAlphaFact α⟩) hs h⟩

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
