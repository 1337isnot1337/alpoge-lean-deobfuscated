/- Reading edition
Shows that enlarging a cone ideal preserves weight-zero degree bounds and transfers Witt
polynomial existence back to the original cone under power divisibility hypotheses.
-/

module
public import P.AbelianHeights.C.ConeRegularFunctionPrimeBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

structure Cone.Enlargement (𝒞 : Cone) where
  I : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)
  le : 𝒞.I ≤ I
  blockOfSubmodules : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent 𝒞.lossWeight m G ∈ I
  Δ : 𝒞.A → MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ
  homogeneous : ∀ α, ∃ m, (Δ α).IsWeightedHomogeneous 𝒞.lossWeight m
  dvd : ∀ α, 𝒞.Δ α ∣ Δ α
  span : ∀ α, ∀ G ∈ I, Δ α * G ∈ Ideal.span (Set.range (𝒞.eqn α))

def Cone.Enlargement.cone2 {𝒞 : Cone} (E : 𝒞.Enlargement) : Cone :=
  { 𝒞 with
    I := E.I
    blockOfSubmodules := E.blockOfSubmodules
    integral := fun y => (𝒞.integral y).imp fun _ h => ⟨h.1, E.le h.2⟩
    genMem := fun α i => E.le (𝒞.genMem α i)
    Δ := E.Δ
    homogeneous2 := E.homogeneous
    dvd2 := fun α => (𝒞.dvd2 α).trans (E.dvd α)
    span := E.span }

def Cone.scaleChartFactors (𝒞 : Cone) (N : ℤ) : 𝒞.Enlargement where
  I := 𝒞.I
  le := le_rfl
  blockOfSubmodules := 𝒞.blockOfSubmodules
  Δ α := C N * 𝒞.Δ α
  homogeneous α := (𝒞.homogeneous2 α).imp fun _ h => h.C_mul N
  dvd _ := dvd_mul_left _ _
  span α G hG := by
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ _ (𝒞.span α G hG)

namespace WittVectors2

theorem is_unit_witt_nat_cast_of_not_dvd {p : ℕ} [Fact p.Prime] (k S : Type) [Field k] [CharP k p]
    [CommRing S] [Algebra k S] {N : ℕ} (hN : ¬ p ∣ N) : IsUnit (N : WittVector p S) := by
  have h : IsUnit (N : WittVector p k) := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, map_natCast]
    exact mt (CharP.cast_eq_zero_iff k p N).mp hN
  simpa using h.map (WittVector.map (algebraMap k S))

theorem witt_aeval_eq_zero_of_pow_mul_mem {p : ℕ} [Fact p.Prime] (k : Type) {S σ : Type} [Field k]
    [CharP k p] [CommRing S] [Algebra k S] {N n : ℕ} (hN : ¬ p ∣ N)
    {J : Ideal (MvPolynomial σ ℤ)} {y : CoordinateFamily p σ S} (hy : ∀ G ∈ J, aeval y G = 0)
    {G : MvPolynomial σ ℤ} (hG : (N : MvPolynomial σ ℤ) ^ n * G ∈ J) : aeval y G = 0 := by
  have h := hy _ hG
  rw [map_mul, map_pow, map_natCast] at h
  exact ((is_unit_witt_nat_cast_of_not_dvd k S hN).pow n).mul_right_eq_zero.mp h

theorem weight_zero_bound_of_enlargement {𝒞 : Cone} (E : 𝒞.Enlargement) {c : ℕ}
    (h : 𝒞.hasWeightZeroDegreeBound c) : E.cone2.hasWeightZeroDegreeBound c := by
  obtain ⟨q, hq, hsum⟩ := h
  exact ⟨q, fun y hy => ⟨(hq y hy).1, E.le (hq y hy).2⟩, hsum⟩

theorem descend_witt_bound_of_enlargement {𝒞 : Cone} (E : 𝒞.Enlargement) {N : ℕ} (hN : 0 < N)
    (hPowMemSpan2 : ∀ G ∈ E.I, ∃ n : ℕ, (N : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) ^ n * G ∈ 𝒞.I)
    (hΔ : ∀ α, ∃ n : ℕ, E.Δ α ∣ ((N : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) * 𝒞.Δ α) ^ n) {g e b : ℕ}
    {p₀ : ℕ → ℕ} (h : E.cone2.RegularFunctionsWithPrimeBound g e b p₀) :
    𝒞.RegularFunctionsWithPrimeBound g e b fun d => max (p₀ d) N := by
  intro d p _ hp x hx
  have hpNotDvd : ¬ p ∣ N := fun hdvd =>
    absurd (Nat.le_of_dvd hN hdvd) ((le_max_right _ _).trans_lt hp).not_ge
  have hResidueSpec : ∀ (S : Type) [CommRing S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S]
      (y : CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) S), 𝒞.IsPoint2 y → E.cone2.IsPoint2 y := by
    intro S _ _ y ⟨hI, α, hα⟩
    refine ⟨fun G hG => (hPowMemSpan2 G hG).elim fun _ hn =>
      witt_aeval_eq_zero_of_pow_mul_mem (PrimeCoordinates.PrimeFieldClosure p) hpNotDvd hI hn, α, ?_⟩
    obtain ⟨n, hn⟩ := hΔ α
    have hdvd := map_dvd WittVector.constantCoeff (map_dvd (aeval y) hn)
    rw [map_pow, map_mul, map_natCast, map_pow, map_mul] at hdvd
    exact isUnit_of_dvd_unit hdvd
      ((((is_unit_witt_nat_cast_of_not_dvd (PrimeCoordinates.PrimeFieldClosure p) S hpNotDvd).map _).mul hα).pow n)
  obtain ⟨P, hRelation, hPairingNe, hDistEq⟩ := h d p ((le_max_left _ _).trans_lt hp) x
    fun j => hResidueSpec _ _ (hx j)
  exact ⟨P, hRelation, hPairingNe, fun S _ _ y hy => hDistEq S y (hResidueSpec S y hy)⟩

end WittVectors2

end ArithmeticCore.AbelianHeights2
