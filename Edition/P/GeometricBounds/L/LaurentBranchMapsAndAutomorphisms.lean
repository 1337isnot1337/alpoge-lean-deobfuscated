/- Reading edition
Transports Laurent branches along coefficient maps and leading coefficient scaling
automorphisms, tracking the branch algebra and the constant term of the differential
factor.
-/

import P.GeometricBounds.L.LaurentDerivativeChainRule
import P.GeometricBounds.P.PlaneCoordinateSubalgebraInvariance

noncomputable section

open MvPolynomial Matrix
open scoped LaurentSeries
open HahnSeries (single)

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.LaurentBranchTransport
open Genus2

variable {R : Type} [CommRing R]

private lemma coeff_derivative8 (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
    Ring.choose_one_right, zsmul_eq_mul]

private lemma coeff_mul_eq_zero_of_neg {x y : R⸨X⸩} (hx : ∀ m < 0, x.coeff m = 0)
    (hy : ∀ m < 0, y.coeff m = 0) : ∀ m < 0, (x * y).coeff m = 0 := by
  intro m hm
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun pairIdx12 hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h : pairIdx12.1 < 0
  · rw [hx _ h, zero_mul]
  · rw [hy pairIdx12.2 (by omega), mul_zero]

private lemma coeff_zero_mul_of_nonnegative_support {x y : R⸨X⸩} (hx : ∀ m < 0, x.coeff m = 0)
    (hy : ∀ m < 0, y.coeff m = 0) : (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  rw [HahnSeries.coeff_mul, Finset.sum_eq_single ((0 : ℤ), (0 : ℤ))]
  · intro pairIdx12 hij hPair
    rw [Finset.mem_antidiagonal] at hij
    by_cases h : pairIdx12.1 < 0
    · rw [hx _ h, zero_mul]
    · by_cases h' : pairIdx12.2 < 0
      · rw [hy _ h', mul_zero]
      · exact absurd (Prod.ext (by omega) (by omega)) hPair
  · intro h
    by_cases hx0 : x.coeff 0 = 0
    · rw [hx0, zero_mul]
    by_cases hy0 : y.coeff 0 = 0
    · rw [hy0, mul_zero]
    exact absurd (Finset.mem_antidiagonal.mpr (by simp [hx0, hy0])) h

private def mapRingHom2 {R' : Type} [CommRing R'] (φ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map φ
  map_one' := by
    ext n
    rw [HahnSeries.map_coeff]
    by_cases hn : n = 0 <;> simp [hn, HahnSeries.coeff_one]
  map_mul' x y := by
    have e : ∀ z : R⸨X⸩, z.map φ = z.map (φ : R →ₙ+* R') := fun z => by ext; rfl
    rw [e (x * y), e x, e y]
    exact HahnSeries.map_mul _
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private lemma coeff_map_ring_hom {R' : Type} [CommRing R'] (φ : R →+* R') (y : R⸨X⸩) (n : ℤ) :
    (mapRingHom2 φ y).coeff n = φ (y.coeff n) := rfl

private lemma hahn_map_eq_laurentMap {R' : Type} [CommRing R'] (φ : R →+* R') (y : R⸨X⸩) :
    y.map φ = mapRingHom2 φ y := rfl

private lemma derivative_laurentMap {R' : Type} [CommRing R'] (φ : R →+* R') (y : R⸨X⸩) :
    LaurentSeries.derivative R' (mapRingHom2 φ y) = mapRingHom2 φ (LaurentSeries.derivative R y) := by
  ext n
  rw [coeff_derivative8, coeff_map_ring_hom, coeff_map_ring_hom, coeff_derivative8, map_mul, map_intCast]

private lemma aeval_map_laurentMap {R' : Type} [CommRing R'] (φ : R →+* R') {σ : Type}
    (v : σ → R⸨X⸩) (P : MvPolynomial σ R) :
    aeval (fun i => mapRingHom2 φ (v i)) (map φ P) = mapRingHom2 φ (aeval v P) := by
  rw [aeval_def, aeval_def, eval₂_map, eval₂_comp_left]
  congr 1
  ext r n
  rw [RingHom.comp_apply, RingHom.comp_apply, coeff_map_ring_hom, Genus2.algebraMap_eq_single_zero,
    Genus2.algebraMap_eq_single_zero, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

theorem laurent_branch_map {G : CoordDual R} {x : Fin 3 → R} {X : Fin 3 → R⸨X⸩} {ρ : R⸨X⸩} (h : IsLaurentParametrization2 G x X ρ)
    (R' : Type) [CommRing R'] (φ : R →+* R') :
    IsLaurentParametrization2 (map φ G) (φ ∘ x) (fun i => (X i).map φ) (ρ.map φ) := by
  obtain ⟨h0, hc, hρ, hu, hRest27⟩ := h
  have e : ∀ y : R⸨X⸩, y.map φ = mapRingHom2 φ y := hahn_map_eq_laurentMap φ
  refine ⟨?_, fun i => ⟨by simp [(hc i).1], fun n hn => by simp [(hc i).2 n hn]⟩,
    fun n hn => by simp [hρ n hn], by simpa using hu.map φ, ?_⟩
  · simp only [e]
    rw [aeval_map_laurentMap, h0, map_zero]
  · have hg : ∀ j, evalGradient (map φ G) (fun i => mapRingHom2 φ (X i)) j = mapRingHom2 φ (evalGradient G X j) := by
      intro j
      simp only [evalGradient, pderiv_map]
      exact aeval_map_laurentMap φ X _
    have hd : ∀ i, LaurentSeries.derivative R' (mapRingHom2 φ (X i)) =
        mapRingHom2 φ (LaurentSeries.derivative R (X i)) := fun i => derivative_laurentMap φ (X i)
    simp only [e]
    funext j
    have hj := congrArg (mapRingHom2 φ) (congrFun hRest27 j)
    fin_cases j <;> simpa [cross_apply, hg, hd, map_sub, map_mul] using hj

private lemma alg_hom_aeval2 {σ : Type} (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) (v : σ → R⸨X⸩) (P : MvPolynomial σ R) :
    Φ (aeval v P) = aeval (fun i => Φ (v i)) P := by
  rw [aeval_def, aeval_def, ← AlgHom.coe_toRingHom, eval₂_comp_left]
  congr 1
  ext r
  simp

theorem laurent_branch_leading_scaled_auto {G : CoordDual R} {x : Fin 3 → R} {X : Fin 3 → R⸨X⸩} {ρ : R⸨X⸩}
    (h : IsLaurentParametrization2 G x X ρ) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsLeadingScaledAuto μ Φ) :
    (regularSubalgebra3 X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = regularSubalgebra3 (Φ ∘ X) ∧
      ∃ ρ', IsLaurentParametrization2 G x (Φ ∘ X) ρ' ∧ ρ'.coeff 0 = μ * ρ.coeff 0 := by
  obtain ⟨h0, hc, hρ, hu, hRest27⟩ := h
  have hPrincipal : ∀ y : R⸨X⸩, (∀ m < 0, y.coeff m = 0) →
      (∀ m < 0, (Φ y).coeff m = 0) ∧ (Φ y).coeff 0 = y.coeff 0 := by
    intro y hy
    obtain ⟨h1, h2⟩ := hΦ 0 y hy
    exact ⟨h1, by rw [h2]; simp⟩
  refine ⟨PlaneCoordinateAlgebra.map_subalgebra_of_coeff_zero_eq X Φ fun i => (hPrincipal _ (hc i).2).2, ?_⟩
  set t := Φ (single 1 1) with ht
  have hOne := hΦ 1 (single 1 1) (fun m hm => by rw [HahnSeries.coeff_single_of_ne (by omega)])
  have hdt : ∀ m < 0, (LaurentSeries.derivative R t).coeff m = 0 := fun m hm => by
    rw [coeff_derivative8, hOne.1 (m + 1) (by omega), mul_zero]
  have hDerivCoeff : (LaurentSeries.derivative R t).coeff 0 = μ := by
    rw [coeff_derivative8, zero_add, hOne.2]
    simp
  obtain ⟨hFirst, hSecond⟩ := hPrincipal ρ hρ
  have hCoeffZero : (Φ ρ * LaurentSeries.derivative R t).coeff 0 = μ * ρ.coeff 0 := by
    rw [coeff_zero_mul_of_nonnegative_support hFirst hdt, hSecond, hDerivCoeff, mul_comm]
  have hg : ∀ j, evalGradient G (Φ ∘ X) j = Φ (evalGradient G X j) := fun j => by
    simp only [evalGradient]
    exact (alg_hom_aeval2 (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) X _).symm
  have hd : ∀ i, LaurentSeries.derivative R (Φ (X i)) =
      Φ (LaurentSeries.derivative R (X i)) * LaurentSeries.derivative R t := fun i =>
    ArithmeticCore.MilnorWood2.PlaneCurveHeights.setup8.LaurentBranchProperties.LaurentDerivativeChainRule.derivative_leading_scaled_auto hΦ (X i)
  refine ⟨Φ ρ * LaurentSeries.derivative R t, ⟨?_, fun i => ⟨?_, ?_⟩,
    coeff_mul_eq_zero_of_neg hFirst hdt, ?_, ?_⟩, hCoeffZero⟩
  · have := alg_hom_aeval2 (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) X G
    rw [h0, map_zero] at this
    exact this.symm
  · exact (hPrincipal _ (hc i).2).2.trans (hc i).1
  · exact (hPrincipal _ (hc i).2).1
  · rw [hCoeffZero]
    exact μ.isUnit.mul hu
  · funext j
    have hj := congrArg Φ (congrFun hRest27 j)
    fin_cases j <;>
    · simp only [cross_apply, Pi.smul_apply, smul_eq_mul, hg, hd, Function.comp_apply] at hj ⊢
      simp only [map_sub, map_mul, Fin.reduceFinMk, Matrix.cons_val, Fin.isValue] at hj ⊢
      linear_combination LaurentSeries.derivative R t * hj

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.LaurentBranchTransport
