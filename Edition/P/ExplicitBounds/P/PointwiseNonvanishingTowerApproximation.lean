/- Reading edition
Uses polynomial remainders and weighted degree estimates to construct a bounded tower
approximation whose specified linear combination is nonzero at a curve point away from
discriminant zeros.
-/

import P.ExplicitBounds.T.TowerApproximationByDimensionCounting
import P.ExplicitBounds.T.TowerApproximationDerivationLaws
import P.ExplicitBounds.C.CurveTangentDerivationObstruction

noncomputable section
namespace ArithBounds.Curves2
open Polynomial

section
variable {K : Type} [Field K]

private theorem chart_eval_mod_by_monic_of_root {G : K[X][X]} {t0 s0 : K} (h0 : evalBivariate2 G t0 s0 = 0)
    (u : K[X][X]) : evalBivariate2 (u %ₘ G) t0 s0 = evalBivariate2 u t0 s0 := by
  conv_rhs => rw [← modByMonic_add_div u G]
  simp only [evalBivariate2, eval_add, eval_mul] at h0 ⊢
  rw [h0, zero_mul, add_zero]

private theorem CongruenceRelations.mod_by_monic {p : ℕ} {G b c : K[X][X]} {Δ : K[X]}
    {q qs lhsPoly R R' : K[X][X]} (h : CongruenceRelations p G b c Δ q qs lhsPoly R R') :
    CongruenceRelations p G b c Δ q qs lhsPoly (R %ₘ G) (R' %ₘ G) := by
  constructor
  · convert dvd_sub h.1 (dvd_modByMonic_sub R G) using 1
    ring
  · convert dvd_sub h.2 (dvd_modByMonic_sub R' G) using 1
    ring

private theorem exists_coeff_mod_decomposition (h : K[X]) (u : K[X][X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  classical
  have key (f : K[X] → K[X]) (hf : f 0 = 0) (i : ℕ) :
      (∑ j ∈ u.support, monomial j (f (u.coeff j))).coeff i = f (u.coeff i) := by
    simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hi
    · rfl
    · rw [not_not.mp hi, hf]
  refine ⟨∑ j ∈ u.support, monomial j (u.coeff j / h), _, ?_, key (· % h) (by simp)⟩
  ext1 i
  rw [coeff_add, coeff_C_mul, key (· / h) (by simp), key (· % h) (by simp)]
  exact (EuclideanDomain.div_add_mod _ _).symm

private theorem weight_bound_coeff_remainder {a N : ℕ} {h : K[X]} (hh : h ≠ 0) {u ρ : K[X][X]}
    (hu : u.natDegree < N) (hρ : ∀ i, ρ.coeff i = u.coeff i % h) :
    HasWeightedDegreeBound a (h.natDegree + a * N - a - 1) ρ := by
  intro i hi
  have hui : u.coeff i ≠ 0 := fun h0 => hi (by rw [hρ, h0, EuclideanDomain.zero_mod])
  have hISuccLeN : (i : ℤ) + 1 ≤ N := by exact_mod_cast (le_natDegree_of_ne_zero hui).trans_lt hu
  have hIndexWeightEq : ((ρ.coeff i).natDegree : ℤ) + 1 ≤ h.natDegree := by
    exact_mod_cast natDegree_lt_natDegree hi (hρ i ▸ degree_mod_lt _ hh)
  nlinarith [mul_le_mul_of_nonneg_left hISuccLeN (Int.natCast_nonneg a)]

private theorem exists_mul_eq_algebra_map_norm {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Free R S] [Module.Finite R S] (x : S) :
    ∃ y : S, x * y = algebraMap R S (Algebra.norm R x) := by
  classical
  let b := Module.Free.chooseBasis R S
  set χ := (Algebra.leftMulMatrix b x).charpoly
  have hχ : aeval x χ = 0 := by
    apply Algebra.leftMulMatrix_injective b
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  refine ⟨-((-1) ^ Fintype.card (Module.Free.ChooseBasisIndex R S) * aeval x χ.divX), ?_⟩
  have e := congrArg (aeval x) (X_mul_divX_add χ)
  rw [hχ, map_add, map_mul, aeval_X, aeval_C] at e
  rw [Algebra.norm_eq_matrix_det b, Matrix.det_eq_sign_charpoly_coeff]
  simp only [map_mul, map_pow, map_neg, map_one]
  linear_combination (-(-1 : S) ^ Fintype.card (Module.Free.ChooseBasisIndex R S)) * e

private theorem exists_nonzero_const_mod_mul {G H : K[X][X]} (hG : G.Monic) (hirr : Irreducible G)
    (hH : ¬ G ∣ H) : ∃ h : K[X], h ≠ 0 ∧ ∃ polyRep : K[X][X], G ∣ C h - H * polyRep := by
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hirr.prime
  let pb := AdjoinRoot.powerBasis' hG
  have : Module.Free K[X] (AdjoinRoot G) := Module.Free.of_basis pb.basis
  have : Module.Finite K[X] (AdjoinRoot G) := Module.Finite.of_basis pb.basis
  refine ⟨Algebra.norm K[X] (AdjoinRoot.mk G H), ?_, ?_⟩
  · rwa [Ne, Algebra.norm_eq_zero_iff, AdjoinRoot.mk_eq_zero]
  · obtain ⟨y, hy⟩ := exists_mul_eq_algebra_map_norm (R := K[X]) (AdjoinRoot.mk G H)
    obtain ⟨polyRep, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨polyRep, AdjoinRoot.mk_eq_mk.mp ?_⟩
    rw [map_mul, hy, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]

private theorem HasWeightedDegreeBound.curveTangentDerivative {a N : ℕ} {G u : K[X][X]} {n : ℤ}
    (hu : HasWeightedDegreeBound a n u) (hG : HasWeightedDegreeBound a (a * N) G) :
    HasWeightedDegreeBound a (n + a * N - a - 1) (curveTangentDerivative G u) :=
  HasWeightedDegreeBound.sub2 ((hG.derivative3.mul hu.inner_derivative_weight_bound).mono (by linarith))
    ((hG.inner_derivative_weight_bound.mul hu.derivative3).mono (by linarith))

private theorem weight_bound_mod_of_scaled_congr {a N : ℕ} {G Y Z : K[X][X]} {h : K[X]} {n : ℤ}
    (hG : G.Monic) (hN : G.natDegree = N) (hwG : HasWeightedDegreeBound a (a * N) G) (hh : h ≠ 0)
    (hd : G ∣ C h * Y - Z) (hDataZ : HasWeightedDegreeBound a n Z) : HasWeightedDegreeBound a (n - h.natDegree) (Y %ₘ G) := by
  have e : C h * (Y %ₘ G) = Z %ₘ G := by
    rw [← smul_eq_C_mul, ← smul_modByMonic, smul_eq_C_mul]
    exact modByMonic_eq_of_dvd_sub hG hd
  have hw := (HasWeightedDegreeBound.mod_by_monic_and_div_by_monic hG hN hwG hDataZ).1
  rw [← e] at hw
  exact (HasWeightedDegreeBound.const_mul_iff hh).mp (hw.mono (by linarith))

end

theorem exists_nonvanishing_tower_approx {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (hA : TowerCurveData p a N G b c Δ)
    (hp : 12 * a * N ^ 2 < p) {t0 s0 t1 : K} (hGEvalZero2 : evalBivariate2 G t0 s0 = 0) (hΔ : Δ.eval t0 ≠ 0) :
    ∃ q qs lhsPoly R R' : K[X][X], CongruenceRelations p G b c Δ q qs lhsPoly R R' ∧
      HasRemainderWeightBounds p a N (ceilDivFourN p N : ℤ) R R' ∧
      evalBivariate2 R t0 s0 + evalBivariate2 R' t0 s0 * t1 ≠ 0 := by
  obtain ⟨q, qs, lhsPoly, R, R', hrep, ⟨hRWeight, hInvMemR⟩, hR'⟩ := exists_bounded_tower_approximation2 hA hp
  have hOneLeA : (1 : ℤ) ≤ a := by exact_mod_cast hA.one_le
  have hN2 : (2 : ℤ) ≤ N := by exact_mod_cast hA.two_le
  have haN : (1 : ℤ) ≤ a * N - a := by nlinarith
  have hp1 : ((p - 1 : ℕ) : ℤ) + 1 = p := by have := (Fact.out : p.Prime).pos; omega
  have hk : ((ceilDivFourN p N + 2 * a * N : ℕ) : ℤ) =
      ceilDivFourN p N + 2 * a * N := by push_cast; ring
  rw [hk] at hRWeight hInvMemR
  have hPolyWeight : HasWeightedDegreeBound a ((p - 1 : ℕ) : ℤ) (innerXPowPred p : K[X][X]) := by
    have := HasWeightedDegreeBound.const_X_pow_mul_X_pow (K := K) (a := a) (p - 1) 0
    rwa [pow_zero, mul_one, mul_zero, add_zero] at this
  have hTransformedWeight := (hRWeight.curveTangentDerivative hA.hWeightG).sub2
    (((hA.hWeightG.derivative3.mul hPolyWeight).mul hInvMemR).mono (by linarith))
  have hInvTransform := hInvMemR.curveTangentDerivative hA.hWeightG
  have hRepTransform := hrep.curveTangentDerivative hA
  obtain ⟨h, hh, polyRep, hHs⟩ := exists_nonzero_const_mod_mul hA.monic hA.irreducible
    (not_dvd_tangent_quotient_obstruction hA hp hR')
  have hGNeOne : G ≠ 1 := fun e => by
    have h1 := hA.natDegree_eq
    rw [e, natDegree_one] at h1
    have := hA.two_le
    omega
  have hIndexWeightEq (u : K[X][X]) : (u %ₘ G).natDegree < N :=
    hA.natDegree_eq ▸ natDegree_modByMonic_lt u hA.monic hGNeOne
  obtain ⟨m1, rho, hA1, hRhoBound⟩ :=
    exists_coeff_mod_decomposition h ((C (Δ ^ p) * polyRep * R') %ₘ G)
  obtain ⟨mSecond, rhoSecond, hA2, hRhoSecondBound⟩ :=
    exists_coeff_mod_decomposition h ((-(C (Δ ^ p) * polyRep * curveTangentDerivative G R')) %ₘ G)
  have hRhoEstimate2 := weight_bound_coeff_remainder (a := a) hh (hIndexWeightEq _) hRhoBound
  have hRhoSecondEstimate := weight_bound_coeff_remainder (a := a) hh (hIndexWeightEq _) hRhoSecondBound
  have d1 : G ∣ C h * m1 + rho - C (Δ ^ p) * polyRep * R' := hA1 ▸ dvd_modByMonic_sub _ _
  have d2 : G ∣ C h * mSecond + rhoSecond + C (Δ ^ p) * polyRep * curveTangentDerivative G R' := by
    simpa only [hA2, sub_neg_eq_add] using dvd_modByMonic_sub
      (-(C (Δ ^ p) * polyRep * curveTangentDerivative G R')) G
  have hCombinedRep := ((tower_approximation_one.add (hRepTransform.mul_left2 (-m1))).add (hrep.mul_left2 (-mSecond))).mod_by_monic
  set adjustedR := curveTangentDerivative G R - derivative G * innerXPowPred p * R'
  have dX : G ∣ C h * (C (Δ ^ p) + -m1 * adjustedR + -mSecond * R) - (rho * adjustedR + rhoSecond * R) := by
    convert dvd_sub (dvd_sub (dvd_mul_of_dvd_right hHs (C (Δ ^ p)))
      (dvd_mul_of_dvd_right d1 adjustedR)) (dvd_mul_of_dvd_right d2 R) using 1
    ring
  have hDvdSecondRelation : G ∣ C h * (0 + -m1 * curveTangentDerivative G R' + -mSecond * R') -
      (rho * curveTangentDerivative G R' + rhoSecond * R') := by
    convert dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right d1 (curveTangentDerivative G R')))
      (dvd_mul_of_dvd_right d2 R') using 1
    ring
  have hXRelation := weight_bound_mod_of_scaled_congr hA.monic hA.natDegree_eq hA.hWeightG hh dX
    ((hRhoEstimate2.mul hTransformedWeight).add ((hRhoSecondEstimate.mul hRWeight).mono (by linarith)))
  have hSecondRelation := weight_bound_mod_of_scaled_congr hA.monic hA.natDegree_eq hA.hWeightG hh hDvdSecondRelation
    ((hRhoEstimate2.mul hInvTransform).add ((hRhoSecondEstimate.mul hInvMemR).mono (by linarith)))
  by_cases hWitness : evalBivariate2 R t0 s0 + evalBivariate2 R' t0 s0 * t1 = 0
  swap
  · exact ⟨q, qs, lhsPoly, R, R', hrep, ⟨hRWeight.mono (by linarith), hInvMemR.mono (by linarith)⟩, hWitness⟩
  by_cases hLinearEvalZero : evalBivariate2 adjustedR t0 s0 + evalBivariate2 (curveTangentDerivative G R') t0 s0 * t1 = 0
  swap
  · exact ⟨_, _, _, _, _, hRepTransform, ⟨hTransformedWeight.mono (by linarith), hInvTransform.mono (by linarith)⟩, hLinearEvalZero⟩
  refine ⟨_, _, _, _, _, hCombinedRep, ⟨hXRelation.mono (by linarith), hSecondRelation.mono (by linarith)⟩, ?_⟩
  rw [chart_eval_mod_by_monic_of_root hGEvalZero2, chart_eval_mod_by_monic_of_root hGEvalZero2]
  intro hz
  apply pow_ne_zero p hΔ
  simp only [evalBivariate2, eval_add, eval_mul, eval_neg, eval_C, eval_pow, eval_zero] at hz hWitness hLinearEvalZero
  linear_combination hz + ((m1.eval (C s0)).eval t0) * hLinearEvalZero + ((mSecond.eval (C s0)).eval t0) * hWitness

end ArithBounds.Curves2
