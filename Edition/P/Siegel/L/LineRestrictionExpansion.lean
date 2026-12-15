/- Reading edition
Expands polynomials with multivariate coefficients along affine lines y + t·z as finite
power series in t, with explicitly bounded degree, to derive the line restriction
statement.
-/

import Mathlib
import P.Siegel.A.AlgebraicFunctionClosureFramework
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace Siegel2.AnalyticUniformization

section Shift

variable {κ : Type}

private def lineShift (z : κ → ℂ) : MvPolynomial κ ℂ →ₐ[ℂ] Polynomial (MvPolynomial κ ℂ) :=
  MvPolynomial.aeval fun i =>
    Polynomial.C (MvPolynomial.X i) + Polynomial.C (MvPolynomial.C (z i)) * Polynomial.X

private lemma eval_add_smul_eq_lineShift (z y : κ → ℂ) (t : ℂ) (c : MvPolynomial κ ℂ) :
    MvPolynomial.eval (y + t • z) c = ((lineShift z c).map (MvPolynomial.eval y)).eval t := by
  induction c using MvPolynomial.induction_on with
  | C a => simp [lineShift]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, ← hp]
    congr 1
    simp [lineShift]
    ring

private def specializeCoeffPoly (z : κ → ℂ) (P : Polynomial (MvPolynomial κ ℂ)) (k : ℕ) :
    Polynomial (MvPolynomial κ ℂ) :=
  ∑ n ∈ Finset.range (P.natDegree + 1),
    Polynomial.C ((lineShift z (P.coeff n)).coeff k) * Polynomial.X ^ n

private def shiftDegreeBound (z : κ → ℂ) (P : Polynomial (MvPolynomial κ ℂ)) : ℕ :=
  (Finset.range (P.natDegree + 1)).sup fun n => (lineShift z (P.coeff n)).natDegree + 1

private lemma natDegree_lineShift_lt (z : κ → ℂ) (P : Polynomial (MvPolynomial κ ℂ)) {n : ℕ}
    (hn : n ∈ Finset.range (P.natDegree + 1)) :
    (lineShift z (P.coeff n)).natDegree < shiftDegreeBound z P :=
  Nat.lt_of_succ_le
    (Finset.le_sup (f := fun n => (lineShift z (P.coeff n)).natDegree + 1) hn)

private lemma evalConstraint_shiftedCoeffs (z y : κ → ℂ) (P : Polynomial (MvPolynomial κ ℂ)) (k : ℕ) (Y : ℂ) :
    polyEvalAt (specializeCoeffPoly z P k) y Y = ∑ n ∈ Finset.range (P.natDegree + 1),
      MvPolynomial.eval y ((lineShift z (P.coeff n)).coeff k) * Y ^ n := by
  simp [polyEvalAt, specializeCoeffPoly, Polynomial.map_sum, Polynomial.eval_finsetSum]

private lemma shiftedCoeffs_eq_zero_of_le (z : κ → ℂ) (P : Polynomial (MvPolynomial κ ℂ)) {k : ℕ}
    (hk : shiftDegreeBound z P ≤ k) : specializeCoeffPoly z P k = 0 := by
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt
    (lt_of_lt_of_le (natDegree_lineShift_lt z P hn) hk), map_zero, zero_mul]

private lemma evalConstraint_line_expand (z y : κ → ℂ) (P : Polynomial (MvPolynomial κ ℂ)) (t Y : ℂ) :
    polyEvalAt P (y + t • z) Y =
      ∑ k ∈ Finset.range (shiftDegreeBound z P), t ^ k * polyEvalAt (specializeCoeffPoly z P k) y Y := by
  have h1 : polyEvalAt P (y + t • z) Y = ∑ n ∈ Finset.range (P.natDegree + 1),
      MvPolynomial.eval (y + t • z) (P.coeff n) * Y ^ n := by
    rw [polyEvalAt, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
    simp [Polynomial.coeff_map]
  have h2 : ∀ n ∈ Finset.range (P.natDegree + 1), MvPolynomial.eval (y + t • z) (P.coeff n) =
      ∑ k ∈ Finset.range (shiftDegreeBound z P),
        MvPolynomial.eval y ((lineShift z (P.coeff n)).coeff k) * t ^ k := by
    intro n hn
    rw [eval_add_smul_eq_lineShift, Polynomial.eval_eq_sum_range'
      (lt_of_le_of_lt Polynomial.natDegree_map_le (natDegree_lineShift_lt z P hn))]
    simp [Polynomial.coeff_map]
  rw [h1, Finset.sum_congr rfl fun n hn => by rw [h2 n hn]]
  simp only [evalConstraint_shiftedCoeffs, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => by ring

end Shift

theorem line_restriction_from_inputs : relationFromInverseFunction := by
  intro hUniformizationInput κ _ W T x φ hW hx hinj hφ hP T_sub hExistsNonzero
  obtain ⟨P, hP0, hP⟩ := hP
  obtain ⟨v0, hvMemT2⟩ := hExistsNonzero
  obtain ⟨n, hn⟩ : ∃ n, P.coeff n ≠ 0 := by
    by_contra h
    push Not at h
    exact hP0 (Polynomial.ext fun m => by simpa using h m)
  obtain ⟨w, hw⟩ : ∃ w, MvPolynomial.eval w (P.coeff n) ≠ 0 := by
    by_contra h
    push Not at h
    exact hn (MvPolynomial.funext fun w => by simpa using h w)
  obtain ⟨z, hz⟩ : ∃ z : κ → ℂ, x v0 + z = w := ⟨w - x v0, add_sub_cancel _ _⟩
  have hex : ∃ k, ∃ v ∈ T, (specializeCoeffPoly z P k).map (MvPolynomial.eval (x v)) ≠ 0 := by
    by_contra h
    push Not at h
    have hw0 : ∀ Y, (P.map (MvPolynomial.eval w)).eval Y = 0 := by
      intro Y
      have h1 := evalConstraint_line_expand z (x v0) P 1 Y
      rw [one_smul, hz] at h1
      rw [← polyEvalAt, h1]
      exact Finset.sum_eq_zero fun k _ => by simp [polyEvalAt, h k v0 hvMemT2]
    have h0 : P.map (MvPolynomial.eval w) = 0 := Polynomial.funext fun Y => by simp [hw0 Y]
    exact hw (by simpa [Polynomial.coeff_map] using congrArg (fun p => p.coeff n) h0)
  classical
  refine ⟨specializeCoeffPoly z P (Nat.find hex), Nat.find_spec hex, fun v hvMemT => ?_⟩
  set k := Nat.find hex with hk
  have hEarlierEvalZero : ∀ j < k, ∀ Y, polyEvalAt (specializeCoeffPoly z P j) (x v) Y = 0 := by
    intro j hj Y
    have h1 := Nat.find_min hex hj
    push Not at h1
    simp [polyEvalAt, h1 v hvMemT]
  have hkLtOrder : k < shiftDegreeBound z P := by
    by_contra h
    push Not at h
    obtain ⟨v', _, hMapNeZero⟩ := Nat.find_spec hex
    exact hMapNeZero (by rw [← hk, shiftedCoeffs_eq_zero_of_le z P h, Polynomial.map_zero])
  have hvMemW := T_sub hvMemT
  obtain ⟨ψ, hψ, hPsiAtPoint, hPsiEq⟩ := hUniformizationInput κ x v (hx v hvMemW) (hinj v hvMemW)
  have hLineTendsto : Tendsto (fun t : ℂ => x v + t • z) (𝓝 0) (𝓝 (x v)) := by
    have hc : Continuous fun t : ℂ => x v + t • z := by fun_prop
    simpa using hc.tendsto 0
  have hγ : Tendsto (fun t : ℂ => ψ (x v + t • z)) (𝓝 0) (𝓝 v) := by
    have h1 := hψ.continuousAt.tendsto.comp hLineTendsto
    rwa [hPsiAtPoint.self_of_nhds] at h1
  have hEventuallyMemW : ∀ᶠ t in 𝓝 (0 : ℂ), ψ (x v + t • z) ∈ W := hγ.eventually (hW.mem_nhds hvMemW)
  have hEventuallyRightInverse : ∀ᶠ t in 𝓝 (0 : ℂ), x (ψ (x v + t • z)) = x v + t • z := hLineTendsto.eventually hPsiEq
  have hCompTendsto : Tendsto (fun t : ℂ => φ (ψ (x v + t • z))) (𝓝 0) (𝓝 (φ v)) :=
    (hφ v hvMemW).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hγ, hEventuallyMemW⟩)
  let h : ℂ → ℂ := fun t => ∑ j ∈ Finset.Ico k (shiftDegreeBound z P),
    t ^ (j - k) * polyEvalAt (specializeCoeffPoly z P j) (x v) (φ (ψ (x v + t • z)))
  have hmul : ∀ᶠ t in 𝓝 (0 : ℂ), t ^ k * h t = 0 := by
    filter_upwards [hEventuallyMemW, hEventuallyRightInverse] with t ht hxt
    have h1 := hP _ ht
    rw [hxt, evalConstraint_line_expand] at h1
    rw [← h1, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le k) hkLtOrder.le,
      Finset.sum_eq_zero fun j hj => by simp [hEarlierEvalZero j (Finset.mem_Ico.1 hj).2], zero_add,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (Finset.mem_Ico.1 hj).1]
  have hcont : Tendsto h (𝓝 0) (𝓝 (∑ j ∈ Finset.Ico k (shiftDegreeBound z P),
      (0 : ℂ) ^ (j - k) * polyEvalAt (specializeCoeffPoly z P j) (x v) (φ v))) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    refine ((continuous_pow _).tendsto 0).mul ?_
    exact ((Polynomial.continuous _).tendsto (φ v)).comp hCompTendsto
  have hsum : ∑ j ∈ Finset.Ico k (shiftDegreeBound z P),
      (0 : ℂ) ^ (j - k) * polyEvalAt (specializeCoeffPoly z P j) (x v) (φ v) =
        polyEvalAt (specializeCoeffPoly z P k) (x v) (φ v) := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j hj hjk
      have hpos : j - k ≠ 0 := by
        have := (Finset.mem_Ico.1 hj).1
        omega
      simp [zero_pow hpos]
    · intro hk'
      exact absurd (Finset.mem_Ico.2 ⟨le_rfl, hkLtOrder⟩) hk'
  have hEventuallyZero : h =ᶠ[𝓝[≠] (0 : ℂ)] fun _ => 0 := by
    filter_upwards [nhdsWithin_le_nhds hmul, self_mem_nhdsWithin] with t ht hPos12
    exact (mul_eq_zero.1 ht).resolve_left (pow_ne_zero _ hPos12)
  have hlim := tendsto_nhds_unique (hcont.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' hEventuallyZero.symm)
  rw [hsum] at hlim
  exact hlim

end Siegel2.AnalyticUniformization
