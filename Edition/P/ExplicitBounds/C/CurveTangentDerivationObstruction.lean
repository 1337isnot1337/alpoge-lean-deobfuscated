/- Reading edition
Uses a tangent derivation and independence of Frobenius powers modulo an irreducible curve
to rule out a differential congruence when the denominator is nonzero modulo the curve.
-/

import P.ExplicitBounds.W.WeightedCurveTowerApproximationData

noncomputable section
namespace ArithBounds.Curves2
open Polynomial

section Derivation
variable {K : Type} [Field K]

private theorem coeff_coeffDerivative (u : K[X][X]) (n : ℕ) :
    (innerDerivative u).coeff n = derivative (u.coeff n) := by
  rw [innerDerivative, Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem inner_derivative_mul (u v : K[X][X]) : innerDerivative (u * v) = innerDerivative u * v + u * innerDerivative v := by
  ext1 n
  simp only [coeff_coeffDerivative, coeff_add, coeff_mul, derivative_sum, derivative_mul,
    Finset.sum_add_distrib]

private theorem coeffDerivative_C2 (f : K[X]) : innerDerivative (C f) = C (derivative f) := by
  ext1 n
  rw [coeff_coeffDerivative, coeff_C, coeff_C]
  split_ifs <;> simp

private def tangentDerivationAddHom (G : K[X][X]) : K[X][X] →+ K[X][X] :=
  AddMonoidHom.mk' (curveTangentDerivative G) fun u v => by
    have : innerDerivative (u + v) = innerDerivative u + innerDerivative v := by
      ext1 n; simp only [coeff_coeffDerivative, coeff_add, derivative_add]
    simp only [curveTangentDerivative, this, derivative_add]
    ring

private theorem jacobian_derivation_mul (G u v : K[X][X]) :
    curveTangentDerivative G (u * v) = curveTangentDerivative G u * v + u * curveTangentDerivative G v := by
  simp only [curveTangentDerivative, inner_derivative_mul, derivative_mul]
  ring

private theorem jacobian_derivation_self (G : K[X][X]) : curveTangentDerivative G G = 0 := by
  rw [curveTangentDerivative]
  ring

private theorem tangent_derivation_C (G : K[X][X]) (f : K[X]) :
    curveTangentDerivative G (C f) = derivative G * C (derivative f) := by
  simp only [curveTangentDerivative, coeffDerivative_C2, derivative_C, mul_zero, sub_zero]

private theorem tangent_derivation_pow_succ (G u : K[X][X]) (k : ℕ) :
    curveTangentDerivative G (u ^ (k + 1)) = ((k + 1 : ℕ) : K[X][X]) * u ^ k * curveTangentDerivative G u := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, jacobian_derivation_mul, ih]; push_cast; ring

private theorem coeffDerivative_pow_char_eq_zero (p : ℕ) [Fact p.Prime] [CharP K p] (G u : K[X][X]) :
    curveTangentDerivative G (u ^ p) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 :=
    ⟨p - 1, (Nat.succ_pred_eq_of_pos (Fact.out : p.Prime).pos).symm⟩
  rw [hk, tangent_derivation_pow_succ, ← hk, CharP.cast_eq_zero, zero_mul, zero_mul]

private theorem dvd_tangent_derivation_of_dvd {G w : K[X][X]} (h : G ∣ w) :
    G ∣ curveTangentDerivative G w := by
  obtain ⟨v, rfl⟩ := h
  rw [jacobian_derivation_mul, jacobian_derivation_self, zero_mul, zero_add]
  exact dvd_mul_right G _

private theorem tangent_derivation_C_mul_X_pow_p_mul (p : ℕ) [Fact p.Prime] [CharP K p] (G : K[X][X])
    (f : K[X]) (i : ℕ) :
    curveTangentDerivative G (C f * X ^ (p * i)) = derivative G * C (derivative f) * X ^ (p * i) := by
  rw [jacobian_derivation_mul, tangent_derivation_C, pow_mul', coeffDerivative_pow_char_eq_zero p]
  ring

end Derivation

private theorem derivative_ne_X_pow_mul_pow {K : Type} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] {m : K[X]} (hm : m ≠ 0) (f : K[X]) : derivative f ≠ X ^ (p - 1) * m ^ p := by
  intro h
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have h1 := congrArg (coeff · (p * m.natDegree + (p - 1))) h
  rw [coeff_derivative, mul_comm (X ^ (p - 1)), coeff_mul_X_pow, coeff_pow_mul_natDegree] at h1
  have hc : ((p * m.natDegree + (p - 1) : ℕ) : K) + 1 = 0 := by
    rw [← Nat.cast_succ, CharP.cast_eq_zero_iff K p]
    exact ⟨m.natDegree + 1, by zify [hp1]; ring⟩
  rw [hc, mul_zero] at h1
  exact pow_ne_zero p (leadingCoeff_ne_zero.2 hm) h1.symm

private theorem frobenius_basis_and_inverse_mod_curve {K : Type} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] {N : ℕ} {G : K[X][X]} (hGMonic : G.Monic) (hIndexWeightEq : G.natDegree = N)
    (hirr : Irreducible G) (hN : 0 < N) (hg : derivative G ≠ 0) :
    (∀ u : K[X][X], ∃ h : K[X], h ≠ 0 ∧ ∃ f : ℕ → K[X],
      G ∣ C h * u - ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) ∧
    (∀ f : ℕ → K[X], G ∣ ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i) → ∀ i < N, f i = 0) ∧
    (∀ R' : K[X][X], ¬ G ∣ R' → ∃ S : K[X][X], ∃ n : K[X], n ≠ 0 ∧ G ∣ R' * S - C n) := by
  classical
  let F := FractionRing K[X]
  have : CharP F p := charP_of_injective_algebraMap (IsFractionRing.injective K[X] F) p
  have : ExpChar F p := ExpChar.prime (Fact.out : p.Prime)
  let φ : K[X] →+* F := algebraMap K[X] F
  have hφ : Function.Injective φ := IsFractionRing.injective K[X] F
  let mappedG : F[X] := G.map φ
  have hMappedGMonic : mappedG.Monic := hGMonic.map φ
  have hMappedGIrreducible : Irreducible mappedG := (hGMonic.irreducible_iff_irreducible_map_fraction_map (K := F)).1 hirr
  have : Fact (Irreducible mappedG) := ⟨hMappedGIrreducible⟩
  let L := AdjoinRoot mappedG
  let ι : K[X][X] →+* L := (AdjoinRoot.mk mappedG).comp (mapRingHom φ)
  have hι : ∀ w, ι w = 0 ↔ G ∣ w := fun w => by
    change AdjoinRoot.mk mappedG (w.map φ) = 0 ↔ _
    rw [AdjoinRoot.mk_eq_zero]
    exact map_dvd_map φ hφ hGMonic
  have hIotaC : ∀ h : K[X], ι (C h) = algebraMap F L (φ h) := fun h => by
    change AdjoinRoot.mk mappedG ((C h).map φ) = _
    rw [map_C, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
  let s : L := AdjoinRoot.root mappedG
  have hsep : mappedG.Separable := (separable_iff_derivative_ne_zero hMappedGIrreducible).2 <| by
    rw [derivative_map]; exact (Polynomial.map_ne_zero_iff hφ).2 hg
  have hMinpolySEq : minpoly F s = mappedG :=
    (minpoly.eq_of_irreducible_of_monic hMappedGIrreducible (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
      hMappedGMonic).symm
  have htop : IntermediateField.adjoin F {s ^ p} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable F L
      (by rw [IsSeparable, hMinpolySEq]; exact hsep) p]
    exact IntermediateField.adjoin_root_eq_top mappedG
  let pb := AdjoinRoot.powerBasis hMappedGMonic.ne_zero
  have : FiniteDimensional F L := pb.finite
  have hfin : Module.finrank F L = N := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hGMonic.natDegree_map, hIndexWeightEq]
  have hMinpolyPowNatDegree : (minpoly F (s ^ p)).natDegree = N := by
    rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite F _), htop,
      IntermediateField.finrank_top', hfin]
  have hli : LinearIndependent F (fun i : Fin N => (s ^ p) ^ (i : ℕ)) :=
    hMinpolyPowNatDegree ▸ linearIndependent_pow (s ^ p)
  have hcard : Fintype.card (Fin N) = Module.finrank F L := by rw [Fintype.card_fin, hfin]
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hB : ∀ i, B i = (s ^ p) ^ (i : ℕ) := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) i
  have hIotaPowSum : ∀ f : ℕ → K[X], ι (∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) =
      ∑ i : Fin N, φ (f i) • (s ^ p) ^ (i : ℕ) := fun f => by
    rw [map_sum, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hIotaXEqS : ι X = s := by
      change AdjoinRoot.mk mappedG ((X : K[X][X]).map φ) = _
      rw [map_X, AdjoinRoot.mk_X]
    rw [map_mul, map_pow, hIotaC, hIotaXEqS, Algebra.smul_def, pow_mul]
  have hClearDenominators3 : ∀ y : L, ∃ b : K[X], b ≠ 0 ∧ ∃ f : ℕ → K[X],
      algebraMap F L (φ b) * y = ι (∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) := by
    intro y
    obtain ⟨⟨b, hb⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finite
      (nonZeroDivisors K[X]) fun i : Fin N => B.repr y i
    choose f hf using hint
    refine ⟨b, nonZeroDivisors.ne_zero hb, fun i => if h : i < N then f ⟨i, h⟩ else 0, ?_⟩
    rw [hIotaPowSum]
    conv_lhs => rw [← B.sum_repr y]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.is_lt, ↓reduceDIte, Fin.eta]
    rw [hf i, hB]
    simp only [Algebra.smul_def, map_mul, φ]
    ring
  refine ⟨fun u => ?_, fun f hf i hi => ?_, fun R' hR' => ?_⟩
  · obtain ⟨b, hb, f, hf⟩ := hClearDenominators3 (ι u)
    exact ⟨b, hb, f, (hι _).1 (by rw [map_sub, map_mul, hIotaC, hf, sub_self])⟩
  · rw [← hι, hIotaPowSum] at hf
    exact hφ ((Fintype.linearIndependent_iff.1 hli _ hf ⟨i, hi⟩).trans (map_zero φ).symm)
  · have hIotaRNeZero : ι R' ≠ 0 := fun h => hR' ((hι _).1 h)
    obtain ⟨b, hb, f, hf⟩ := hClearDenominators3 (ι R')⁻¹
    refine ⟨∑ i ∈ Finset.range N, C (f i) * X ^ (p * i), b, hb, (hι _).1 ?_⟩
    rw [map_sub, map_mul, hIotaC, ← hf, mul_left_comm, mul_inv_cancel₀ hIotaRNeZero, mul_one, sub_self]

theorem not_dvd_tangent_quotient_obstruction {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {a N : ℕ}
    {G b c : K[X][X]} {Δ : K[X]} (hA : TowerCurveData p a N G b c Δ) (hp : 12 * a * N ^ 2
      < p) {R R' : K[X][X]} (hR' : ¬ G ∣ R') :
    ¬ G ∣ R' * curveTangentDerivative G R - R * curveTangentDerivative G R' - derivative G * innerXPowPred p
      * R' ^ 2 := by
  intro hAssumption
  have hpp : p.Prime := Fact.out
  have hNPos : 0 < N := by have := hA.two_le; omega
  have hNLtP : N < p := by
    have : N ≤ 12 * a * N ^ 2 := by
      calc N = 1 * 1 * N := by ring
        _ ≤ 12 * a * (N * N) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hA.one_le) (Nat.le_mul_of_pos_left N hNPos)
        _ = 12 * a * N ^ 2 := by ring
    omega
  have hg : derivative G ≠ 0 := by
    intro h0
    have h1 := congrArg (coeff · (N - 1)) h0
    have hN1 : N - 1 + 1 = N := by omega
    simp only [coeff_derivative, coeff_zero, hN1] at h1
    rw [← Nat.cast_add_one, hN1, ← hA.natDegree_eq, hA.monic.coeff_natDegree, one_mul,
      hA.natDegree_eq, CharP.cast_eq_zero_iff K[X] p] at h1
    exact absurd (Nat.le_of_dvd hNPos h1) (by omega)
  have hGNotDvdDerivative : ¬ G ∣ derivative G := fun h => by
    have := natDegree_le_of_dvd h hg
    have := natDegree_derivative_lt (p := G) (by rw [hA.natDegree_eq]; omega)
    omega
  have hGPrime : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.1 hA.irreducible
  obtain ⟨hClearDenominators3, hind, hinv⟩ :=
    frobenius_basis_and_inverse_mod_curve p hA.monic hA.natDegree_eq hA.irreducible hNPos hg
  obtain ⟨S, n, hn, hSn⟩ := hinv R' hR'
  obtain ⟨k, hk⟩ : ∃ k, p = k + 2 := ⟨p - 2, by have := hpp.two_le; omega⟩
  have hcast : ((k + 1 : ℕ) : K[X][X]) + 1 = 0 := by
    have h0 : ((p : ℕ) : K[X][X]) = 0 := CharP.cast_eq_zero _ p
    rw [hk] at h0; push_cast at h0 ⊢; linear_combination h0
  set u := R * R' ^ (p - 1) * S ^ p with hu
  have hdu : curveTangentDerivative G u =
      S ^ p * R' ^ k * (R' * curveTangentDerivative G R - R * curveTangentDerivative G R') := by
    rw [hu, show p - 1 = k + 1 by omega, jacobian_derivation_mul, coeffDerivative_pow_char_eq_zero p,
      jacobian_derivation_mul, tangent_derivation_pow_succ]
    linear_combination (R * R' ^ k * curveTangentDerivative G R' * S ^ p) * hcast
  have hGDvdDerivDiff : G ∣ curveTangentDerivative G u - derivative G * innerXPowPred p * C n ^ p := by
    have e : curveTangentDerivative G u - derivative G * innerXPowPred p * C n ^ p =
        S ^ p * R' ^ k * (R' * curveTangentDerivative G R - R * curveTangentDerivative G R' -
          derivative G * innerXPowPred p * R' ^ 2) +
          derivative G * innerXPowPred p * ((R' * S) ^ p - C n ^ p) := by
      rw [hdu, mul_pow, show R' ^ p = R' ^ k * R' ^ 2 by rw [hk, pow_add]]
      ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right hAssumption _)
      (dvd_mul_of_dvd_right (hSn.trans (sub_dvd_pow_sub_pow _ _ p)) _)
  obtain ⟨h, hh, f, hf⟩ := hClearDenominators3 u
  let f' : ℕ → K[X] := fun i => h ^ (p - 1) * f i
  have hGDvdScaledUSubSum : G ∣ C (h ^ p) * u - ∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i) := by
    have e : C (h ^ p) * u - ∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i) =
        C (h ^ (p - 1)) * (C h * u - ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) := by
      have h1 : C (h ^ (p - 1)) * (C h * u) = C (h ^ p) * u := by
        rw [← mul_assoc, ← map_mul, ← pow_succ, Nat.sub_add_cancel hpp.pos]
      rw [mul_sub, Finset.mul_sum, h1]
      refine congrArg (C (h ^ p) * u - ·) (Finset.sum_congr rfl fun i _ => ?_)
      simp only [f', map_mul]; ring
    rw [e]; exact dvd_mul_of_dvd_right hf _
  have hGDvdScaledDerivSubSum : G ∣ C (h ^ p) * curveTangentDerivative G u -
      ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i) := by
    have hDerivCPowZero : curveTangentDerivative G (C (h ^ p)) = 0 := by
      rw [map_pow]; exact coeffDerivative_pow_char_eq_zero p G _
    have := dvd_tangent_derivation_of_dvd hGDvdScaledUSubSum
    have hsum := map_sum (tangentDerivationAddHom G) (fun i => C (f' i) * X ^ (p * i))
      (Finset.range N)
    have hsub := map_sub (tangentDerivationAddHom G) (C (h ^ p) * u)
      (∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i))
    simp only [tangentDerivationAddHom, AddMonoidHom.mk'_apply] at hsum hsub
    rwa [hsub, jacobian_derivation_mul, hsum, hDerivCPowZero, zero_mul, zero_add,
      Finset.sum_congr rfl fun i _ => tangent_derivation_C_mul_X_pow_p_mul p G (f' i) i] at this
  have hGDvdDerivativeMulDiff : G ∣ derivative G * (∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
      C (h ^ p * X ^ (p - 1) * n ^ p)) := by
    have e : derivative G * (∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
        C (h ^ p * X ^ (p - 1) * n ^ p)) =
        C (h ^ p) * (curveTangentDerivative G u - derivative G * innerXPowPred p * C n ^ p) -
          (C (h ^ p) * curveTangentDerivative G u -
            ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i)) := by
      have hs : ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i) =
          derivative G * ∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      rw [hs]
      simp only [innerXPowPred, map_mul, map_pow]
      ring
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_right hGDvdDerivDiff _) hGDvdScaledDerivSubSum
  have hGDvdDiff := (hGPrime.dvd_or_dvd hGDvdDerivativeMulDiff).resolve_left hGNotDvdDerivative
  obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  let e : ℕ → K[X] := fun i =>
    if i = 0 then derivative (f' 0) - h ^ p * X ^ (p - 1) * n ^ p else derivative (f' i)
  have he : ∑ i ∈ Finset.range N, C (e i) * X ^ (p * i) =
      ∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
        C (h ^ p * X ^ (p - 1) * n ^ p) := by
    rw [hM, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [e, ↓reduceIte, Nat.add_one_ne_zero, mul_zero, pow_zero, mul_one, map_sub]
    ring
  have h0 := hind e (he ▸ hGDvdDiff) 0 hNPos
  simp only [e, ↓reduceIte] at h0
  exact derivative_ne_X_pow_mul_pow p (mul_ne_zero hh hn) (f' 0)
    (by rw [mul_pow]; linear_combination h0)

end ArithBounds.Curves2
