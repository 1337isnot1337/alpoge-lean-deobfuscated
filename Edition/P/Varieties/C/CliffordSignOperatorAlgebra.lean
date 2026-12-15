/- Reading edition
Develops algebraic identities for anticommuting generator families, including intertwining
under polynomial evaluation, weight conditions for sums of commuting involutions, sign
operator swaps, and positivity of a Hermitian form from Clifford kernel conditions.
-/

import P.Varieties.F.FormModelAxiomsAndEstimates

noncomputable section

open Polynomial Complex

namespace ProjectiveVarieties2.OperatorModel.hodgeSign

section alg
variable {A : Type} [Ring A] [Algebra ℂ A]

theorem aeval_mul_intertwine {T T' X : A} (h : T' * X = X * T) (p : ℂ[X]) : aeval T' p * X = X * aeval T p := by
  induction p using Polynomial.induction_on with
  | C a => simp only [aeval_C]; exact Algebra.commutes a X
  | add p q hp hq => simp only [map_add, add_mul, mul_add, hp, hq]
  | monomial m a hm =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval T), aeval_X, aeval_X, mul_assoc, h, ← mul_assoc, hm, mul_assoc]

theorem eq_of_add_self_eq {x y : A} (h : x + x = y + y) : x = y := by
  have h2 : (2 : ℂ) • x = (2 : ℂ) • y := by rw [two_smul, two_smul, h]
  have := congrArg (fun z => (2 : ℂ)⁻¹ • z) h2
  simpa only [inv_smul_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)] using this

theorem sl2Weights_add_involution {m : ℕ} {T t : A} (hT : HasSl2Weights m T) (ht : t * t = 1) (hc : Commute T t) : HasSl2Weights (m + 1) (T + t) := by
  unfold HasSl2Weights at hT ⊢
  have e1 : (Lagrange.nodal (Finset.range (m + 1 + 1)) (sl2Weight (m + 1))).comp (X + 1) =
      Lagrange.nodal (Finset.range (m + 1)) (sl2Weight m) * (X - C (sl2Weight m (m + 1))) := by
    rw [Lagrange.nodal_eq, Lagrange.nodal_eq, ← Finset.prod_range_succ (fun i => X - C (sl2Weight m i)), Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun j _ => ?_
    have : sl2Weight (m + 1) j = sl2Weight m j + 1 := by simp only [sl2Weight]; push_cast; ring
    rw [this, sub_comp, X_comp, C_comp, map_add, map_one]
    ring
  have e2 : (Lagrange.nodal (Finset.range (m + 1 + 1)) (sl2Weight (m + 1))).comp (X - 1) =
      Lagrange.nodal (Finset.range (m + 1)) (sl2Weight m) * (X - C (sl2Weight (m + 1) 0)).comp (X - 1) := by
    rw [Lagrange.nodal_eq, Lagrange.nodal_eq, Finset.prod_range_succ', mul_comp, Polynomial.prod_comp]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have : sl2Weight (m + 1) (j + 1) = sl2Weight m j - 1 := by simp only [sl2Weight]; push_cast; ring
    rw [this, sub_comp, X_comp, C_comp, map_sub, map_one]
    ring
  have f1 := congrArg (aeval T) e1
  have f2 := congrArg (aeval T) e2
  rw [aeval_comp, map_mul, hT, zero_mul] at f1 f2
  simp only [map_add, map_sub, aeval_X, map_one] at f1 f2
  have g1 : (T + t) * (1 + t) = (1 + t) * (T + 1) := by
    linear_combination (norm := noncomm_ring) ht + hc.eq
  have g2 : (T + t) * (1 - t) = (1 - t) * (T - 1) := by
    linear_combination (norm := noncomm_ring) - ht - hc.eq
  have hKerStable3 := aeval_mul_intertwine g1 (Lagrange.nodal (Finset.range (m + 1 + 1)) (sl2Weight (m + 1)))
  have hKerStablePrime := aeval_mul_intertwine g2 (Lagrange.nodal (Finset.range (m + 1 + 1)) (sl2Weight (m + 1)))
  rw [f1, mul_zero] at hKerStable3
  rw [f2, mul_zero] at hKerStablePrime
  apply eq_of_add_self_eq
  linear_combination (norm := noncomm_ring) hKerStable3 + hKerStablePrime

theorem hasSl2Weights_sum_involutions {ι : Type} (t : ι → A) (ht : ∀ j, t j * t j = 1) (hc : ∀ j k, j ≠ k → Commute (t j) (t k)) (s : Finset ι) :
    HasSl2Weights s.card (∑ j ∈ s, t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HasSl2Weights, Lagrange.nodal_eq, sl2Weight]
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.sum_insert hi, add_comm (t i)]
    exact sl2Weights_add_involution ih (ht i) (Commute.sum_left _ _ _ fun j hj => hc j i fun e => hi (e ▸ hj))

theorem commutator_mul_sub_one (p q y : A) (α β : ℂ) (h1 : y * p + p * y = α • 1) (h2 : y * q + q * y = β • 1) :
    (p * q - 1) * y - y * (p * q - 1) = β • p - α • q := by
  have e1 : (y * p + p * y) * q = α • q := by rw [h1, smul_mul_assoc, one_mul]
  have e2 : p * (y * q + q * y) = β • p := by rw [h2, mul_smul_comm, mul_one]
  rw [← e1, ← e2]
  noncomm_ring

theorem anticomm_scaled_combination {x₁ x₂ y₁ y₂ : A} (hAntiFirst : x₁ * y₁ + y₁ * x₁ = 0) (h12 : x₁ * y₂ + y₂ * x₁ = 0) (h21 : x₂ * y₁ + y₁ * x₂ = 0)
    (hAntiSecond : x₂ * y₂ + y₂ * x₂ = 0) (r s s' : ℂ) :
    (r • (x₁ + s • x₂)) * (r • (y₁ + s' • y₂)) + (r • (y₁ + s' • y₂)) * (r • (x₁ + s • x₂)) = 0 := by
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul]
  linear_combination (norm := module) (r * r) • hAntiFirst + (r * r * s') • h12 + (r * r * s) • h21 + (r * r * s * s') • hAntiSecond

def kroneckerDelta {n : ℕ} (j k : Fin n) : ℂ := if j = k then 1 else 0

theorem kronecker_symm {n : ℕ} (j k : Fin n) : kroneckerDelta j k = kroneckerDelta k j := by simp only [kroneckerDelta, eq_comm]

structure CanonicalAnticommRelations {n : ℕ} (a b a' b' : Fin n → A) : Prop where
  anticomm_aa : ∀ j k, a j * a k + a k * a j = 0
  anticomm_ab : ∀ j k, a j * b k + b k * a j = 0
  hBAnticomm : ∀ j k, b j * b k + b k * b j = 0
  aPrimeAEmpty : ∀ j k, a' j * a' k + a' k * a' j = 0
  aPrimeBPrime : ∀ j k, a' j * b' k + b' k * a' j = 0
  bPrimeBPrime : ∀ j k, b' j * b' k + b' k * b' j = 0
  aa' : ∀ j k, a j * a' k + a' k * a j = kroneckerDelta j k • 1
  anticomm_a_bp : ∀ j k, a j * b' k + b' k * a j = 0
  hInvMul : ∀ j k, b j * a' k + a' k * b j = 0
  anticomm_b_bp : ∀ j k, b j * b' k + b' k * b j = kroneckerDelta j k • 1

variable {n : ℕ} {a b a' b' : Fin n → A}

theorem CanonicalAnticommRelations.anticomm_shifted_unprimed_eq_zero (h : CanonicalAnticommRelations a b a' b') (s : ℂ) (j k : Fin n) :
    (a j + s • b' j) * (a k - b' k) + (a k - b' k) * (a j + s • b' j) = (0 : ℂ) • 1 := by
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
  linear_combination (norm := module) h.anticomm_aa j k - h.anticomm_a_bp j k + s • h.anticomm_a_bp k j - s • h.bPrimeBPrime j k

theorem CanonicalAnticommRelations.anticomm_unprimed_primed_delta (h : CanonicalAnticommRelations a b a' b') (s : ℂ) (j k : Fin n) :
    (a j + s • b' j) * (a' k - b k) + (a' k - b k) * (a j + s • b' j) = ((1 - s) * kroneckerDelta j k) • 1 := by
  have e := h.anticomm_b_bp k j
  rw [kronecker_symm] at e
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
  linear_combination (norm := module) h.aa' j k - h.anticomm_ab j k + s • h.aPrimeBPrime k j - s • e

theorem CanonicalAnticommRelations.anticomm_primed_unprimed_delta (h : CanonicalAnticommRelations a b a' b') (s : ℂ) (j k : Fin n) :
    (a' j + s • b j) * (a k - b' k) + (a k - b' k) * (a' j + s • b j) = ((1 - s) * kroneckerDelta j k) • 1 := by
  have e := h.aa' k j
  rw [kronecker_symm] at e
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
  linear_combination (norm := module) e - h.aPrimeBPrime j k + s • h.anticomm_ab k j - s • h.anticomm_b_bp j k

theorem CanonicalAnticommRelations.anticomm_shifted_primed_eq_zero (h : CanonicalAnticommRelations a b a' b') (s : ℂ) (j k : Fin n) :
    (a' j + s • b j) * (a' k - b k) + (a' k - b k) * (a' j + s • b j) = (0 : ℂ) • 1 := by
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
  linear_combination (norm := module) h.aPrimeAEmpty j k - h.hInvMul k j + s • h.hInvMul j k - s • h.hBAnticomm j k

def numberOp (a b a' b' : Fin n → A) (k : Fin n) : A := (a k - b' k) * (a' k - b k) - 1

theorem CanonicalAnticommRelations.numberOp_commutator_unprimed (h : CanonicalAnticommRelations a b a' b') (s : ℂ) (j k : Fin n) :
    numberOp a b a' b' k * (a j + s • b' j) - (a j + s • b' j) * numberOp a b a' b' k = ((1 - s) * kroneckerDelta j k) • (a k - b' k) := by
  rw [numberOp, commutator_mul_sub_one _ _ _ _ _ (h.anticomm_shifted_unprimed_eq_zero s j k) (h.anticomm_unprimed_primed_delta s j k), zero_smul, sub_zero]

theorem CanonicalAnticommRelations.numberOp_commutator_primed (h : CanonicalAnticommRelations a b a' b') (s : ℂ) (j k : Fin n) :
    numberOp a b a' b' k * (a' j + s • b j) - (a' j + s • b j) * numberOp a b a' b' k = -(((1 - s) * kroneckerDelta j k) • (a' k - b k)) := by
  rw [numberOp, commutator_mul_sub_one _ _ _ _ _ (h.anticomm_primed_unprimed_delta s j k) (h.anticomm_shifted_primed_eq_zero s j k), zero_smul, zero_sub]

theorem CanonicalAnticommRelations.sumNumberOp_commutator_unprimed (h : CanonicalAnticommRelations a b a' b') (s : ℂ) (j : Fin n) :
    (∑ k, numberOp a b a' b' k) * (a j + s • b' j) - (a j + s • b' j) * ∑ k, numberOp a b a' b' k = (1 - s) • (a j - b' j) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ => h.numberOp_commutator_unprimed s j k]
  simp [kroneckerDelta]

theorem CanonicalAnticommRelations.sumNumberOp_commutator_primed (h : CanonicalAnticommRelations a b a' b') (s : ℂ) (j : Fin n) :
    (∑ k, numberOp a b a' b' k) * (a' j + s • b j) - (a' j + s • b j) * ∑ k, numberOp a b a' b' k = -((1 - s) • (a' j - b j)) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ => h.numberOp_commutator_primed s j k]
  simp [kroneckerDelta]

theorem CanonicalAnticommRelations.hasSl2Weights_sumNumberOp (h : CanonicalAnticommRelations a b a' b') : HasSl2Weights n (∑ k, numberOp a b a' b' k) := by
  have := hasSl2Weights_sum_involutions (numberOp a b a' b') (fun j => ?_) (fun j k hjk => ?_) Finset.univ
  · simpa only [Finset.card_univ, Fintype.card_fin] using this
  · have e1 := h.anticomm_shifted_unprimed_eq_zero (-1) j j
    have e2 := h.anticomm_unprimed_primed_delta (-1) j j
    have hTwoSmul : ((1 - -1) * kroneckerDelta j j : ℂ) • (1 : A) = 1 + 1 := by
      rw [kroneckerDelta, if_pos rfl, mul_one, sub_neg_eq_add, add_smul, one_smul]
    rw [neg_smul, one_smul, ← sub_eq_add_neg] at e1 e2
    rw [hTwoSmul] at e2
    rw [zero_smul] at e1
    have hSqZero : (a j - b' j) * (a j - b' j) = 0 := eq_of_add_self_eq (by rw [e1, add_zero])
    unfold numberOp
    generalize a j - b' j = p at *
    generalize a' j - b j = q at *
    linear_combination (norm := noncomm_ring) p * e2 * q - hSqZero * q * q
  · have e1 := h.numberOp_commutator_unprimed (-1) k j
    have e2 := h.numberOp_commutator_primed (-1) k j
    rw [neg_smul, one_smul, ← sub_eq_add_neg, kroneckerDelta, if_neg hjk.symm, mul_zero, zero_smul] at e1 e2
    rw [neg_zero] at e2
    have c1 : Commute (numberOp a b a' b' j) (a k - b' k) := sub_eq_zero.1 e1
    have c2 : Commute (numberOp a b a' b' j) (a' k - b k) := sub_eq_zero.1 e2
    exact (c1.mul_right c2).sub_right (Commute.one_right _)

theorem CanonicalAnticommRelations.signOp_intertwines (hP : SpectralProjectorFacts) (h : CanonicalAnticommRelations a b a' b') (j : Fin n) (σ : A) (hσ : σ = alternatingProjectorSum n (∑ k, numberOp a b a' b' k)) :
    σ * a j = b' j * σ ∧ σ * b' j = a j * σ ∧ σ * a' j = b j * σ ∧ σ * b j = a' j * σ := by
  obtain ⟨p1, -, hPropAt, -⟩ := hP A n (∑ k, numberOp a b a' b' k)
  obtain ⟨-, -, -, -, -, -, hCommLeft2, hCommRight2, -⟩ := hPropAt h.hasSl2Weights_sumNumberOp
  have e1 := h.sumNumberOp_commutator_unprimed 1 j
  have e2 := h.sumNumberOp_commutator_primed 1 j
  have hTwoSmul := h.sumNumberOp_commutator_unprimed (-1) j
  have hSqZero := h.sumNumberOp_commutator_primed (-1) j
  rw [one_smul, sub_self, zero_smul] at e1 e2
  rw [neg_zero] at e2
  rw [neg_smul, one_smul, ← sub_eq_add_neg, sub_neg_eq_add, one_add_one_eq_two] at hTwoSmul hSqZero
  rw [← neg_smul] at hSqZero
  have f1 := (p1 _ _ (sub_eq_zero.1 e1)).2
  have f2 := (p1 _ _ (sub_eq_zero.1 e2)).2
  have hFormula := (hCommRight2 _ hTwoSmul).2.2
  have hDefinable := (hCommLeft2 _ hSqZero).2.2
  rw [← hσ] at f1 f2 hFormula hDefinable
  refine ⟨eq_of_add_self_eq ?_, eq_of_add_self_eq ?_, eq_of_add_self_eq ?_, eq_of_add_self_eq ?_⟩
  · linear_combination (norm := noncomm_ring) f1 + hFormula
  · linear_combination (norm := noncomm_ring) f1 - hFormula
  · linear_combination (norm := noncomm_ring) f2 + hDefinable
  · linear_combination (norm := noncomm_ring) f2 - hDefinable

theorem signMatrix_anticomm_lowering (hP : SpectralProjectorFacts) {L Λ h N : A} (hs : IsSl2Triple2 L Λ h) (c1 : Commute N L) (c2 : Commute N Λ)
    (hg : HasSl2Weights n (N + I • (L - Λ))) : alternatingProjectorSum n (N + I • (L - Λ)) * Λ = -(L * alternatingProjectorSum n (N + I • (L - Λ))) := by
  obtain ⟨p1, -, hPropAt, -⟩ := hP A n (N + I • (L - Λ))
  obtain ⟨-, -, -, -, -, -, hCommLeft2, hCommRight2, -⟩ := hPropAt hg
  have hCommute : Commute N h := hs.hBracket2 ▸ (c1.mul_right c2).sub_right (c2.mul_right c1)
  have r1 := hs.hBracket2
  have r2 : h * L - L * h = (2 : ℂ) • L := hs.hL
  have hBracket : h * Λ - Λ * h = (-2 : ℂ) • Λ := hs.hΛ
  have hI : (I * I) • (L + Λ) = -(L + Λ) := by rw [I_mul_I, neg_smul, one_smul]
  have e0 : (N + I • (L - Λ)) * (L - Λ) = (L - Λ) * (N + I • (L - Λ)) :=
    ((c1.sub_right c2).add_left ((Commute.refl _).smul_left I)).eq
  have e1 : IsAdEigenvector (N + I • (L - Λ)) (L + Λ + I • h) 2 := by
    unfold IsAdEigenvector
    simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
    linear_combination (norm := module) c1.eq + c2.eq + I • hCommute.eq + (2 * I) • r1 - (I * I) • r2 + (I * I) • hBracket - (2 : ℂ) • hI
  have e2 : IsAdEigenvector (N + I • (L - Λ)) (L + Λ - I • h) (-2) := by
    unfold IsAdEigenvector
    simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
    linear_combination (norm := module) c1.eq + c2.eq - I • hCommute.eq + (2 * I) • r1 + (I * I) • r2 - (I * I) • hBracket + (2 : ℂ) • hI
  have hP1 := (p1 _ _ e0).2
  have f1 := (hCommRight2 _ e1).2.2
  have f2 := (hCommLeft2 _ e2).2.2
  generalize alternatingProjectorSum n (N + I • (L - Λ)) = σ at *
  generalize I • h = h' at *
  refine eq_of_add_self_eq (eq_of_add_self_eq ?_)
  linear_combination (norm := noncomm_ring) f1 + f2 - hP1 - hP1

end alg

theorem hermitian_pos_of_clifford_kernel {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [Fintype ι] (x x' : ι → V →L[ℂ] V)
    (H : V → V →L[ℂ] ℂ) (hxx : ∀ i k, x i * x k + x k * x i = 0) (hd : ∀ i, x i * x' i + x' i * x i = 1)
    (ho : ∀ i k, i ≠ k → x i * x' k + x' k * x i = 0)
    (h1 : ∀ i u v, H (x i u) v = H u (x' i v)) (h2 : ∀ i u v, H (x' i u) v = H u (x i v))
    (h0 : ∀ u, u ≠ 0 → (∀ i, x i u = 0) → 0 < (H u u).re) (u : V) (hu : u ≠ 0) : 0 < (H u u).re := by
  classical
  suffices key : ∀ s : Finset ι, ∀ u, u ≠ 0 → (∀ i, i ∉ s → x i u = 0) → 0 < (H u u).re from
    key Finset.univ u hu fun i hi => absurd (Finset.mem_univ i) hi
  have sq : ∀ i v, x i (x i v) = 0 := fun i v => by
    have : x i * x i = 0 := eq_of_add_self_eq (by rw [hxx, add_zero])
    exact congrArg (fun f : V →L[ℂ] V => f v) this
  have dec : ∀ i v, x i (x' i v) + x' i (x i v) = v := fun i v => congrArg (fun f : V →L[ℂ] V => f v) (hd i)
  have hKerStable3 : ∀ i k v, x k v = 0 → x k (x i v) = 0 := fun i k v hWitness => by
    have : x k (x i v) + x i (x k v) = 0 := congrArg (fun f : V →L[ℂ] V => f v) (hxx k i)
    rwa [hWitness, map_zero, add_zero] at this
  have hKerStablePrime : ∀ i k v, k ≠ i → x k v = 0 → x k (x' i v) = 0 := fun i k v hk hWitness => by
    have : x k (x' i v) + x' i (x k v) = 0 := congrArg (fun f : V →L[ℂ] V => f v) (ho k i hk)
    rwa [hWitness, map_zero, add_zero] at this
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun u hu h => h0 u hu fun i => h i (Finset.notMem_empty i)
  | insert i s hi ih =>
    intro u hu h
    have ih' : ∀ u, (∀ i, i ∉ s → x i u = 0) → 0 ≤ (H u u).re := fun u h => by
      by_cases e : u = 0
      · rw [e, map_zero, zero_re]
      · exact (ih u e h).le
    have m1 : ∀ k, k ∉ s → x k (x i u) = 0 := fun k hk => by
      by_cases e : k = i
      · rw [e, sq]
      · exact hKerStable3 _ _ _ (h k (by simp [e, hk]))
    have hVanish : ∀ k, k ∉ s → x k (x i (x' i u)) = 0 := fun k hk => by
      by_cases e : k = i
      · rw [e, sq]
      · exact hKerStable3 _ _ _ (hKerStablePrime _ _ _ e (h k (by simp [e, hk])))
    have e : H u u = H (x i (x' i u)) (x i (x' i u)) + H (x i u) (x i u) := by
      have : x i (x' i (x i (x' i u))) = x i (x' i u) := by
        have := dec i (x i (x' i u))
        rwa [sq, map_zero, add_zero] at this
      rw [h1, h2, this, h1, ← map_add, dec]
    rw [e, add_re]
    by_cases z : x i u = 0
    · have : x i (x' i u) ≠ 0 := by
        have := dec i u
        rw [z, map_zero, add_zero] at this
        rwa [this]
      exact add_pos_of_pos_of_nonneg (ih _ this hVanish) (ih' _ m1)
    · exact add_pos_of_nonneg_of_pos (ih' _ hVanish) (ih _ z m1)

end ProjectiveVarieties2.OperatorModel.hodgeSign
