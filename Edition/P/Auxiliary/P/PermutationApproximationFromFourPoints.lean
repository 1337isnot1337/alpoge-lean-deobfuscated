/- Reading edition
Shows that if cubic growth admits no four-point violation, a permutation approximation
hypothesis holds, using exponential bounds and asymptotic restrictions between tensor
powers of permutation and incidence tensors.
-/

module

public import P.Auxiliary.F.FourPointViolationDiagonalApprox
import P.Auxiliary.W.WalshCayleyGraphCutExpansion
import P.Auxiliary.Q.QuadrilateralInequalityCutComparison
import P.Auxiliary.P.PermutationTensorExpansionRestriction

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

namespace ProductExpansion
open SignedSumProduct

private theorem exp_neg_le_inv_pow {m : ℕ} (hm : 0 < m) : Real.exp (-(2 * m)) ≤ 1 / 2 ^ (m + 1) := by
  rw [Real.exp_neg, ← one_div, one_div_le_one_div (by positivity) (by positivity),
    show (2 * m : ℝ) = ((2 * m : ℕ) : ℝ) * 1 by push_cast; ring, Real.exp_nat_mul]
  calc (2 : ℝ) ^ (m + 1) ≤ 2 ^ (2 * m) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _

section
variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Nonempty P]
  {en : P → Bool → V}

open FiniteConstruction in
private theorem signed_approx_implies_bound
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v)
    (π : Equiv.Perm V) {β l C C' n J : ℕ} (hC' : 0 < C') (hn : 0 < n) (hIndexJ : J ≤ 2 ^ n)
    (h : SignedDyadicApprox (1 / 2 ^ (C' * n)) (1 / 2 ^ (C' * n + C * n + 1)) J
      (scale2 n (segmentPoint π (Fin (2 ^ β)))) (scale2 n (incidenceDiagonal en (Fin (2 ^ l))))) :
    HasDyadicApproximation (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)))
      (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0)
      (IsSignNetwork en fun _ => (l + 1) * n) ((C + C' + (l * Fintype.card P + 3)) * n)
      ((C + (l * Fintype.card P + 3)) * n) (C' * n) (C * n) ((l * Fintype.card P + 3) * n) := by
  obtain ⟨A, hh, Z, hA⟩ := h
  haveI : Nonempty V := ⟨en (Classical.arbitrary P) false⟩
  let e : Fin (2 ^ (β * n)) ≃ (Fin n → Fin (2 ^ β)) := Fintype.equivOfCardEq (by simp [pow_mul])
  let r : ∀ _ : V, Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)) → Fin n → Fin (2 ^ β) × Fin (2 ^ β) :=
    fun _ w i => (e w.1 i, e w.2 i)
  choose t ht ht' using fun j => exists_network_of_signed_local_apply (en := en) (A j) r
  have key : ∀ x, scale2 n (segmentPoint π (Fin (2 ^ β))) (fun v => r v (x v)) = segmentPoint π _ x :=
    fun x => tensor_pow_permutation_eq π e x
  have htAbsBound : ∀ x j, |t j x| ≤ 2 ^ (l * n * Fintype.card P) := fun x j => by
    simpa [Fintype.card_fun, ← pow_mul] using (ht j).abs_apply_le x
  have hSignNetworks : ∀ j, IsSignNetwork en (fun _ => l * n) (t j) := fun j =>
    sign_network_iff_uniform.2 ((ht j).of_card_eq2 (by simp only [Fintype.card_fin, Fintype.card_fun]; ring))
  rw [show (C + C' + (l * Fintype.card P + 3)) * n
    = (C + (l * Fintype.card P + 3)) * n + C' * n by ring]
  refine HasDyadicApproximation.of_sum_closed (Good := IsSignNetwork en fun _ => l * n) (fun t s ht => ?_)
    (has_dyadic_approx_of_scaled_error (b := l * n * Fintype.card P + n)
      (sign_network_iff_uniform.2 uniform_sign_network_zero) (by positivity) t
      hSignNetworks
      hh (fun x => Z fun v => r v (x v)) (fun x => ⟨?_, ?_⟩) (by nlinarith) (by nlinarith) hIndexJ
      fun x => ?_)
  · simpa [add_one_mul] using FiniteConstruction.sum_restricts_bound hc le_rfl t s ht
  · split_ifs <;> simp [one_le_pow₀]
  · calc ∑ j, |t j x| ≤ ∑ _j : Fin J, (2 : ℤ) ^ (l * n * Fintype.card P) :=
          sum_le_sum fun j _ => htAbsBound x j
      _ ≤ 2 ^ n * 2 ^ (l * n * Fintype.card P) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hIndexJ) (by positivity)
      _ = _ := by ring
  · have hx := hA fun v => r v (x v)
    rw [key] at hx
    simp only [ht', segmentPoint] at hx
    split_ifs at hx ⊢ <;> simpa using hx

open FiniteConstruction in
private theorem eventually_bound_of_asympRestricts
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v)
    (π : Equiv.Perm V) {β l : ℕ}
    (h : AsympRestricts cubicGrowth (segmentPoint π (Fin (2 ^ β))) (incidenceDiagonal en (Fin (2 ^ l)))) :
    ∃ n₀ : ℕ, ∀ C C' n : ℕ, 1 ≤ C → 1 ≤ C' → n₀ * (C + C') ^ 3 ≤ n →
      HasDyadicApproximation (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)))
        (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0)
        (IsSignNetwork en fun _ => (l + 1) * n)
        ((C + C' + (l * Fintype.card P + 3)) * n) ((C + (l * Fintype.card P + 3)) * n)
        (C' * n) (C * n) ((l * Fintype.card P + 3) * n) := by
  obtain ⟨f, ⟨c, hf⟩, H⟩ := h (Real.log 2) (Real.log_pos one_lt_two)
  refine ⟨8 * ⌈c⌉₊ + 1, fun C C' n hC hC' hn => ?_⟩
  have hnPos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hK : (1 : ℝ) ≤ 2 * ((C : ℝ) + C') := by
    have : (1 : ℝ) ≤ C := by exact_mod_cast hC
    have : (0 : ℝ) ≤ C' := by positivity
    linarith
  have hfAtDoubleSumLeN : f (2 * ((C : ℝ) + C')) ≤ n := by
    have h1 := Nat.le_ceil c
    have h2 : (((8 * ⌈c⌉₊ + 1) * (C + C') ^ 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : (0 : ℝ) ≤ ((C : ℝ) + C') ^ 3 := by positivity
    push_cast at h2
    nlinarith [hf _ hK, mul_le_mul_of_nonneg_right h1 h3]
  obtain ⟨J, hIndexJ, A, hh, Z, hA⟩ := H _ hK n hfAtDoubleSumLeN (1 / 2 ^ (C' * n))
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log two_pos] at hIndexJ
  refine signed_approx_implies_bound hc π hC' hnPos (by exact_mod_cast hIndexJ) ⟨A, hh, Z, fun x => (hA x).trans ?_⟩
  calc _ = Real.exp (-(2 * (((C + C') * n : ℕ) : ℝ))) := by congr 1; push_cast; ring
    _ ≤ _ := exp_neg_le_inv_pow (by positivity)
    _ = _ := by rw [show (C + C') * n + 1 = C' * n + C * n + 1 by ring]

end

theorem of_not_fourPointViolation (h : ¬ FourPointViolation cubicGrowth) : PermutationApproximationHypothesis := by
  refine ⟨5, fun ν k₀ => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * ν + k₀ + 1 := ⟨_, rfl⟩
  obtain ⟨g, hgProperty, hg⟩ := FiniteConstruction.exists_expander_generators a
  have hD : 0 < 4 ^ a := by positivity
  haveI : Nonempty (Fin (4 ^ a)) := ⟨⟨0, hD⟩⟩
  let en : (Fin (a * a) → BinaryField) × Fin (4 ^ a) → Bool → Fin (a * a) → BinaryField :=
    fun p c => cond c (p.1 + g p.2) p.1
  choose n₀ hn₀ using fun π => eventually_bound_of_asympRestricts (en := en)
    (fun S hS => FiniteConstruction.connected_of_cut_expansion hD hg S fun u p => hS (u, p)) π
    (FiniteConstruction.permutation_asymp_restricts_of_expansion h en (fun S _ => hg S) π)
  refine ⟨a * a, by nlinarith, 4 ^ a, g, 4 ^ a, 5, hD, ?_, le_rfl, hgProperty, le_rfl, univ.sup n₀,
    4 * Fintype.card ((Fin (a * a) → BinaryField) × Fin (4 ^ a)) + 3, fun C C' n hC hC' hn π =>
      hn₀ π C C' n hC hC' ((Nat.mul_le_mul_right _ (le_sup (mem_univ π))).trans hn)⟩
  rw [← pow_mul, show 4 = 2 ^ 2 from rfl, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end ProductExpansion

end AuxiliaryTheory
