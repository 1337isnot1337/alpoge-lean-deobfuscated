/- Reading edition
Uses the Chinese remainder theorem and induction on the sieve cutoff to factor the sieve
density into local proportions modulo prime squares.
-/

module
public import P.Arithmetic.S.SquarefreePrimeDensityDefinitions
public import P.Arithmetic.M.MultiplicativityOfPolynomialRootCounts

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial

namespace SieveDensityProductFormula

theorem coprime_mod_iff (x n : ℕ) : (x % n).Coprime n ↔ x.Coprime n := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec, Nat.gcd_comm]

theorem card_periodic_inter_coprime_mul {a b : ℕ} (h : a.Coprime b) (P R : ℕ → Prop) [DecidablePred P] [DecidablePred R]
    (hP : ∀ x, P x ↔ P (x % a)) (hR : ∀ x, R x ↔ R (x % b)) :
    {x ∈ Finset.range (a * b) | P x ∧ R x}.card =
      {x ∈ Finset.range a | P x}.card * {x ∈ Finset.range b | R x}.card := by
  rw [← Finset.card_product]
  refine Finset.card_nbij' (fun x => (x % a, x % b))
    (fun p => (Nat.chineseRemainder h p.1 p.2 : ℕ)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx
    obtain ⟨hValLtOne8, hPx, hRescale⟩ := hx
    have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hValLtOne8)
    have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hValLtOne8)
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_range, Set.mem_prod, Set.mem_ofPred_eq]
    exact ⟨⟨Nat.mod_lt _ ha, (hP x).mp hPx⟩, ⟨Nat.mod_lt _ hb, (hR x).mp hRescale⟩⟩
  · intro p hp
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_range, Set.mem_prod,
      Set.mem_ofPred_eq] at hp
    obtain ⟨⟨hOneLt3, h1⟩, ⟨hTwoLt, h2⟩⟩ := hp
    have ha : a ≠ 0 := by rintro rfl; simp at hOneLt3
    have hb : b ≠ 0 := by rintro rfl; simp at hTwoLt
    have hc := (Nat.chineseRemainder h p.1 p.2).2
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨Nat.chineseRemainder_lt_mul h p.1 p.2 ha hb, (hP _).mpr ?_, (hR _).mpr ?_⟩
    · rw [hc.1, Nat.mod_eq_of_lt hOneLt3]
      exact h1
    · rw [hc.2, Nat.mod_eq_of_lt hTwoLt]
      exact h2
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx
    have hc := (Nat.chineseRemainder h (x % a) (x % b)).2
    have hCongr3 : (Nat.chineseRemainder h (x % a) (x % b) : ℕ) ≡ x [MOD a * b] :=
      (Nat.modEq_and_modEq_iff_modEq_mul h).mp
        ⟨hc.1.trans (Nat.mod_modEq x a), hc.2.trans (Nat.mod_modEq x b)⟩
    have ha : a ≠ 0 := by rintro rfl; simp at hx
    have hb : b ≠ 0 := by rintro rfl; simp at hx
    exact hCongr3.eq_of_lt_of_lt (Nat.chineseRemainder_lt_mul h _ _ ha hb) hx.1
  · intro p hp
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_range, Set.mem_prod,
      Set.mem_ofPred_eq] at hp
    have hc := (Nat.chineseRemainder h p.1 p.2).2
    ext
    · exact Eq.trans hc.1 (Nat.mod_eq_of_lt hp.1.1)
    · exact Eq.trans hc.2 (Nat.mod_eq_of_lt hp.2.1)

theorem sq_dvd_eval_iff_mod_of_sq_dvd (f : ℤ[X]) {n m : ℕ} (hnm : n ^ 2 ∣ m) (x : ℕ) :
    (n : ℤ) ^ 2 ∣ f.eval (x : ℤ) ↔ (n : ℤ) ^ 2 ∣ f.eval ((x % m : ℕ) : ℤ) := by
  have key := RootCountMultiplicative.dvd_eval_iff_dvd_eval_mod_self f (n ^ 2)
  have hcast : ((n ^ 2 : ℕ) : ℤ) = (n : ℤ) ^ 2 := by push_cast; rfl
  rw [← hcast, key x, key (x % m), Nat.mod_mod_of_dvd x hnm]

theorem primorial_succ_of_prime {z : ℕ} (hp : (z + 1).Prime) : primorial (z + 1) = primorial z * (z + 1) := by
  unfold primorial
  rw [Finset.range_add_one (n := z + 1), Finset.filter_insert, ite_eq_left hp,
    Finset.prod_insert (by simp), mul_comm]

theorem primorial_succ_of_not_prime {z : ℕ} (hp : ¬ (z + 1).Prime) : primorial (z + 1) = primorial z := by
  unfold primorial
  rw [Finset.range_add_one (n := z + 1), Finset.filter_insert, ite_eq_right hp]

theorem sieveModulus_succ_of_prime {z : ℕ} (hp : (z + 1).Prime) : sieveModulus (z + 1) = sieveModulus z * (z + 1) ^ 2 := by
  unfold sieveModulus
  rw [primorial_succ_of_prime hp, mul_pow]

theorem sieve_modulus_coprime_succ_sq {z : ℕ} (hp : (z + 1).Prime) : (sieveModulus z).Coprime ((z + 1) ^ 2) := by
  unfold sieveModulus
  refine Nat.Coprime.pow _ _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr ?_).symm
  rw [hp.dvd_primorial_iff]
  omega

theorem card_good_residues_succ_of_prime (f : ℤ[X]) {z : ℕ} (hp : (z + 1).Prime) :
    (admissibleResidues f (z + 1)).card = (admissibleResidues f z).card * goodResidueCount f (z + 1) := by
  have hcop := sieve_modulus_coprime_succ_sq hp
  set l := z + 1 with hl
  unfold admissibleResidues goodResidueCount
  rw [sieveModulus_succ_of_prime hp, ← card_periodic_inter_coprime_mul hcop
    (fun x => x.Coprime (sieveModulus z) ∧
      ∀ l' ∈ Finset.range (z + 1), l'.Prime → ¬ (l' : ℤ) ^ 2 ∣ f.eval ((x : ℕ) : ℤ))
    (fun x => x.Coprime l ∧ ¬ (l : ℤ) ^ 2 ∣ f.eval ((x : ℕ) : ℤ))]
  · refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
    rw [Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff two_pos, hl, Finset.range_add_one (n := z + 1),
      Finset.forall_mem_insert]
    constructor
    · rintro ⟨⟨hQx, hLogX⟩, hlast, hRest⟩
      exact ⟨⟨hQx, hRest⟩, hLogX, hlast hp⟩
    · rintro ⟨⟨hQx, hRest⟩, hLogX, hlast⟩
      exact ⟨⟨hQx, hLogX⟩, fun _ => hlast, hRest⟩
  · intro x
    refine and_congr (coprime_mod_iff x _).symm (forall₂_congr fun l' hl' => imp_congr_right fun hPremise4 => ?_)
    refine not_congr (sq_dvd_eval_iff_mod_of_sq_dvd f ?_ x)
    unfold sieveModulus
    refine pow_dvd_pow_of_dvd ((hPremise4.dvd_primorial_iff).mpr ?_) 2
    simpa [Nat.lt_succ_iff] using hl'
  · intro x
    refine and_congr ?_ (not_congr (sq_dvd_eval_iff_mod_of_sq_dvd f dvd_rfl x))
    rw [← Nat.coprime_pow_right_iff two_pos x l, ← Nat.coprime_pow_right_iff two_pos (x % l ^ 2) l,
      coprime_mod_iff]

theorem admissibleResidues_succ_of_not_prime (f : ℤ[X]) {z : ℕ} (hp : ¬ (z + 1).Prime) :
    admissibleResidues f (z + 1) = admissibleResidues f z := by
  unfold admissibleResidues
  rw [sieveModulus, primorial_succ_of_not_prime hp, ← sieveModulus]
  refine Finset.filter_congr fun x _ => and_congr_right fun _ => ?_
  rw [Finset.range_add_one (n := z + 1), Finset.forall_mem_insert]
  exact ⟨fun h => h.2, fun h => ⟨fun h' => absurd h' hp, h⟩⟩

end SieveDensityProductFormula

open SieveDensityProductFormula in
theorem sieve_density_product_formula : SieveDensityProductFormula := by
  intro f z
  induction z with
  | zero =>
    have hadm : admissibleResidues f 0 = {0} := by
      ext x
      simp [admissibleResidues, sieveModulus, primorial_zero, Nat.not_prime_zero]
    simp [sieveDensity, hadm, sieveModulus, primorial_zero, Finset.filter_singleton, Nat.not_prime_zero]
  | succ z ih =>
    by_cases hp : (z + 1).Prime
    · rw [Finset.range_add_one (n := z + 1), Finset.filter_insert, ite_eq_left hp, Finset.prod_insert (by simp), ← ih]
      unfold sieveDensity
      rw [card_good_residues_succ_of_prime f hp, sieveModulus_succ_of_prime hp, Nat.totient_mul (sieve_modulus_coprime_succ_sq hp)]
      push_cast
      rw [mul_div_mul_comm, mul_comm]
    · rw [Finset.range_add_one (n := z + 1), Finset.filter_insert, ite_eq_right hp, ← ih]
      unfold sieveDensity
      rw [admissibleResidues_succ_of_not_prime f hp, sieveModulus, primorial_succ_of_not_prime hp, ← sieveModulus]

end ArithmeticCore.PolynomialValues2
