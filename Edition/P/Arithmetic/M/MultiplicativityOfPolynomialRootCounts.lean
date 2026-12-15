/- Reading edition
Uses reduction of polynomial arguments modulo integers and the Chinese remainder
correspondence to prove multiplicativity of root counts for coprime moduli.
-/

module
public import P.Arithmetic.P.PowerFreeSieveEstimateStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial

namespace RootCountMultiplicative

theorem dvd_eval_iff_dvd_eval_mod_self (f : ℤ[X]) (n x : ℕ) :
    (n : ℤ) ∣ f.eval (x : ℤ) ↔ (n : ℤ) ∣ f.eval ((x % n : ℕ) : ℤ) := by
  have hsub : (n : ℤ) ∣ f.eval (x : ℤ) - f.eval ((x % n : ℕ) : ℤ) := by
    refine dvd_trans ?_ (Polynomial.sub_dvd_eval_sub _ _ f)
    refine ⟨((x / n : ℕ) : ℤ), ?_⟩
    have h : ((x % n : ℕ) : ℤ) + (n : ℤ) * ((x / n : ℕ) : ℤ) = (x : ℤ) := by
      exact_mod_cast Nat.mod_add_div x n
    linarith
  constructor
  · intro hx
    simpa using dvd_sub hx hsub
  · intro hr
    simpa using dvd_add hsub hr

theorem coprime_mul_dvd_iff {a b : ℕ} (h : a.Coprime b) (z : ℤ) :
    ((a * b : ℕ) : ℤ) ∣ z ↔ (a : ℤ) ∣ z ∧ (b : ℤ) ∣ z := by
  push_cast
  refine ⟨fun hz => ⟨dvd_trans (dvd_mul_right _ _) hz, dvd_trans (dvd_mul_left _ _) hz⟩, fun hz => ?_⟩
  exact (Nat.isCoprime_iff_coprime.mpr h).mul_dvd hz.1 hz.2

end RootCountMultiplicative

open RootCountMultiplicative in
theorem root_count_multiplicative : RootCountMultiplicative := by
  intro f a b h
  unfold rootCountMod2
  rw [← Finset.card_product]
  refine Finset.card_nbij' (fun x => (x % a, x % b))
    (fun p => (Nat.chineseRemainder h p.1 p.2 : ℕ)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx
    obtain ⟨hValLtOne8, hdvd⟩ := hx
    have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hValLtOne8)
    have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hValLtOne8)
    rw [coprime_mul_dvd_iff h] at hdvd
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_range, Set.mem_prod, Set.mem_ofPred_eq]
    exact ⟨⟨Nat.mod_lt _ ha, (dvd_eval_iff_dvd_eval_mod_self f a x).mp hdvd.1⟩,
      ⟨Nat.mod_lt _ hb, (dvd_eval_iff_dvd_eval_mod_self f b x).mp hdvd.2⟩⟩
  · intro p hp
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_range, Set.mem_prod,
      Set.mem_ofPred_eq] at hp
    obtain ⟨⟨hOneLt3, h1⟩, ⟨hTwoLt, h2⟩⟩ := hp
    have ha : a ≠ 0 := by rintro rfl; simp at hOneLt3
    have hb : b ≠ 0 := by rintro rfl; simp at hTwoLt
    have hc := (Nat.chineseRemainder h p.1 p.2).2
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨Nat.chineseRemainder_lt_mul h p.1 p.2 ha hb, ?_⟩
    rw [coprime_mul_dvd_iff h, dvd_eval_iff_dvd_eval_mod_self f a, dvd_eval_iff_dvd_eval_mod_self f b, hc.1, hc.2,
      Nat.mod_eq_of_lt hOneLt3, Nat.mod_eq_of_lt hTwoLt]
    exact ⟨h1, h2⟩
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

end ArithmeticCore.PolynomialValues2
