/- Reading edition
Bounds a positive integer `w` by `torsionBound2 d` when its Euler totient is at most
`d`. The totient of a number field's torsion order is at most its rational degree, and
every root of unity raised to the torsion order is one. These assemble the bounded
torsion exponent specification. Warnings: `torsionBound2` and
`pow_torsionOrder_eq_one2` carry numeric suffixes.
-/

module
public import P.Roth.S.SimpleRecurrencePositivitySpecs
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField NumberField.Units

private theorem le_torsionBound_of_totient_le {w d : ℕ} (hw : 0 < w) (hφ : w.totient ≤ d) :
    w ≤ torsionBound2 d := by
  unfold torsionBound2
  have hd : ∀ p ∈ w.primeFactors, p ^ w.factorization p ≤ 2 * d ∧ p ≤ d + 1 := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have ha : 0 < w.factorization p :=
      hpp.factorization_pos_of_dvd hw.ne' (Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨a, ha'⟩ : ∃ a, w.factorization p = a + 1 := ⟨_, (Nat.succ_pred_eq_of_pos ha).symm⟩
    have hle : (p ^ w.factorization p).totient ≤ d :=
      (Nat.le_of_dvd (Nat.totient_pos.2 hw) (Nat.totient_dvd_of_dvd (Nat.ordProj_dvd w p))).trans hφ
    rw [ha', Nat.totient_prime_pow_succ hpp] at hle
    rw [ha']
    have h2 := hpp.two_le
    have h1 : 1 ≤ p ^ a := Nat.one_le_pow _ _ hpp.pos
    constructor
    · calc p ^ (a + 1) = p ^ a * p := pow_succ _ _
        _ ≤ p ^ a * (2 * (p - 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (p ^ a * (p - 1)) := by ring
        _ ≤ 2 * d := Nat.mul_le_mul_left _ hle
    · have : p - 1 ≤ p ^ a * (p - 1) := Nat.le_mul_of_pos_left _ h1
      omega
  have hcard : w.primeFactors.card ≤ d + 1 := by
    calc w.primeFactors.card ≤ (Finset.Icc 1 (d + 1)).card :=
          Finset.card_le_card fun p hp => Finset.mem_Icc.2
            ⟨(Nat.prime_of_mem_primeFactors hp).one_le, (hd p hp).2⟩
      _ = d + 1 := by simp
  have hOneLeD : 1 ≤ d := (Nat.totient_pos.2 hw).trans_le hφ
  calc w = ∏ p ∈ w.primeFactors, p ^ w.factorization p :=
        Nat.prod_primeFactors_pow_factorization hw.ne'
    _ ≤ (2 * d) ^ w.primeFactors.card := Finset.prod_le_pow_card _ _ _ fun p hp => (hd p hp).1
    _ ≤ (2 * d) ^ (d + 1) := Nat.pow_le_pow_right (by omega) hcard

private theorem torsionOrder_totient_le_finrank (K : Type) [Field K] [NumberField K] :
    (torsionOrder K).totient ≤ Module.finrank ℚ K := by
  obtain ⟨μ, hμ⟩ : ∃ μ : torsion K, orderOf μ = torsionOrder K :=
    IsCyclic.exists_ofOrder_eq_natCard
  rw [← IsPrimitiveRoot.iff_orderOf, ← IsPrimitiveRoot.coe_submonoidClass_iff,
    ← IsPrimitiveRoot.coe_units_iff] at hμ
  replace hμ := hμ.map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have h := IsPrimitiveRoot.lcm_totient_le_finrank (K := ℚ) hμ hμ
    (Polynomial.cyclotomic.irreducible_rat (Nat.lcm_pos (torsionOrder_pos K) (torsionOrder_pos K)))
  simpa using h

private theorem pow_torsionOrder_eq_one2 {K : Type} [Field K] {ζ : K}
    {m : ℕ} (hm : 0 < m) (hζ : ζ ^ m = 1) : ζ ^ torsionOrder K = 1 := by
  have hpos : 0 < orderOf ζ := (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, hζ⟩).orderOf_pos
  have : NeZero (orderOf ζ) := ⟨hpos.ne'⟩
  exact ((IsPrimitiveRoot.orderOf ζ).pow_eq_one_iff_dvd _).2
    (dvd_torsionOrder_of_isPrimitiveRoot (IsPrimitiveRoot.orderOf ζ))

theorem exists_bounded_torsion_exponent : TorsionOrderBoundSpec := by
  intro K _ _
  refine ⟨torsionOrder K, torsionOrder_pos K,
    le_torsionBound_of_totient_le (torsionOrder_pos K) (torsionOrder_totient_le_finrank K), ?_⟩
  rintro ζ ⟨m, hm, hζ⟩
  exact pow_torsionOrder_eq_one2 hm hζ

end ArithmeticCore.Roth2.Subspace2
