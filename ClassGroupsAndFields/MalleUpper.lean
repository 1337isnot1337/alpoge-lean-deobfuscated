import ClassGroupsAndFields.Basic
import Mathlib.Data.Set.Card.Arithmetic

/-!
# The Malle upper bound

Reading edition of project 11, `P.M14822` (lines 10–50) and `P.M64306` (lines 10–61).
Assume the index divisibility law and a lower bound `a` on nonzero indices.
Then the a-th power of the radical is at most the absolute discriminant.
Sum the assumed unramified counts over the possible radicals `m ≤ X^(1/a)`.
-/

noncomputable section

namespace ClassGroupsAndFieldsReading

open NumberField Module

-- Project 11 · P.M14822 · lines 10–25
theorem primeFactors_prod_pow_dvd {n a : ℕ} (h : ∀ p ∈ n.primeFactors, p ^ a ∣ n) :
    (∏ p ∈ n.primeFactors, p) ^ a ∣ n := by
  have key : ∀ s ⊆ n.primeFactors, (∏ p ∈ s, p) ^ a ∣ n := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert q s hq ih =>
      intro hs
      have hqs : q ∈ n.primeFactors := hs (Finset.mem_insert_self q s)
      have hs' : s ⊆ n.primeFactors := (Finset.subset_insert q s).trans hs
      have hcop : Nat.Coprime q (∏ p ∈ s, p) := Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hqs)
          (Nat.prime_of_mem_primeFactors (hs' hp))).mpr fun e => hq (e ▸ hp)
      rw [Finset.prod_insert hq, mul_pow]
      exact (hcop.pow a a).mul_dvd_of_dvd_of_dvd (h q hqs) (ih hs')
  exact key _ subset_rfl

-- Project 11 · P.M14822 · lines 27–43
theorem radicalPow_le_discriminant (hdvd : RamifiedIndexPowerDvd) {a : ℕ} (K : EmbeddedField)
    (hidx : ∀ σ, index K σ = 0 ∨ a ≤ index K σ) :
    0 < ∏ p ∈ (discr K.1).natAbs.primeFactors, p ∧
      (∏ p ∈ (discr K.1).natAbs.primeFactors, p) ^ a ≤ (discr K.1).natAbs ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ ∏ p ∈ (discr K.1).natAbs.primeFactors, p := by
  have hD : (discr K.1).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (discr_ne_zero K.1)
  have hprimePowDvd : ∀ p ∈ (discr K.1).natAbs.primeFactors, p ^ a ∣ (discr K.1).natAbs := by
    intro p hp
    obtain ⟨hpp, hpDvdAbs, -⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨σ, hidxNe, hσ⟩ := hdvd K p hpp (Int.natCast_dvd.mpr hpDvdAbs)
    have haIdx : a ≤ index K σ := (hidx σ).resolve_left hidxNe
    have h : (p : ℤ) ^ a ∣ discr K.1 := (pow_dvd_pow _ haIdx).trans hσ
    exact Int.natCast_dvd.mp (by rw [Nat.cast_pow]; exact h)
  have hm := primeFactors_prod_pow_dvd hprimePowDvd
  refine ⟨Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos,
    Nat.le_of_dvd (Nat.pos_of_ne_zero hD) hm, fun p hp h => ?_⟩
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp h, hD⟩)

-- Project 11 · P.M14822 · lines 45–50
theorem le_rpow_one_div_of_pow_le {m a : ℕ} {X : ℝ} (ha : 0 < a) (h : (m : ℝ) ^ a ≤ X) :
    (m : ℝ) ≤ X ^ (1 / (a : ℝ)) := by
  calc (m : ℝ) = ((m : ℝ) ^ a) ^ ((a : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (Nat.cast_nonneg m) ha.ne').symm
    _ ≤ X ^ ((a : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = X ^ (1 / (a : ℝ)) := by rw [one_div]

-- Project 11 · P.M64306 · lines 10–61
theorem malleUpper_of_unramifiedOutside : MalleUpperOfUnramifiedOutside := by
  intro C hdvd hC d a g ha X hX
  have hX0 : 0 < X := by linarith
  set ε : ℝ := 1 / (g + 1 : ℝ)
  have hε : 0 ≤ ε := by positivity
  set N := ⌊X ^ (1 / (a : ℝ))⌋₊
  let T : ℕ → Set EmbeddedField := fun m => {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime →
      (p : ℤ) ∣ discr K.1 → p ∣ m}
  have hsub : {K : EmbeddedField | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧ ∀ σ, index K σ = 0 ∨ a ≤
      index K σ} ⊆
      ⋃ m ∈ Finset.Icc 1 N, T m := by
    rintro K ⟨hd, hdiscX, hidx⟩
    obtain ⟨hm0, hradPowLe, hprimes⟩ := radicalPow_le_discriminant hdvd K hidx
    have hradPowX : ((∏ p ∈ (discr K.1).natAbs.primeFactors, p : ℕ) : ℝ) ^ a ≤ X := by
      have h2 : (((∏ p ∈ (discr K.1).natAbs.primeFactors, p) ^ a : ℕ) : ℝ) ≤
          ((discr K.1).natAbs : ℝ) :=
        Nat.cast_le.mpr hradPowLe
      have hDX : ((discr K.1).natAbs : ℝ) = |(discr K.1 : ℝ)| := by
        rw [← Int.cast_natCast (R := ℝ) (discr K.1).natAbs, Int.natCast_natAbs, Int.cast_abs]
      rw [Nat.cast_pow, hDX] at h2
      exact h2.trans hdiscX
    refine Set.mem_iUnion₂.mpr ⟨_, Finset.mem_Icc.mpr ⟨hm0, Nat.le_floor ?_⟩, hd, hprimes⟩
    exact le_rpow_one_div_of_pow_le ha hradPowX
  have hfin : (⋃ m ∈ Finset.Icc 1 N, T m).Finite :=
    (Finset.Icc 1 N).finite_toSet.biUnion fun m hm => (hC d g m (Finset.mem_Icc.mp hm).1).1
  have hY : X ^ (1 / (a : ℝ)) ≤ X := by
    calc X ^ (1 / (a : ℝ)) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by
          rw [div_le_one (by exact_mod_cast ha)]; exact_mod_cast ha)
      _ = X := Real.rpow_one X
  have hTcard : ∀ m ∈ Finset.Icc 1 N, ((T m).ncard : ℝ) ≤ (C d g : ℝ) * X ^ ε := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hmN : (m : ℝ) ≤ X ^ (1 / (a : ℝ)) :=
        (Nat.cast_le.mpr hm.2).trans (Nat.floor_le (by positivity))
    calc ((T m).ncard : ℝ) ≤ C d g * (m : ℝ) ^ ε := (hC d g m hm.1).2
      _ ≤ C d g * X ^ ε :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (hmN.trans hY) hε)
            (by positivity)
  refine ⟨hfin.subset hsub, ?_⟩
  have hcard : (({K : EmbeddedField | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧
      ∀ σ, index K σ = 0 ∨ a ≤ index K σ}).ncard : ℝ) ≤ ∑ m ∈ Finset.Icc 1 N,
          ((T m).ncard : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr ((Set.ncard_le_ncard hsub hfin).trans
        ((Finset.Icc 1 N).set_ncard_biUnion_le T))
  calc _ ≤ ∑ m ∈ Finset.Icc 1 N, ((T m).ncard : ℝ) := hcard
    _ ≤ ∑ _m ∈ Finset.Icc 1 N, (C d g : ℝ) * X ^ ε := Finset.sum_le_sum hTcard
    _ = (N : ℝ) * ((C d g : ℝ) * X ^ ε) := by simp
    _ ≤ X ^ (1 / (a : ℝ)) * ((C d g : ℝ) * X ^ ε) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
    _ = C d g * X ^ (1 / (a : ℝ) + 1 / (g + 1 : ℝ)) := by rw [Real.rpow_add hX0]; ring

end ClassGroupsAndFieldsReading
