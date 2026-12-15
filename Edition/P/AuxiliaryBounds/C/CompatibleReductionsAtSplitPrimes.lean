/- Reading edition
Constructs compatible ring maps from integers to ZMod pⁿ with kernel 𝔓ⁿ for unramified
primes of norm p, and installs them into the field data with simp lemmas.
-/

module
public import P.AuxiliaryBounds.V.VanishingLiftWitnessScales
public import P.ZeroEstimates.F.FrobeniusSharesAndKernelPrimeSums
public import P.ZeroEstimates.S.SplitPrimeFrobeniusCounting
public import P.ZeroEstimates.R.ResidueHomomorphismsAndFrobenius

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory ZeroEstimates.Field

section NumberFieldSection2
variable {L : Type} [Field L] [NumberField L]

theorem exists_compatible_reductions {P : Nat.Primes} (hG : Good L P) {𝔓 : Ideal (𝓞 L)} (hPMem2 : 𝔓.IsPrime)
    (hN : Ideal.absNorm 𝔓 = (P : ℕ)) :
    ∃ primePowerReduction : ∀ n : ℕ, 𝓞 L →+* ZMod ((P : ℕ) ^ n), (∀ n, RingHom.ker (primePowerReduction n) = 𝔓 ^ n) ∧
      ∀ (n : ℕ) (a : 𝓞 L), (((primePowerReduction (n + 1) a).val : ℕ) : ZMod ((P : ℕ) ^ n)) = primePowerReduction n a := by
  have hPp : (P : ℕ).Prime := P.2
  have : Fact (P : ℕ).Prime := ⟨hPp⟩
  have hmem : (((P : ℕ) : ℤ) : 𝓞 L) ∈ 𝔓 := by
    have h0 := Ideal.absNorm_mem 𝔓
    rw [hN] at h0
    exact_mod_cast h0
  have hSpanPMaximal : (Ideal.span {((P : ℕ) : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast hPp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hPp)).isMaximal (by simpa using hPp.ne_zero)
  have hle : Ideal.span {((P : ℕ) : ℤ)} ≤ 𝔓.under ℤ := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.under, Ideal.mem_comap]
    simpa using hmem
  have hSpanPEqUnder : Ideal.span {((P : ℕ) : ℤ)} = 𝔓.under ℤ :=
    hSpanPMaximal.eq_of_le (Ideal.IsPrime.ne_top (Ideal.IsPrime.under ℤ 𝔓)) hle
  have hMemPrimesOver : 𝔓 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := ⟨hPMem2, ⟨hSpanPEqUnder⟩⟩
  have := prime_over_is_maximal hPp hMemPrimesOver
  have := hMemPrimesOver.2
  have hf : 𝔓.inertiaDeg ℤ = 1 := by
    have h := abs_norm_eq_pow_inertia_deg hMemPrimesOver
    rw [hN] at h
    exact (Nat.pow_eq_self_iff hPp.one_lt).1 h.symm
  have hq := fun n : ℕ => ZeroEstimates.Field.quotient_prime_pow_surjective_and_ker (L := L) (P : ℕ) hG 𝔓 hf n
  let e : ∀ n : ℕ, (𝓞 L ⧸ 𝔓 ^ n) ≃+* ZMod ((P : ℕ) ^ n) := fun n =>
    ((RingHom.quotientKerEquivOfSurjective (hq n).1).symm.trans
      (Ideal.quotEquivOfEq (by rw [(hq n).2]; norm_cast))).trans
      (Int.quotientSpanNatEquivZMod ((P : ℕ) ^ n))
  refine ⟨fun n => (e n).toRingHom.comp (Ideal.Quotient.mk (𝔓 ^ n)), fun n => ?_, ?_⟩
  · ext x
    simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  · intro n x
    have hc : (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n))).comp
        ((e (n + 1)).toRingHom.comp (Ideal.Quotient.mk (𝔓 ^ (n + 1)))) =
        (e n).toRingHom.comp (Ideal.Quotient.mk (𝔓 ^ n)) := by
      ext y
      obtain ⟨k, hk⟩ := (hq (n + 1)).1 (Ideal.Quotient.mk _ y)
      have hxk : y - (k : 𝓞 L) ∈ 𝔓 ^ (n + 1) := by
        rw [← Ideal.Quotient.eq, ← hk]
        simp
      have hSubMemPow : y - (k : 𝓞 L) ∈ 𝔓 ^ n := Ideal.pow_le_pow_right (Nat.le_succ n) hxk
      have h1 : Ideal.Quotient.mk (𝔓 ^ (n + 1)) y = Ideal.Quotient.mk (𝔓 ^ (n + 1)) (k : 𝓞 L) :=
        Ideal.Quotient.eq.2 hxk
      have h2 : Ideal.Quotient.mk (𝔓 ^ n) y = Ideal.Quotient.mk (𝔓 ^ n) (k : 𝓞 L) :=
        Ideal.Quotient.eq.2 hSubMemPow
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, h1, h2, map_intCast]
    have := congrArg (fun f => f x) hc
    simp only [RingHom.comp_apply, ZMod.castHom_apply] at this
    simp only [RingHom.comp_apply]
    rw [← this, ZMod.cast_eq_val]

theorem unramified_of_mem_splitPrimes {P : Nat.Primes} (hP : (P : ℕ) ∈ splitPrimes L) : Good L P := by
  obtain ⟨_, h1⟩ := hP
  unfold frobeniusShare at h1
  split_ifs at h1 with hc
  · exact hc.2
  · exact absurd h1 zero_ne_one

theorem absNorm_eq_of_mem_primesOver {P : Nat.Primes} (hP : (P : ℕ) ∈ splitPrimes L) {𝔓 : Ideal (𝓞 L)}
    (hPMem2 : 𝔓 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L)) : Ideal.absNorm 𝔓 = (P : ℕ) :=
  (absNorm_eq_and_not_dvd_discr hP hPMem2).1

end NumberFieldSection2

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

def chosenReduction2 (SubFamily : Set Nat.Primes) (𝔓 : Nat.Primes → Ideal (𝓞 L))
    (h : ∀ P ∈ SubFamily, Good L P ∧ (𝔓 P).IsPrime ∧ Ideal.absNorm (𝔓 P) = (P : ℕ)) (P : Nat.Primes) (hP : P ∈ SubFamily)
    (n : ℕ) : 𝓞 L →+* ZMod ((P : ℕ) ^ n) :=
  (exists_compatible_reductions (h P hP).1 (h P hP).2.1 (h P hP).2.2).choose n

def withPrimeIdeals (SubFamily : Set Nat.Primes) (𝔓 : Nat.Primes → Ideal (𝓞 L))
    (h : ∀ P ∈ SubFamily, Good L P ∧ (𝔓 P).IsPrime ∧ Ideal.absNorm (𝔓 P) = (P : ℕ)) : Setup2 L :=
  { w with
    SubFamily := SubFamily
    hPrimeCondition4 := fun P hP => (h P hP).1
    ι := fun P hP => (ZMod.castHom (dvd_pow_self (P : ℕ) one_ne_zero) (algClosureZMod P)).comp (chosenReduction2 SubFamily 𝔓 h P hP 1)
    reduction_exists := chosenReduction2 SubFamily 𝔓 h
    atBadPrimes := fun P hP n a => (exists_compatible_reductions (h P hP).1 (h P hP).2.1 (h P hP).2.2).choose_spec.2 n a
    mapApply := fun P hP a => by
      simp only [RingHom.comp_apply, ZMod.castHom_apply]
      exact ZMod.cast_eq_val _ }

variable (SubFamily : Set Nat.Primes) (𝔓 : Nat.Primes → Ideal (𝓞 L))
  (h : ∀ P ∈ SubFamily, Good L P ∧ (𝔓 P).IsPrime ∧ Ideal.absNorm (𝔓 P) = (P : ℕ))

@[simp] theorem withPrimeIdeals_toLocal : (w.withPrimeIdeals SubFamily 𝔓 h).toLocalExpansionData = w.toLocalExpansionData := rfl

@[simp] theorem withPrimeIdeals_canonical : (w.withPrimeIdeals SubFamily 𝔓 h).supportedSet = w.supportedSet := rfl

@[simp] theorem withPrimeIdeals_m0 : (w.withPrimeIdeals SubFamily 𝔓 h).m0 = w.m0 := rfl

@[simp] theorem withPrimeIdeals_derivation : (w.withPrimeIdeals SubFamily 𝔓 h).toBase5 = w.toBase5 := rfl

@[simp] theorem withPrimeIdeals_subFamily : (w.withPrimeIdeals SubFamily 𝔓 h).SubFamily = SubFamily := rfl

theorem ker_withPrimeIdeals_reduction (P : Nat.Primes) (hP : P ∈ SubFamily) (n : ℕ) :
    RingHom.ker ((w.withPrimeIdeals SubFamily 𝔓 h).reduction_exists P hP n) = 𝔓 P ^ n :=
  (exists_compatible_reductions (h P hP).1 (h P hP).2.1 (h P hP).2.2).choose_spec.1 n

theorem gatherAt_eq_zero_iff {P : Nat.Primes} (hP : P ∈ SubFamily) (n : ℕ) (a : 𝓞 L) :
    (w.withPrimeIdeals SubFamily 𝔓 h).primePowerReduction P n a = 0 ↔ a ∈ 𝔓 P ^ n := by
  have hP' : P ∈ (w.withPrimeIdeals SubFamily 𝔓 h).SubFamily := hP
  rw [← ker_withPrimeIdeals_reduction w SubFamily 𝔓 h P hP n, RingHom.mem_ker]
  simp only [Setup2.primePowerReduction, dif_pos hP']
  rfl

end Setup2

end ZeroEstimates.Field.Quantitative2
