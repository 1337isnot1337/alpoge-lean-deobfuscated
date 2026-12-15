/- Reading edition
Shows that splitting a residue modulo 2^k into its low n bits and high quotient is
bijective, and that this split preserves nondegeneracy and the associated partition
element.
-/

module
public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.ZeroEstimates.D.DigitTruncationGramBound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.DyadicSplit

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality

def split (n k : ℕ) (x : ZMod (2 ^ k)) : ZMod (2 ^ n) × ZMod (2 ^ (k - n)) :=
  ((x.val : ZMod (2 ^ n)), ((x.val / 2 ^ n : ℕ) : ZMod (2 ^ (k - n))))

theorem split_bijective {n k : ℕ} (hn : n ≤ k) : Function.Bijective (split n k) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => ?_, ?_⟩
  · simp only [split, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : x.val % 2 ^ n = y.val % 2 ^ n := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
    have e2 : x.val / 2 ^ n = y.val / 2 ^ n := by
      have h3 := congrArg ZMod.val h2
      rwa [ZMod.val_natCast_of_lt (ZeroEstimates.val_div_pow_lt_pow hn x), ZMod.val_natCast_of_lt (ZeroEstimates.val_div_pow_lt_pow hn y)]
        at h3
    apply ZMod.val_injective
    rw [← Nat.div_add_mod x.val (2 ^ n), ← Nat.div_add_mod y.val (2 ^ n), e1, e2]
  · rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, ← pow_add, Nat.add_sub_cancel' hn]

theorem nondegenerate_split_family {n k : ℕ} (hn : n ≤ k) {B : SampleDomain → ZMod (2 ^ k)} (hB : Uniform2 B) :
    Uniform2 (pair2 (fun o => ((B o).val : ZMod (2 ^ n))) fun o => (((B o).val / 2 ^ n : ℕ) : ZMod (2 ^ (k - n)))) :=
  DigitPartitions.nondegenerate_comp_bijective hB (split_bijective hn)

theorem partition_element_split_dyadic {K : Type} [Field K] (W : EquivariantModel K) {n k : ℕ} (hn : n ≤ k) (B : SampleDomain → ZMod (2 ^ k)) :
    partitionValue W (pair2 (fun o => ((B o).val : ZMod (2 ^ n))) fun o => (((B o).val / 2 ^ n : ℕ) : ZMod (2 ^ (k - n)))) =
      partitionValue W B := by
  refine partitionElement_eq_of_refines (fun ω ω' h => ?_) (fun ω ω' h => (split_bijective hn).1 h)
  show split n k (B ω) = split n k (B ω')
  rw [h]

end ZetaTheory.Filter.DyadicSplit
