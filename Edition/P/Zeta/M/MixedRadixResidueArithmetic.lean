/- Reading edition
Proves that joining two residue digits is bijective, recovers the upper digit by division,
and separates modular linear combinations into residue and correction terms.
-/

module

public import P.Zeta.B.BinomialMatrixCoefficientBounds

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ZetaTheory.GridApproximation.BinomialDigitTransfer.MixedRadixArithmetic

def join2 (q m : ℕ) (p : ZMod q × ZMod m) : ZMod (q * m) := ((p.1.val + q * p.2.val : ℕ) : ZMod (q * m))

theorem join_representative_lt (q m : ℕ) [NeZero q] [NeZero m] (p : ZMod q × ZMod m) : p.1.val + q * p.2.val < q * m := by
  have h1 := ZMod.val_lt p.1
  have h2 := ZMod.val_lt p.2
  have h3 : p.2.val + 1 ≤ m := h2
  nlinarith

theorem join_val2 (q m : ℕ) [NeZero q] [NeZero m] (p : ZMod q × ZMod m) :
    (join2 q m p).val = p.1.val + q * p.2.val :=
  ZMod.val_natCast_of_lt (join_representative_lt q m p)

theorem join_bijective (q m : ℕ) [NeZero q] [NeZero m] : Function.Bijective (join2 q m) := by
  have hinj : Function.Injective (join2 q m) := by
    intro p p' h
    have hValEq := congrArg ZMod.val h
    rw [join_val2, join_val2] at hValEq
    have hq : 0 < q := NeZero.pos q
    have h1 : p.1.val = p'.1.val := by
      have := congrArg (· % q) hValEq
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] using this
    have h2 : p.2.val = p'.2.val := by
      have := congrArg (· / q) hValEq
      rwa [Nat.add_mul_div_left _ _ hq, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (ZMod.val_lt _),
        Nat.div_eq_of_lt (ZMod.val_lt _), zero_add, zero_add] at this
    exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩
  simp [ZMod.card]

theorem join_val_div_eq_upper (q m : ℕ) [NeZero q] [NeZero m] (p : ZMod q × ZMod m) :
    ((((join2 q m p).val / q : ℕ)) : ZMod m) = p.2 := by
  rw [join_val2, Nat.add_mul_div_left _ _ (NeZero.pos q), Nat.div_eq_of_lt (ZMod.val_lt _), zero_add,
    ZMod.natCast_zmod_val]

theorem cast_linear_sum_split_residues {N : ℕ} {k : Type} [Fintype k] (g z e u Q : k → ℤ) (E : k → ZMod N)
    (hE : ∀ l, ((e l : ℤ) : ZMod N) = E l) (hz : ∀ l, z l = e l + N * Q l) (q t : ℤ) :
    ((∑ l, g l * (z l + q * u l) - t : ℤ) : ZMod N) =
      ∑ l, (g l : ZMod N) * E l + ((∑ l, g l * (q * u l) - t : ℤ) : ZMod N) := by
  simp only [hz, ← hE]
  push_cast
  simp only [ZMod.natCast_self, zero_mul, add_zero, mul_add, Finset.sum_add_distrib]
  ring

open MeasureTheory AuxiliaryTheory.PrimeCoordinates in
theorem prob_mono8 {A B : SampleDomain → Prop} (h : ∀ o, A o → B o) : prob A ≤ prob B :=
  measureReal_mono fun o ho => h o ho

open MeasureTheory AuxiliaryTheory.PrimeCoordinates in
theorem prob_or_le_add3 (A B : SampleDomain → Prop) : prob (fun o => A o ∨ B o) ≤ prob A + prob B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

open MeasureTheory AuxiliaryTheory.PrimeCoordinates in
theorem prob_exists_le_sum2 {ι : Type} [Fintype ι] (A : ι → SampleDomain → Prop) :
    prob (fun o => ∃ i, A i o) ≤ ∑ i, prob (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold prob
  rw [e]
  exact measureReal_biUnion_finset_le _ _

end ZetaTheory.GridApproximation.BinomialDigitTransfer.MixedRadixArithmetic
