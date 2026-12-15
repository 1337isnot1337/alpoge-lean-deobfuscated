/- Reading edition
Defines the map gluing a low residue and a high residue into one dyadic residue, proves it
bijective, packages it as an equivalence of product families, and translates low parts
bijectively.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ZetaTheory.Filter.CoordinateSplitting3

open ZeroEstimates AuxiliaryTheory

def join2 (n j : ℕ) (p : ZMod (2 ^ n) × ZMod (2 ^ (j - n))) : ZMod (2 ^ j) :=
  ((p.1.val + 2 ^ n * p.2.val : ℕ) : ZMod (2 ^ j))

theorem join_val {n j : ℕ} (hnj : n ≤ j) (p : ZMod (2 ^ n) × ZMod (2 ^ (j - n))) :
    (join2 n j p).val = p.1.val + 2 ^ n * p.2.val := by
  have h1 : p.1.val < 2 ^ n := ZMod.val_lt _
  have h2 : p.2.val + 1 ≤ 2 ^ (j - n) := ZMod.val_lt _
  have h3 : 2 ^ n * 2 ^ (j - n) = 2 ^ j := by rw [← pow_add, Nat.add_sub_cancel' hnj]
  have hlt : p.1.val + 2 ^ n * p.2.val < 2 ^ j := by
    calc p.1.val + 2 ^ n * p.2.val < 2 ^ n + 2 ^ n * p.2.val := Nat.add_lt_add_right h1 _
      _ = 2 ^ n * (p.2.val + 1) := by ring
      _ ≤ 2 ^ n * 2 ^ (j - n) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ j := h3
  unfold join2
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

theorem join_injective {n j : ℕ} (hnj : n ≤ j) : Function.Injective (join2 n j) := by
  intro p q h
  have hValEq := congrArg ZMod.val h
  rw [join_val hnj, join_val hnj] at hValEq
  have hP : 0 < 2 ^ n := by positivity
  have h1 : p.1.val = q.1.val := by
    have := congrArg (· % 2 ^ n) hValEq
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt p.1),
      Nat.mod_eq_of_lt (ZMod.val_lt q.1)] using this
  have h2 : p.2.val = q.2.val := by
    have := congrArg (· / 2 ^ n) hValEq
    simpa [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt (ZMod.val_lt p.1),
      Nat.div_eq_of_lt (ZMod.val_lt q.1)] using this
  exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)

theorem join_bijective {n j : ℕ} (hnj : n ≤ j) : Function.Bijective (join2 n j) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨join_injective hnj, ?_⟩
  simp only [Fintype.card_prod, ZMod.card]
  rw [← pow_add, Nat.add_sub_cancel' hnj]

abbrev LowDigits (κ m n : ℕ) : Type := CoordIndex2 κ m → ZMod (2 ^ n)

abbrev Top (κ m : ℕ) (k : Fin (m + 1) → ℕ) (n : ℕ) : Type := ∀ α : CoordIndex2 κ m, ZMod (2 ^ (k α.2 - n))

def splitEquiv2 {κ m : ℕ} {k : Fin (m + 1) → ℕ} {n : ℕ} (hk : ∀ i, n ≤ k i) :
    LowDigits κ m n × Top κ m k n ≃ ResidueBox (κ := κ) (fun i => 2 ^ k i) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans
    (Equiv.piCongrRight fun α : CoordIndex2 κ m => Equiv.ofBijective _ (join_bijective (hk α.2)))

theorem splitEquiv_apply {κ m : ℕ} {k : Fin (m + 1) → ℕ} {n : ℕ} (hk : ∀ i, n ≤ k i)
    (p : LowDigits κ m n × Top κ m k n) (α : CoordIndex2 κ m) : splitEquiv2 hk p α = join2 n (k α.2) (p.1 α, p.2 α) := rfl

def shiftLow {κ m : ℕ} {k : Fin (m + 1) → ℕ} {n : ℕ} (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (N : ℕ)
    (p : LowDigits κ m n × Top κ m k n) (x : weightedSimplex 𝓔 N) : LowDigits κ m n × Top κ m k n :=
  (fun α => p.1 α + ((gridLiftInt 𝓔 N x α : ℤ) : ZMod (2 ^ n)), p.2)

theorem shiftLow_bijective {κ m : ℕ} {k : Fin (m + 1) → ℕ} {n : ℕ} (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (N : ℕ)
    (x : weightedSimplex 𝓔 N) : Function.Bijective fun p : LowDigits κ m n × Top κ m k n => shiftLow 𝓔 N p x :=
  (Equiv.prodCongr (Equiv.addRight fun α => ((gridLiftInt 𝓔 N x α : ℤ) : ZMod (2 ^ n)))
    (Equiv.refl (Top κ m k n))).bijective

end ZetaTheory.Filter.CoordinateSplitting3
