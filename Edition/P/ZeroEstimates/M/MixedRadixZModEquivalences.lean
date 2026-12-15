/- Reading edition
Constructs mixed-radix bijections between products of cyclic rings and lifts them
coordinatewise to indexed function spaces, together with evaluation formulas and
elementary modular carry equivalences.
-/

module
public import P.ZeroEstimates.F.FieldReductionBasics

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field
namespace TowerDigitHelpers

theorem mixed_radix_injective (s m : ℕ) [NeZero s] [NeZero m] :
    Function.Injective fun p : ZMod s × ZMod m => ((p.1.val + s * p.2.val : ℕ) : ZMod (s * m)) := by
  rintro ⟨a, z⟩ ⟨a', z'⟩ h
  have hs : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have ha := ZMod.val_lt a
  have ha' := ZMod.val_lt a'
  have hz := ZMod.val_lt z
  have hz' := ZMod.val_lt z'
  have hlt : a.val + s * z.val < s * m := by nlinarith
  have hlt' : a'.val + s * z'.val < s * m := by nlinarith
  have h0 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt'] at h0
  have h1 : a.val = a'.val := by
    have := congrArg (· % s) h0
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at this
    exact this
  have h2 : z.val = z'.val := by
    rw [h1] at h0
    exact Nat.eq_of_mul_eq_mul_left hs (by omega)
  exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)

def mixedRadixEquiv (s m : ℕ) [NeZero s] [NeZero m] : ZMod s × ZMod m ≃ ZMod (s * m) :=
  Equiv.ofBijective (fun p => ((p.1.val + s * p.2.val : ℕ) : ZMod (s * m)))
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨mixed_radix_injective s m, by simp [ZMod.card]⟩)

theorem mixed_radix_equiv_apply (s m : ℕ) [NeZero s] [NeZero m] (p : ZMod s × ZMod m) :
    mixedRadixEquiv s m p = ((p.1.val + s * p.2.val : ℕ) : ZMod (s * m)) :=
  rfl

theorem cast_add_mul_eq_mod_add_mul_carry (s m m' x t : ℕ) (hm : s * m = m') :
    ((x + s * t : ℕ) : ZMod m') = ((x % s + s * ((t + x / s) % m) : ℕ) : ZMod m') := by
  subst hm
  have e1 : x + s * t = x % s + s * ((t + x / s) % m) + s * m * ((t + x / s) / m) := by
    have h1 := Nat.mod_add_div x s
    have h2 := Nat.mod_add_div (t + x / s) m
    calc x + s * t = x % s + s * (x / s) + s * t := by rw [h1]
      _ = x % s + s * (t + x / s) := by ring
      _ = x % s + s * ((t + x / s) % m + m * ((t + x / s) / m)) := by rw [h2]
      _ = _ := by ring
  rw [e1, Nat.cast_add, Nat.cast_mul (s * m), ZMod.natCast_self, zero_mul, add_zero]

theorem mod_ne_self_iff_le (a m : ℕ) (hm : 0 < m) : a % m ≠ a ↔ m ≤ a := by
  constructor
  · intro h
    by_contra h'
    exact h (Nat.mod_eq_of_lt (by omega))
  · intro h h'
    have := Nat.mod_lt a hm
    omega

theorem mul_le_add_mul_iff_le_add_div (s m x B : ℕ) (hs : 0 < s) : s * m ≤ x + s * B ↔ m ≤ B + x / s := by
  rcases le_or_gt m B with h | h
  · exact ⟨fun _ => le_trans h (Nat.le_add_right _ _),
      fun _ => le_trans (Nat.mul_le_mul_left _ h) (Nat.le_add_left _ _)⟩
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h.le
    rw [show s * (B + t) = s * B + s * t by ring, show x + s * B = s * B + x by ring,
      Nat.add_le_add_iff_left, Nat.add_le_add_iff_left, Nat.le_div_iff_mul_le hs, mul_comm]

variable {D : Type}

def copySumMixedRadixEquiv (s m m' : ℕ) [NeZero s] [NeZero m] (hm : s * m = m') : ResidueVector D s × ResidueVector D m ≃ ResidueVector D m' where
  toFun p j := ZMod.ringEquivCongr hm (mixedRadixEquiv s m (p.1 j, p.2 j))
  invFun x := (fun j => ((mixedRadixEquiv s m).symm ((ZMod.ringEquivCongr hm).symm (x j))).1,
    fun j => ((mixedRadixEquiv s m).symm ((ZMod.ringEquivCongr hm).symm (x j))).2)
  left_inv p := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> simp
  right_inv x := by
    funext j
    simp

theorem copySumMixedRadixEquiv_apply (s m m' : ℕ) [NeZero s] [NeZero m] (hm : s * m = m') (p : ResidueVector D s × ResidueVector D m)
    (j : D) : copySumMixedRadixEquiv s m m' hm p j = (((p.1 j).val + s * (p.2 j).val : ℕ) : ZMod m') := by
  show ZMod.ringEquivCongr hm (mixedRadixEquiv s m (p.1 j, p.2 j)) = _
  rw [mixed_radix_equiv_apply, map_natCast]

end TowerDigitHelpers
end ZeroEstimates.Field
