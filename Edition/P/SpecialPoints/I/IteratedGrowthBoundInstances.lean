/- Reading edition
Develops typeclass machinery bounding sizes of numbers by iterates of a growth function,
with instances for arithmetic, exponentials, logarithms, factorials and Ackermann, plus
bounded existentials and polynomial growth predicates.
-/

import Mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimuraBounds2.N

def iterate4 (F : ℕ → ℕ) (k : ℕ) : ℕ → ℕ := F^[k]
variable {F G : ℕ → ℕ} {i j k R R' a b : ℕ} {x y : ℝ}
theorem hundred_le_lam (b : ℕ) : 2 ^ 2 ^ (b + 5) ≤ ack 6 b := by
  have h : ∀ n, 2 ^ n ≤ ack 3 n := fun n => by rw [ack_three, pow_add]; have := Nat.one_le_two_pow (n := n); omega
  calc 2 ^ 2 ^ (b + 5) ≤ ack 3 (ack 3 (ack 4 b)) := (h _).trans (ack_mono_right 3 ((h _).trans (ack_mono_right 3 (by
        have := add_add_one_le_ack 4 b; omega))))
    _ = ack 4 (b + 1 + 1) := by rw [ack_succ_succ 3, ack_succ_succ 3]
    _ ≤ _ := (ack_succ_right_le_ack_succ_left _ _).trans (ack_succ_right_le_ack_succ_left _ _)
theorem add_three_pow_self_le_two_pow_two_pow (b : ℕ) : (b + 3) ^ (b + 3) ≤ 2 ^ 2 ^ (b + 5) := by
  have h : (b + 3) * (b + 3) ≤ 2 ^ (b + 5) := by
    induction b with
    | zero => simp
    | succ b h => rw [show b + 1 + 5 = b + 5 + 1 from rfl, pow_succ]; nlinarith
  exact (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right two_pos h))
class Sc (F : ℕ → ℕ) : Prop where
  mono : Monotone F
  le : ∀ b, 2 ^ 2 ^ (b + 5) ≤ F b
class FinitenessStatement (F : ℕ → ℕ) : Prop where le : ∀ b, ack 6 b ≤ F b
variable [γ : Sc F]
omit γ in
theorem iterate_succ_apply2 (k R : ℕ) : iterate4 F (k + 1) R = F (iterate4 F k R) := Function.iterate_succ_apply' _ _ _
omit γ in
theorem iterate_add_apply_rev (j i R : ℕ) : iterate4 F (i + j) R = iterate4 F j (iterate4 F i R) := by rw [add_comm]; exact Function.iterate_add_apply _ _ _ _
theorem monotone_A (k : ℕ) (h : R ≤ R') : iterate4 F k R ≤ iterate4 F k R' := γ.mono.iterate k h
theorem le_ack_iterate2 (k R : ℕ) : R ≤ iterate4 F k R := Function.id_le_iterate_of_id_le (fun n =>
  (le_self_add.trans (Nat.lt_two_pow_self.trans Nat.lt_two_pow_self).le).trans (γ.le n)) k R
class SizeCost (α : Type) where sizeCost : α → ℝ
instance : SizeCost ℕ := ⟨(↑)⟩
instance : SizeCost ℝ := ⟨abs⟩
instance : SizeCost ℤ := ⟨fun z => z.natAbs⟩
instance : SizeCost ℚ := ⟨fun q => (max q.num.natAbs q.den : ℕ)⟩
variable {α : Type} [SizeCost α] {c : α} {P Q : α → Prop}
class IsPlaneNorm (G : semiOutParam (ℕ → ℕ)) (R : semiOutParam ℕ) (c : α) : Prop where le : SizeCost.sizeCost c ≤ G R
class SizeLeIterate (F : ℕ → ℕ) (k R : ℕ) (c : α) : Prop where le : SizeCost.sizeCost c ≤ iterate4 F k R
class ShiftedBaseIndex (j k : ℕ) (i : outParam ℕ) : Prop where eq : k = i + j
class TaggedIndex (b : Bool) : Prop where eq : b = true
instance : TaggedIndex (no_index true) := ⟨rfl⟩
class Support2 (R c : ℕ) : Prop where le : c ≤ R
inductive BoundedExists (G : ℕ → ℕ) (R : ℕ) (P : α → Prop) : Prop
  | intro (c : α) [n : IsPlaneNorm G R c] (h : P c) : BoundedExists G R P
instance : ShiftedBaseIndex j (no_index (i + j)) i := ⟨rfl⟩
instance [h : Support2 b a] : Support2 (R + b) a := ⟨h.le.trans le_add_self⟩
instance [h : Support2 b a] : Support2 (b + R) a := ⟨h.le.trans le_self_add⟩
instance : Support2 a a := ⟨le_rfl⟩
theorem SizeLeIterate.nat_cast_bound (h : SizeLeIterate F k R a) : a ≤ iterate4 F k R := Nat.cast_le.1 h.le
theorem SizeLeIterate.of_dist_le2 (h : a ≤ iterate4 F k R) : SizeLeIterate F k R a := ⟨Nat.cast_le.2 h⟩
theorem SizeLeIterate.up (h : SizeCost.sizeCost c ≤ ((iterate4 F k R : ℝ) + 3) ^ (iterate4 F k R + 3)) : SizeLeIterate F (k + 1) R c := ⟨h.trans (by
  rw [iterate_succ_apply2]; exact_mod_cast (add_three_pow_self_le_two_pow_two_pow _).trans (γ.le _))⟩
theorem SizeLeIterate.hAngleMono (h : SizeCost.sizeCost c ≤ ((iterate4 F k R : ℝ) + 3) ^ 2) : SizeLeIterate F (k + 1) R c :=
  .up (h.trans (pow_le_pow_right₀ (by linarith [(iterate4 F k R).cast_nonneg (α := ℝ)]) (by omega)))
set_option synthInstance.checkSynthOrder false in
instance [TaggedIndex (Nat.ble k k)] [h : SizeLeIterate F k R c] : IsPlaneNorm (iterate4 F k) R c := ⟨h.le⟩
instance (priority := 9) SizeLeIterate.trans_id [h : IsPlaneNorm id R' c] [h' : SizeLeIterate F k R R'] : SizeLeIterate F k R c := ⟨h.le.trans h'.le⟩
instance (priority := 10) SizeLeIterate.pairSub [h : IsPlaneNorm (iterate4 F j) R' c] [e : ShiftedBaseIndex j k i] [h' : SizeLeIterate F i R R'] : SizeLeIterate F k R c :=
  ⟨h.le.trans (Nat.cast_le.2 (by rw [e.eq, iterate_add_apply_rev]; exact monotone_A j h'.nat_cast_bound))⟩
instance (priority := 11) SizeLeIterate.trans_step [h : IsPlaneNorm F R' c] [h' : SizeLeIterate F k R R'] : SizeLeIterate F (k + 1) R c :=
  ⟨h.le.trans (Nat.cast_le.2 (by rw [iterate_succ_apply2]; exact γ.mono h'.nat_cast_bound))⟩
instance (priority := 20) [h : Support2 R a] : SizeLeIterate F k R a := .of_dist_le2 (h.le.trans (le_ack_iterate2 k R))
instance (priority := high) [e : TaggedIndex (Nat.ble a 4000000000)] : SizeLeIterate F (k + 1) R a := .of_dist_le2 (by
  have : 2 ^ 2 ^ 5 ≤ 2 ^ 2 ^ (iterate4 F k R + 5) := by gcongr; omega
  rw [iterate_succ_apply2]; exact le_trans (le_trans (show a ≤ _ by have := Nat.le_of_ble_eq_true e.eq; omega) this) (γ.le _))
section
variable [h : SizeLeIterate F k R x] [h' : SizeLeIterate F k R y] [u : SizeLeIterate F k R a] [v : SizeLeIterate F k R b]
instance SizeLeIterate.add : SizeLeIterate F (k + 1) R (x + y) := .hAngleMono ((abs_add_le _ _).trans (by
  have : |x| ≤ _ := h.le; have : |y| ≤ _ := h'.le; nlinarith [(iterate4 F k R).cast_nonneg (α := ℝ)]))
instance SizeLeIterate.mul : SizeLeIterate F (k + 1) R (x * y) := .hAngleMono ((abs_mul _ _).trans_le (by
  have : |x| ≤ _ := h.le; have : |y| ≤ _ := h'.le; rw [sq]; gcongr <;> linarith))
instance SizeLeIterate.pow : SizeLeIterate F (k + 1) R (x ^ a) := .up ((abs_pow _ _).trans_le ((pow_le_pow_left₀ (abs_nonneg _) (h.le.trans (le_add_of_nonneg_right
  zero_le_three)) _).trans (pow_le_pow_right₀ (by linarith [(iterate4 F k R).cast_nonneg (α := ℝ)]) (u.nat_cast_bound.trans le_self_add))))
instance SizeLeIterate.natCastReal : SizeLeIterate F k R (a : ℝ) := ⟨(Nat.abs_cast a).trans_le u.le⟩
omit u in
theorem SizeLeIterate.of_nat_cast_real (u : SizeLeIterate F k R (a : ℝ)) : SizeLeIterate F k R a := ⟨(Nat.abs_cast a).ge.trans u.le⟩
instance : SizeLeIterate F k R (-x) := ⟨(abs_neg x).trans_le h.le⟩
instance : SizeLeIterate F k R |x| := ⟨(abs_abs x).trans_le h.le⟩
instance : SizeLeIterate F (k + 1) R (x - y) := sub_eq_add_neg x y ▸ inferInstance
instance : SizeLeIterate F k R (max x y) := max_rec' (SizeLeIterate F k R) h h'
instance : SizeLeIterate F k R ⌈x⌉₊ := .of_dist_le2 (Nat.ceil_le.2 ((le_abs_self x).trans h.le))
instance : SizeLeIterate F k R ⌊x⌋₊ := .of_dist_le2 ((Nat.floor_le_ceil x).trans (SizeLeIterate.nat_cast_bound inferInstance))
instance : SizeLeIterate F (k + 1) R (Real.exp x) := .up ((abs_of_pos (Real.exp_pos x)).trans_le ((Real.exp_le_exp.2 ((le_abs_self x).trans
  (h.le.trans (Nat.cast_le.2 le_self_add)))).trans ((Real.exp_one_pow _).ge.trans (pow_le_pow_left₀ (Real.exp_pos 1).le
    (by linarith [(iterate4 F k R).cast_nonneg (α := ℝ), Real.exp_one_lt_three]) _))))
instance : SizeLeIterate F (k + 1) R (a + b) := .of_nat_cast_real (Nat.cast_add (R := ℝ) a b ▸ inferInstance)
instance : SizeLeIterate F (k + 1) R (a * b) := .of_nat_cast_real (Nat.cast_mul (α := ℝ) a b ▸ inferInstance)
instance : SizeLeIterate F (k + 1) R (a ^ b) := .of_nat_cast_real (Nat.cast_pow (α := ℝ) a b ▸ inferInstance)
instance : SizeLeIterate F (k + 1) R a.succ := .hAngleMono ((Nat.cast_succ a).trans_le (by have : (a : ℝ) ≤ _ := u.le; nlinarith [(iterate4 F k R).cast_nonneg (α := ℝ)]))
instance : SizeLeIterate F (k + 1) R a.factorial := .of_dist_le2 (a.factorial_le_pow.trans (SizeLeIterate.nat_cast_bound inferInstance))
instance : SizeLeIterate F (k + 1) R (a.choose b) := .of_dist_le2 ((Nat.choose_le_pow a b).trans (SizeLeIterate.nat_cast_bound inferInstance))
instance : SizeLeIterate F k R (max a b) := max_rec' (SizeLeIterate F k R) u v
omit v
instance : SizeLeIterate F k R (a - b) := .of_dist_le2 ((Nat.sub_le a b).trans u.nat_cast_bound)
instance : SizeLeIterate F k R (a / b) := .of_dist_le2 ((Nat.div_le_self a b).trans u.nat_cast_bound)
end
instance [a.AtLeastTwo] [u : SizeLeIterate F k R (OfNat.ofNat a : ℕ)] : SizeLeIterate F k R (no_index (OfNat.ofNat a : ℝ)) := SizeLeIterate.natCastReal (u := u)
instance : SizeLeIterate F k R (0 : ℝ) := ⟨abs_zero.trans_le (Nat.cast_nonneg _)⟩
instance : SizeLeIterate F (k + 1) R (1 : ℝ) := Nat.cast_one (R := ℝ) ▸ inferInstance
instance : SizeLeIterate F (k + 1) R Real.pi := ⟨(abs_of_pos Real.pi_pos).trans_le (Real.pi_le_four.trans (by
  exact_mod_cast (inferInstance : SizeLeIterate F (k + 1) R 4).nat_cast_bound))⟩
section
variable {z : ℤ} {q : ℚ}
instance [h : SizeLeIterate F k R x] [SizeLeIterate F k R y⁻¹] : SizeLeIterate F (k + 1) R (x / y) := (div_eq_mul_inv x y).symm ▸ inferInstance
instance [h : SizeLeIterate F k R x] : SizeLeIterate F k R x⁻¹⁻¹ := (inv_inv x).symm ▸ h
instance [SizeLeIterate F k R x⁻¹] [SizeLeIterate F k R y⁻¹] : SizeLeIterate F (k + 1) R (x * y)⁻¹ := (mul_inv x y).symm ▸ inferInstance
instance [SizeLeIterate F k R x⁻¹] [SizeLeIterate F k R y] : SizeLeIterate F (k + 1) R (x / y)⁻¹ := (inv_div x y).symm ▸ inferInstance
instance [SizeLeIterate F k R x⁻¹] [SizeLeIterate F k R a] : SizeLeIterate F (k + 1) R (x ^ a)⁻¹ := inv_pow x a ▸ inferInstance
instance [h : SizeLeIterate F k R x⁻¹] [h' : SizeLeIterate F k R y⁻¹] : SizeLeIterate F k R (min x y)⁻¹ := min_rec' (fun x : ℝ => SizeLeIterate F k R x⁻¹) h h'
instance [h : SizeLeIterate F k R x] [h' : SizeLeIterate F k R y] : SizeLeIterate F k R (min x y) := min_rec' (SizeLeIterate F k R) h h'
instance [SizeLeIterate F k R x] : SizeLeIterate F (k + 1) R (Real.exp x)⁻¹ := Real.exp_neg x ▸ inferInstance
theorem SizeLeIterate.of_abs_le2 [h : SizeLeIterate F k R y] (l : |x| ≤ y) : SizeLeIterate F k R x := ⟨l.trans ((le_abs_self y).trans h.le)⟩
theorem SizeLeIterate.mono10 [h : SizeLeIterate F k R b] (l : a ≤ b) : SizeLeIterate F k R a := .of_dist_le2 (l.trans h.nat_cast_bound)
theorem SizeLeIterate.inv2 (l : 1 ≤ x) : SizeLeIterate F (k + 1) R x⁻¹ := .of_abs_le2 (y := 1) ((abs_of_nonneg (by positivity)).trans_le (inv_le_one_of_one_le₀ l))
instance SizeLeIterate.natCast_inv : SizeLeIterate F (k + 1) R (a : ℝ)⁻¹ := .of_abs_le2 (y := 1) ((abs_of_nonneg (by positivity)).trans_le a.cast_inv_le_one)
instance [a.AtLeastTwo] : SizeLeIterate F (k + 1) R (no_index (OfNat.ofNat a : ℝ))⁻¹ := SizeLeIterate.natCast_inv
instance : SizeLeIterate F (k + 1) R (1 : ℝ)⁻¹ := .inv2 le_rfl
instance : SizeLeIterate F (k + 1) R Real.pi⁻¹ := .inv2 (one_le_two.trans Real.two_le_pi)
instance [SizeLeIterate F k R x] : SizeLeIterate F (k + 1) R √x := .of_abs_le2 (y := Real.exp x) ((abs_of_nonneg x.sqrt_nonneg).trans_le
  (Real.sqrt_le_iff.2 ⟨(Real.exp_pos x).le, by rw [← Real.exp_nat_mul]; nlinarith [Real.add_one_le_exp ((2 : ℕ) * x), Real.exp_pos ((2 : ℕ) * x),
    show ((2 : ℕ) : ℝ) = 2 from rfl]⟩))
instance [SizeLeIterate F k R a] : SizeLeIterate F k R (Real.log a) := .of_abs_le2 (y := a) ((abs_of_nonneg (Real.log_natCast_nonneg a)).trans_le
  (Real.log_le_self a.cast_nonneg))
instance [h : SizeLeIterate F k R z] : SizeLeIterate F k R z.natAbs := ⟨h.le⟩
instance [h : SizeLeIterate F k R z] : SizeLeIterate F k R (z : ℝ) := ⟨(Int.cast_abs.symm.trans (Nat.cast_natAbs z).symm).trans_le h.le⟩
instance [h : SizeLeIterate F k R a] : SizeLeIterate F k R (a : ℤ) := ⟨h.le⟩
instance [h : SizeLeIterate F k R q] : SizeLeIterate F k R q.den := ⟨(Nat.cast_le.2 (le_max_right _ _)).trans h.le⟩
instance [h : SizeLeIterate F k R q] : SizeLeIterate F k R q.num := ⟨(Nat.cast_le.2 (le_max_left _ _)).trans h.le⟩
instance [SizeLeIterate F (k + 1) R q] : SizeLeIterate F (k + 2) R (q : ℝ) := (Rat.cast_def (K := ℝ) q).symm ▸ inferInstance
instance [SizeLeIterate F k R a] (t : Fin a) : SizeLeIterate F k R t.1 := .mono10 t.2.le
instance [h : SizeLeIterate F k R a] : SizeLeIterate F k R (Fintype.card (Fin a)) := (Fintype.card_fin a).symm ▸ h
instance [s : FinitenessStatement F] [h : SizeLeIterate F k R a] [e : TaggedIndex (Nat.ble b 6)] : SizeLeIterate F (k + 1) R (ack b a) := .of_dist_le2 (by
  rw [iterate_succ_apply2]; exact (ack_le_ack (Nat.le_of_ble_eq_true e.eq) h.nat_cast_bound).trans (s.le _))
instance (priority := 15) [h : SizeLeIterate F k R a] : SizeLeIterate F (k + 1) R (no_index (F a)) := .of_dist_le2 (by rw [iterate_succ_apply2]; exact γ.mono h.nat_cast_bound)
theorem SizeLeIterate.sup2 {ι : Type*} (s : Finset ι) {f : ι → ℕ} (h : ∀ t ∈ s, SizeLeIterate F k R (f t)) : SizeLeIterate F k R (s.sup f) :=
  .of_dist_le2 (Finset.sup_le fun t m => (h t m).nat_cast_bound)
theorem SizeLeIterate.sum2 {ι : Type*} (s : Finset ι) {f : ι → ℕ} [SizeLeIterate F k R s.card] (h : ∀ t ∈ s, SizeLeIterate F k R (f t)) : SizeLeIterate F (k + 1) R (∑ t ∈ s, f t) :=
  have := SizeLeIterate.sup2 s h; .mono10 (b := s.card * s.sup f) (Finset.sum_le_card_nsmul s f _ fun _ => Finset.le_sup)
theorem SizeLeIterate.abelianProd {ι : Type*} (s : Finset ι) {f : ι → ℕ} [SizeLeIterate F k R s.card] (h : ∀ t ∈ s, SizeLeIterate F k R (f t)) : SizeLeIterate F (k + 1) R (∏ t ∈ s, f t) :=
  have := SizeLeIterate.sup2 s h; .mono10 (Finset.prod_le_pow_card s f _ fun _ => Finset.le_sup)
theorem SizeLeIterate.to_is_plane_norm (h : SizeLeIterate F k R c) : IsPlaneNorm (iterate4 F k) R c := ⟨h.le⟩
theorem ground_le_iterated_scale (a : ℕ) [h : SizeLeIterate F k R a] : a ≤ F^[k] R := h.nat_cast_bound
theorem abs_le_iterate (x : ℝ) [h : SizeLeIterate F k R x] : |x| ≤ (F^[k] R : ℕ) := h.le
instance : Sc (ack 6) := ⟨ack_mono_right 6, hundred_le_lam⟩
instance : FinitenessStatement (ack 6) := ⟨fun _ => le_rfl⟩
instance : Sc (iterate4 F (k + 1)) := ⟨γ.mono.iterate _, fun R => (γ.le R).trans (le_ack_iterate2 k _)⟩
end
omit γ
theorem is_plane_norm_of_le (h : a ≤ G R) : IsPlaneNorm G R a := ⟨Nat.cast_le.2 h⟩
theorem bounded_id_of_le (h : a ≤ R) : IsPlaneNorm id R a := is_plane_norm_of_le h
theorem BoundedExists.elim {q : Prop} (h : BoundedExists G R P) (f : ∀ c, P c → ∀ [IsPlaneNorm G R c], q) : q := by obtain ⟨c, h⟩ := h; exact f c h
theorem BoundedExists.iff {P : ℕ → Prop} : BoundedExists G R P ↔ ∃ c ≤ G R, P c :=
  ⟨(·.elim fun c h => ⟨c, Nat.cast_le.1 (IsPlaneNorm.le (c := c)), h⟩), fun ⟨c, l, h⟩ => have := is_plane_norm_of_le l; ⟨c, h⟩⟩
theorem BoundedExists.ex (h : BoundedExists G R P) : ∃ c, P c := h.elim fun c h => ⟨c, h⟩
def HasBoundedProjectiveCoords (G : ℕ → ℕ) (R : ℕ) : ℕ := G R
instance : IsPlaneNorm G R (HasBoundedProjectiveCoords G R) := ⟨le_rfl⟩
theorem BoundedExists.imp_of_const {G' : ℕ → ℕ} (f : ∀ c, P c → ∀ [IsPlaneNorm G' R' c], Q c) (h : BoundedExists G' R' P) [u : IsPlaneNorm G R (HasBoundedProjectiveCoords G' R')] : BoundedExists G R Q :=
  h.elim fun c h => have q := f c h; have : IsPlaneNorm G R c := ⟨(IsPlaneNorm.le (G := G') (R := R')).trans u.le⟩; ⟨c, q⟩
inductive BoundedInvExists (G : ℕ → ℕ) (R : ℕ) (P : ℝ → Prop) : Prop
  | intro (c : ℝ) [n : IsPlaneNorm G R c⁻¹] (h : P c) : BoundedInvExists G R P
theorem BoundedExists.selectCoordinateBlock {ι : Sort*} {r : ι → ℕ} {P : ι → α → Prop} (h : ∀ e, BoundedExists G (r e) (P e)) :
    ∃ c : ι → α, (∀ e, IsPlaneNorm G (r e) (c e)) ∧ ∀ e, P e (c e) := by
  have : ∀ e, ∃ c, IsPlaneNorm G (r e) c ∧ P e c := fun e => (h e).elim fun c h => ⟨c, inferInstance, h⟩
  choose c a b using this
  exact ⟨c, a, b⟩

def ForallAboveIterate (F : ℕ → ℕ) (k R : ℕ) (P : ℕ → Prop) : Prop := ∀ c, iterate4 F k R ≤ c → P c
theorem ForallAboveIterate.conj2 {P Q : ℕ → Prop} (h : ForallAboveIterate F k R P) (h' : ForallAboveIterate F k R Q) : ForallAboveIterate F k R fun c => P c ∧ Q c := fun c l => ⟨h c l, h' c l⟩
theorem ForallAboveIterate.mono {P Q : ℕ → Prop} (h : ForallAboveIterate F k R P) (f : ∀ c, P c → Q c) : ForallAboveIterate F k R Q := fun c l => f c (h c l)
theorem ForallAboveIterate.exists {P : ℕ → Prop} (h : ForallAboveIterate F k R P) : BoundedExists (iterate4 F k) R P := BoundedExists.iff.2 ⟨_, le_rfl, h _ le_rfl⟩
include γ
theorem eventually_le_of_bound (a : ℕ) [u : SizeLeIterate F k R a] : ForallAboveIterate F k R (a ≤ ·) := fun _ => u.nat_cast_bound.trans
theorem eventually_forall_le2 {P : ℕ → ℕ → Prop} (n : ℕ) (h : ∀ e [IsPlaneNorm id n e], ForallAboveIterate F k R (P e)) : BoundedExists (iterate4 F k) R fun c => ∀ e ≤ n, P e c :=
  BoundedExists.iff.2 ⟨_, le_rfl, fun e l => have := bounded_id_of_le l; h e _ le_rfl⟩
def Place2 (F : ℕ → ℕ) (k R : ℕ) (f : ℝ → ℝ) : Prop := ForallAboveIterate F k R fun c => ∀ x ≥ 0, |f x| ≤ (x + 2) ^ c
section
variable {f g : ℝ → ℝ}
theorem Place2.of_dist_le2 (c : ℕ) [u : SizeLeIterate F k R c] (h : ∀ x ≥ 0, |f x| ≤ (x + 2) ^ c) : Place2 F k R f :=
  fun _ l x hx => (h x hx).trans (pow_le_pow_right₀ (by linarith) (u.nat_cast_bound.trans l))
instance : SizeLeIterate F k R (iterate4 F k R) := .of_dist_le2 le_rfl
theorem Place2.id2 : Place2 F (k + 1) R fun x => x := .of_dist_le2 1 fun x hx => by rw [abs_of_nonneg hx]; linarith
theorem Place2.const (a : ℝ) [SizeLeIterate F k R a] : Place2 F k R fun _ => a := .of_dist_le2 ⌈|a|⌉₊ fun x hx => (Nat.le_ceil _).trans
  (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two (by linarith) _))
theorem Place2.add (hf : Place2 F k R f) (hg : Place2 F k R g) : Place2 F (k + 1) R fun x => f x + g x := .of_dist_le2 (iterate4 F k R).succ fun x hx => (abs_add_le _ _).trans (by
  rw [pow_succ]
  nlinarith [hf _ le_rfl x hx, hg _ le_rfl x hx, mul_nonneg hx ((abs_nonneg _).trans (hf _ le_rfl x hx))])
theorem Place2.mul (hf : Place2 F k R f) (hg : Place2 F k R g) : Place2 F (k + 1) R fun x => f x * g x := .of_dist_le2 (iterate4 F k R + iterate4 F k R) fun x hx => by
  rw [abs_mul, pow_add]
  exact mul_le_mul (hf _ le_rfl x hx) (hg _ le_rfl x hx) (abs_nonneg _) (by positivity)
theorem Place2.pow {n : ℕ} [SizeLeIterate F k R n] (hf : Place2 F k R f) : Place2 F (k + 1) R fun x => f x ^ n := .of_dist_le2 (iterate4 F k R * n) fun x hx => by
  rw [abs_pow, pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (hf _ le_rfl x hx) n
end
omit γ
def encodedChartWitness (t : ℕ) (f : ℕ → ℕ) : Prop := BoundedExists id t fun c : ℕ => ∀ X, 2 ≤ X → f X ≤ X ^ c
section
variable {f g : ℕ → ℕ} {s t : ℕ}
theorem encodedChartWitness.of_dist_le2 (h : ∀ X, 2 ≤ X → f X ≤ X ^ t) : encodedChartWitness t f := BoundedExists.iff.2 ⟨t, le_rfl, h⟩
theorem encodedChartWitness.le (h : encodedChartWitness t f) (X : ℕ) (l : 2 ≤ X) : f X ≤ X ^ t :=
  let ⟨_, u, v⟩ := BoundedExists.iff.1 h; (v X l).trans (Nat.pow_le_pow_right (by omega) u)
theorem encodedChartWitness.const (n : ℕ) : encodedChartWitness n fun _ => n := .of_dist_le2 fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)
theorem encodedChartWitness.id2 : encodedChartWitness 1 fun X => X := .of_dist_le2 fun _ _ => (pow_one _).ge
theorem encodedChartWitness.mul (h : encodedChartWitness s f) (h' : encodedChartWitness t g) : encodedChartWitness (s + t) fun X => f X * g X :=
  .of_dist_le2 fun X l => pow_add X s t ▸ Nat.mul_le_mul (h.le X l) (h'.le X l)
theorem encodedChartWitness.add (h : encodedChartWitness s f) (h' : encodedChartWitness t g) : encodedChartWitness (s + t + 1) fun X => f X + g X := .of_dist_le2 fun X l => by
  have a := (h.le X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right s t))
  have b := (h'.le X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left t s))
  rw [pow_succ]; nlinarith
theorem encodedChartWitness.pow (h : encodedChartWitness s f) (n : ℕ) : encodedChartWitness (s * n) fun X => f X ^ n := .of_dist_le2 fun X l => pow_mul X s n ▸ Nat.pow_le_pow_left (h.le X l) n
theorem encodedChartWitness.mono (h : encodedChartWitness s f) (u : ∀ X, 2 ≤ X → g X ≤ f X) : encodedChartWitness s g := .of_dist_le2 fun X l => (u X l).trans (h.le X l)
end

end PureShimuraBounds2.N
