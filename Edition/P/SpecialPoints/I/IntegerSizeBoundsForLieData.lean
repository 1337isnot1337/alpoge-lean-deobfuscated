/- Reading edition
Tracks bounds |x| ≤ tᵈ for integers through sums, products, matrix products and
determinants, bounds Killing-form entries of structure constants, and builds an injective
base-encoding dot product.
-/

import P.PureShimura.C.ChevalleyGroupStructureStatements

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.FiniteGrowthAlgebra
open Matrix PureShimura2
variable {n N l l₀ R t d e k : ℕ} {x y : ℤ}

def Sc (R : ℕ) (L : LieLattice2 n) : Prop := n ≤ R ∧ ∀ i a b, |L.c i a b| ≤ R
def AuxiliaryBounds (R k : ℕ) : ℕ := R ^ R ^ k
def AbsLePow (t d : ℕ) (x : ℤ) : Prop := x.natAbs ≤ t ^ d
theorem AbsLePow.mul (a : AbsLePow t d x) (b : AbsLePow t e y) : AbsLePow t (d + e) (x * y) := by rw [AbsLePow, Int.natAbs_mul, pow_add]; exact Nat.mul_le_mul a b
theorem AbsLePow.le (a : AbsLePow t d x) (h : 99 ≤ t) (b : d ≤ e := by omega) : AbsLePow t e x := a.trans (Nat.pow_le_pow_right (by omega) b)
theorem AbsLePow.sub2 (a : AbsLePow t d x) (h : 99 ≤ t) (b : AbsLePow t d y) : AbsLePow t (d + 1) (x - y) :=
  (Int.natAbs_sub_le _ _).trans ((add_le_add a b).trans (by rw [pow_succ]; nlinarith [Nat.zero_le (t ^ d)]))
theorem bounded_zero6 : AbsLePow t d 0 := Nat.zero_le _
theorem bounded_one7 (h : 99 ≤ t) : AbsLePow t d 1 := Nat.one_le_pow _ _ (by omega)
theorem bounded_sum22 {ι : Type} [Fintype ι] {f : ι → ℤ} (c : Fintype.card ι ≤ t) (a : ∀ i, AbsLePow t d (f i)) : AbsLePow t (d + 1) (∑ i, f i) :=
  (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => a i).trans (by
    rw [pow_succ', smul_eq_mul]; exact Nat.mul_le_mul_right _ c))
theorem bounded_prod21 {ι : Type} {s : Finset ι} {f : ι → ℤ} (a : ∀ i, AbsLePow t d (f i)) : AbsLePow t (d * s.card) (∏ i ∈ s, f i) := by
  rw [AbsLePow, pow_mul, show (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs from map_prod Int.natAbsHom _ _]
  exact Finset.prod_le_pow_card _ _ _ fun i _ => a i
theorem bounded_matrix_mul_entry2 {A B : SquareMatrix n ℤ} (c : n ≤ t) (a : ∀ i j, AbsLePow t d (A i j)) (b : ∀ i j, AbsLePow t e (B i j)) (i j) : AbsLePow t (d + e + 1) ((A * B) i j) :=
  bounded_sum22 (by simpa using c) fun k => (a i k).mul (b k j)
theorem bounded_det4 {A : SquareMatrix n ℤ} (h : 99 ≤ t) (c : n ≤ t) (a : ∀ i j, AbsLePow t d (A i j)) : AbsLePow t ((d + 1) * t) A.det := by
  have := Matrix.det_le (abv := AbsoluteValue.abs) (A := A) (x := (t ^ d : ℕ)) fun i j => by
    rw [AbsoluteValue.abs_apply, Int.abs_eq_natAbs]; exact_mod_cast a i j
  rw [AbsoluteValue.abs_apply, Int.abs_eq_natAbs, Fintype.card_fin, nsmul_eq_mul] at this
  refine (show _ ≤ n.factorial * (t ^ d) ^ n by exact_mod_cast this).trans ?_
  rw [add_mul, one_mul, pow_add, pow_mul, mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) c)
    (n.factorial_le_pow.trans ((Nat.pow_le_pow_left c _).trans (Nat.pow_le_pow_right (by omega) c)))
theorem fieldConstruction_mono (h : 99 ≤ R) (a : d ≤ e) : AuxiliaryBounds R d ≤ AuxiliaryBounds R e := Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) a)
theorem exponent_le_slotDegree (h : 99 ≤ R) : R ≤ AuxiliaryBounds R k := by simpa [AuxiliaryBounds] using fieldConstruction_mono h (Nat.zero_le k)
theorem tower_pow_le (h : 99 ≤ R) (a : d ≤ R ^ e) : AuxiliaryBounds R k ^ d ≤ AuxiliaryBounds R (k + e) := by
  rw [AuxiliaryBounds, AuxiliaryBounds, ← pow_mul, pow_add]; exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ a)
theorem mul_fieldConstruction_le_succ (h : 99 ≤ R) : 99 * AuxiliaryBounds R k ≤ AuxiliaryBounds R (k + 1) :=
  (Nat.mul_le_mul_right _ (h.trans (exponent_le_slotDegree h))).trans ((sq _).symm.trans_le (tower_pow_le h (by rw [pow_one]; omega)))
theorem AbsLePow.slotDegree (a : AbsLePow R d x) (h : 99 ≤ R) (b : d ≤ R ^ k) : x.natAbs ≤ AuxiliaryBounds R k := a.le h b
theorem Sc.c {L : LieLattice2 n} (s : Sc R L) (i a b) : AbsLePow R 1 (L.c i a b) := by
  have := s.2 i a b; rw [Int.abs_eq_natAbs] at this; rw [AbsLePow, pow_one]; exact_mod_cast this
theorem Sc.killingMatrix2 {L : LieLattice2 n} (s : Sc R L) (i j) : AbsLePow R 4 (killingMatrix2 L ℤ i j) := bounded_sum22 (by simpa using s.1) fun a => bounded_matrix_mul_entry2 s.1 (s.c i) (s.c j) a a
theorem Sc.monoElt {L : LieLattice2 n} (s : Sc R L) (h : 99 ≤ R) (i j a b) : AbsLePow R 4 ((L.c i * L.c j - L.c j * L.c i) a b) :=
  (bounded_matrix_mul_entry2 s.1 (s.c i) (s.c j) a b).sub2 h (bounded_matrix_mul_entry2 s.1 (s.c j) (s.c i) a b)

theorem eq_zero_of_base_digits (B : ℕ) : ∀ (l : ℕ) (v : Fin l → ℤ), (∀ k, (v k).natAbs < B) → v ⬝ᵥ (fun k => (B : ℤ) ^ k.1) = 0 → v = 0
  | 0, _, _, _ => Subsingleton.elim _ _
  | l + 1, v, a, e => by
    have e' : v 0 + B * Fin.tail v ⬝ᵥ (fun k => (B : ℤ) ^ k.1) = 0 := by
      simpa [dotProduct, Fin.sum_univ_succ, Finset.mul_sum, pow_succ', Fin.tail, mul_left_comm] using e
    have z : v 0 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨_, (eq_neg_of_add_eq_zero_left e').trans (mul_neg _ _).symm⟩ (by simpa using a 0)
    rw [z, zero_add] at e'
    have := eq_zero_of_base_digits B l _ (fun k => a k.succ) ((mul_eq_zero.1 e').resolve_left (by have := a 0; omega))
    exact funext (Fin.cases z (congrFun this))
theorem target2 (h : 99 ≤ t) (c : l ≤ t) (d : ℕ) : ∃ μ : Fin l → ℤ, ∀ v, (∀ k, AbsLePow t d (v k)) → (v ⬝ᵥ μ = 0 → v = 0) ∧ AbsLePow t (d + (d + 1) * t + 1) (v ⬝ᵥ μ) :=
  ⟨_, fun v a => ⟨eq_zero_of_base_digits (t ^ (d + 1)) l v fun k => (a k).trans_lt (Nat.pow_lt_pow_right (by omega) (by omega)), bounded_sum22 (by simpa using c) fun k =>
    (a k).mul (by rw [AbsLePow, Int.natAbs_pow, Int.natAbs_natCast, pow_mul]; exact Nat.pow_le_pow_right (Nat.pow_pos (by omega)) (by omega))⟩⟩

end PureShimuraBounds2.FiniteGrowthAlgebra
