/- Reading edition
Studies Verschiebung shifted Teichmüller vectors, their coefficients and products in
characteristic p, and proves a^(p^m) truncates to one when the zeroth coefficient is one,
plus shifted filtration closure.
-/

module
public import Q.SpecialSubvarieties.W.WittVectorFilteredDegreeBounds

@[expose] public section

noncomputable section
namespace WittAuxiliary
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : Filtration2 S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

namespace WittVanishing

def shiftedTeich (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] (i : ℕ) (x : S) : WittVector p S :=
  (⇑(WittVector.verschiebung (p := p) (R := S)))^[i] (WittVector.teichmuller p x)

theorem shiftedTeich_coeff (i : ℕ) (x : S) (j : ℕ) : (shiftedTeich p i x).coeff j = if j = i then x else 0 := by
  unfold shiftedTeich
  rcases lt_trichotomy j i with h | h | h
  · rw [if_neg h.ne]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ h
  · rw [if_pos h, h]
    have e := WittVector.iterate_verschiebung_coeff (WittVector.teichmuller p x) i 0
    rwa [zero_add, WittVector.teichmuller_coeff_zero] at e
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [if_neg (by omega), show i + k + 1 = k + 1 + i by omega,
      WittVector.iterate_verschiebung_coeff, WittVector.teichmuller_coeff_pos _ _ _ k.succ_pos]
theorem sum_shiftedTeich_coeff (a : WittVector p S) (k j : ℕ) :
    (∑ i ∈ Finset.range k, shiftedTeich p i (a.coeff i)).coeff j = if j < k then a.coeff j else 0 := by
  rw [WittVector.sum_coeff_eq_coeff_sum]
  · simp [shiftedTeich_coeff, Finset.mem_range]
  · refine fun n => ⟨?_⟩
    rintro ⟨r, -, hr⟩ ⟨s, -, hs⟩
    rw [shiftedTeich_coeff] at hr hs
    split_ifs at hr hs <;> simp_all
theorem truncate_eq_sum_shiftedTeich (a : WittVector p S) (m : ℕ) : WittVector.truncate (m + 1) a =
    WittVector.truncate (m + 1) (∑ i ∈ Finset.range (m + 1), shiftedTeich p i (a.coeff i)) :=
  truncate_eq_iff_coeff.2 fun j hj => by rw [sum_shiftedTeich_coeff, if_pos (by omega)]
theorem iterate_frobenius_teichmuller [CharP S p] (l : ℕ) (u : S) :
    (⇑(WittVector.frobenius (p := p) (R := S)))^[l] (WittVector.teichmuller p u) =
      WittVector.teichmuller p (u ^ p ^ l) := by
  refine WittVector.ext fun k => ?_
  rcases k with _ | k <;> simp [WittVector.iterate_frobenius_coeff,
    WittVector.teichmuller_coeff_pos, (Fact.out : p.Prime).ne_zero, -map_pow]
theorem shiftedTeich_mul_charP [CharP S p] (i l : ℕ) (u w : S) :
    shiftedTeich p i u * shiftedTeich p l w = shiftedTeich p (i + l) (u ^ p ^ l * w ^ p ^ i) := by
  unfold shiftedTeich
  rw [WittVector.iterate_verschiebung_mul, iterate_frobenius_teichmuller, iterate_frobenius_teichmuller, ← map_mul]
theorem filtered_shifted_shiftedTeich {i : ℕ} {x : S} (hx : x ∈ Φ.F ((γ + i) * (p : ℤ) ^ i)) : WittFilteredShifted Φ γ m (shiftedTeich p i x) := by
  intro j _
  rw [shiftedTeich_coeff]
  split_ifs with h
  · rw [h]; exact hx
  · exact zero_mem _
theorem filteredShifted_of_truncate_eq (ha : WittFilteredShifted Φ γ m a)
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) : WittFilteredShifted Φ γ m b := by
  intro j hj
  rw [← truncate_eq_iff_coeff.1 h j hj]
  exact ha j hj
def Z (n : ℕ) (x : WittVector p S) : Prop := ∀ j < n, x.coeff j = 0

private theorem Z.mul_right2 {n : ℕ} {x : WittVector p S} (hx : Z n x) (y : WittVector p S) :
    Z n (x * y) := by
  intro j hj
  rw [WittVector.eq_iterate_verschiebung hx, WittVector.iterate_verschiebung_mul_left]
  exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj

theorem Z.mul [CharP S p] {i l : ℕ} {x y : WittVector p S} (hx : Z i x) (hy : Z l y) :
    Z (i + l) (x * y) := by
  intro j hj
  rw [WittVector.eq_iterate_verschiebung hx, WittVector.eq_iterate_verschiebung hy,
    WittVector.iterate_verschiebung_mul]
  exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj
theorem pow_p_pow_sub_one_vanishes [CharP S p] (h : a.coeff 0 = 1) (k : ℕ) : Z (k + 1) (a ^ p ^ k - 1) := by
  induction k with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    rw [← WittVector.constantCoeff_apply, map_sub, map_pow, map_one,
      WittVector.constantCoeff_apply, h, one_pow, sub_self]
  | succ k ih =>
    rw [pow_succ p k, pow_mul]
    generalize a ^ p ^ k = b at ih ⊢
    have hp : Z 1 (p : WittVector p S) := fun j hj => by
      obtain rfl : j = 0 := by omega
      exact WittVector.coeff_p_zero p S
    have e : b ^ p - 1 = (b - 1) * ∑ i ∈ Finset.range p, (b ^ i - 1) + (b - 1) * p := by
      rw [Finset.sum_sub_distrib, ← mul_geom_sum b p]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      ring
    rw [e]
    refine (EquivariantBasisChanges.add_coeff_of_low_zero (j := k + 1 + 1) ?_ (ih.mul hp)).1
    exact fun j hj => ih.mul (Finset.sum_induction (fun i => b ^ i - 1) (Z (k + 1))
      (fun _ _ x y => (EquivariantBasisChanges.add_coeff_of_low_zero x y).1) (fun _ _ => by simp)
      fun i _ => by simpa only [mul_geom_sum] using ih.mul_right2 (∑ j ∈ Finset.range i, b ^ j))
      j (by omega)
end WittVanishing

theorem HasWittDegreeBound.toR (hm : Monotone Φ.F) (ha : HasWittDegreeBound Φ γ m a) : WittFilteredShifted Φ γ m a :=
  fun j hj => hm (mul_le_mul_of_nonneg_right (by omega) (by positivity)) (ha j hj)
theorem WittFilteredShifted.toI (hm : Monotone Φ.F) (ha : WittFilteredShifted Φ γ m a) : HasWittDegreeBound Φ (γ + m) m a :=
  fun j hj => hm (mul_le_mul_of_nonneg_right (by omega) (by positivity)) (ha j hj)

private theorem WittFilteredShifted.shifted_of_le (hm : Monotone Φ.F) (ha : WittFilteredShifted Φ γ m a) {j : ℕ} (hj : j ≤ m) :
    HasWittDegreeBound Φ (γ + j) j a :=
  fun i hi => hm (mul_le_mul_of_nonneg_right (by omega) (by positivity)) (ha i (hi.trans hj))

theorem WittFilteredShifted.add (hm : Monotone Φ.F) (ha : WittFilteredShifted Φ γ m a) (hb : WittFilteredShifted Φ γ m b) : WittFilteredShifted Φ γ m (a + b) :=
  fun j hj => (HasWittDegreeBound.add (WittFilteredShifted.shifted_of_le hm ha hj) (WittFilteredShifted.shifted_of_le hm hb hj)) j le_rfl
theorem WittFilteredShifted.sum2 (hm : Monotone Φ.F) {ι : Type*} {t : Finset ι} {c : ι → WittVector p S}
    (h : ∀ i ∈ t, WittFilteredShifted Φ γ m (c i)) : WittFilteredShifted Φ γ m (∑ i ∈ t, c i) :=
  fun j hj => (HasWittDegreeBound.sum2 fun i hi => WittFilteredShifted.shifted_of_le hm (h i hi) hj) j le_rfl
theorem WittFilteredShifted.mul [CharP S p] (hm : Monotone Φ.F) (ha : WittFilteredShifted Φ γ m a) (hb : WittFilteredShifted Φ δ m b) :
    WittFilteredShifted Φ (γ + δ) m (a * b) := by
  refine WittVanishing.filteredShifted_of_truncate_eq (a := (∑ i ∈ Finset.range (m + 1), WittVanishing.shiftedTeich p i (a.coeff i)) *
    ∑ l ∈ Finset.range (m + 1), WittVanishing.shiftedTeich p l (b.coeff l)) ?_ ?_
  · rw [Finset.sum_mul_sum]
    refine WittFilteredShifted.sum2 hm fun i hi => WittFilteredShifted.sum2 hm fun l hl => ?_
    have hi' := Finset.mem_range.1 hi
    have hl' := Finset.mem_range.1 hl
    rw [WittVanishing.shiftedTeich_mul_charP]
    refine WittVanishing.filtered_shifted_shiftedTeich ?_
    have hx := Φ.pow (ha i (by omega)) (p ^ l)
    have hy := Φ.pow (hb l (by omega)) (p ^ i)
    convert Φ.mul hx hy using 2
    push_cast
    ring
  · rw [map_mul, map_mul, ← WittVanishing.truncate_eq_sum_shiftedTeich a m, ← WittVanishing.truncate_eq_sum_shiftedTeich b m]
theorem WittFilteredShifted.pow [CharP S p] (hm : Monotone Φ.F) (ha : WittFilteredShifted Φ 0 m a) (r : ℕ) : WittFilteredShifted Φ 0 m (a ^ r) := by
  induction r with
  | zero => rw [pow_zero]; exact HasWittDegreeBound.one2.toR hm
  | succ r ih =>
    rw [pow_succ]
    have e := WittFilteredShifted.mul hm ih ha
    rwa [add_zero] at e
theorem WittFilteredShifted.act2 [CharP S p] (hm : Monotone Φ.F) {n : ℕ} {k : Type*} [CommRing k] [Algebra k S]
    (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0) (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z : Fin n → WittVector p S} (hz : ∀ i, WittFilteredShifted Φ γ m (z i)) (i : Fin n) :
    WittFilteredShifted Φ γ m (act2 B z i) := by
  show WittFilteredShifted Φ γ m (∑ j, (B.map (constantLift p k S)) i j * z j)
  refine WittFilteredShifted.sum2 hm fun j _ => ?_
  have e := WittFilteredShifted.mul hm ((HasWittDegreeBound.constantLift hk (B i j)).toR hm) (hz j)
  rwa [zero_add] at e
theorem truncate_pow_p_pow_eq_one [CharP S p] (h : a.coeff 0 = 1) :
    WittVector.truncate (m + 1) (a ^ p ^ m) = 1 := by
  have hz := WittVanishing.pow_p_pow_sub_one_vanishes h m
  have e : WittVector.truncate (m + 1) (a ^ p ^ m - 1) = WittVector.truncate (m + 1) 0 :=
    truncate_eq_iff_coeff.2 fun j hj => by rw [WittVector.zero_coeff]; exact hz j (by omega)
  rwa [map_sub, map_one, map_zero, sub_eq_zero] at e
end WittAuxiliary
