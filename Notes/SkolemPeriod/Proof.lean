import Statements.SkolemProblem

noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SkolemPeriod

open SkolemProblem.Arithmetic.Roth.Subspace

/-- The set encoded by a certificate (exactly the right-hand side of `SkolemZeroSet`). -/
def certified (S : List ℕ) (Ps : List (ℕ × ℕ)) (k : ℕ) : Prop :=
  k ∈ S ∨ ∃ pr ∈ Ps, pr.1 ≤ k ∧ k % pr.2 = pr.1 % pr.2

/-! ### The threshold: a maximum over finitely many numbers -/

/-- An upper bound for every entry of a list (its maximum, or `0` when the list is empty). -/
def listBound : List ℕ → ℕ
  | [] => 0
  | a :: l => max a (listBound l)

theorem le_listBound {a : ℕ} {l : List ℕ} (h : a ∈ l) : a ≤ listBound l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
      show a ≤ max b (listBound l)
      rcases List.mem_cons.1 h with rfl | h'
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih h') (Nat.le_max_right _ _)

/-- The threshold bounds every isolated point and every progression start. -/
def threshold (S : List ℕ) (Ps : List (ℕ × ℕ)) : ℕ :=
  max (listBound S) (listBound (Ps.map Prod.fst))

theorem le_threshold_left {S : List ℕ} {Ps : List (ℕ × ℕ)} {a : ℕ} (h : a ∈ S) :
    a ≤ threshold S Ps :=
  Nat.le_trans (le_listBound h) (Nat.le_max_left _ _)

theorem le_threshold_right {S : List ℕ} {Ps : List (ℕ × ℕ)} {pr : ℕ × ℕ} (h : pr ∈ Ps) :
    pr.1 ≤ threshold S Ps := by
  have hmem : pr.1 ∈ Ps.map Prod.fst := List.mem_map.2 ⟨pr, h, rfl⟩
  exact Nat.le_trans (le_listBound hmem) (Nat.le_max_right _ _)

/-! ### The period: a product of the positive moduli -/

/-- The product of the moduli. `max q 1` replaces a zero modulus by `1` and leaves a
positive modulus unchanged. -/
def periodOf : List (ℕ × ℕ) → ℕ
  | [] => 1
  | pr :: Ps => max pr.2 1 * periodOf Ps

theorem periodOf_pos (Ps : List (ℕ × ℕ)) : 0 < periodOf Ps := by
  induction Ps with
  | nil => exact Nat.zero_lt_one
  | cons pr Ps ih =>
      show 0 < max pr.2 1 * periodOf Ps
      exact Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)) ih

/-- Every positive modulus divides the period. -/
theorem dvd_periodOf {pr : ℕ × ℕ} {Ps : List (ℕ × ℕ)} (h : pr ∈ Ps) (hq : 0 < pr.2) :
    pr.2 ∣ periodOf Ps := by
  induction Ps with
  | nil => simp at h
  | cons qr Ps ih =>
      show pr.2 ∣ max qr.2 1 * periodOf Ps
      rcases List.mem_cons.1 h with heq | h'
      · -- the head progression: here `max pr.2 1 = pr.2` because `pr.2` is positive
        rw [← heq]
        have h1 : 1 ≤ pr.2 := hq
        rw [Nat.max_eq_left h1]
        exact Nat.dvd_mul_right _ _
      · exact Nat.dvd_trans (ih h') (Nat.dvd_mul_left _ _)

/-! ### Periodicity of a certified set beyond the threshold -/

/-- One direction: if `k` and `k'` both exceed the threshold and agree modulo the period,
then membership of `k` implies membership of `k'`. -/
theorem certified_of_certified (S : List ℕ) (Ps : List (ℕ × ℕ)) {k k' : ℕ}
    (hk : threshold S Ps < k) (hk' : threshold S Ps < k')
    (hmod : k % periodOf Ps = k' % periodOf Ps) (h : certified S Ps k) :
    certified S Ps k' := by
  unfold certified at h ⊢
  rcases h with hS | ⟨pr, hpr, -, hkq⟩
  · -- isolated points lie at or below the threshold, so `k` cannot be one
    exact absurd (le_threshold_left (Ps := Ps) hS) (Nat.not_le_of_lt hk)
  · have hb : pr.1 ≤ threshold S Ps := le_threshold_right hpr
    rcases Nat.eq_zero_or_pos pr.2 with h0 | hq
    · -- modulus zero: by `Nat.mod_zero` the progression is `{pr.1}`, which lies at or
      -- below the threshold, so this case cannot happen
      simp only [h0, Nat.mod_zero] at hkq
      have hkb : k ≤ threshold S Ps := by rw [hkq]; exact hb
      exact absurd hkb (Nat.not_le_of_lt hk)
    · -- positive modulus: `pr.2 ∣ L`, so `k % pr.2` is determined by `k % L`
      have hd : pr.2 ∣ periodOf Ps := dvd_periodOf hpr hq
      refine Or.inr ⟨pr, hpr, Nat.le_trans hb (Nat.le_of_lt hk'), ?_⟩
      calc k' % pr.2 = k' % periodOf Ps % pr.2 := (Nat.mod_mod_of_dvd k' hd).symm
        _ = k % periodOf Ps % pr.2 := by rw [hmod]
        _ = k % pr.2 := Nat.mod_mod_of_dvd k hd
        _ = pr.1 % pr.2 := hkq

/-- If a function's zero set is a certified set, its zeros are periodic beyond the
threshold, and the period is positive. -/
theorem certified_periodic (S : List ℕ) (Ps : List (ℕ × ℕ)) (f : ℕ → ℤ)
    (hf : ∀ k, f k = 0 ↔ certified S Ps k) :
    0 < periodOf Ps ∧ ZerosPeriodicFrom f (periodOf Ps) (threshold S Ps) := by
  refine ⟨periodOf_pos Ps, ?_⟩
  intro k k' hk hk' hmod
  rw [hf k, hf k']
  -- apply the one-directional lemma in both directions
  exact ⟨certified_of_certified S Ps hk hk' hmod,
    certified_of_certified S Ps hk' hk hmod.symm⟩

/-! ### Main results -/

/-- The only mathematical input is `SkolemZeroSet`, its finite zero-set certificate. -/
theorem zeros_eventually_periodic_of_zeroSet (hZS : SkolemZeroSet) (p : List ℤ × List ℤ) :
    ∃ L B : ℕ, 0 < L ∧ ZerosPeriodicFrom (recSeqList p.1 p.2) L B := by
  obtain ⟨Z, -, hZ⟩ := hZS
  exact ⟨periodOf (Z p).2, threshold (Z p).1 (Z p).2,
    certified_periodic (Z p).1 (Z p).2 (recSeqList p.1 p.2) (hZ p)⟩

/-- Use the second conjunct, `SkolemZeroSet`, from the published statement. -/
theorem zeros_eventually_periodic (sk : SkolemProblem.Statement) (p : List ℤ × List ℤ) :
    ∃ L B : ℕ, 0 < L ∧ ZerosPeriodicFrom (recSeqList p.1 p.2) L B := by
  obtain ⟨-, hZS, -⟩ := sk
  exact zeros_eventually_periodic_of_zeroSet hZS p

end SkolemPeriod

end
