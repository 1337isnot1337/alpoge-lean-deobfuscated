import RationalAbc.LocalEstimate.SectionPrice

/-!
# Counting coefficients after Frobenius pullback

For a sequence B of lengths in degrees below e, the pullback splits
the coefficients into residue classes modulo q. Its lengths add over
these classes. When e grows by one only the class e mod q changes.
Thus the maximal increment stays the same. At multiples q m the length
and the deficit are q times the old ones at m.

We take the length decomposition as input. The calculation works for
any positive q. It proves preservation of bounded deficit and the
scaling of the degree, including the convention for unbounded deficit.
-/

open Filter Topology
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.Pullback
variable {q : ℕ}

-- Project 11 · P.M59150 · lines 16–20,27–32
def width (q r e : ℕ) : ℕ := (e + q - 1 - r) / q

theorem lt_width {r : ℕ} (hr : r < q) {e j : ℕ} :
    j < width q r e ↔ q * j + r < e := by
  rw [Nat.lt_iff_add_one_le, width, Nat.le_div_iff_mul_le (by omega), add_mul, mul_comm j q]
  omega

theorem width_mul {r : ℕ} (hr : r < q) (m : ℕ) : width q r (q * m) = m := by
  refine eq_of_forall_lt_iff fun j => (lt_width hr).trans ⟨fun h => ?_, fun h => ?_⟩
  · exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.le_add_right _ r) h) q.zero_le
  · have := Nat.mul_le_mul_left q (show j + 1 ≤ m from h)
    rw [mul_add] at this
    omega

-- Project 11 · P.M59150 · lines 53–65
theorem width_succ (hq : 0 < q) (r : Fin q) (e : ℕ) :
    (r = ⟨e % q, Nat.mod_lt _ hq⟩ → width q r e = e / q ∧ width q r (e + 1) = e / q + 1) ∧
    (r ≠ ⟨e % q, Nat.mod_lt _ hq⟩ → width q r (e + 1) = width q r e) := by
  have he := Nat.div_add_mod e q
  refine ⟨?_, fun hr => eq_of_forall_lt_iff fun j => ?_⟩
  · rintro rfl
    constructor <;> refine eq_of_forall_lt_iff fun j => (lt_width (Nat.mod_lt _ hq)).trans ?_
    · rw [← Nat.mul_lt_mul_left (b := j) hq]
      omega
    · rw [Nat.lt_succ_iff (m := j), ← Nat.mul_le_mul_left_iff (n := j) hq]
      omega
  · rw [lt_width r.2, lt_width r.2]
    have : q * j + r ≠ e := fun h => hr (Fin.ext (by simp [← h, Nat.mod_eq_of_lt]))
    omega

-- Project 11 · P.M27842 · lines 52–54
def rank (B : ℕ → ℝ) : ℝ := ⨆ e, (B (e + 1) - B e)

def deficit (B : ℕ → ℝ) (e : ℕ) : ℝ := e * rank B - B e

def degree (B : ℕ → ℝ) : ℝ := ⨆ e, deficit B e

variable {B A : ℕ → ℝ} (hq : 0 < q)
  (split : ∀ e, A e = ∑ r : Fin q, B (width q r e))

include hq split

-- Project 11 · P.M11309 · lines 19–34
theorem increment (e : ℕ) : A (e + 1) - A e = B (e / q + 1) - B (e / q) := by
  rw [split, split, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single ⟨e % q, Nat.mod_lt _ hq⟩ (fun r _ hr => ?_) (by simp)]
  · obtain ⟨h, h'⟩ := (width_succ hq _ e).1 rfl
    rw [h, h']
  · rw [(width_succ hq r e).2 hr, sub_self]

theorem rank_eq : rank A = rank B := by
  simp only [rank, increment hq split]
  exact Function.Surjective.iSup_comp (f := fun e => e / q)
    (fun m => ⟨q * m, Nat.mul_div_cancel_left m hq⟩) fun m => B (m + 1) - B m

theorem deficit_mul (m : ℕ) : deficit A (q * m) = q * deficit B m := by
  rw [deficit, deficit, rank_eq hq split, split, Finset.sum_congr rfl fun r _ => by rw [width_mul r.2]]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  ring

variable (bounded : BddAbove (Set.range fun e => B (e + 1) - B e))
include bounded

-- Project 11 · P.M64423 · lines 49–53, using just the increment bound
theorem monotone_pulled : Monotone (deficit A) := by
  refine monotone_nat_of_le_succ fun e => ?_
  have h : A (e + 1) - A e ≤ rank A := by
    rw [increment hq split, rank_eq hq split]
    exact le_ciSup bounded (e / q)
  simp only [deficit, Nat.cast_add, Nat.cast_one]
  linarith

-- Project 11 · P.M11309 · lines 39–55
theorem bounded_iff : BddAbove (Set.range (deficit A)) ↔ BddAbove (Set.range (deficit B)) := by
  have hp : (0 : ℝ) < q := Nat.cast_pos.2 hq
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c / q, Set.forall_mem_range.2 fun m => ?_⟩
    rw [le_div_iff₀' hp, ← deficit_mul hq split]
    exact hc ⟨_, rfl⟩
  · rintro ⟨c, hc⟩
    refine ⟨q * c, Set.forall_mem_range.2 fun e => ?_⟩
    refine (monotone_pulled hq split bounded (Nat.le_mul_of_pos_left e hq)).trans ?_
    exact (deficit_mul hq split e).trans_le (mul_le_mul_of_nonneg_left (hc ⟨e, rfl⟩) hp.le)

theorem degree_eq : degree A = q * degree B := by
  by_cases h : BddAbove (Set.range (deficit B))
  · have mono : Monotone (deficit B) := by
      refine monotone_nat_of_le_succ fun e => ?_
      have hle : B (e + 1) - B e ≤ rank B := le_ciSup bounded e
      simp only [deficit, Nat.cast_add, Nat.cast_one]
      linarith
    have lim := (tendsto_atTop_ciSup (monotone_pulled hq split bounded)
      ((bounded_iff hq split bounded).2 h)).comp (tendsto_id.const_mul_atTop' hq)
    exact tendsto_nhds_unique (lim.congr (deficit_mul hq split)) ((tendsto_atTop_ciSup mono h).const_mul _)
  · rw [degree, degree, Real.iSup_of_not_bddAbove h,
      Real.iSup_of_not_bddAbove (mt (bounded_iff hq split bounded).1 h), mul_zero]

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.Pullback
