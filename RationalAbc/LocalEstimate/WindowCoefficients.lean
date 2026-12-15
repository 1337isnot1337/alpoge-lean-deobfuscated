import RationalAbc.LocalEstimate.WeightWindow
import RationalAbc.LocalEstimate.JetRepresentatives
import RationalAbc.LocalEstimate.ValuedSubspaces

/-!
# Evaluating a column of coefficients at one

Think of f as the coefficient vector of a polynomial in X. The two
opposite flags constrain its entries from either end. The third flag
constrains the coefficients in powers of X − 1. Evaluation at one
reads the constant coefficient in this last expansion.

If f(1) = 0, the strict tail sums give the coefficients of f/(X − 1).
This injects the kernel of evaluation into a shorter column and lowers
the required level at one by one. Iterating the length estimate gives
a sum of dimensions of attainable values, one per shorter column.

Reading edition of Alpöge–Anonymous–Claude, project 11. P.M39329 lines
14–16 use slotSubspace, slot_mem and slot_mono from SectionTransfer
and WeightWindow. GapFrame.product_test supplies the coordinate test.
-/

open RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel Coordinates.GaussianGrid ValuedSpace
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.WeightWindow
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

-- Project 11 · P.M39329 · lines 18–31
-- Pascal’s matrix changes the origin from zero to one.
def coefficientAtOne {e : ℕ} (j : ℕ) (f : Fin e → M.W) : M.W := ∑ i : Fin e, (((i : ℕ).choose j : ℕ) : K) • f i
def pascal (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin e) K := fun j i => ((i : ℕ).choose j : ℕ)
def evaluateOne (K : Type) [Field K] (e : ℕ) : Matrix Unit (Fin e) K := fun _ _ => 1
def tailSums (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) K := fun i k => if (i : ℕ) < k then 1 else 0

theorem coefficientAtOne_eq_zero {e j : ℕ} (h : e ≤ j) (f : Fin e → M.W) : coefficientAtOne j f = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [Nat.choose_eq_zero_of_lt (i.2.trans_le h), Nat.cast_zero, zero_smul]

theorem evaluateOne_apply {e : ℕ} (f : Fin e → M.W) : matrixAction M.W (evaluateOne K e) f () = ∑ i, f i := by simp [matrixAction_apply, evaluateOne]

theorem coefficientAtOne_zero {e : ℕ} (f : Fin e → M.W) : coefficientAtOne 0 f = ∑ i, f i := by simp [coefficientAtOne]

theorem tailSums_apply {e : ℕ} (f : Fin (e + 1) → M.W) (i : Fin e) :
    matrixAction M.W (tailSums K e) f i = ∑ k : Fin (e + 1), if (i : ℕ) < k then f k else 0 := by simp [matrixAction_apply, tailSums]

-- Project 11 · P.M39329 · lines 33–51
-- Summing the j-th binomial column gives the (j + 1)-st.
private theorem sum_choose {e k : ℕ} (hk : k ≤ e) (j : ℕ) :
    ∑ i : Fin e, (if (i : ℕ) < k then (i : ℕ).choose j else 0) = k.choose (j + 1) := by
  have : ∀ k, ∑ i ∈ Finset.range k, i.choose j = k.choose (j + 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ', add_comm]
  rw [← this, Fin.sum_univ_eq_sum_range (fun i => if i < k then i.choose j else 0), ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem coefficientAtOne_tailSums {e : ℕ} (j : ℕ) (f : Fin (e + 1) → M.W) : coefficientAtOne j (matrixAction M.W (tailSums K e) f) = coefficientAtOne (j + 1) f := by
  simp only [coefficientAtOne, tailSums_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sum_choose (Nat.lt_succ_iff.1 k.2) j, Nat.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

-- Project 11 · P.M39329 · lines 53–71
-- Recover each coefficient by subtracting two consecutive tails.
theorem eq_zero_of_tailSums {e : ℕ} {f : Fin (e + 1) → M.W} (h₀ : ∑ i, f i = 0) (h : matrixAction M.W (tailSums K e) f = 0) : f = 0 := by
  have tail : ∀ n : ℕ, ∑ k : Fin (e + 1), (if n ≤ k then f k else 0) = 0 := fun n => by
    cases n with
    | zero => simpa using h₀
    | succ n =>
      rcases lt_or_ge n e with hn | hn
      · exact (tailSums_apply f ⟨n, hn⟩).symm.trans (congrFun h _)
      · exact Finset.sum_eq_zero fun k _ => ite_eq_right (by have := k.2; omega)
  funext i
  have : ∑ k : Fin (e + 1), (if (i : ℕ) ≤ k then f k else 0) =
      f i + ∑ k : Fin (e + 1), (if (i : ℕ) + 1 ≤ k then f k else 0) := by
    rw [← Fintype.sum_ite_eq i f, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy i k with hk | rfl | hk
    · simp [hk.ne, hk.le, Nat.succ_le_of_lt hk]
    · simp
    · have : (k : ℕ) < i := hk
      rw [ite_eq_right (by omega), ite_eq_right hk.ne', ite_eq_right (by omega), add_zero]
  rwa [tail, tail, add_zero, eq_comm] at this

-- Project 11 · P.M39329 · lines 73–100
-- Impose the three flags. The order-zero test at one bounds the values.
variable (A A' : ℕ → M.Sub Unit) (P : ℤ → M.Sub Unit)

def columns (e : ℕ) (l : ℤ) : M.Sub (Fin e) :=
  JetSteps.productSpace (fun i : Fin e => A i ⊓ A' (e - 1 - i)) ⊓ (JetSteps.productSpace fun j : Fin e => P (l - j)).comap2 (pascal K e)
def values (e : ℕ) (l : ℤ) : M.Sub Unit := (columns A A' P e l).map (evaluateOne K e)

variable {A A' P}
theorem mem_columns {e : ℕ} {l : ℤ} {f : Fin e → M.W} : f ∈ (columns A A' P e l).1 ↔
    (∀ i : Fin e, f i ∈ slotSubspace (A i) ∧ f i ∈ slotSubspace (A' (e - 1 - i))) ∧ ∀ j : ℕ, coefficientAtOne j f ∈ slotSubspace (P (l - j)) := by
  refine and_congr GapFrame.product_test (GapFrame.product_test.trans ⟨fun h j => ?_, fun h j => h j⟩)
  rcases lt_or_ge j e with hj | hj
  · exact h ⟨j, hj⟩
  · rw [coefficientAtOne_eq_zero hj]; exact zero_mem _

theorem mem_values {e : ℕ} {l : ℤ} {y : M.W} : y ∈ slotSubspace (values A A' P e l) ↔ ∃ f ∈ (columns A A' P e l).1, ∑ i, f i = y :=
  ⟨fun ⟨f, hf, h⟩ => ⟨f, hf, (evaluateOne_apply f).symm.trans (congrFun h ())⟩,
    fun ⟨f, hf, h⟩ => ⟨f, hf, funext fun _ => (evaluateOne_apply f).trans h⟩⟩

theorem values_le (e : ℕ) (l : ℤ) : values A A' P e l ≤ P l := fun y hy => by
  obtain ⟨f, hf, h⟩ := mem_values.1 (slot_mem.1 hy)
  have := (mem_columns.1 hf).2 0
  rwa [coefficientAtOne_zero, h, Nat.cast_zero, sub_zero] at this

theorem columns_eq_bot {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (l : ℤ) : columns A A' P e l = ⊥ :=
  le_bot_iff.1 fun f hf => funext fun i => by
    have : (fun _ => f i) ∈ (A i ⊓ A' (e - 1 - i)).1 := (mem_columns.1 hf).1 i
    rw [h i i.2] at this
    exact congrFun this ()

-- Project 11 · P.M39329 · lines 102–121
-- For the left flag, a tail is minus the complementary prefix.
variable (hA : Monotone A) (hA' : Monotone A')
include hA hA'

theorem tailSums_mem {e : ℕ} {l : ℤ} {f : Fin (e + 1) → M.W} (hf : f ∈ (columns A A' P (e + 1) l).1) (h₀ : ∑ i, f i = 0) :
    matrixAction M.W (tailSums K e) f ∈ (columns A A' P e (l - 1)).1 := by
  obtain ⟨h₁, h₂⟩ := mem_columns.1 hf
  refine mem_columns.2 ⟨fun i => ⟨?_, ?_⟩, fun j => ?_⟩
  · have : matrixAction M.W (tailSums K e) f i = -∑ k : Fin (e + 1), if (i : ℕ) < k then 0 else f k := by
      rw [eq_neg_iff_add_eq_zero, tailSums_apply, ← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun k _ => by split_ifs <;> simp).trans h₀
    rw [this]
    refine neg_mem (sum_mem fun k _ => ?_)
    split_ifs with hk
    exacts [zero_mem _, slot_mono (hA (not_lt.1 hk)) (h₁ k).1]
  · rw [tailSums_apply]
    refine sum_mem fun k _ => ?_
    split_ifs with hk
    exacts [slot_mono (hA' (by omega)) (h₁ k).2, zero_mem _]
  · rw [coefficientAtOne_tailSums, show l - 1 - j = l - (j + 1 : ℕ) by push_cast; ring]
    exact h₂ (j + 1)

-- Project 11 · P.M39329 · lines 123–142
-- Use additivity on the evaluation kernel, then descend to a zero column.
theorem length_columns_succ (e : ℕ) (l : ℤ) :
    subspaceLength (columns A A' P (e + 1) l) ≤ subspaceLength (values A A' P (e + 1) l) + subspaceLength (columns A A' P e (l - 1)) := by
  set Z : M.Sub (Fin (e + 1)) := columns A A' P (e + 1) l ⊓ SubmoduleModel.Sub.comap2 (evaluateOne K (e + 1)) ⊥ with hZ
  have zero : ∀ f ∈ Z.1, ∑ i, f i = 0 := fun f hf => (evaluateOne_apply f).symm.trans (congrFun hf.2 ())
  have ker : Z ⊓ SubmoduleModel.Sub.comap2 (tailSums K e) ⊥ = ⊥ := le_bot_iff.1 fun f hf => eq_zero_of_tailSums (zero f hf.1) hf.2
  have im : Z.map (tailSums K e) ≤ columns A A' P e (l - 1) := by
    rintro _ ⟨f, hf, rfl⟩
    exact tailSums_mem hA hA' hf.1 (zero f hf)
  rw [length_eq_map_add_kernel (evaluateOne K (e + 1)), ← hZ, length_eq_map_add_kernel (tailSums K e) Z, ker, dim_bot, add_zero]
  exact add_le_add le_rfl (length_mono im)

theorem length_columns_le {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (t : ℕ) (l : ℤ) :
    subspaceLength (columns A A' P (e + t) l) ≤ ∑ s ∈ Finset.range t, subspaceLength (values A A' P (e + (t - s)) (l - s)) := by
  induction t generalizing l with
  | zero => simp [columns_eq_bot h, dim_bot]
  | succ t ih =>
    rw [Finset.sum_range_succ', add_comm (∑ s ∈ Finset.range t, _), Nat.sub_zero, Nat.cast_zero, sub_zero]
    refine (length_columns_succ hA hA' (e + t) l).trans (add_le_add le_rfl ((ih _).trans_eq ?_))
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Nat.add_sub_add_right, show l - 1 - s = l - (s + 1 : ℕ) by push_cast; ring]

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.WeightWindow
