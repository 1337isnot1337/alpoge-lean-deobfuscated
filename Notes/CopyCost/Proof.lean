import P.Auxiliary.T.TensorDegenerationAndColorConstraints
import P.Auxiliary.L.LagrangeCoefficientExtraction

/-!
How much can it cost to record the common color at a vertex?
Adapted from the project 11 argument of Alpöge, Anonymous and Claude.
We use the public diagonal degeneration and valuation laws from the reading edition.
-/

open Finset AuxiliaryTheory
namespace CopyCost

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

-- Project 11 · P.M86327 · lines 59–61
def recordColor {M : Type} [DecidableEq M] (S : Finset V) (q : V) (c : ∀ v, X v → M)
    (T : (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0

-- Project 11 · P.M86327 · lines 63–84 · adapted
theorem withOverhead {P : Type} (F : TensorValuation P) {M : Type}
    [Fintype M] [DecidableEq M] [Nonempty M] (T : (∀ v, X v) → ℚ) (y : V → P)
    {S : Finset V} (hS : S.Nonempty) {c : ∀ v, X v → M}
    (agree : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    {q : V} (hq : q ∉ S) (nonzero : recordColor S q c T ≠ 0) :
    F.val (mkLabeled (recordColor S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤
      F.val (mkLabeled T y) + (F.g fun v : (insert q S : Finset V) => y v) *
        Real.log (2 * S.card * Fintype.card M + 1 : ℕ) := by
  classical
  -- The source of the degeneration carries a large diagonal on S ∪ {q}.
  let number := Fintype.equivFin M
  obtain ⟨_, _, _, degenerate⟩ :=
    exists_diagonalColor_degeneration (Fintype.card M) S hS q hq fun v a => number (c v a)
  have comparison := F.val_le_of_degenerates_with
    (degenerate T fun x hx u hu v hv => congrArg number (agree x hx u hu v hv)) y
  -- Use the record at q and a separate diagonal coordinate everywhere in S.
  have extract : RatRestricts (tensor2 (recordColor S q c T) (diagonalIndicator (A := M) S))
      (diagonalColorTensor S q (fun v a => number (c v a)) T) := by
    refine RatRestricts.sub' (fun v z => (z.1.1, number (if v = q then z.1.2 else z.2))) fun z => ?_
    have onS : (∀ u ∈ S, ∀ v ∈ S, (if u = q then (z u).1.2 else (z u).2) =
        if v = q then (z v).1.2 else (z v).2) ↔ ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 :=
      forall₂_congr fun u hu => forall₂_congr fun v hv => by
        rw [ite_eq_right (ne_of_mem_of_not_mem hu hq), ite_eq_right (ne_of_mem_of_not_mem hv hq)]
    simp only [tensor2, recordColor, diagonalIndicator, diagonalColorTensor, number.apply_eq_iff_eq,
      ite_true, onS, ite_and, mul_ite, mul_one, mul_zero]
    split_ifs <;> rfl
  have lower := F.val_le_of_ratRestricts extract y
  have upper := F.val_prod_le_add T
    (diagonalIndicator (A := Fin (2 * S.card * Fintype.card M + 1)) (insert q S)) y
  rw [F.mul _ _ y nonzero (diagonal_ne_zero S), F.val_uniform] at lower
  rw [F.val_uniform, Fintype.card_fin] at upper
  exact lower.trans (comparison.trans upper)

-- Project 11 · P.M86327 · lines 86–92 · adapted
omit [∀ v, Fintype (X v)] in
theorem bundleCopies {M : Type} [DecidableEq M] (S : Finset V) (q : V)
    (c : ∀ v, X v → M) (T : (∀ v, X v) → ℚ) (n : ℕ) (z : ∀ v, Fin n → X v × M) :
    tensorPow n (recordColor S q c T) z =
      recordColor S q (fun v a i => c v (a i)) (tensorPow n T)
        fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
  -- Testing each copy on all of S is the same as testing each vertex on a word.
  have swap : (∀ i, ∀ u ∈ S, c u (z u i).1 = (z q i).2) ↔
      ∀ u ∈ S, ∀ i, c u (z u i).1 = (z q i).2 :=
    ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩
  simp only [recordColor, tensorPow, Fintype.prod_ite_zero, funext_iff, swap]

-- Project 11 · P.M86327 · lines 94–100 · adapted
theorem logBudget {s m : ℕ} (hm : 0 < m) (n : ℕ) :
    Real.log (2 * s * m ^ n + 1 : ℕ) ≤ Real.log (2 * s + 1) + n * Real.log m := by
  -- Replace the last 1 by m^n before factoring out m^n.
  have one : (1 : ℝ) ≤ (m : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hm)
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  rw [add_mul, one_mul]
  exact add_le_add_right one _

-- Project 11 · P.M86327 · lines 102–119 · adapted
theorem outside {P : Type} (F : TensorValuation P) {M : Type}
    [Fintype M] [DecidableEq M] [Nonempty M] (T : (∀ v, X v) → ℚ) (y : V → P)
    {S : Finset V} (hS : S.Nonempty) {c : ∀ v, X v → M}
    (agree : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    {q : V} (hq : q ∉ S) (nonzero : recordColor S q c T ≠ 0) :
    F.val (mkLabeled (recordColor S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤
      F.val (mkLabeled T y) + (F.g fun v : (insert q S : Finset V) => y v) *
        Real.log (Fintype.card M) := by
  -- This additive error is independent of the number of copies.
  refine TensorDegeneration.le_of_linear_const_bound
    (c := (F.g fun v : (insert q S : Finset V) => y v) * Real.log (2 * S.card + 1)) fun n => ?_
  have packed : RatRestricts (tensorPow n (recordColor S q c T))
      (recordColor S q (fun v a i => c v (a i)) (tensorPow n T)) :=
    RatRestricts.sub' (fun _ a => (fun i => (a i).1, fun i => (a i).2)) (bundleCopies S q c T n)
  have wordsAgree : ∀ x, tensorPow n T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S,
      (fun i => c u (x u i)) = fun i => c v (x v i) := by
    intro x hx u hu v hv
    funext i
    exact agree _ (prod_ne_zero_iff.1 hx i (mem_univ i)) u hu v hv
  have lower := F.val_le_of_ratRestricts packed y
  have upper := withOverhead F (tensorPow n T) y hS wordsAgree hq
    (packed.ne_zero_of_ne_zero (tensorPow_ne_zero nonzero n))
  have cost := mul_le_mul_of_nonneg_left (logBudget (s := S.card) (Fintype.card_pos (α := M)) n)
    (F.g_nonneg2 fun v : (insert q S : Finset V) => y v)
  rw [F.pow] at lower
  rw [F.pow, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at upper
  linarith

-- Project 11 · P.M86327 · lines 134–140 · adapted into a local restriction
theorem inside {M : Type} [Fintype M] [DecidableEq M] (T : (∀ v, X v) → ℚ)
    {S : Finset V} {c : ∀ v, X v → M}
    (agree : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    {q : V} (hq : q ∈ S) : RatRestricts (recordColor S q c T) T := by
  refine RatRestricts.sub2 (fun v a => if v = q then if c v a.1 = a.2 then 1 else 0 else 1)
    (fun _ a => a.1) fun z => ?_
  by_cases hz : T (fun v => (z v).1) = 0
  · simp [recordColor, hz]
  rw [prod_ite_eq', ite_eq_left (mem_univ q), ite_mul, one_mul, zero_mul]
  exact if_congr ⟨fun h => h q hq, fun h u hu => (agree _ hz u hu q hq).trans h⟩ rfl rfl

-- Project 11 · P.M86327 · lines 121–144 · adapted
theorem copyCost {P : Type} (F : TensorValuation P) {M : Type} [Fintype M] [DecidableEq M]
    (T : (∀ v, X v) → ℚ) (y : V → P) (S : Finset V) (hS : S.Nonempty) (c : ∀ v, X v → M)
    (agree : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    F.val (mkLabeled (recordColor S q c T) y) ≤ F.val (mkLabeled T y) +
      ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) *
        Real.log (Fintype.card M) := by
  have mono : (F.g fun v : S => y v) ≤ F.g fun v : (insert q S : Finset V) => y v :=
    F.g_mono_of_range_subset fun _ ⟨v, hv⟩ => ⟨⟨v, mem_insert_of_mem v.2⟩, hv⟩
  have fee := mul_nonneg (sub_nonneg.2 mono) (Real.log_natCast_nonneg (Fintype.card M))
  by_cases hq : q ∈ S
  · exact (F.val_le_of_ratRestricts (inside T agree hq) y).trans (le_add_of_nonneg_right fee)
  by_cases zero : recordColor S q c T = 0
  · rw [zero, F.zero]
    exact add_nonneg (F.nonneg2 _) fee
  -- The public theorem does not assume M inhabited. A surviving entry supplies a color.
  obtain ⟨z, _⟩ := Function.ne_iff.1 zero
  have : Nonempty M := ⟨(z q).2⟩
  have bound := outside F T y hS agree hq zero
  linarith

end CopyCost
