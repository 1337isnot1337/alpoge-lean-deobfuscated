/- Reading edition
Proves submodularity of the joint g-value over union and intersection of vertex sets, a
color-tagging lower bound, and the inequality that twice a triangle g-value is at most the
perimeter.
-/

module

public import P.Auxiliary.P.PolynomialDegenerationColorBounds
public import P.Auxiliary.V.ValuationRestrictionAndConvexityPart2
import P.Auxiliary.P.PartialDiagonalSumGradeBounds
import P.Auxiliary.T.TriangleTensorDegreeBounds
import P.Auxiliary.L.LagrangeBasisAtIntegerNodes

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

namespace TensorValuation
variable {P : Type} (F : TensorValuation P)

theorem chain_of_normal {M : Type} [Fintype M] [DecidableEq M] (T : M → (∀ v, X v) → ℚ) (y : V → P)
    (S : Finset V) (hS : S.Nonempty) {s : ℝ} (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (mkLabeled (T m) y))
    (m₀ : M) :
    s + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤
      F.val (mkLabeled (fun z : ∀ v, X v × M => ∑ m, if (∀ u ∈ S, (z u).2 = m) ∧ (∀ u ∉ S, (z u).2 = m₀)
        then T m fun v => (z v).1 else 0) y) := by
  have : Nonempty M := ⟨m₀⟩
  refine (ImportedChain.val_partial_sum_lower_bound F T y hS h).trans (F.mono _ _ y
    (RatRestricts.sub' (fun v a => (a.1, if v ∈ S then a.2 else m₀)) fun z => ?_) fun h0 => ?_)
  · simp +contextual [ImportedChain.partialDiagonalSum]
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 (h m₀).1
    have := congrFun h0 fun v => (x v, m₀)
    rw [ImportedChain.partial_diagonal_sum_of_constant hS T (z := fun v => (x v, m₀)) (m := m₀) fun _ _ => rfl] at this
    exact hx this

private theorem chain_increment_antitone (y : V → P) {S A : Finset V} (hS : S.Nonempty) (hSA : S ⊆ A)
    (q : V) :
    ImportedChain.restrictedGrade F y (insert q A) - ImportedChain.restrictedGrade F y A ≤
      ImportedChain.restrictedGrade F y (insert q S) - ImportedChain.restrictedGrade F y S := by
  have h1 := F.val_colorConstraint_le (M := Bool) (diagonalIndicator (A := Bool) A) y S hS (fun _ b => b)
    (fun x hx u hu v hv => by
      unfold diagonalIndicator at hx
      split_ifs at hx with H
      · exact H u (hSA hu) v (hSA hv)
      · exact absurd rfl hx) q
  have h2 : F.val (mkLabeled (diagonalIndicator (A := Bool) (insert q A)) y) ≤ F.val (mkLabeled (fun z : V → Bool × Bool =>
      if ∀ u ∈ S, (z u).1 = (z q).2 then diagonalIndicator (A := Bool) A (fun v => (z v).1) else 0) y) := by
    refine F.mono _ _ y (RatRestricts.sub' (fun _ b => (b, b)) fun x => ?_) (diagonal_ne_zero _)
    obtain ⟨s, hs⟩ := hS
    have hA := fun u (hu : u ∈ S) => hSA hu
    simp only [diagonalIndicator]
    split_ifs <;> first | rfl | grind
  rw [F.val_uniform] at h2
  have h3 := h2.trans h1
  rw [F.val_uniform] at h3
  simp only [Fintype.card_bool, Nat.cast_ofNat] at h3
  unfold ImportedChain.restrictedGrade
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  linarith

theorem g_submodular (y : V → P) (S T : Finset V) (h : (S ∩ T).Nonempty) :
    (F.g fun v : (S ∪ T : Finset V) => y v) + (F.g fun v : (S ∩ T : Finset V) => y v) ≤
      (F.g fun v : S => y v) + F.g fun v : T => y v := by
  have key : ∀ B : Finset V, ImportedChain.restrictedGrade F y (B ∪ S) - ImportedChain.restrictedGrade F y S ≤
      ImportedChain.restrictedGrade F y (B ∪ (S ∩ T)) - ImportedChain.restrictedGrade F y (S ∩ T) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert q B _ ih =>
      rw [insert_union, insert_union]
      have := F.chain_increment_antitone y (A := B ∪ S) (h.mono subset_union_right)
        (union_subset_union_right inter_subset_left) q
      linarith
  have := key T
  rw [union_eq_left.2 inter_subset_right, union_comm] at this
  unfold ImportedChain.restrictedGrade at this
  linarith

theorem two_g_triangle_le_perimeter (a b c : P) : 2 * F.g ![a, b, c] ≤ F.d a b + F.d b c + F.d c a := by
  refine Interpolation2.le_of_linear_const_bound (c := F.d a b + F.d b c + F.d c a) fun n => ?_
  have h := ImportedChain.three_label_log_bound F ![a, b, c] (2 ^ n - 1)
  change F.g ![a, b, c] * _ ≤ (F.d a b + F.d b c + F.d c a) * _ at h
  have hk : ((2 ^ n - 1 : ℕ) : ℝ) + 1 = 2 ^ n := by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    ring
  have hl : Real.log (2 * ((2 ^ n - 1 : ℕ) : ℝ) + 1) ≤ (n + 1) * Real.log 2 := by
    have e : Real.log ((2 : ℝ) ^ (n + 1)) = (n + 1) * Real.log 2 := by
      rw [Real.log_pow]
      push_cast
      ring
    rw [← e, pow_succ]
    exact Real.log_le_log (by positivity) (by linarith)
  rw [hk, Real.log_pow] at h
  have hP := add_nonneg (add_nonneg (F.d_nonneg a b) (F.d_nonneg b c)) (F.d_nonneg c a)
  have := mul_le_mul_of_nonneg_left hl hP
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  linarith

end TensorValuation

end AuxiliaryTheory
