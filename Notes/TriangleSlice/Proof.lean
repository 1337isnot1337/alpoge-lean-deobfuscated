import P.Auxiliary.T.TriangleTensorMinimumWeightSlice
import P.Auxiliary.P.PartialDiagonalSumValuationBounds

open Finset AuxiliaryTheory AuxiliaryTheory.ImportedChain

namespace TriangleSlice

-- Project 11, P.M29854:32–61. Keep only the lowest possible weight on the support.
def slice (m : ℕ) (z : Fin 3 → Fin 3 → Fin (m + 1)) : ℚ :=
  if ∑ v, triangleWeight m v (z v) = 2 * m ^ 2 then degree_blockSum_ge m z else 0

-- Each row has sum m. Two entries in each row already agree with the
-- diagonal by the edge tests. The sum of the diagonal forces the third.
theorem rowsEqual {m : ℕ} (z : Fin 3 → Fin 3 → Fin (m + 1))
    (rows : ∀ v, (z v 0).val + (z v 1).val + (z v 2).val = m)
    (edges : z 0 0 = z 1 0 ∧ z 1 1 = z 2 1 ∧ z 2 2 = z 0 2)
    (diag : (z 0 0).val + (z 1 1).val + (z 2 2).val = m) :
    ∀ v, z v = fun i => z i i := by
  have r0 := rows 0
  have r1 := rows 1
  have r2 := rows 2
  obtain ⟨e0, e1, e2⟩ := edges
  intro v
  funext i
  fin_cases v <;> fin_cases i <;> apply Fin.ext <;> dsimp <;> omega

-- Project 11, P.M29854:63–98. Any injective family of triples on this plane works.
theorem restrictSlice {A : Type} [Fintype A] [DecidableEq A] {m : ℕ} (code : A → Fin 3 → Fin (m + 1))
    (inj : Function.Injective code)
    (total : ∀ a, (code a 0).val + (code a 1).val + (code a 2).val = m) :
    RatRestricts (diagonalIndicator (A := A) (univ : Finset (Fin 3))) (slice m) := by
  refine RatRestricts.sub' (fun _ => code) fun w => ?_
  rw [slice, triangle_tensor_apply, ← ite_and, diagonalIndicator]
  congr 1
  refine propext ⟨fun hw => ?_, ?_⟩
  · have const : w = fun _ => w 0 := funext fun v => hw _ (mem_univ _) _ (mem_univ _)
    rw [const]
    exact ⟨(triangle_weight_min_iff (z := fun _ => code (w 0)) ⟨rfl, rfl, rfl⟩).2
      (total (w 0)), rfl, rfl, rfl⟩
  · rintro ⟨weight, edges⟩
    let z := fun i => code (w i)
    have diag := (triangle_weight_min_iff (z := z) edges).1 weight
    have eq := rowsEqual z (fun v => total (w v)) edges diag
    exact fun u _ v _ => inj ((eq u).trans (eq v).symm)

theorem square (k : ℕ) :
    RatRestricts (diagonalIndicator (A := Fin (k + 1) × Fin (k + 1)) (univ : Finset (Fin 3)))
      (slice (2 * k)) := by
  apply restrictSlice (triangleTriple k)
  · intro p q h
    exact Prod.ext (Fin.ext (congrArg (@Fin.val (2 * k + 1)) (congrFun h 0)))
      (Fin.ext (congrArg (@Fin.val (2 * k + 1)) (congrFun h 1)))
  · intro p
    change p.1.val + p.2.val + (2 * k - p.1.val - p.2.val) = 2 * k
    omega

variable {P : Type} (F : TensorValuation P)

-- Project 11, P.M29854:100–115. Separate the size of the diagonal
-- from the m + 1 choices on each edge.
theorem logBound (y : Fin 3 → P) {m : ℕ} {A : Type} [Fintype A] [DecidableEq A]
    (restricts : RatRestricts (diagonalIndicator (A := A) (univ : Finset (Fin 3))) (slice m)) :
    F.g y * Real.log (Fintype.card A) ≤
      (F.d (y 0) (y 1) + F.d (y 1) (y 2) + F.d (y 2) (y 0)) * Real.log (m + 1) := by
  have lower := F.upper_companion restricts y
  rw [F.scaleParameter] at lower
  have upper := val_min_weight_slice_le F (triangleWeight m) (2 * m ^ 2)
    (degree_blockSum_ge m) (fun z hz => by
      have edges := sum_triangle_weight_eq (z := z)
        (by_contra fun h => hz (by rw [triangle_tensor_apply, ite_eq_right h]))
      have sq := sq_nonneg (((z 0 0 : ℕ) : ℤ) + (z 1 1 : ℕ) + (z 2 2 : ℕ) - m)
      exact_mod_cast (by rw [edges]; push_cast; linarith :
        ((2 * m ^ 2 : ℕ) : ℤ) ≤ (∑ v, triangleWeight m v (z v) : ℕ))) y
  refine (lower.trans upper).trans_eq ?_
  unfold degree_blockSum_ge
  rw [F.edgeDiagonal, Fin.sum_univ_three]
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_mul]
  rfl

theorem squareBound (y : Fin 3 → P) (k : ℕ) :
    F.g y * (2 * Real.log (k + 1)) ≤
      (F.d (y 0) (y 1) + F.d (y 1) (y 2) + F.d (y 2) (y 0)) * Real.log (2 * k + 1) := by
  have bound := logBound F y (square k)
  rw [Fintype.card_prod, Fintype.card_fin, ← sq, Nat.cast_pow, Real.log_pow] at bound
  push_cast at bound
  exact bound

/-- Choose the sum of the first two entries, then the second entry. -/
abbrev Codes (m : ℕ) := Σ i : Fin (m + 1), Fin (i.val + 1)

def encode {m : ℕ} (p : Codes m) : Fin 3 → Fin (m + 1) :=
  ![⟨p.1.val - p.2.val, by omega⟩, ⟨p.2.val, by omega⟩, ⟨m - p.1.val, by omega⟩]

theorem encode_injective {m : ℕ} : Function.Injective (encode (m := m)) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have hlast : m - i.val = m - i'.val := congrArg Fin.val (congrFun h 2)
  have hi : i = i' := Fin.ext (by omega)
  subst i'
  have hmid : j.val = j'.val := congrArg (@Fin.val (m + 1)) (congrFun h 1)
  rw [Fin.ext hmid]

theorem encode_sum {m : ℕ} (p : Codes m) :
    (encode p 0).val + (encode p 1).val + (encode p 2).val = m := by
  change p.1.val - p.2.val + p.2.val + (m - p.1.val) = m
  omega

theorem card_codes (m : ℕ) : Fintype.card (Codes m) = (m + 1) * (m + 2) / 2 := by
  simp only [Codes, Fintype.card_sigma, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1)]
  have shift := Finset.sum_range_succ' (fun i => i) (m + 1)
  rw [add_zero] at shift
  rw [← shift, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]

theorem fullBound (y : Fin 3 → P) (m : ℕ) :
    F.g y * Real.log ((m + 1) * (m + 2) / 2 : ℕ) ≤
      (F.d (y 0) (y 1) + F.d (y 1) (y 2) + F.d (y 2) (y 0)) * Real.log (m + 1) := by
  rw [← card_codes]
  exact logBound F y (restrictSlice encode encode_injective encode_sum)

-- Project 11, P.M00624:69–83. The smaller square already suffices in the limit.
theorem halfPerimeter (a b c : P) : 2 * F.g ![a, b, c] ≤ F.d a b + F.d b c + F.d c a := by
  let perimeter := F.d a b + F.d b c + F.d c a
  have nonneg : 0 ≤ perimeter :=
    add_nonneg (add_nonneg (F.d_nonneg ..) (F.d_nonneg ..)) (F.d_nonneg ..)
  refine le_of_nat_mul_le_add_const2 (c := perimeter) fun t => ?_
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℝ) + 1 = 2 ^ t :=
    ⟨2 ^ t - 1, by exact_mod_cast Nat.sub_add_cancel Nat.one_le_two_pow⟩
  have budget : Real.log (2 * k + 1) ≤ (t + 1) * Real.log 2 := by
    have h := Real.log_le_log (by positivity)
      (show (2 * k + 1 : ℝ) ≤ 2 ^ (t + 1) by rw [pow_succ, ← hk]; linarith)
    rwa [Real.log_pow, Nat.cast_succ] at h
  have bound : F.g ![a, b, c] * (2 * Real.log (k + 1)) ≤ perimeter * Real.log (2 * k + 1) :=
    squareBound F ![a, b, c] k
  have scaled := bound.trans (mul_le_mul_of_nonneg_left budget nonneg)
  rw [hk, Real.log_pow] at scaled
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  change (t * (2 * F.g ![a, b, c])) * Real.log 2 ≤ (t * perimeter + perimeter) * Real.log 2
  linarith

end TriangleSlice
