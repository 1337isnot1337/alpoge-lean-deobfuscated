/- Reading edition
Builds shifted fast-growing functions and iterates of a base function, proving
monotonicity, composition and iteration bounds, and comparison with the Ackermann
function.
-/

import P.AdditionalResults.I.ImportedNamespaceScaffolding
import P.AdditionalResults.G.GrowthAndAlgebraicSizeMonotonicity
import P.SpecialPoints.I.IteratedScalesAndCoordinateBounds
set_option autoImplicit false
namespace ImportedFramework

def A (j : ℕ) : ℕ → ℕ := BoundConditions.A (j + 5)
def U (c x : ℕ) : ℕ := (BoundConditions.A 3)^[c] x
theorem A_succ_eq_iterate (j x : ℕ) : A (j + 1) x = (A j)^[x + 99] x := BoundConditions.A_succ_eq_iterate (j + 5) x
theorem monotone_A (j : ℕ) : Monotone (A j) := BoundConditions.monotone_A _
theorem le_ack_iterate2 (j x : ℕ) : x ≤ A j x := BoundConditions.le_ack_iterate2 _ x
theorem iterate_A_le_iterate_A (j : ℕ) {a b x y : ℕ} (h : a ≤ b) (h' : x ≤ y) : (A j)^[a] x ≤ (A j)^[b] y := BoundConditions.iterate_A_le_iterate_A _ h h'
theorem ground_le_iterated_scale (j a x : ℕ) : x ≤ (A j)^[a] x := BoundConditions.ground_le_iterated_scale _ a x
theorem ground_iterate_mono_count (j : ℕ) {n x y : ℕ} (h : n ≤ y + 99) (h' : x ≤ y) : (A j)^[n] x ≤ A (j + 1) y := BoundConditions.ground_iterate_mono_count (j + 5) h h'
theorem base_A_le_shifted {j j' x x' : ℕ} (h : j ≤ j' + 5 := by omega) (h' : x ≤ x' := by omega) : BoundConditions.A j x ≤ A j' x' := BoundConditions.aLeM h h'
theorem aLeM {j j' x x' : ℕ} (h : j ≤ j') (h' : x ≤ x') : A j x ≤ A j' x' := BoundConditions.aLeM (by omega) h'
theorem tower_le_A {k x y : ℕ} (j : ℕ) (h : k ≤ 99 := by omega) (h' : x ≤ y := by omega) : SupplementaryConsequences.T k x ≤ A j y := BoundConditions.tower_le_A _ h h'
theorem iterate_mono_index2 {i j a x y : ℕ} (h : i ≤ j) (h' : x ≤ y) : (A i)^[a] x ≤ (A j)^[a] y := BoundConditions.iterate_mono_index2 (by omega) h'
theorem up {i j n a x : ℕ} (h : a ≤ (A j)^[n] x) (e : i ≤ j := by omega) : A i a ≤ (A j)^[n + 1] x := BoundConditions.up h (by omega)
theorem A_comp_A_le_succ {i i' j x y : ℕ} (e : i ≤ j := by omega) (e' : i' ≤ j := by omega) (h : x ≤ y := by omega) : A i (A i' x) ≤ A (j + 1) y :=
  (up (up (n := 0) h e') e).trans (ground_iterate_mono_count j (by omega) le_rfl)
theorem A_triple_comp_le {i i' i'' j x y : ℕ} (e : i ≤ j := by omega) (e' : i' ≤ j := by omega) (e'' : i'' ≤ j := by omega)
    (h : x ≤ y := by omega) : A i (A i' (A i'' x)) ≤ A (j + 1) y :=
  (up (up (up (n := 0) h e'') e') e).trans (ground_iterate_mono_count j (by omega) le_rfl)
theorem iterate_le_A_one_of_large (j x : ℕ) : x + 65536 ≤ A j x := BoundConditions.iterate_le_A_one_of_large _ x
theorem le_A_of_tower_bound {a x : ℕ} (j k : ℕ) (h : SupplementaryConsequences.Le k (SupplementaryConsequences.T 0 x) a) (hk : k ≤ 99 := by omega) : a ≤ A j x := BoundConditions.le_A_of_tower_bound _ k h hk
theorem U_zero2 (x : ℕ) : U 0 x = x := rfl
theorem uniform_mono {c c' x x' : ℕ} (h : c ≤ c' := by omega) (h' : x ≤ x' := by omega) : U c x ≤ U c' x' := BoundConditions.iterate_A_le_iterate_A 3 h h'
theorem le_U (c x : ℕ) : x ≤ U c x := BoundConditions.ground_le_iterated_scale 3 c x
theorem U_add (a b x : ℕ) : U a (U b x) = U (a + b) x := (Function.iterate_add_apply _ a b x).symm
theorem uniform_comp_le {a b c x y : ℕ} (h : y ≤ U b x) (e : a + b ≤ c := by omega) : U a y ≤ U c x :=
  (uniform_mono le_rfl h).trans ((U_add a b x).trans_le (uniform_mono e le_rfl))
theorem base_A_le_U_succ {j c x y : ℕ} (h : y ≤ U c x) (e : j ≤ 3 := by omega) : BoundConditions.A j y ≤ U (c + 1) x := BoundConditions.up h e
theorem tower_le_U_succ {k c x y : ℕ} (h : y ≤ U c x) (e : k ≤ 99 := by omega) : SupplementaryConsequences.T k y ≤ U (c + 1) x := (BoundConditions.tower_le_A 3 e le_rfl).trans (base_A_le_U_succ h)
theorem le_uniform_of_tower_le {a x : ℕ} (c k : ℕ) (h : SupplementaryConsequences.Le k (SupplementaryConsequences.T 0 (U c x)) a) (hk : k ≤ 99 := by omega) : a ≤ U (c + 1) x :=
  (BoundConditions.le_A_of_tower_bound 3 k h hk).trans (base_A_le_U_succ le_rfl)
theorem add_le_U_succ (c x : ℕ) : x + 65536 ≤ U (c + 1) x := (BoundConditions.iterate_le_A_one_of_large 3 x).trans (base_A_le_U_succ (le_U c x))
theorem U_iterate_le_A4 {c n x y : ℕ} (h : c * n ≤ y) (h' : x ≤ y) : (U c)^[n] x ≤ BoundConditions.A 4 y :=
  (congrFun (Function.iterate_mul (BoundConditions.A 3) c n) x).ge.trans (BoundConditions.ground_iterate_mono_count 3 (by omega) h')
theorem U_le_A4_twice {c x : ℕ} (h : c ≤ 65536 := by omega) : U c x ≤ (BoundConditions.A 4)^[2] x :=
  have := BoundConditions.iterate_le_A_one_of_large 4 x
  BoundConditions.ground_iterate_mono_count 3 (by omega) (BoundConditions.le_ack_iterate2 4 x)
theorem A4_iterate_le_A {n x y : ℕ} (j : ℕ) (h : n ≤ 99 := by omega) (h' : x ≤ y := by omega) : (BoundConditions.A 4)^[n] x ≤ A j y :=
  (BoundConditions.ground_iterate_mono_count 4 (by omega) h').trans (BoundConditions.aLeM (by omega) le_rfl)
theorem U_le_A {c x y : ℕ} (j : ℕ) (h : c ≤ 65536 := by omega) (h' : x ≤ y := by omega) : U c x ≤ A j y := (U_le_A4_twice h).trans (A4_iterate_le_A j (by omega) h')
theorem ack_succ_add_eq_iterate (m n : ℕ) : ack (m + 1) n = (ack m)^[n + 1] 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [ack_succ_succ, ih, Function.iterate_succ_apply' _ (n + 1)]
theorem ack_le_growth (j x : ℕ) : ack (j + 3) x ≤ BoundConditions.A j x := by
  induction j generalizing x with
  | zero =>
    rw [zero_add, ack_three]
    exact (Nat.sub_le _ _).trans ((Nat.pow_le_pow_right two_pos (by omega : x + 3 ≤ x + 65536)).trans (BoundConditions.tower_le_A (k := 1) 0))
  | succ j ih =>
    rw [add_right_comm, ack_succ_add_eq_iterate, BoundConditions.A_succ_eq_iterate]
    have := BoundConditions.iterate_le_A_one_of_large j x
    exact ((BoundConditions.monotone_A j).le_iterate_of_le ih _ 1).trans ((BoundConditions.iterate_A_le_iterate_A j le_rfl (by omega : 1 ≤ BoundConditions.A j x)).trans
      (BoundConditions.iterate_A_le_iterate_A j (a := x + 1 + 1) (by omega) le_rfl))
theorem coreA_le_U {k c x y : ℕ} (h : y ≤ U c x) : PureShimuraBounds2.A k y ≤ U (k + c) x :=
  ((BoundConditions.monotone_A 3).le_iterate_of_le (ack_le_growth 3) k y).trans (uniform_comp_le h le_rfl)
theorem growth_function_core (j : ℕ) : PureShimuraBounds2.MonotoneWithAckermannLowerBound (A j) := ⟨monotone_A j, fun R => (coreA_le_U (c := 0) le_rfl).trans (U_le_A j)⟩
attribute [irreducible] A U
end ImportedFramework
