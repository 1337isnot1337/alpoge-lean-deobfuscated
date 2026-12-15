/- Reading edition
Develops tensor valuations: nonnegativity, monotonicity under restriction, additivity on
products and powers, a distance-like pairwise quantity satisfying the triangle inequality,
log-sum-exp bounds for sums, pullbacks, scalings, and limits.
-/

module

public import P.Auxiliary.D.DominationOfRationalTensorsPart2
public import Q.Analytic.T.TripleEqualityTensorDistances
import P.Auxiliary.L.LabeledHeightLogValuation

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v,
    Fintype (Y v)]
  [∀ v, Fintype (Z v)]

namespace TensorValuation
variable {P Q : Type} (F : TensorValuation P)

@[ext] theorem ext {F G : TensorValuation P} (h : F.val = G.val) : F = G := by
  cases F; cases G; congr

private theorem val_one_eq_zero (y : V → P) : F.val (mkLabeled (RationalPoint2.one2 V) y) = 0 := by
  have h1 : RatRestricts (tensor2 (RationalPoint2.one2 V) (RationalPoint2.one2 V)) (RationalPoint2.one2 V) := RatRestricts.sub' (fun _ _ => ()) fun _ =>
      mul_one 1
  have h2 : RatRestricts (RationalPoint2.one2 V) (tensor2 (RationalPoint2.one2 V) (RationalPoint2.one2 V)) := RatRestricts.sub' (fun _ _ => ((), ())) fun
      _ =>
    (mul_one 1).symm
  have := F.mul _ _ y RationalPoint2.one_ne_zero' RationalPoint2.one_ne_zero'
  linarith [F.mono _ _ y h1 (tensor_ne_zero RationalPoint2.one_ne_zero' RationalPoint2.one_ne_zero'), F.mono _ _ y h2
      RationalPoint2.one_ne_zero']

private theorem val_eq_zero_of_isEmpty [IsEmpty V] (T : (∀ v, X v) → ℚ) (y : V → P) : F.val (mkLabeled T y) = 0 :=
  F.preservesRelation2 T y fun u => isEmptyElim u

theorem nonneg2 (x : LabeledTensor P) : 0 ≤ F.val x := by
  obtain ⟨V, X, T, y⟩ := x
  by_cases hT : T = 0
  · subst hT; exact (F.zero y).ge
  rcases isEmpty_or_nonempty V with hV | hV
  · exact (val_eq_zero_of_isEmpty F T y).ge
  have h := RatRestricts.prod_coeff_dominated (fun (_ : V) (_ : Unit) => (1 : ℚ)) hT
  simp only [prod_const_one] at h
  exact (val_one_eq_zero F y).ge.trans (F.mono _ _ y h RationalPoint2.one_ne_zero')

theorem upper_companion {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : RatRestricts S T) (y : V → P) :
    F.val (mkLabeled S y) ≤ F.val (mkLabeled T y) := by
  by_cases hS : S = 0
  · subst hS; rw [F.zero]; exact F.nonneg2 _
  exact F.mono S T y h hS

protected theorem congr {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : Equivalent S T) (y : V → P) :
    F.val (mkLabeled S y) = F.val (mkLabeled T y) :=
  le_antisymm (F.upper_companion h.1.upper_companion y) (F.upper_companion h.2.upper_companion y)
protected theorem smul {c : ℚ} (hc : c ≠ 0) (T : (∀ v, X v) → ℚ) (y : V → P) :
    F.val (mkLabeled (c • T) y) = F.val (mkLabeled T y) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [val_eq_zero_of_isEmpty, val_eq_zero_of_isEmpty]
  exact le_antisymm (F.upper_companion (RatRestricts.smul c T) y)
    (by simpa [smul_smul, hc] using F.upper_companion (RatRestricts.smul c⁻¹ (c • T)) y)

theorem val_prod_le_add (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P) :
    F.val (mkLabeled (tensor2 S T) y) ≤ F.val (mkLabeled S y) + F.val (mkLabeled T y) := by
  by_cases hST : S = 0 ∨ T = 0
  · have : tensor2 S T = 0 := by rcases hST with rfl | rfl <;> funext z <;> simp [tensor2]
    rw [this, F.zero]; exact      add_nonneg (F.nonneg2 _) (F.nonneg2 _)
  push_neg at hST
  exact (F.mul S T y hST.1 hST.2).le

private theorem val_eq_zero_of_const_one {S : (∀ v, X v) → ℚ} (h : ∀ z, S z = 1) (y : V → P) : F.val (mkLabeled S
    y) = 0 :=
  le_antisymm ((F.upper_companion (RatRestricts.sub' (T := RationalPoint2.one2 V) (fun _ _ => ()) fun x => by simp [h, RationalPoint2.one2])
      y).trans
    (val_one_eq_zero F y).le) (F.nonneg2 _)

private theorem val_finset_prod_eq_sum {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype
    (X i v)]
    (T : ∀ i, (∀ v, X i v) → ℚ) (h : ∀ i, T i ≠ 0) (y : V → P) (s : Finset ι) :
    F.val (mkLabeled (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) y) = ∑ i ∈ s, F.val (mkLabeled (T
        i) y) := by
  choose w hw using fun i => Function.ne_iff.1 (h i)
  have hNonzero (s : Finset ι) : (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) ≠ 0 := fun
      hs => by
    obtain ⟨i, -, hi⟩ := prod_eq_zero_iff.1 (congrFun hs fun v i => w i v)
    exact hw i hi
  induction s using Finset.induction_on with
  | empty => simpa using val_eq_zero_of_const_one F (fun z => by simp) y
  | insert j s hj ih =>
    rw [sum_insert hj, ← ih, ← F.mul _ _ y (h j) (hNonzero s)]
    refine le_antisymm (F.upper_companion (RatRestricts.sub' (fun v x => (x j, x)) fun x => ?_) y)
      (F.upper_companion (RatRestricts.sub' (fun v x => Function.update x.2 j x.1) fun x => ?_) y)
    · simp [tensor2, prod_insert hj]
    · simp only [tensor2, prod_insert hj, Function.update_self]
      exact congrArg _ (prod_congr rfl fun i hi => by simp [Function.update_of_ne
          (ne_of_mem_of_not_mem hi hj)])

protected theorem bigTensor {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X
    i v)]
    (T : ∀ i, (∀ v, X i v) → ℚ) (h : ∀ i, T i ≠ 0) (y : V → P) :
    F.val (mkLabeled (bigTensor T) y) = ∑ i, F.val (mkLabeled (T i) y) :=
  val_finset_prod_eq_sum F T h y univ

protected theorem pow (T : (∀ v, X v) → ℚ) (y : V → P) (n : ℕ) : F.val (mkLabeled (scale2 n T) y) = n * F.val
    (mkLabeled T y) := by
  by_cases hT : T = 0
  · subst hT
    rw [F.zero, mul_zero]
    rcases n with _ | n
    · exact val_eq_zero_of_const_one F (fun z => by simp [scale2]) y
    · have : scale2 (n + 1) (0 : (∀ v, X v) → ℚ) = 0 := funext fun z => by simp [scale2]
      rw [this, F.zero]
  rw [tensorPow_eq_bigTensor, F.bigTensor _ fun _ => hT]
  simp

theorem push' [Fintype V'] [DecidableEq V'] (h : V → V') (T : (∀ v, X v) → ℚ) (y : V' → P) :
    F.val (mkLabeled (AuxiliaryTheory.push h T) y) = F.val (mkLabeled T (y ∘ h)) := by
  by_cases hT : T = 0
  · subst hT
    rw [show AuxiliaryTheory.push h (0 : (∀ v, X v) → ℚ) = 0 from rfl, F.zero, F.zero]
  exact F.push h T y hT

theorem val_le_of_factorization [Fintype V'] [DecidableEq V'] {X' : V' → Type} [∀ v, Fintype (X' v)] (h : V →
    V')
    (S : (∀ v, X' v) → ℚ) (T : (∀ v, X v) → ℚ) (a : ∀ v', X' v' → ℚ) (r : ∀ v, X' (h v) → X v)
    (hS : ∀ z, S z = (∏ v', a v' (z v')) * T fun v => r v (z (h v))) (y : V' → P) :
    F.val (mkLabeled S y) ≤ F.val (mkLabeled T (y ∘ h)) := by
  by_cases hT : T = 0
  · have : S = 0 := funext fun z => by simp [hS, hT]
    rw [this, F.zero]; exact F.nonneg2 _
  obtain ⟨t, -⟩ := Function.ne_iff.1 hT
  rw [← F.push']
  refine F.upper_companion (RatRestricts.sub2 a (fun v' x v => if hWitness : h v = v' then r v (hWitness ▸ x) else t v) fun z => ?_) y
  rw [hS z]; simp [AuxiliaryTheory.push]

theorem val_disjoint_prod_eq_add [Fintype V'] [DecidableEq V'] {X' : V' → Type} [∀ v, Fintype (X' v)] {W : V ⊕ V' →
    Type}
    [∀ v, Fintype (W v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, X' v) → ℚ) (hS : S ≠ 0) (hT : T ≠ 0)
    (l : ∀ v, W (.inl v) ≃ X v) (r : ∀ v, W (.inr v) ≃ X' v) (y : V ⊕ V' → P) :
    F.val (mkLabeled (fun z : ∀ v, W v => S (fun v => l v (z (.inl v))) * T fun v => r v (z (.inr v)))
        y) =
      F.val (mkLabeled S (y ∘ .inl)) + F.val (mkLabeled T (y ∘ .inr)) := by
  apply le_antisymm
  · set S₁ : (∀ w, W w) → ℚ := fun z => S fun v => l v (z (.inl v))
    set T₁ : (∀ w, W w) → ℚ := fun z => T fun v => r v (z (.inr v))
    refine (F.upper_companion (RatRestricts.sub' (T := tensor2 S₁ T₁) (fun _ x => (x, x)) fun z => rfl) y).trans
      ((F.val_prod_le_add _ _ y).trans (add_le_add ?_ ?_))
    · exact F.val_le_of_factorization Sum.inl _ S (fun _ _ => 1) (fun v => l v) (fun z => by simp [S₁]) y
    · exact F.val_le_of_factorization Sum.inr _ T (fun _ _ => 1) (fun v => r v) (fun z => by simp [T₁]) y
  · rw [← F.push', ← F.push', ← F.mul _ _ _ (push_ne_zero hS _) (push_ne_zero hT _)]
    refine F.upper_companion (RatRestricts.sub' (fun w p => match w with
      | .inl v => (l v).symm (p.1 v)
      | .inr v => (r v).symm (p.2 v)) fun z => ?_) y
    simp [tensor2, AuxiliaryTheory.push]

private theorem val_uniform_empty {A : Type} [Fintype A] [DecidableEq A] [IsEmpty A] (S : Finset V) (c :
    ℝ) (y : V → P) :
    F.val (mkLabeled (diagonalIndicator (A := A) S) y) = c * Real.log (Fintype.card A) := by
  rw [Fintype.card_eq_zero, Nat.cast_zero, Real.log_zero, mul_zero]
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
  · exact val_eq_zero_of_isEmpty F _ y
  · have : diagonalIndicator (A := A) S = 0 := funext fun z => isEmptyElim (z v)
    rw [this, F.zero]

private theorem val_uniform_bool (y : V → P) :
    F.val (mkLabeled (diagonalIndicator (A := Bool) (univ : Finset V)) y) = F.g y * Real.log 2 :=
  (div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne').symm

private theorem val_uniform_pow {A : Type} [Fintype A] [DecidableEq A] (n : ℕ) (y : V → P) :
    F.val (mkLabeled (diagonalIndicator (A := Fin n → A) (univ : Finset V)) y) =
      n * F.val (mkLabeled (diagonalIndicator (A := A) (univ : Finset V)) y) := by
  rw [← F.congr (tensorPow_diagonal _ n) y, F.pow]

protected theorem scaleParameter {A : Type} [Fintype A] [DecidableEq A] (y : V → P) :
    F.val (mkLabeled (diagonalIndicator (A := A) (univ : Finset V)) y) = F.g y * Real.log (Fintype.card A) := by
  rcases isEmpty_or_nonempty A with hA | hA
  · exact val_uniform_empty F _ _ y
  have hg : 0 ≤ F.g y := div_nonneg (F.nonneg2 _) (Real.log_nonneg one_le_two)
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (RationalPoint2.nonpos_of_forall_nat_mul_le (c := F.g y * Real.log 2) fun
      n => ?_))
  obtain ⟨k, h1, h2⟩ : ∃ k, 2 ^ k ≤ Fintype.card A ^ n ∧ Fintype.card A ^ n < 2 ^ (k + 1) :=
    ⟨_, Nat.pow_log_le_self 2 (pow_ne_zero _ Fintype.card_ne_zero), Nat.lt_pow_succ_log_self
        one_lt_two _⟩
  have e1 := F.upper_companion (diagonal_le_of_card_le (A := Fin k → Bool) (B := Fin n → A) univ (by simpa using h1)).upper_companion y
  have e2 := F.upper_companion (diagonal_le_of_card_le (A := Fin n → A) (B := Fin (k + 1) → Bool) univ (by simpa using
      h2.le)).upper_companion y
  have r1 := Real.log_le_log (by positivity) (by exact_mod_cast h1 : (2 : ℝ) ^ k ≤ (Fintype.card A :
      ℝ) ^ n)
  have r2 := Real.log_le_log (by positivity) (by exact_mod_cast h2.le : (Fintype.card A : ℝ) ^ n ≤
      2 ^ (k + 1))
  rw [val_uniform_pow, val_uniform_pow, val_uniform_bool] at e1 e2
  rw [Real.log_pow, Real.log_pow] at r1 r2
  push_cast at e2 r2
  rw [← Nat.abs_cast n, ← abs_mul, abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left r2 hg, mul_le_mul_of_nonneg_left r1 hg]

theorem val_uniform {A : Type} [Fintype A] [DecidableEq A] (S : Finset V) (y : V → P) :
    F.val (mkLabeled (diagonalIndicator (A := A) S) y) = (F.g fun v : S => y v) * Real.log (Fintype.card A) := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact val_uniform_empty F S _ y
  rw [← F.scaleParameter]
  refine le_antisymm (F.val_le_of_factorization Subtype.val _ _ (fun _ _ => 1) (fun _ x => x) (fun z => ?_)
      y) ?_
  · simp [diagonalIndicator]
  · refine (F.push' Subtype.val _ y).symm.trans_le (F.upper_companion (RatRestricts.sub' (fun v x => if hWitness : v ∈ S then x
      ⟨v, hWitness⟩ else a₀) fun z => ?_) y)
    simp +contextual [diagonalIndicator, AuxiliaryTheory.push]

theorem g_nonneg2 (y : V → P) : 0 ≤ F.g y :=
  div_nonneg (F.nonneg2 _) (Real.log_nonneg one_le_two)

theorem g_mono_of_range_subset [Fintype V'] [DecidableEq V'] {y : V → P} {y' : V' → P} (h : Set.range y ⊆ Set.range
    y') :
    F.g y ≤ F.g y' := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [TensorValuation.g, val_eq_zero_of_isEmpty, zero_div]; exact F.g_nonneg2 y'
  choose f hf using fun v => h ⟨v, rfl⟩
  obtain rfl : y = y' ∘ f := funext fun v => (hf v).symm
  unfold TensorValuation.g
  gcongr
  rw [← F.push']
  exact F.upper_companion (RationalPoint2.push_bool_diagonal_restricts f) y'

theorem g_eq_of_range_eq [Fintype V'] [DecidableEq V'] {y : V → P} {y' : V' → P} (h : Set.range y = Set.range
    y') :
    F.g y = F.g y' :=
  le_antisymm (F.g_mono_of_range_subset h.le) (F.g_mono_of_range_subset h.ge)
theorem val_uniform_pair {A : Type} [Fintype A] [DecidableEq A] (u v : V) (y : V → P) :
    F.val (mkLabeled (diagonalIndicator (A := A) {u, v}) y) = F.d (y u) (y v) * Real.log (Fintype.card A) := by
  rw [F.val_uniform, TensorValuation.d, F.g_eq_of_range_eq (y' := ![y u, y v])]
  ext p
  simp [Fin.exists_fin_two, eq_comm]
  exact or_comm

protected theorem edgeDiagonal {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type)
    [∀ e, DecidableEq (A e)] [∀ e, Fintype (A e)] [∀ e, Nonempty (A e)] (y : V → P) : F.val (mkLabeled
        (edgeDiagonal en A) y) =
      ∑ e, F.d (y (en e false)) (y (en e true)) * Real.log (Fintype.card (A e)) := by
  rw [RationalPoint2.edgeDiagonal_eq_bigTensor, F.bigTensor _ fun e => diagonal_ne_zero _]
  simp only [F.val_uniform_pair]

theorem d_nonneg (p q : P) : 0 ≤ F.d p q :=
  F.g_nonneg2 _
theorem d_self (p : P) : F.d p p = 0 := by
  rw [TensorValuation.d, TensorValuation.g, F.preservesRelation2 _ _ fun i j => by fin_cases i <;> fin_cases j <;> rfl, zero_div]

theorem d_comm (p q : P) : F.d p q = F.d q p :=
  F.g_eq_of_range_eq (by ext r; simp [Fin.exists_fin_two, or_comm])

theorem move (T : (∀ v, X v) → ℚ) (y : V → P) (v : V) (q : P) (A : Finset (X v)) (hA : ∀ x, T x ≠
    0 → x v ∈ A) :
    F.val (mkLabeled T (Function.update y v q)) ≤ F.val (mkLabeled T y) + Real.log A.card * F.d (y v) q := by
  have e1 : Function.update y v q = (fun w : Option V => w.elim q y) ∘ Function.update some v
      none := by
    rw [Function.comp_update]; rfl
  rw [e1, ← F.push']
  refine (F.upper_companion (IntRestricts.push_update T some v none A hA).upper_companion _).trans ((F.val_prod_le_add _ _ _).trans ?_)
  rw [F.push', F.val_uniform_pair, Fintype.card_fin, mul_comm (F.d _ _)]
  rfl

theorem val_le_move_all (T : (∀ v, X v) → ℚ) (y y' : V → P) (A : ∀ v, Finset (X v)) (hA : ∀ x, T x ≠ 0 → ∀
    v, x v ∈ A v) :
    F.val (mkLabeled T y') ≤ F.val (mkLabeled T y) + ∑ v, Real.log (A v).card * F.d (y v) (y' v) := by
  have key : ∀ s : Finset V, F.val (mkLabeled T (s.piecewise y' y)) ≤
      F.val (mkLabeled T y) + ∑ v ∈ s, Real.log (A v).card * F.d (y v) (y' v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.piecewise_insert, sum_insert ha]
      refine (F.move T _ a (y' a) (A a) fun x hx => hA x hx a).trans ?_
      rw [Finset.piecewise_eq_of_notMem _ _ _ ha]
      linarith
  simpa using key univ

theorem d_triangle (p q r : P) : F.d p r ≤ F.d p q + F.d q r := by
  have h := F.move (diagonalIndicator (A := Bool) (univ : Finset (Fin 2))) ![p, q] 1 r univ fun _ _ => mem_univ
      _
  rw [show Function.update ![p, q] 1 r = ![p, r] by ext i; fin_cases i <;> simp, val_uniform_bool F,
      val_uniform_bool F] at h
  simp at h
  change F.d p r * _ ≤ F.d p q * _ + _ * F.d q r at h
  exact le_of_mul_le_mul_right (by linarith) (Real.log_pos one_lt_two)

theorem d_le_g (y : V → P) (u v : V) : F.d (y u) (y v) ≤ F.g y :=
  F.g_mono_of_range_subset (by rintro _ ⟨i, rfl⟩; fin_cases i; exacts [⟨u, rfl⟩, ⟨v, rfl⟩])

theorem g_le_sum_d (y : V → P) (p : P) : F.g y ≤ ∑ v, F.d p (y v) := by
  have h := F.val_le_move_all (diagonalIndicator (A := Bool) (univ : Finset V)) (fun _ => p) y (fun _ => univ)
    fun _ _ _ => mem_univ _
  rw [val_uniform_bool F y, F.preservesRelation2 (diagonalIndicator (A := Bool) (univ : Finset V)) (fun _ => p) fun _ _ => rfl,
    zero_add] at h
  simp [← mul_sum] at h
  exact le_of_mul_le_mul_right (by linarith) (Real.log_pos one_lt_two)

private theorem val_add_le (S T : (∀ v, X v) → ℚ) (y : V → P) {b : ℝ} (hS : F.val (mkLabeled S y) ≤ b)
    (hT : F.val (mkLabeled T y) ≤ b) : F.val (mkLabeled (S + T) y) ≤ b + F.g y * Real.log 2 := by
  have hg : 0 ≤ F.g y * Real.log 2 := mul_nonneg (F.g_nonneg2 y) (Real.log_nonneg one_le_two)
  by_cases h1 : S = 0
  · subst h1; rw [zero_add]; linarith
  by_cases h2 : T = 0
  · subst h2; rw [add_zero]; linarith
  by_cases h3 : S + T = 0
  · rw [h3, F.zero]; linarith [F.nonneg2 (mkLabeled S y)]
  refine (F.add S T y h1 h2 h3).trans ?_
  rw [val_uniform_bool]; linarith [max_le hS hT]

private theorem val_finset_sum_le {ι : Type} (T : ι → (∀ v, X v) → ℚ) (y : V → P) {b : ℝ} (hb : 0 ≤ b)
    (m : ℕ)
    (s : Finset ι) (hs : s.card ≤ 2 ^ m) (h : ∀ i ∈ s, F.val (mkLabeled (T i) y) ≤ b) :
    F.val (mkLabeled (∑ i ∈ s, T i) y) ≤ b + m * (F.g y * Real.log 2) := by
  classical
  induction m generalizing s with
  | zero =>
    rcases s.eq_empty_or_nonempty with rfl | hNonzero
    · rw [sum_empty, F.zero]; simpa using hb
    · obtain ⟨i, rfl⟩ := card_eq_one.1 (le_antisymm (by simpa using hs) hNonzero.card_pos)
      simpa using h i (mem_singleton_self i)
  | succ m ih =>
    obtain ⟨t, hSub, ht⟩ := exists_subset_card_eq (Nat.div_le_self #s 2)
    rw [pow_succ] at hs
    have h1 : #(s \ t) ≤ 2 ^ m := by rw [card_sdiff_of_subset hSub]; omega
    have h2 : #t ≤ 2 ^ m := by omega
    rw [← sum_sdiff hSub]
    refine (val_add_le F _ _ y (ih _ h1 fun i hi => h i (sdiff_subset hi))
      (ih _ h2 fun i hi => h i (hSub hi))).trans_eq ?_
    push_cast; ring

theorem exp_val_add_le (S T : (∀ v, X v) → ℚ) (y : V → P) {G : ℝ} (hG : F.g y ≤ G) (h0 : 0 < G) (hS :
    S ≠ 0)
    (hT : T ≠ 0) : Real.exp (F.val (mkLabeled (S + T) y) / G) ≤
      Real.exp (F.val (mkLabeled S y) / G) + Real.exp (F.val (mkLabeled T y) / G) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp only [val_eq_zero_of_isEmpty, zero_div, Real.exp_zero]; norm_num
  obtain ⟨a, ha⟩ : ∃ a, F.val (mkLabeled S y) = G * a := ⟨_, (mul_div_cancel₀ _ h0.ne').symm⟩
  obtain ⟨b, hb⟩ : ∃ b, F.val (mkLabeled T y) = G * b := ⟨_, (mul_div_cancel₀ _ h0.ne').symm⟩
  have ha0 : 0 ≤ a := by nlinarith [F.nonneg2 (mkLabeled S y)]
  rw [ha, hb, mul_div_cancel_left₀ _ h0.ne', mul_div_cancel_left₀ _ h0.ne']
  set L := Real.log (Real.exp a + Real.exp b)
  have hL : a ≤ L := by
    rw [← Real.log_exp a]; exact Real.log_le_log (Real.exp_pos a) (by linarith [Real.exp_pos b])
  refine TensorRestrictions.le_of_pow_le_poly_mul_pow (C := 2) 1 (by positivity) fun n => ?_
  obtain ⟨W, hW, hWBound⟩ := RationalPoint2.exists_tensorPow_add_expansion S T n
  have key : ∀ k ∈ range (n + 1), F.val (mkLabeled (W k) y) ≤ G * (n * L) := by
    intro k hk
    refine ((F.upper_companion (hWBound k) y).trans (F.val_prod_le_add _ _ y)).trans ?_
    refine (add_le_add le_rfl (F.val_prod_le_add (scale2 k S) (scale2 (n - k) T) y)).trans ?_
    rw [F.scaleParameter, F.pow, F.pow, ha, hb, Fintype.card_coe, card_powersetCard, card_univ,
        Fintype.card_fin]
    have hC : (1 : ℝ) ≤ n.choose k := by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1
        (mem_range.1 hk))
    have c2 : Real.log (Real.exp a ^ k * Real.exp b ^ (n - k) * n.choose k) ≤ n * L := by
      rw [← Real.log_pow]
      refine Real.log_le_log (by positivity) ?_
      rw [add_pow]
      apply single_le_sum _ hk
      intros; positivity
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      ← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.log_exp, Real.log_exp] at c2
    nlinarith [mul_le_mul_of_nonneg_left c2 h0.le, mul_le_mul_of_nonneg_right hG (Real.log_nonneg
        hC)]
  have hsum := val_finset_sum_le F W y (mul_nonneg h0.le (mul_nonneg n.cast_nonneg (ha0.trans hL)))
      (Nat.log 2 (n + 1) + 1) (range (n + 1))
    (by rw [card_range]; exact (Nat.lt_pow_succ_log_self one_lt_two _).le) key
  rw [← hW, F.pow] at hsum
  have hm := Real.log_le_log (by positivity) (by
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_log_le_self 2 n.succ_ne_zero)
        zero_le_two :
      (2 : ℝ) ^ (Nat.log 2 (n + 1) + 1) ≤ 2 * (n + 1))
  rw [Real.log_pow] at hm
  rw [pow_one, ← Real.exp_nat_mul, ← Real.exp_log (by positivity : (0 : ℝ) < 2 * (n + 1)),
    ← Real.exp_log (by positivity : 0 < Real.exp a + Real.exp b), ← Real.exp_nat_mul, ←
        Real.exp_add,
    Real.exp_le_exp, ← mul_div_assoc, div_le_iff₀ h0]
  have h5 := mul_le_mul_of_nonneg_right hG (mul_nonneg (Nat.cast_nonneg (Nat.log 2 (n + 1) + 1))
    (Real.log_nonneg one_le_two))
  push_cast at hsum hm h5
  show _ ≤ (_ + _ * L) * G
  nlinarith [mul_le_mul_of_nonneg_left hm h0.le]

theorem exp_val_sum_le {ι : Type} (s : Finset ι) (hs : s.Nonempty) (T : ι → (∀ v, X v) → ℚ) (y : V →
    P) {G : ℝ}
    (hG : F.g y ≤ G) (h0 : 0 < G) :
    Real.exp (F.val (mkLabeled (∑ i ∈ s, T i) y) / G) ≤ ∑ i ∈ s, Real.exp (F.val (mkLabeled (T i) y) / G) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih =>
    rw [sum_cons, sum_cons]
    by_cases h1 : T i = 0
    · rw [h1, zero_add, F.zero, zero_div, Real.exp_zero]; linarith
    by_cases h2 : ∑ j ∈ s, T j = 0
    · rw [h2, add_zero]
      linarith [sum_nonneg fun j (_ : j ∈ s) => (Real.exp_pos (F.val (mkLabeled (T j) y) / G)).le]
    exact (F.exp_val_add_le _ _ y hG h0 h1 h2).trans (add_le_add le_rfl ih)

theorem val_sum_le_log_card {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → F.val (mkLabeled (T i) y) ≤ s) (h0 : ∑ i, T i ≠ 0) :
    F.val (mkLabeled (∑ i, T i) y) ≤ s + F.g y * Real.log (Fintype.card ι) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, T i ≠ 0 := by by_contra! hc; exact h0 (by simp [hc])
  have hs0 : 0 ≤ s := (F.nonneg2 _).trans (h i hi)
  have hT (j) : F.val (mkLabeled (T j) y) ≤ s := by
    by_cases hj : T j = 0
    · rw [hj, F.zero]; exact hs0
    · exact h j hj
  rcases (F.g_nonneg2 y).eq_or_lt with hg0 | hPos26
  · rw [← hg0, zero_mul, add_zero]
    rcases isEmpty_or_nonempty V with hV | hV
    · rw [val_eq_zero_of_isEmpty]; exact hs0
    have := F.upper_companion (RatRestricts.scaleParameter (∑ i, T i) id fun x _ => ⟨x, rfl⟩) y
    rw [F.scaleParameter, ← hg0, zero_mul] at this
    linarith
  haveI : Nonempty ι := ⟨i⟩
  have := Real.log_le_log (Real.exp_pos _) ((F.exp_val_sum_le univ univ_nonempty T y le_rfl hPos26).trans
    (sum_le_card_nsmul univ _ _ fun j _ => Real.exp_le_exp.2 (div_le_div_of_nonneg_right (hT j)
        hPos26.le)))
  rw [Real.log_exp, card_univ, nsmul_eq_mul, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_exp,
    div_le_iff₀ hPos26, add_mul, div_mul_cancel₀ _ hPos26.ne'] at this
  linarith

theorem val_pi_le {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    (T : ∀ i, (∀ v, W i v) → ℚ) (y : V → P) {s : ℝ} (hs : 0 ≤ s) (h : ∀ i, F.val (mkLabeled (T i) y) ≤
        s) :
    F.val (mkLabeled (sigmaTensor T) y) ≤ s + F.g y * Real.log (Fintype.card ι) := by
  obtain ⟨S, hS, hSEq⟩ := sigma_eq_sum T
  rw [hS]
  by_cases h0 : ∑ i, S i = 0
  · rw [h0, F.zero]; exact add_nonneg hs (mul_nonneg (F.g_nonneg2 y) (Real.log_natCast_nonneg _))
  exact F.val_sum_le_log_card S y (fun i _ => (F.upper_companion (hSEq i).upper_companion y).trans (h i)) h0

theorem val_le_pi {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    (T : ∀ i, (∀ v, W i v) → ℚ) (y : V → P) (i : ι) : F.val (mkLabeled (T i) y) ≤ F.val (mkLabeled (sigmaTensor T)
        y) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [val_eq_zero_of_isEmpty, val_eq_zero_of_isEmpty]
  exact F.upper_companion (IntRestricts.le_sigma_component T i).upper_companion y

theorem val_le_of_close {x : LabeledTensor P} {N r : ℝ} (hN : x.supportLogLe N) (y' : x.V → P) (hr : 0 ≤ r)
    (h : ∀ v, F.d (x.y v) (y' v) ≤ r) : F.val { x with y := y' } ≤ F.val x + r * N := by
  obtain ⟨A, hA, hN⟩ := hN
  refine (F.val_le_move_all x.T x.y y' A hA).trans (add_le_add le_rfl ?_)
  calc ∑ v, Real.log (A v).card * F.d (x.y v) (y' v) ≤ ∑ v, Real.log (A v).card * r :=
        sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (Real.log_natCast_nonneg _)
    _ = r * ∑ v, Real.log (A v).card := by rw [mul_sum]; simp [mul_comm]
    _ ≤ r * N := mul_le_mul_of_nonneg_left hN hr

theorem val_le_of_ball {x : LabeledTensor P} {N r : ℝ} (hN : x.supportLogLe N) (p : P) (hr : 0 ≤ r) (h : ∀ v, F.d p (x.y
    v) ≤ r) :
    F.val x ≤ r * N := by
  have := F.val_le_of_close (x := { x with y := fun _ => p }) hN x.y hr h
  rwa [F.preservesRelation2 x.T (fun _ => p) fun _ _ => rfl, zero_add] at this

def comap2 (f : Q → P) : TensorValuation Q where
  val x := F.val { x with y := f ∘ x.y }
  zero y := F.zero _
  mono S T y := F.mono S T _
  mul S T y := F.mul S T _
  push h T y := F.push h T _
  add S T y := F.add S T _
  preservesRelation2 T y h := F.preservesRelation2 T _ fun u v => congrArg f (h u v)

@[simp] theorem comap_val (f : Q → P) (T : (∀ v, X v) → ℚ) (y : V → Q) :
    (F.comap2 f).val (mkLabeled T y) = F.val (mkLabeled T (f ∘ y)) := rfl
@[simp] theorem comap_g (f : Q → P) (y : V → Q) : (F.comap2 f).g y = F.g (f ∘ y) := rfl
@[simp] theorem comap_d (f : Q → P) (p q : Q) : (F.comap2 f).d p q = F.d (f p) (f q) := by
  unfold TensorValuation.d
  rw [comap_g]
  congr 1
  ext i; fin_cases i <;> rfl
theorem AsympMonotone.comap2 {O : GrowthClass} {F : TensorValuation P} (h : F.AsympMonotone O) (f : Q → P) : (F.comap2 f).AsympMonotone O := by
  intro V X Y _ _ _ _ S T y h1 h2 h3 h4 h5
  exact h S T (f ∘ y) h1 h2 h3 h4 h5

def scale_transfer_props (c : ℝ) (hc : 0 ≤ c) : TensorValuation P where
  val x := c * F.val x
  zero y := by rw [F.zero, mul_zero]
  mono S T y h h0 := mul_le_mul_of_nonneg_left (F.mono S T y h h0) hc
  mul S T y hS hT := by rw [F.mul S T y hS hT, mul_add]
  push h T y h0 := by rw [F.push h T y h0]
  add S T y hS hT h := by
    have := mul_le_mul_of_nonneg_left (F.add S T y hS hT h) hc
    rwa [mul_add, mul_max_of_nonneg _ _ hc] at this
  preservesRelation2 T y h := by rw [F.preservesRelation2 T y h, mul_zero]

@[simp] theorem scale_val (c : ℝ) (hc : 0 ≤ c) (x : LabeledTensor P) : (F.scale_transfer_props c hc).val x = c * F.val
    x := rfl
@[simp] theorem scale_g (c : ℝ) (hc : 0 ≤ c) (y : V → P) : (F.scale_transfer_props c hc).g y = c * F.g y :=
  mul_div_assoc _ _ _
@[simp] theorem scale_d (c : ℝ) (hc : 0 ≤ c) (p q : P) : (F.scale_transfer_props c hc).d p q = c * F.d p q :=
  F.scale_g c hc ![p, q]
theorem AsympMonotone.scale_transfer_props {O : GrowthClass} {F : TensorValuation P} (h : F.AsympMonotone O) (c : ℝ) (hc : 0 ≤ c) : (F.scale_transfer_props c hc).AsympMonotone
    O := by
  intro V X Y _ _ _ _ S T y h1 h2 h3 h4 h5
  exact mul_le_mul_of_nonneg_left (h S T y h1 h2 h3 h4 h5) hc

theorem exists_limit_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] (G : ι → TensorValuation P) (f : LabeledTensor P → ℝ)
    (h : ∀ x, Tendsto (fun i => (G i).val x) l (𝓝 (f x))) :
    ∃ F : TensorValuation P, F.val = f ∧ ∀ O, (∀ᶠ i in l, (G i).AsympMonotone O) → F.AsympMonotone O := by
  refine ⟨⟨f, fun y => tendsto_nhds_unique (h _) (tendsto_const_nhds.congr fun i => ((G i).zero
      y).symm),
    fun S T y hST hS => le_of_tendsto_of_tendsto' (h _) (h _) fun i => (G i).mono S T y hST hS,
    fun S T y hS hT => tendsto_nhds_unique (h _) (((h _).add (h _)).congr fun i => ((G i).mul S T y
        hS hT).symm),
    fun k T y hT => tendsto_nhds_unique (h _) ((h _).congr fun i => ((G i).push k T y hT).symm),
    fun S T y hS hT hST => le_of_tendsto_of_tendsto' (h _) (((h _).max (h _)).add (h _))
      fun i => (G i).add S T y hS hT hST,
    fun T y hy => tendsto_nhds_unique (h _) (tendsto_const_nhds.congr fun i => ((G i).preservesRelation2 T y
        hy).symm)⟩,
    rfl, ?_⟩
  intro O hO V X Y _ _ _ _ S T y h1 h2 h3 h4 h5
  exact le_of_tendsto_of_tendsto (h _) (h _) (hO.mono fun i hi => hi S T y h1 h2 h3 h4 h5)

theorem exists_ultralimit {ι : Type*} (𝒰 : Ultrafilter ι) (G : ι → TensorValuation P)
    (h : ∀ p q, ∃ b, ∀ᶠ i in (𝒰 : Filter ι), (G i).d p q ≤ b) :
    ∃ F : TensorValuation P, (∀ x, Tendsto (fun i => (G i).val x) 𝒰 (𝓝 (F.val x))) ∧
      ∀ O, (∀ᶠ i in (𝒰 : Filter ι), (G i).AsympMonotone O) → F.AsympMonotone O := by
  choose b hb using h
  have hlim (x : LabeledTensor P) : ∃ a, Tendsto (fun i => (G i).val x) 𝒰 (𝓝 a) := by
    obtain ⟨R, hR⟩ : ∃ R, ∀ᶠ i in (𝒰 : Filter ι), (G i).val x ∈ Set.Icc 0 R := by
      rcases isEmpty_or_nonempty x.V with hV | ⟨⟨v₀⟩⟩
      · exact ⟨0, .of_forall fun i => ⟨(G i).nonneg2 x, ((G i).preservesRelation2 x.T x.y fun u => isEmptyElim
          u).le⟩⟩
      refine ⟨(∑ v, |b (x.y v₀) (x.y v)|) * x.logFormatSize,
        (eventually_all.2 fun v => hb (x.y v₀) (x.y v)).mono fun i hi => ⟨(G i).nonneg2 x, ?_⟩⟩
      exact (G i).val_le_of_ball x.bound_self (x.y v₀) (sum_nonneg fun _ _ => abs_nonneg _) fun v =>
        (hi v).trans ((le_abs_self _).trans
          (single_le_sum (f := fun v => |b (x.y v₀) (x.y v)|) (fun _ _ => abs_nonneg _) (mem_univ
              v)))
    obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map fun i => (G i).val x)
      (by rwa [Ultrafilter.coe_map, le_principal_iff])
    exact ⟨a, by rwa [Ultrafilter.coe_map] at ha⟩
  choose f hf using hlim
  obtain ⟨F, rfl, hMod⟩ := exists_limit_of_tendsto G f hf
  exact ⟨F, hf, hMod⟩

theorem tendsto_d {ι : Type*} {l : Filter ι} {G : ι → TensorValuation P} {F : TensorValuation P}
    (h : ∀ x, Tendsto (fun i => (G i).val x) l (𝓝 (F.val x))) (p q : P) :
    Tendsto (fun i => (G i).d p q) l (𝓝 (F.d p q)) :=
  (h _).div_const (Real.log 2)

open Classical in
noncomputable def expWeight (y : V → P) (G : ℝ) (T : TensorRestrictions.FiniteTensor ℚ V) : ℝ :=
  if T.f = 0 then 0 else Real.exp (F.val (mkLabeled T.f y) / G)

private theorem expWeight_of_ne_zero (y : V → P) (G : ℝ) {T : TensorRestrictions.FiniteTensor ℚ V} (hT : T.f ≠ 0) :
    F.expWeight y G T = Real.exp (F.val (mkLabeled T.f y) / G) := by
  rw [expWeight, if_neg hT]

theorem expWeight_isValuation [Inhabited V] (y : V → P) {G : ℝ} (hG : F.g y ≤ G) (h0 : 0 < G) : TensorRestrictions.SubFamily (F.expWeight
    y G) := by
  have e0 (T : TensorRestrictions.FiniteTensor ℚ V) (h : T.f = 0) : F.expWeight y G T = 0 := if_pos h
  have hnn (T : TensorRestrictions.FiniteTensor ℚ V) : 0 ≤ F.expWeight y G T := by unfold expWeight; positivity
  refine {
    mono := fun S T hST => ?_
    add := fun X _ S T => ?_
    zero := fun X _ => e0 _ rfl
    one := ?_
    mul := fun S T => ?_ }
  · by_cases hS : S.f = 0
    · rw [e0 S hS]; exact hnn T
    rw [expWeight_of_ne_zero F y G hS, expWeight_of_ne_zero F y G (RatRestricts.ne_zero_of_ne_zero hST hS)]
    exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (F.upper_companion hST y) h0.le)
  · by_cases hS : S = 0
    · subst hS; rw [e0 (TensorRestrictions.ofFunction 0) rfl, zero_add, zero_add]
    by_cases hT : T = 0
    · subst hT; rw [e0 (TensorRestrictions.ofFunction 0) rfl, add_zero, add_zero]
    by_cases hST : S + T = 0
    · rw [e0 _ hST]; exact add_nonneg (hnn _) (hnn _)
    unfold expWeight
    rw [if_neg hST, if_neg hS, if_neg hT]
    exact F.exp_val_add_le S T y hG h0 hS hT
  · rw [expWeight_of_ne_zero F y G (T := 1) RationalPoint2.one_ne_zero', show F.val (mkLabeled (1 : TensorRestrictions.FiniteTensor ℚ V).f y) = 0
      from
      val_one_eq_zero F y, zero_div, Real.exp_zero]
  · by_cases hS : S.f = 0
    · rw [e0 S hS, zero_mul, e0]; show TensorRestrictions.tensor2 S.f T.f = 0; funext z; simp [TensorRestrictions.tensor2, hS]
    by_cases hT : T.f = 0
    · rw [e0 T hT, mul_zero, e0]; show TensorRestrictions.tensor2 S.f T.f = 0; funext z; simp [TensorRestrictions.tensor2, hT]
    rw [expWeight_of_ne_zero F y G (T := S * T) (tensor_ne_zero hS hT), expWeight_of_ne_zero F y G hS, expWeight_of_ne_zero F y G hT,
      ← Real.exp_add, ← add_div]
    exact congrArg (fun t => Real.exp (t / G)) (F.mul S.f T.f y hS hT)

theorem d_expWeight [Inhabited V] (y : V → P) {G : ℝ} (h0 : 0 < G) (u v : V) :
    TensorRestrictions.d (F.expWeight y G) u v = F.d (y u) (y v) / G := by
  have e : TensorRestrictions.wittVariables ℚ Bool u v v = diagonalIndicator (A := Bool) {u, v} := by
    funext z; simp [RationalPoint2.diagonalIndicator_pair, TensorRestrictions.wittVariables, TensorRestrictions.indicator_eq_one_eq_self]
  have hNonzero : (TensorRestrictions.ofFunction (TensorRestrictions.wittVariables ℚ Bool u v v)).f ≠ 0 := by rw [e]; exact diagonal_ne_zero _
  have : F.val (mkLabeled (TensorRestrictions.ofFunction (TensorRestrictions.wittVariables ℚ Bool u v v)).f y) = F.d (y u) (y v) * Real.log 2 := by
    show F.val (mkLabeled (TensorRestrictions.wittVariables ℚ Bool u v v) y) = _
    rw [e, F.val_uniform_pair, Fintype.card_bool, Nat.cast_ofNat]
  rw [TensorRestrictions.d, TensorRestrictions.g, expWeight_of_ne_zero F y G hNonzero, Real.log_exp, this]
  have := Real.log_pos one_lt_two
  field_simp

theorem exists_of_log_valuation [Fintype P] [DecidableEq P] [Inhabited P] {φ : TensorRestrictions.FiniteTensor ℚ P → ℝ} (h :
    TensorRestrictions.SubFamily φ) :
    ∃ F : TensorValuation P, ∀ x : LabeledTensor P, F.val x = Real.log (φ (TensorRestrictions.ofFunction (AuxiliaryTheory.push x.y x.T))) :=
  ⟨RationalPoint2.logTensorValuation h, fun x => rfl⟩

end TensorValuation

end AuxiliaryTheory
