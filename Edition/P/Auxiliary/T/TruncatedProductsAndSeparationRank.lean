/- Reading edition
Bounds the error modulo integers from truncating three-part indicator products and derives
rank estimates for filtered coefficient matrices and bounded matrices approximating half
the identity.
-/

module

public import P.Auxiliary.W.WeightedLaurentNormsAndTruncation
import P.Auxiliary.D.DyadicMultiplesAndTriStateSums
import P.Auxiliary.R.RankOfNearHalfIdentityMatrices

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical RankLowerBound
open Fintype (card)
noncomputable section
variable {D i : ℕ} {H : ℕ → ℕ}

def boundedBranchCounts {U : Type} [Fintype U] (σ : ℕ) (st : U → TriState) : Prop := ∀ b, #{u | st u = some b} ≤ σ

theorem weighted_truncation_mod_one {Y U : Type} [Fintype Y] [Fintype U] {c s h σ : ℕ} (p : GadgetParams) (ℓ : Y → ℚ) (I : Y → U → Prop)
    (g : Y → U → TriState → ℚ) (hℓ : ∑ y, |ℓ y| ≤ 2 ^ c) (hUpperEstimate : ∀ y, IsDyadicMultiple (-(h : ℤ)) (ℓ y))
    (hg : ∀ y u, ∑ t, g y u t = indicator2 (I y u) ∧ |g y u (some false)| ≤ 1 / 2 ^ p.e ∧
      IsDyadicMultiple (-p.b) (g y u (some false)) ∧ IsDyadicMultiple p.ζ (g y u (some true)))
    (hc : c + s ≤ h) (hp : p.AdmissibleScale h (card U) σ) :
    IsNearInteger (1 / 2 ^ s) (∑ y, ℓ y * ∏ u, indicator2 (I y u))
      (∑ y, ℓ y * ∑ st : U → TriState, indicator2 (boundedBranchCounts σ st) * ∏ u, g y u (st u)) := by
  set falseTail : Y → ℚ := fun y => ∑ st : U → TriState, indicator2 (σ < #{u | st u = some false}) * ∏ u, g y u (st u)
  set trueTail : Y → ℚ := fun y => ∑ st : U → TriState,
    indicator2 (#{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}) * ∏ u, g y u (st u)
  have hsplit : ∀ y, (∏ u, indicator2 (I y u) : ℚ) =
      ∑ st : U → TriState, indicator2 (boundedBranchCounts σ st) * ∏ u, g y u (st u) + falseTail y + trueTail y := fun y => by
    simp only [falseTail, trueTail, ← sum_add_distrib, ← add_mul, ← fun u => (hg y u).1, ← sum_prod_pi]
    refine sum_congr rfl fun st _ => ?_
    rw [boundedBranchCounts, ← one_eq_indicator_split fun b => #{u | st u = some b}, one_mul]
  have hE : ∀ y, |falseTail y| ≤ 1 / 2 ^ h := fun y => by
    refine (abs_sum_threshold_le (g y) (fun u => ?_) fun u => (hg y u).2.1).trans ?_
    · rw [(hg y u).1]
      by_cases hI : I y u <;> simp [hI]
    · rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul, add_comm]
      exact pow_le_pow_right₀ one_le_two hp.1
  have hYAll : ∀ y, IsDyadicMultiple h (trueTail y) := fun y => isDyadicMultiple_sum fun st _ => by
    by_cases hst : #{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}
    · rw [boolIndicator_of_true hst, one_mul]
      refine isDyadicMultiple_of_le (isDyadicMultiple_prod_of_many_true (g y) (fun u => (hg y u).1 ▸ isDyadicMultiple_boolIndicator _) (fun u => (hg y u).2.2.1)
        (fun u => (hg y u).2.2.2) st hst.2) ?_
      have : (h : ℤ) + p.b * card U ≤ p.ζ * σ := by exact_mod_cast hp.2
      linarith
    · rw [boolIndicator_of_false hst, zero_mul]
      exact isDyadicMultiple_zero
  obtain ⟨z, hz⟩ : IsDyadicMultiple 0 (∑ y, ℓ y * trueTail y) :=
    isDyadicMultiple_sum fun y _ => isDyadicMultiple_of_le (isDyadicMultiple_mul (hUpperEstimate y) (hYAll y)) (by omega)
  rw [zpow_zero, one_mul] at hz
  refine ⟨z, ?_⟩
  simp only [hsplit, mul_add, sum_add_distrib, hz]
  rw [add_assoc, add_sub_cancel_left, add_sub_cancel_right]
  calc |∑ y, ℓ y * falseTail y| ≤ ∑ y, |ℓ y| * (1 / 2 ^ h) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hE y) (abs_nonneg _))
    _ ≤ 2 ^ c * (1 / 2 ^ h) := by rw [← sum_mul]; gcongr
    _ ≤ 1 / 2 ^ s := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul]
        exact pow_le_pow_right₀ one_le_two hc

private lemma norm_truncated_sum_le {U : Type} [Fintype U] {m u σ : ℕ} (g : U → TriState → LaurentPoly) (hg : ∀ v t, norm2 D (g v t) ≤ 2 ^ m)
    (hU : card U ≤ u) : norm2 D (∑ st : U → TriState, indicator2 (boundedBranchCounts σ st) * ∏ v, g v (st v)) ≤ 2 ^ (u * (m + 2)) :=
  calc _ ≤ ∑ st : U → TriState, ∏ v, norm2 D (g v (st v)) :=
        (norm_sum_le2 _ _).trans (sum_le_sum fun st _ => norm_mul_le2.trans
          ((mul_le_of_le_one_left (normOf_nonneg _ _) (norm_indicator_le_one _)).trans (norm_prod_le _ _)))
    _ = ∏ v, ∑ t, norm2 D (g v t) := sum_prod_pi fun v t => norm2 D (g v t)
    _ ≤ ∏ _v : U, (2 : ℝ) ^ (m + 2) := by
        refine prod_le_prod₀ (fun v _ => sum_nonneg fun t _ => normOf_nonneg _ _) fun v _ => ?_
        rw [sum_triState, pow_add]
        linarith [hg v none, hg v (some true), hg v (some false), pow_pos (two_pos : (0 : ℝ) < 2) m]
    _ ≤ _ := by
        rw [prod_const, card_univ, ← pow_mul, mul_comm]
        exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hU)

theorem filtered_truncation_mod_one {Y U : Type} [Fintype Y] [Fintype U] {c s h u σ : ℕ} {p : GadgetParams} (L : Y → LaurentPoly) (I : Y → U → Prop)
    (g : Y → U → TriState → LaurentPoly) (hi : 1 ≤ i) (h0 : H (i - 1) ≤ h) (h1 : h ≤ H i) (hL : ∀ y, VarsInRange 0 i (L y))
    (hn : ∑ y, norm2 D (L y) ≤ 2 ^ c) (hg : ∀ y u, IsSplitGadget D i p (I y u) (g y u)) (hU : card U ≤ u)
    (hc : c + u * (p.m + 2) + s ≤ h) (hp : p.AdmissibleScale h u σ) :
    IsNearInteger (2 / 2 ^ s) (admissibleMultiplicityFamilies H i (∑ y, L y * ∏ u, indicator2 (I y u)))
      (admissibleMultiplicityFamilies H (i + 1) (∑ y, L y * ∑ st : U → TriState, indicator2 (boundedBranchCounts σ st) * ∏ u, g y u (st u))) := by
  have hSumEq : ∀ b : Y → LaurentPoly, (∀ y, VarsInRange i (i + 1) (b y)) →
      admissibleMultiplicityFamilies H i (∑ y, L y * b y) = ∑ y, admissibleMultiplicityFamilies H i (L y) * ev (b y) := fun b hb =>
    (weightedEval_sum _ _).trans (sum_congr rfl fun y _ => weightedEval_mul_of_supported (prefixOk_add_single_iff le_rfl) (hb y))
  have hep : ∀ y, VarsInRange i (i + 1) (∑ st : U → TriState, indicator2 (boundedBranchCounts σ st) * ∏ u, g y u (st u)) := fun y =>
    VarsInRange.sum2 fun st _ => (IsSign.indicator2 _).f670928.mul (VarsInRange.abelianProd fun v _ => (hg y v).f670928 _)
  have hEvalSum : ∀ y, ev (∑ st : U → TriState, indicator2 (boundedBranchCounts σ st) * ∏ u, g y u (st u)) =
      ∑ st : U → TriState, indicator2 (boundedBranchCounts σ st) * ∏ u, ev (g y u (st u)) := fun y =>
    (weightedEval_sum _ _).trans (sum_congr rfl fun st _ => by rw [← ev, ev_mul, ev_boolIndicator, ev_prod])
  have hℓ : ∑ y, |admissibleMultiplicityFamilies H i (L y)| ≤ 2 ^ c := by
    have : ∑ y, (|admissibleMultiplicityFamilies H i (L y)| : ℝ) ≤ 2 ^ c := (sum_le_sum fun y _ => abs_truncEval_le_norm hi (hL y)).trans hn
    exact_mod_cast this
  have hA := weighted_truncation_mod_one (s := s) p (fun y => admissibleMultiplicityFamilies H i (L y)) I (fun y v t => ev (g y v t)) hℓ
    (fun y => isDyadicMultiple_of_le (truncEval_dyadic hi (hL y)) (neg_le_neg (Int.ofNat_le.2 h0)))
    (fun y v => ⟨(hg y v).sum, (hg y v).small, (hg y v).pole, (hg y v).div⟩) (by omega)
    ⟨by have := hp.1; omega, (Nat.add_le_add_left (Nat.mul_le_mul_left _ hU) _).trans hp.2⟩
  have hT : IsNearInteger (1 / 2 ^ s) (admissibleMultiplicityFamilies H i (∑ y, L y * ∑ st : U → TriState, indicator2 (boundedBranchCounts σ st) * ∏ u, g y u (st u)))
      (admissibleMultiplicityFamilies H (i + 1) (∑ y, L y * ∑ st : U → TriState, indicator2 (boundedBranchCounts σ st) * ∏ u, g y u (st u))) := by
    refine trunc (D := D) (c := c + u * (p.m + 2))
      (VarsInRange.sum2 fun y _ => ((hL y).mono le_rfl i.le_succ).mul ((hep y).mono i.zero_le le_rfl)) ?_ (hc.trans h1)
    calc _ ≤ ∑ y, norm2 D (L y) * 2 ^ (u * (p.m + 2)) :=
          (norm_sum_le2 _ _).trans (sum_le_sum fun y _ => norm_mul_le2.trans (mul_le_mul_of_nonneg_left
            (norm_truncated_sum_le (g y) (fun v => (hg y v).norm) hU) (normOf_nonneg _ _)))
      _ ≤ _ := by rw [← sum_mul, pow_add]; gcongr
  rw [hSumEq _ hep] at hT
  rw [hSumEq _ fun y => (IsSign.abelianProd fun v => IsSign.indicator2 (I y v)).f670928]
  simp only [hEvalSum] at hT
  simp only [ev_prod, ev_boolIndicator]
  exact (hA.trans hT).mono (le_of_eq (by ring))

lemma IsSplitGadget.nodeEntropy (p : GadgetParams) : IsSplitGadget D i p True fun s => indicator2 (s = none) where
  f670928 _ := (IsSign.indicator2 _).f670928
  sum := by simp [ev_boolIndicator]
  small := by rw [ev_boolIndicator]; simp
  pole := ⟨0, by rw [ev_boolIndicator]; simp⟩
  div := ⟨0, by rw [ev_boolIndicator]; simp⟩
  norm _ := (norm_indicator_le_one _).trans (one_le_pow₀ one_le_two)

lemma IsSplitGadget.mono {p p' : GadgetParams} {I : Prop} {g : TriState → LaurentPoly} (h : IsSplitGadget D i p I g) (h1 : p'.e ≤ p.e) (h2 : p.b ≤ p'.b)
    (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : IsSplitGadget D i p' I g where
  f670928 := h.f670928
  sum := h.sum
  small := h.small.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two h1))
  pole := isDyadicMultiple_of_le h.pole (by omega)
  div := isDyadicMultiple_of_le h.div (by omega)
  norm s := (h.norm s).trans (pow_le_pow_right₀ one_le_two h4)

theorem rank_filtered_matrix_le {X Y : Type} [Fintype X] [Fintype Y] {n : ℝ} {d : ℕ} (P : ExponentVector → Prop) (T : X → Y → LaurentPoly)
    (hT : HasRankAtMost n T) (he : ∀ x y, VarsInRange 0 i (T x y)) (hd : ∀ x y, ∀ e ∈ (T x y).coeff.support, residueCount e ≤ d) :
    ((Matrix.of fun x y => evalOn P (T x y)).rank : ℝ) ≤ (2 * d + 1) ^ i * n := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := hT
  have h := rank_le_of_factorization (i := i) (d := d) P T A B hT fun x y e h => ⟨fun j hj => (he x y e h j hj).2, hd x y e h⟩
  calc _ ≤ (((2 * d + 1) ^ i * card M : ℕ) : ℝ) := Nat.cast_le.2 h
    _ ≤ _ := by push_cast; gcongr

theorem card_le_rank_mul_of_close_half_id {X : Type} [Fintype X] {h : ℕ} (A : Matrix X X ℚ) (hA : ∀ x y, |A x y| ≤ 2 ^ h)
    (hc : ∀ x y, IsNearInteger (1 / (16 * card X)) (indicator2 (x = y) / 2) (A x y)) :
    card X ≤ A.rank * (h + Nat.log 2 (card X) + 8) := card_le_rank_mul_log A hA hc

namespace HasRankAtMost
variable {X Y X' Y' J : Type} {n n' : ℝ} {T T' : X → Y → LaurentPoly}
lemma mono (h : HasRankAtMost n T) (e : n ≤ n') : HasRankAtMost n' T := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  exact ⟨M, iM, A, B, hM.trans e, hT⟩
lemma congr (h : HasRankAtMost n T) (e : ∀ x y, T' x y = T x y) : HasRankAtMost n T' := by
  rwa [show T' = T from funext₂ e]
lemma comp (h : HasRankAtMost n T) (f : X' → X) (g : Y' → Y) : HasRankAtMost n fun x y => T (f x) (g y) := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  exact ⟨M, iM, fun m x => A m (f x), fun m y => B m (g y), hM, fun x y => hT _ _⟩
lemma swap (h : HasRankAtMost n T) : HasRankAtMost n fun y x => T x y := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  exact ⟨M, iM, B, A, hM, fun y x => (hT x y).trans (sum_congr rfl fun m _ => mul_comm _ _)⟩
lemma left (f : X → LaurentPoly) : HasRankAtMost 1 fun x (_ : Y) => f x :=
  ⟨Unit, inferInstance, fun _ => f, fun _ _ => 1, by simp, fun x y => by simp⟩
lemma right (f : Y → LaurentPoly) : HasRankAtMost 1 fun (_ : X) y => f y := (left f).swap
lemma triv [Fintype X] (T : X → Y → LaurentPoly) : HasRankAtMost (card X) T :=
  ⟨X, inferInstance, fun m x => indicator2 (m = x), T, le_rfl, fun x y => (sum_indicator_eq_mul_right x fun m => T m y).symm⟩
lemma mul (h : HasRankAtMost n T) (h' : HasRankAtMost n' T') : HasRankAtMost (n * n') fun x y => T x y * T' x y := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  obtain ⟨M', iM', A', B', hM', hT'⟩ := h'
  refine ⟨M × M', inferInstance, fun m x => A m.1 x * A' m.2 x, fun m y => B m.1 y * B' m.2 y, ?_, fun x y => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul]
    exact mul_le_mul hM hM' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hM)
  · beta_reduce
    rw [hT, hT', sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun m _ => sum_congr rfl fun m' _ => mul_mul_mul_comm ..
lemma pairing_radical_bound [Fintype J] {T : J → X → Y → LaurentPoly} (h : ∀ j, HasRankAtMost n (T j)) :
    HasRankAtMost (card J * n) fun x y => ∑ j, T j x y := by
  choose M iM A B hM hT using h
  refine ⟨Σ j, M j, inferInstance, fun m => A m.1 m.2, fun m => B m.1 m.2, ?_, fun x y => ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum, ← nsmul_eq_mul, ← card_univ]
    exact sum_le_card_nsmul _ _ _ fun j _ => hM j
  · rw [Fintype.sum_sigma]
    exact sum_congr rfl fun j _ => hT j x y
lemma sum2 [Fintype X'] [Fintype Y'] {T : X × X' → Y × Y' → LaurentPoly} (h : HasRankAtMost n T) :
    HasRankAtMost n fun x y => ∑ a, ∑ b, T (x, a) (y, b) := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  refine ⟨M, iM, fun m x => ∑ a, A m (x, a), fun m y => ∑ b, B m (y, b), hM, fun x y => ?_⟩
  simp only [hT, sum_mul_sum]
  calc ∑ a, ∑ b, ∑ m, A m (x, a) * B m (y, b) = ∑ a, ∑ m, ∑ b, A m (x, a) * B m (y, b) :=
        sum_congr rfl fun a _ => sum_comm
    _ = _ := sum_comm
end HasRankAtMost

open W (F)
def CutOutInWeight2 {Λ : Type} (sd : Λ → Bool) (b : ℝ) (T : (Λ → F) → LaurentPoly) : Prop :=
  HasRankAtMost (2 ^ b) fun x y : Λ → F => T fun j => cond (sd j) y x j
namespace CutOutInWeight2
variable {Λ Λ' J : Type} {sd : Λ → Bool} {b b' : ℝ} {T T' : (Λ → F) → LaurentPoly}
lemma mono (h : CutOutInWeight2 sd b T) (e : b ≤ b') : CutOutInWeight2 sd b' T :=
  HasRankAtMost.mono h (Real.rpow_le_rpow_of_exponent_le one_le_two e)
lemma congr (h : CutOutInWeight2 sd b T) (e : ∀ x, T' x = T x) : CutOutInWeight2 sd b T' := by rwa [funext e]
lemma topPath : CutOutInWeight2 sd b fun _ => 0 :=
  ⟨Empty, inferInstance, fun _ _ => 0, fun _ _ => 0, by simp; positivity, fun x y => by simp⟩
lemma sub2 {hCore4 : Λ' → Bool} (h : CutOutInWeight2 sd b T) (g : (Λ' → F) → Λ → F)
    (hg : ∀ i x y, (∀ j, hCore4 j = sd i → x j = y j) → g x i = g y i) : CutOutInWeight2 hCore4 b fun x => T (g x) := by
  refine (HasRankAtMost.comp h g g).congr fun x y => congrArg T (funext fun i => ?_)
  cases hi : sd i
  · exact hg i _ _ fun j hj => by rw [hj, hi, Bool.cond_false]
  · exact hg i _ _ fun j hj => by rw [hj, hi, Bool.cond_true]
lemma reindex2 {hCore4 : Λ' → Bool} (h : CutOutInWeight2 sd b T) (r : Λ → Λ') (e : ∀ i, hCore4 (r i) = sd i) :
    CutOutInWeight2 hCore4 b fun x => T fun i => x (r i) := h.sub2 _ fun i _ _ H => H _ (e i)
lemma compare_of_coordinate_dependence (p : Bool) (h : ∀ x y, (∀ j, sd j = p → x j = y j) → T x = T y) : CutOutInWeight2 sd 0 T := by
  rw [CutOutInWeight2, Real.rpow_zero]
  cases p
  · exact (HasRankAtMost.left T).congr fun x y => h _ _ fun j hj => by rw [hj, Bool.cond_false]
  · exact (HasRankAtMost.right T).congr fun x y => h _ _ fun j hj => by rw [hj, Bool.cond_true]
lemma mul (h : CutOutInWeight2 sd b T) (h' : CutOutInWeight2 sd b' T') : CutOutInWeight2 sd (b + b') fun x => T x * T' x := by
  rw [CutOutInWeight2, Real.rpow_add two_pos]
  exact HasRankAtMost.mul h h'
lemma abelianProd [Fintype J] {b : J → ℝ} {T : J → (Λ → F) → LaurentPoly} (h : ∀ j, CutOutInWeight2 sd (b j) (T j)) :
    CutOutInWeight2 sd (∑ j, b j) fun x => ∏ j, T j x := by
  induction (univ : Finset J) using Finset.induction_on with
  | empty => exact compare_of_coordinate_dependence true fun _ _ _ => rfl
  | insert j s e i => simpa only [sum_insert e, prod_insert e] using (h j).mul i
lemma sum2 [Fintype Λ'] {T : (Λ ⊕ Λ' → F) → LaurentPoly} (p : Λ' → Bool) (h : CutOutInWeight2 (Sum.elim sd p) b T) :
    CutOutInWeight2 sd b fun x => ∑ u, T (Sum.elim x u) := by
  let e := (Equiv.piEquivPiSubtypeProd (fun j => p j = true) fun _ => F).symm
  have h' := HasRankAtMost.sum2 (HasRankAtMost.comp h (fun z : (Λ → F) × ({j // ¬ p j = true} → F) => Sum.elim z.1 (e (0, z.2)))
    fun z : (Λ → F) × ({j // p j = true} → F) => Sum.elim z.1 (e (z.2, 0)))
  refine h'.congr fun x y => ?_
  beta_reduce
  rw [← e.sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => congrArg T (funext ?_)
  rintro (j | j)
  · cases hj : sd j <;> simp [hj]
  · cases hj : p j <;> simp [hj, e]
lemma canonicalLift (i j : Λ) : CutOutInWeight2 sd (if sd i = sd j then 0 else 1) fun x => indicator2 (x i = x j) := by
  split_ifs with hij
  · exact compare_of_coordinate_dependence (sd i) fun x y e => by rw [e i rfl, e j hij.symm]
  · have h : HasRankAtMost (2 ^ (1 : ℝ)) fun a c : F => (indicator2 (a = c) : LaurentPoly) := (HasRankAtMost.triv _).mono (by simp)
    cases hi : sd i
    · have hj : sd j = true := by simpa [hi] using hij
      exact (h.comp (· i) (· j)).congr fun x y => by simp only [hi, hj, Bool.cond_true, Bool.cond_false]
    · have hj : sd j = false := by simpa [hi] using hij
      exact (h.comp (· i) (· j)).swap.congr fun x y => by simp only [hi, hj, Bool.cond_true, Bool.cond_false]
lemma pairing_radical_bound [Fintype J] {n : ℕ} (hn : card J ≤ 2 ^ n) {T : J → (Λ → F) → LaurentPoly} (h : ∀ j, CutOutInWeight2 sd b (T j)) :
    CutOutInWeight2 sd (b + n) fun x => ∑ j, T j x := by
  refine (HasRankAtMost.pairing_radical_bound h).mono ?_
  rw [Real.rpow_add two_pos, Real.rpow_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)
end CutOutInWeight2

end
end AuxiliaryTheory.SignedSumProduct
