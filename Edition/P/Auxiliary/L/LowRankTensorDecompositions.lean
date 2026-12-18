/- Reading edition
Develops bounded-rank decompositions of polynomial-valued matrices with closure under
products, sums and reindexing, defines weight-cut variants across a bipartition, and
relates rank to near-diagonal rational matrices and approximate truncated expansions.
-/

module

public import P.Auxiliary.L.LaurentNormAndPrefixEvaluation
import P.Auxiliary.D.DyadicMultipleClosureAndThresholdSums
import P.Auxiliary.R.RankBoundsFromBoxedMonomialFactorizations

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical RankLowerBound
open Fintype (card)
noncomputable section
variable {D i : ℕ} {H : ℕ → ℕ}

def boundedBranchCounts {U : Type} [Fintype U] (σ : ℕ) (st : U → TriState) : Prop := ∀ b, #{u | st u = some b} ≤ σ

theorem weighted_truncation_mod_one {Y U : Type} [Fintype Y] [Fintype U] {c s h σ : ℕ} (p : GadgetParams) (ℓ : Y → ℚ)
    (I : Y → U → Prop)
    (g : Y → U → TriState → ℚ) (hℓ : ∑ y, |ℓ y| ≤ 2 ^ c) (hDyadic : ∀ y, IsDyadicMultiple (-(h : ℤ)) (ℓ y))
    (hg : ∀ y u, ∑ t, g y u t = indicator2 (I y u) ∧ |g y u (some false)| ≤ 1 / 2 ^ p.e ∧
      IsDyadicMultiple (-p.b) (g y u (some false)) ∧ IsDyadicMultiple p.ζ (g y u (some true)))
    (hc : c + s ≤ h) (hp : p.AdmissibleScale h (card U) σ) :
    IsNearInteger (1 / 2 ^ s) (∑ y, ℓ y * ∏ u, indicator2 (I y u))
      (∑ y, ℓ y * ∑ st : U → TriState, indicator2 (boundedBranchCounts σ st) * ∏ u, g y u (st u)) := by
  obtain ⟨hf1, hf2⟩ := hp
  set E := fun y => ∑ st : U → TriState, indicator2 (σ < #{u | st u = some false}) * ∏ u, g y u (st u)
  set Z := fun y => ∑ st : U → TriState,
    indicator2 (#{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}) * ∏ u, g y u (st u)
  have hsplit : ∀ y, ∏ u, (indicator2 (I y u) : ℚ) =
      ∑ st : U → TriState, indicator2 (boundedBranchCounts σ st) * ∏ u, g y u (st u) + E y + Z y := fun y => by
    have e : ∀ u, (indicator2 (I y u) : ℚ) = ∑ t, g y u t := fun u => ((hg y u).1).symm
    simp only [E, Z, e, Fintype.prod_sum, ← sum_add_distrib, ← add_mul]
    exact sum_congr rfl fun st _ => (one_mul _).symm.trans
      (congrArg (· * _) (one_eq_indicator_split (σ := σ) fun b => #{u | st u = some b}))
  have hE : |∑ y, ℓ y * E y| ≤ 1 / 2 ^ s := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y _ => (abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (abs_sum_threshold_le (g y) (fun u => by
        rw [(hg y u).1, indicator_eq_one_eq_self]; split_ifs <;> simp) fun u => (hg y u).2.1)
        (abs_nonneg _))).trans ?_)
    rw [← sum_mul, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc (∑ y, |ℓ y|) * 2 ^ (2 * card U) * 2 ^ s ≤ 2 ^ c * 2 ^ (2 * card U) * 2 ^ s := by gcongr
      _ = 2 ^ (c + 2 * card U + s) := by rw [pow_add, pow_add]
      _ ≤ 2 ^ (p.e * σ) := pow_le_pow_right₀ one_le_two (by omega)
  have hWeightedSumRelation : IsDyadicMultiple 0 (∑ y, ℓ y * Z y) := by
    refine isDyadicMultiple_sum fun y _ => isDyadicMultiple_of_le (isDyadicMultiple_mul (k' := (p.ζ : ℤ) * σ - p.b * card U)
      (hDyadic y) (isDyadicMultiple_sum fun st _ => ?_)) ?_
    · by_cases hs : #{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}
      · rw [bool_indicator_of_true hs, one_mul]
        exact isDyadicMultiple_prod_of_many_true (g y) (fun u => by rw [(hg y u).1]; exact isDyadicMultiple_boolIndicator _)
          (fun u => (hg y u).2.2.1) (fun u => (hg y u).2.2.2) st hs.2
      · rw [bool_indicator_of_false hs, zero_mul]; exact isDyadicMultiple_zero
    · zify at hf2; linarith
  obtain ⟨z, hz⟩ := hWeightedSumRelation
  rw [zpow_zero, one_mul] at hz
  refine ⟨z, ?_⟩
  convert hE using 2
  rw [← hz]
  simp only [hsplit, mul_add, sum_add_distrib]
  ring

private lemma norm_truncated_sum_le {U : Type} [Fintype U] {m u σ : ℕ} (g : U → TriState → LaurentPoly)
    (hg : ∀ v t, norm2 D (g v t) ≤ 2 ^ m) (hU : card U ≤ u) :
    norm2 D (∑ st : U → TriState, indicator2 (boundedBranchCounts σ st) * ∏ v, g v (st v)) ≤ 2 ^ (u * (m + 2)) := by
  calc _ ≤ ∑ st : U → TriState, ∏ v, norm2 D (g v (st v)) := (norm_sum_le2 _ _).trans (sum_le_sum
        fun st _ => norm_mul_le2.trans ((mul_le_of_le_one_left (normOf_nonneg _ _)
          (norm_indicator_le_one _)).trans (norm_prod_le _ _)))
    _ = ∏ v, ∑ t, norm2 D (g v t) := sum_prod_pi fun v t => norm2 D (g v t)
    _ ≤ ∏ _v : U, (2 : ℝ) ^ (m + 2) := prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ =>
        normOf_nonneg _ _) fun v _ => by
        rw [sum_triState, pow_add]
        linarith [hg v none, hg v (some true), hg v (some false), pow_pos (two_pos (α := ℝ)) m]
    _ = 2 ^ (card U * (m + 2)) := by rw [prod_const, card_univ, ← pow_mul, mul_comm]
    _ ≤ _ := pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hU)

theorem filtered_truncation_mod_one {Y U : Type} [Fintype Y] [Fintype U] {c s h u σ : ℕ} {p : GadgetParams} (L : Y → LaurentPoly)
    (I : Y → U → Prop)
    (g : Y → U → TriState → LaurentPoly) (hi : 1 ≤ i) (h0 : H (i - 1) ≤ h) (h1 : h ≤ H i)
    (hL : ∀ y, VarsInRange 0 i (L y))
    (hn : ∑ y, norm2 D (L y) ≤ 2 ^ c) (hg : ∀ y u, IsSplitGadget D i p (I y u) (g y u)) (hU : card U ≤ u)
    (hc : c + u * (p.m + 2) + s ≤ h) (hp : p.AdmissibleScale h u σ) :
    IsNearInteger (2 / 2 ^ s) (frameEval H i (∑ y, L y * ∏ u, indicator2 (I y u)))
      (frameEval H (i + 1) (∑ y, L y * ∑ st : U → TriState, indicator2 (boundedBranchCounts σ st) * ∏ u, g y u (st u))) := by
  have hSumVarsInRange : ∀ y, VarsInRange i (i + 1) (∑ st : U → TriState, indicator2 (boundedBranchCounts σ st) * ∏ u, g y u (st u)) := fun y =>
    VarsInRange.sum2 fun st _ => (IsSign.indicator2 _).varsInRange.mul (VarsInRange.abelianProd fun u _ => (hg y u).varsInRange _)
  have hP : ∀ e k, PrefixBounded H i (e + Finsupp.single i k) ↔ PrefixBounded H i e := prefixOk_add_single_iff le_rfl
  have hEvalSum : ∀ {ι : Type} (s : Finset ι) (f : ι → LaurentPoly), ev (∑ j ∈ s, f j) = ∑ j ∈ s, ev (f j) :=
    fun s f => weightedEval_sum s f
  have ex : ∀ b : Y → LaurentPoly, (∀ y, VarsInRange i (i + 1) (b y)) →
      frameEval H i (∑ y, L y * b y) = ∑ y, frameEval H i (L y) * ev (b y) := fun b hb => by
    simp only [frameEval, weightedEval_sum]; exact sum_congr rfl fun y _ => weightedEval_mul_of_supported hP (hb y)
  have hl : ∑ y, |frameEval H i (L y)| ≤ (2 : ℚ) ^ c := by
    exact_mod_cast (sum_le_sum fun y _ => abs_truncEval_le_norm hi (hL y)).trans hn
  have hEvalEstimate := weighted_truncation_mod_one (s := s) p (fun y => frameEval H i (L y)) I (fun y u t => ev (g y u t)) hl
    (fun y => isDyadicMultiple_of_le (truncEval_dyadic hi (hL y)) (by omega))
    (fun y u => ⟨(hg y u).sum, (hg y u).small, (hg y u).pole, (hg y u).div⟩) (by omega)
    ⟨by have := hp.1; omega, (Nat.add_le_add_left (Nat.mul_le_mul_left _ hU) _).trans hp.2⟩
  have hW : norm2 D (∑ y, L y * ∑ st : U → TriState, indicator2 (boundedBranchCounts σ st) * ∏ u, g y u (st u)) ≤
      2 ^ (c + u * (p.m + 2)) := by
    calc _ ≤ ∑ y, norm2 D (L y) * 2 ^ (u * (p.m + 2)) := (norm_sum_le2 _ _).trans (sum_le_sum
          fun y _ => norm_mul_le2.trans (mul_le_mul_of_nonneg_left
            (norm_truncated_sum_le _ (fun v t => (hg y v).norm t) hU) (normOf_nonneg _ _)))
      _ ≤ _ := by rw [← sum_mul, pow_add]; gcongr
  have ht := trunc (H := H) (s := s) (VarsInRange.sum2 fun y _ => ((hL y).mono le_rfl (Nat.le_succ i)).mul
    ((hSumVarsInRange y).mono (Nat.zero_le _) le_rfl)) hW (by omega)
  rw [ex _ fun y => VarsInRange.abelianProd fun u _ => (IsSign.indicator2 _).varsInRange]
  rw [ex _ hSumVarsInRange] at ht
  simp only [hEvalSum, ev_mul, ev_boolIndicator, ev_prod] at ht ⊢
  exact (hEvalEstimate.trans ht).mono (le_of_eq (by ring))

lemma IsSplitGadget.trivial_extension2 (p : GadgetParams) : IsSplitGadget D i p True fun s => indicator2 (s = none) :=
  ⟨fun _ => (IsSign.indicator2 _).varsInRange, by simp only [sum_triState, ev_boolIndicator]; simp,
    by rw [ev_boolIndicator]; simp, by rw [ev_boolIndicator]; simp [isDyadicMultiple_zero], by rw [ev_boolIndicator]; simp [isDyadicMultiple_zero],
    fun _ => (norm_indicator_le_one _).trans (one_le_pow₀ one_le_two)⟩

lemma IsSplitGadget.mono {p p' : GadgetParams} {I : Prop} {g : TriState → LaurentPoly} (h : IsSplitGadget D i p I g) (h1 : p'.e ≤ p.e)
    (h2 : p.b ≤ p'.b) (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : IsSplitGadget D i p' I g :=
  ⟨h.varsInRange, h.sum, h.small.trans (by gcongr; norm_num), isDyadicMultiple_of_le h.pole (by omega),
    isDyadicMultiple_of_le h.div (by exact_mod_cast h3),
    fun s => (h.norm s).trans (pow_le_pow_right₀ one_le_two h4)⟩

theorem rank_filtered_matrix_le {X Y : Type} [Fintype X] [Fintype Y] {n : ℝ} {d : ℕ} (P : ExponentVector → Prop)
    (T : X → Y → LaurentPoly)
    (hT : HasRankAtMost n T) (he : ∀ x y, VarsInRange 0 i (T x y))
    (hd : ∀ x y, ∀ e ∈ (T x y).coeff.support, exponentWeight e ≤ d) :
    ((Matrix.of fun x y => evalOn P (T x y)).rank : ℝ) ≤ (2 * d + 1) ^ i * n := by
  obtain ⟨M, _, A, B, hM, hAB⟩ := hT
  calc _ ≤ (((2 * d + 1) ^ i * card M : ℕ) : ℝ) := by
        exact_mod_cast rank_le_of_factorization (i := i) P T A B hAB fun x y e hPairCondition =>
          ⟨fun j hj => (he x y e hPairCondition j hj).2, hd x y e hPairCondition⟩
    _ ≤ _ := by push_cast; gcongr

theorem card_le_rank_mul_of_close_half_id {X : Type} [Fintype X] {h : ℕ} (A : Matrix X X ℚ) (hA : ∀ x y, |A x y| ≤ 2 ^ h)
    (hc : ∀ x y, IsNearInteger (1 / (16 * card X)) (indicator2 (x = y) / 2) (A x y)) :
    card X ≤ A.rank * (h + Nat.log 2 (card X) + 8) :=
  card_le_rank_mul_log A hA hc

namespace HasRankAtMost
variable {X Y X' Y' J : Type} {n n' : ℝ} {T T' : X → Y → LaurentPoly}
lemma mono (h : HasRankAtMost n T) (e : n ≤ n') : HasRankAtMost n' T :=
  let ⟨M, i, A, B, h1, h2⟩ := h; ⟨M, i, A, B, h1.trans e, h2⟩
lemma congr (h : HasRankAtMost n T) (e : ∀ x y, T' x y = T x y) : HasRankAtMost n T' :=
  let ⟨M, i, A, B, h1, h2⟩ := h; ⟨M, i, A, B, h1, fun x y => (e x y).trans (h2 x y)⟩
lemma comp (h : HasRankAtMost n T) (f : X' → X) (g : Y' → Y) : HasRankAtMost n fun x y => T (f x) (g y) :=
  let ⟨M, i, A, B, h1, h2⟩ := h
  ⟨M, i, fun m x => A m (f x), fun m y => B m (g y), h1, fun _ _ => h2 _ _⟩
lemma swap (h : HasRankAtMost n T) : HasRankAtMost n fun y x => T x y :=
  let ⟨M, i, A, B, h1, h2⟩ := h
  ⟨M, i, B, A, h1, fun x y => (h2 y x).trans (sum_congr rfl fun _ _ => mul_comm _ _)⟩
lemma left (f : X → LaurentPoly) : HasRankAtMost 1 fun x (_ : Y) => f x :=
  ⟨Unit, inferInstance, fun _ x => f x, fun _ _ => 1, by simp, fun _ _ => by simp⟩
lemma right (f : Y → LaurentPoly) : HasRankAtMost 1 fun (_ : X) y => f y :=
  ⟨Unit, inferInstance, fun _ _ => 1, fun _ y => f y, by simp, fun _ _ => by simp⟩
lemma triv [Fintype X] (T : X → Y → LaurentPoly) : HasRankAtMost (card X) T :=
  ⟨X, inferInstance, fun m x => indicator2 (m = x), fun m y => T m y, le_rfl,
    fun x y => (sum_indicator_eq_mul_right x fun m => T m y).symm⟩
lemma mul (h : HasRankAtMost n T) (h' : HasRankAtMost n' T') : HasRankAtMost (n * n') fun x y => T x y * T' x y := by
  obtain ⟨M, _, A, B, h1, h2⟩ := h
  obtain ⟨M', _, A', B', hFactorizationRight, h2'⟩ := h'
  refine ⟨M × M', inferInstance, fun m x => A m.1 x * A' m.2 x, fun m y => B m.1 y * B' m.2 y,
    ?_, fun x y => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul]
    exact mul_le_mul h1 hFactorizationRight (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h1)
  · beta_reduce; rw [h2, h2', sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
lemma pairing_radical_bound [Fintype J] {T : J → X → Y → LaurentPoly} (h : ∀ j, HasRankAtMost n (T j)) :
    HasRankAtMost (card J * n) fun x y => ∑ j, T j x y := by
  choose M hM A B h1 h2 using h
  refine ⟨Σ j, M j, inferInstance, fun q x => A q.1 q.2 x, fun q y => B q.1 q.2 y, ?_,
    fun x y => by beta_reduce; rw [Fintype.sum_sigma]; exact sum_congr rfl fun j _ => h2 j x y⟩
  rw [Fintype.card_sigma, Nat.cast_sum]
  exact (sum_le_sum fun j _ => h1 j).trans (by simp)
lemma sum2 [Fintype X'] [Fintype Y'] {T : X × X' → Y × Y' → LaurentPoly} (h : HasRankAtMost n T) :
    HasRankAtMost n fun x y => ∑ a, ∑ b, T (x, a) (y, b) := by
  obtain ⟨M, i, A, B, h1, h2⟩ := h
  refine ⟨M, i, fun m x => ∑ a, A m (x, a), fun m y => ∑ b, B m (y, b), h1, fun x y => ?_⟩
  simp only [h2, sum_mul_sum]
  exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
end HasRankAtMost

open W (F)
def CutOutInWeight2 {Λ : Type} (sd : Λ → Bool) (b : ℝ) (T : (Λ → F) → LaurentPoly) : Prop :=
  HasRankAtMost (2 ^ b) fun x y : Λ → F => T fun j => cond (sd j) y x j
namespace CutOutInWeight2
variable {Λ Λ' J : Type} {sd : Λ → Bool} {b b' : ℝ} {T T' : (Λ → F) → LaurentPoly}
lemma mono (h : CutOutInWeight2 sd b T) (e : b ≤ b') : CutOutInWeight2 sd b' T :=
  HasRankAtMost.mono h (Real.rpow_le_rpow_of_exponent_le one_le_two e)
lemma congr (h : CutOutInWeight2 sd b T) (e : ∀ x, T' x = T x) : CutOutInWeight2 sd b T' :=
  HasRankAtMost.congr h fun _ _ => e _
lemma topPath : CutOutInWeight2 sd b fun _ => 0 :=
  ⟨Empty, inferInstance, fun e _ => e.elim, fun e _ => e.elim, by simp; positivity,
    fun _ _ => by simp⟩
lemma sub2 {propEquiv : Λ' → Bool} (h : CutOutInWeight2 sd b T) (g : (Λ' → F) → Λ → F)
    (hg : ∀ i x y, (∀ j, propEquiv j = sd i → x j = y j) → g x i = g y i) :
    CutOutInWeight2 propEquiv b fun x => T (g x) :=
  (HasRankAtMost.comp h g g).congr fun x y => congrArg T <| funext fun i => by
    cases hs : sd i <;> exact hg i _ _ fun j hj => by simp [hj, hs]
lemma reindex2 {propEquiv : Λ' → Bool} (h : CutOutInWeight2 sd b T) (r : Λ → Λ') (e : ∀ i, propEquiv (r i) = sd i) :
    CutOutInWeight2 propEquiv b fun x => T fun i => x (r i) :=
  h.sub2 (fun x i => x (r i)) fun i _ _ hxy => hxy _ (e i)
lemma cutOutInWeight_zero_of_depends_on_side (p : Bool) (h : ∀ x y, (∀ j, sd j = p → x j = y j) → T x = T y) : CutOutInWeight2 sd 0 T := by
  unfold CutOutInWeight2; rw [Real.rpow_zero]
  cases p
  · exact (HasRankAtMost.left fun x => T x).congr fun x y => h _ _ fun j hj => by simp [hj]
  · exact (HasRankAtMost.right fun y => T y).congr fun x y => h _ _ fun j hj => by simp [hj]
lemma mul (h : CutOutInWeight2 sd b T) (h' : CutOutInWeight2 sd b' T') : CutOutInWeight2 sd (b + b') fun x => T x * T' x := by
  unfold CutOutInWeight2; rw [Real.rpow_add two_pos]; exact HasRankAtMost.mul h h'
lemma abelianProd [Fintype J] {b : J → ℝ} {T : J → (Λ → F) → LaurentPoly} (h : ∀ j, CutOutInWeight2 sd (b j) (T j)) :
    CutOutInWeight2 sd (∑ j, b j) fun x => ∏ j, T j x := by
  refine Finset.induction_on (univ : Finset J) ?_ fun a s ha ih => ?_
  · simpa using cutOutInWeight_zero_of_depends_on_side (sd := sd) (T := fun _ => 1) true fun _ _ _ => rfl
  · simpa [sum_insert ha, prod_insert ha] using (h a).mul ih
lemma sum2 [Fintype Λ'] {T : (Λ ⊕ Λ' → F) → LaurentPoly} (p : Λ' → Bool) (h : CutOutInWeight2 (Sum.elim sd p) b T) :
    CutOutInWeight2 sd b fun x => ∑ u, T (Sum.elim x u) := by
  let e := Equiv.piEquivPiSubtypeProd (p · = true) fun _ => F
  refine (HasRankAtMost.sum2 (HasRankAtMost.comp h
    (fun q : (Λ → F) × ({k // ¬ p k} → F) => Sum.elim q.1 fun k => e.symm (0, q.2) k)
    (fun q : (Λ → F) × ({k // p k} → F) => Sum.elim q.1 fun k => e.symm (q.2, 0) k))).congr
    fun x y => ?_
  beta_reduce
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => congrArg T (funext fun j => ?_)
  rcases j with l | k
  · simp only [Sum.elim_inl]; cases sd l <;> rfl
  · cases hk : p k <;> simp [e, hk]
lemma coord_eq_indicator (i j : Λ) : CutOutInWeight2 sd (if sd i = sd j then 0 else 1) fun x => indicator2 (x i = x j) := by
  split_ifs with hs
  · exact cutOutInWeight_zero_of_depends_on_side (sd i) fun x y hxy => by rw [hxy i rfl, hxy j hs.symm]
  have w : HasRankAtMost (2 ^ (1 : ℝ)) fun a b : F => (indicator2 (a = b) : LaurentPoly) := (HasRankAtMost.triv _).mono (by simp)
  cases hi : sd i <;> cases hj : sd j <;> simp [hi, hj] at hs
  · exact (w.comp (· i) (· j)).congr fun x y => by simp only [hi, hj, cond_true, cond_false]
  · exact (w.comp (· j) (· i)).congr fun x y => by
      simp only [hi, hj, cond_true, cond_false]; exact bool_indicator_congr eq_comm
lemma pairing_radical_bound [Fintype J] {n : ℕ} (hn : card J ≤ 2 ^ n) {T : J → (Λ → F) → LaurentPoly}
    (h : ∀ j, CutOutInWeight2 sd b (T j)) : CutOutInWeight2 sd (b + n) fun x => ∑ j, T j x := by
  unfold CutOutInWeight2 at h ⊢
  refine (HasRankAtMost.pairing_radical_bound h).mono ?_
  rw [Real.rpow_add two_pos, Real.rpow_natCast, mul_comm]
  gcongr
  exact_mod_cast hn
end CutOutInWeight2

end
end AuxiliaryTheory.SignedSumProduct
