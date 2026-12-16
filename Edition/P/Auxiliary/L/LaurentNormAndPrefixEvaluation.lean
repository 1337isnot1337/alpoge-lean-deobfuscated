/- Reading edition
Studies an exponentially weighted coefficient norm on integer Laurent polynomials,
variable-range support predicates and prefix-filtered dyadic evaluations, proving
subadditivity, submultiplicativity, truncation near-integrality and bounded signed binary
re-expansions.
-/

module
public import P.Auxiliary.I.IndicatorAndSignLemmasPart2

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open Fintype (card)
noncomputable section
variable {D i j lo hi lo' hi' : ℕ} {H : ℕ → ℕ} {P : ExponentVector → Prop} {a b w : LaurentPoly} {ι : Type}

private lemma totalExp_add (e e' : ExponentVector) : exponentSum (e + e') = exponentSum e + exponentSum e' := by
  unfold exponentSum; exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
private lemma totalExp_single (i : ℕ) (k : ℤ) : exponentSum (Finsupp.single i k) = k := by
  unfold exponentSum; exact Finsupp.sum_single_index rfl
private lemma totalExp_eq_sum_range {e : ExponentVector} (h : ∀ j ∈ e.support, j < i) : exponentSum e = ∑ k ∈ range i, e k := by
  unfold exponentSum; exact Finsupp.sum_of_support_subset e (fun j hj => mem_range.2 (h j hj)) _ (fun _ _ => rfl)
private lemma absExp_eq_sum_of_subset {e : ExponentVector} {s : Finset ℕ} (h : e.support ⊆ s) : exponentWeight e = ∑ k ∈ s, (e k).natAbs := by
  unfold exponentWeight; exact Finsupp.sum_of_support_subset e h _ (fun _ _ => rfl)
private lemma absExp_add_le (e e' : ExponentVector) : exponentWeight (e + e') ≤ exponentWeight e + exponentWeight e' := by
  rw [absExp_eq_sum_of_subset Finsupp.support_add, absExp_eq_sum_of_subset (subset_union_left : e.support ⊆ e.support ∪ e'.support),
    absExp_eq_sum_of_subset (subset_union_right : e'.support ⊆ e.support ∪ e'.support), ← sum_add_distrib]
  exact sum_le_sum fun k _ => by simp only [Finsupp.add_apply]; exact Int.natAbs_add_le _ _
private lemma absExp_single (i : ℕ) (k : ℤ) : exponentWeight (Finsupp.single i k) = k.natAbs := by
  unfold exponentWeight; exact Finsupp.sum_single_index rfl
private lemma natAbs_le_absExp (e : ExponentVector) (k : ℕ) : (e k).natAbs ≤ exponentWeight e := by
  rw [absExp_eq_sum_of_subset (subset_insert k e.support)]
  exact single_le_sum (f := fun j => (e j).natAbs) (fun _ _ => Nat.zero_le _) (mem_insert_self k _)

private lemma intCast_eq_single (z : ℤ) : (z : LaurentPoly) = AddMonoidAlgebra.single 0 z := by rfl

private def wt (D : ℕ) (e : ExponentVector) : ℝ := 2 ^ ((exponentWeight e : ℝ) / D)
private lemma one_le_wt (D : ℕ) (e : ExponentVector) : 1 ≤ wt D e := Real.one_le_rpow one_le_two (by positivity)
private lemma wt_add_le (D : ℕ) (e e' : ExponentVector) : wt D (e + e') ≤ wt D e * wt D e' := by
  unfold wt
  rw [← Real.rpow_add two_pos, ← add_div]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact_mod_cast absExp_add_le e e'
private lemma norm_eq_sum_of_subset {s : Finset ExponentVector} (h : w.coeff.support ⊆ s) :
    norm2 D w = ∑ e ∈ s, |(w.coeff e : ℝ)| * wt D e := by
  unfold norm2; exact Finsupp.sum_of_support_subset _ h _ (fun _ _ => by simp)
private lemma norm_single2 (e : ExponentVector) (z : ℤ) : norm2 D (AddMonoidAlgebra.single e z) = |(z : ℝ)| * wt D e := by
  unfold norm2; rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]; rfl
private lemma coeff_term_le_norm (e : ExponentVector) : |(w.coeff e : ℝ)| * wt D e ≤ norm2 D w := by
  rw [norm_eq_sum_of_subset (subset_insert e _)]
  exact single_le_sum (f := fun e => |(w.coeff e : ℝ)| * wt D e)
    (fun e _ => mul_nonneg (abs_nonneg _) (zero_le_one.trans (one_le_wt D e))) (mem_insert_self e _)
private lemma sum_abs_coeff_le_norm : ∑ e ∈ w.coeff.support, |(w.coeff e : ℝ)| ≤ norm2 D w := by
  rw [norm_eq_sum_of_subset subset_rfl]
  exact sum_le_sum fun e _ => le_mul_of_one_le_right (abs_nonneg _) (one_le_wt D e)

lemma normOf_nonneg (D w) : 0 ≤ norm2 D w := by
  rw [norm_eq_sum_of_subset subset_rfl]; exact sum_nonneg fun e _ => mul_nonneg (abs_nonneg _) (zero_le_one.trans (one_le_wt D e))
@[simp] lemma norm_from_zero_zero : norm2 D 0 = 0 := by simp [norm2]
@[simp] lemma norm_one3 : norm2 D 1 = 1 := by rw [AddMonoidAlgebra.one_def, norm_single2]; simp [wt, exponentWeight]
@[simp] lemma norm_neg3 : norm2 D (-w) = norm2 D w := by
  unfold norm2; rw [AddMonoidAlgebra.coeff_neg, Finsupp.sum_neg_index (by simp)]; simp
lemma norm_add_le2 : norm2 D (a + b) ≤ norm2 D a + norm2 D b := by
  rw [norm_eq_sum_of_subset (w := a + b) (s := a.coeff.support ∪ b.coeff.support) Finsupp.support_add,
    norm_eq_sum_of_subset (w := a) (s := a.coeff.support ∪ b.coeff.support) subset_union_left,
    norm_eq_sum_of_subset (w := b) (s := a.coeff.support ∪ b.coeff.support) subset_union_right, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Int.cast_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (zero_le_one.trans (one_le_wt D e))
lemma norm_sum_le2 (s : Finset ι) (f : ι → LaurentPoly) : norm2 D (∑ i ∈ s, f i) ≤ ∑ i ∈ s, norm2 D (f i) := by
  exact Finset.le_sum_of_subadditive (norm2 D) norm_from_zero_zero.le (fun _ _ => norm_add_le2) s f
lemma norm_mul_le2 : norm2 D (a * b) ≤ norm2 D a * norm2 D b := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single a, ← AddMonoidAlgebra.sum_coeff_single b]
  rw [Finsupp.sum, Finsupp.sum, sum_mul_sum]
  refine (norm_sum_le2 _ _).trans ?_
  rw [norm_eq_sum_of_subset (w := a) subset_rfl, norm_eq_sum_of_subset (w := b) subset_rfl, sum_mul_sum]
  refine sum_le_sum fun e _ => (norm_sum_le2 _ _).trans (sum_le_sum fun e' _ => ?_)
  rw [AddMonoidAlgebra.single_mul_single, norm_single2, Int.cast_mul, abs_mul]
  calc |(a.coeff e : ℝ)| * |(b.coeff e' : ℝ)| * wt D (e + e')
      ≤ |(a.coeff e : ℝ)| * |(b.coeff e' : ℝ)| * (wt D e * wt D e') :=
        mul_le_mul_of_nonneg_left (wt_add_le D e e') (by positivity)
    _ = _ := by ring
lemma norm_prod_le (s : Finset ι) (f : ι → LaurentPoly) : norm2 D (∏ i ∈ s, f i) ≤ ∏ i ∈ s, norm2 D (f i) := by
  refine Finset.prod_hom_rel (r := fun x y => norm2 D x ≤ y) norm_one3.le (fun k x y h => ?_)
  exact norm_mul_le2.trans (mul_le_mul_of_nonneg_left h (normOf_nonneg _ _))
lemma IsSign.norm_from_zero_le (h : IsSign w) : norm2 D w ≤ 1 := by obtain ⟨s, rfl⟩ := h; cases s <;> simp
lemma norm_indicator_le_one (p : Prop) : norm2 D (indicator2 p) ≤ 1 := (IsSign.indicator2 p).norm_from_zero_le
lemma norm_mono_le_two {p : SignType × ℤ} (h : |p.2| ≤ D) : norm2 D (mono i p) ≤ 2 := by
  unfold mono
  rw [norm_single2]
  have h1 : |((p.1 : ℤ) : ℝ)| ≤ 1 := by cases p.1 <;> simp
  have h3 : (p.2.natAbs : ℝ) ≤ D := by
    have : (p.2.natAbs : ℤ) ≤ D := by rw [Int.natCast_natAbs]; exact h
    exact_mod_cast this
  have h2 : wt D (Finsupp.single i p.2) ≤ 2 := by
    unfold wt; rw [absExp_single]
    calc (2 : ℝ) ^ ((p.2.natAbs : ℝ) / D) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_one_of_le₀ h3 (Nat.cast_nonneg _))
      _ = 2 := Real.rpow_one 2
  calc _ ≤ 1 * 2 := mul_le_mul h1 h2 (zero_le_one.trans (one_le_wt _ _)) zero_le_one
    _ = 2 := one_mul 2
lemma norm_monomial (e : ExponentVector) : norm2 D (monomialOf e) = 2 ^ ((exponentWeight e : ℝ) / D) := by unfold monomialOf; rw [norm_single2]; simp [wt]
lemma abs_coeff_le_of_norm {c : ℕ} (h : norm2 D w ≤ 2 ^ c) (e : ExponentVector) : |w.coeff e| ≤ 2 ^ c := by
  have h2 : |(w.coeff e : ℝ)| ≤ 2 ^ c :=
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_wt D e)).trans ((coeff_term_le_norm e).trans h)
  exact_mod_cast h2
lemma stage_sequence_length_le {c : ℕ} (hD : 0 < D) (h : norm2 D w ≤ 2 ^ c) {e : ExponentVector} (he : e ∈ w.coeff.support) : exponentWeight e ≤ D * c := by
  have h1 : (1 : ℝ) ≤ |(w.coeff e : ℝ)| := by exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.1 he)
  have h2 : wt D e ≤ 2 ^ c :=
    (le_mul_of_one_le_left (zero_le_one.trans (one_le_wt D e)) h1).trans ((coeff_term_le_norm e).trans h)
  unfold wt at h2
  rw [← Real.rpow_natCast, Real.rpow_le_rpow_left_iff one_lt_two, div_le_iff₀ (by exact_mod_cast hD)] at h2
  exact_mod_cast (show (exponentWeight e : ℝ) ≤ (D : ℝ) * c by linarith)

private lemma supportedIn_single {e : ExponentVector} (z : ℤ) (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) :
    VarsInRange lo hi (AddMonoidAlgebra.single e z) := by
  intro e' hOneLeE4
  rw [AddMonoidAlgebra.coeff_single] at hOneLeE4
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hOneLeE4)]
  exact h
lemma VarsInRange.mono (h : VarsInRange lo hi w) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : VarsInRange lo' hi' w := by
  exact fun e he j hj => ⟨h1.trans (h e he j hj).1, (h e he j hj).2.trans_le h2⟩
lemma VarsInRange.topPath : VarsInRange lo hi 0 := by intro e he; simp at he
lemma VarsInRange.intCast2 (z : ℤ) : VarsInRange lo hi (z : LaurentPoly) := by rw [intCast_eq_single]; exact supportedIn_single z (by simp)
lemma IsSign.varsInRange (h : IsSign w) : VarsInRange lo hi w := by obtain ⟨s, rfl⟩ := h; rw [← SignType.intCast_cast]; exact VarsInRange.intCast2 _
lemma VarsInRange.add (h : VarsInRange lo hi a) (h' : VarsInRange lo hi b) : VarsInRange lo hi (a + b) := by
  intro e he
  rcases Finset.mem_union.1 (Finsupp.support_add he) with h1 | h1
  exacts [h e h1, h' e h1]
lemma VarsInRange.mul (h : VarsInRange lo hi a) (h' : VarsInRange lo hi b) : VarsInRange lo hi (a * b) := by
  intro e he j hj
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset a b he)
  rcases Finset.mem_union.1 (Finsupp.support_add hj) with h1 | h1
  exacts [h x hx j h1, h' y hy j h1]
lemma VarsInRange.sum2 {s : Finset ι} {f : ι → LaurentPoly} (h : ∀ i ∈ s, VarsInRange lo hi (f i)) : VarsInRange lo hi (∑ i ∈ s, f i) := by
  exact Finset.sum_induction f (VarsInRange lo hi) (fun _ _ => VarsInRange.add) VarsInRange.topPath h
lemma VarsInRange.abelianProd {s : Finset ι} {f : ι → LaurentPoly} (h : ∀ i ∈ s, VarsInRange lo hi (f i)) : VarsInRange lo hi (∏ i ∈ s, f i) := by
  exact Finset.prod_induction f (VarsInRange lo hi) (fun _ _ => VarsInRange.mul) (by simpa using VarsInRange.intCast2 (lo := lo) (hi := hi) 1) h
lemma supportedIn_mono (p : SignType × ℤ) (h1 : lo ≤ i) (h2 : i < hi) : VarsInRange lo hi (mono i p) := by
  unfold mono; exact supportedIn_single _ fun j hj => by rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hj)]; exact ⟨h1, h2⟩
lemma supportedIn_monomial {e : ExponentVector} (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) : VarsInRange lo hi (monomialOf e) := supportedIn_single 1 h

private lemma weightedEval_eq_sum :
    evalOn P w = ∑ e ∈ w.coeff.support, if P e then w.coeff e * (2 : ℚ) ^ (-exponentSum e) else 0 := rfl
lemma weightedEval_add : evalOn P (a + b) = evalOn P a + evalOn P b := by
  unfold evalOn; rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun e x y => by split_ifs <;> push_cast <;> ring)
lemma weightedEval_sum (s : Finset ι) (f : ι → LaurentPoly) : evalOn P (∑ i ∈ s, f i) = ∑ i ∈ s, evalOn P (f i) := by
  exact map_sum (AddMonoidHom.mk' (evalOn P) fun _ _ => weightedEval_add) f s
lemma weightedEval_intCast_mul (z : ℤ) : evalOn P ((z : LaurentPoly) * w) = z * evalOn P w := by
  have := map_zsmul (AddMonoidHom.mk' (evalOn P) fun _ _ => weightedEval_add) z w
  simpa [zsmul_eq_mul] using this
lemma weightedEval_single (e : ExponentVector) (z : ℤ) :
    evalOn P (AddMonoidAlgebra.single e z) = if P e then z * (2 : ℚ) ^ (-exponentSum e) else 0 := by
  unfold evalOn; rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
private lemma weightedEval_mul_of_invariant (hP : ∀ e, ∀ e' ∈ b.coeff.support, (P (e + e') ↔ P e)) :
    evalOn P (a * b) = evalOn P a * ev b := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single a, ← AddMonoidAlgebra.sum_coeff_single b]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single a, ← AddMonoidAlgebra.sum_coeff_single b]
  simp only [Finsupp.sum, sum_mul_sum, AddMonoidAlgebra.single_mul_single, weightedEval_sum, weightedEval_single, ev, ↓reduceIte]
  refine sum_congr rfl fun e _ => sum_congr rfl fun e' hOneLeE4 => ?_
  rw [hP e e' hOneLeE4, totalExp_add, neg_add, zpow_add₀ two_ne_zero]
  split_ifs <;> push_cast <;> ring
lemma ev_mul : ev (a * b) = ev a * ev b := weightedEval_mul_of_invariant (P := fun _ => True) fun _ _ _ => Iff.rfl
lemma ev_mono (p : SignType × ℤ) : ev (mono i p) = (p.1 : ℤ) * (2 : ℚ) ^ (-p.2) := by
  unfold ev mono; rw [weightedEval_single, totalExp_single, ite_eq_left trivial]
lemma ev_intCast (z : ℤ) : ev (z : LaurentPoly) = z := by rw [intCast_eq_single]; unfold ev; rw [weightedEval_single]; simp [exponentSum]
lemma weightedEval_mul_of_supported (hP : ∀ e h, P (e + Finsupp.single i h) ↔ P e) (hb : VarsInRange i (i + 1) b) :
    evalOn P (a * b) = evalOn P a * ev b := by
  refine weightedEval_mul_of_invariant fun e e' hOneLeE4 => ?_
  have hs : e'.support ⊆ {i} := fun j hj => by
    have := hb e' hOneLeE4 j hj; rw [Finset.mem_singleton]; omega
  rw [Finsupp.support_subset_singleton.1 hs]
  exact hP e _
lemma prefixOk_add_single_iff (h : j ≤ i) (e : ExponentVector) (k : ℤ) : PrefixBounded H j (e + Finsupp.single i k) ↔ PrefixBounded H j e := by
  have key : ∀ j' < j, ∑ m ∈ range (j' + 1), (e + Finsupp.single i k) m = ∑ m ∈ range (j' + 1), e m := by
    intro j' hj'
    refine sum_congr rfl fun m hm => ?_
    rw [mem_range] at hm
    rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right (by omega), add_zero]
  unfold PrefixBounded
  exact forall₂_congr fun j' hj' => by rw [key j' hj']
private lemma prefixOk_succ_iff_of_supported (h : VarsInRange 0 (i + 1) w) {e : ExponentVector} (he : e ∈ w.coeff.support) :
    PrefixBounded H (i + 1) e ↔ PrefixBounded H i e ∧ 0 < exponentSum e ∧ exponentSum e ≤ H i := by
  have ht := totalExp_eq_sum_range (i := i + 1) fun j hj => (h e he j hj).2
  unfold PrefixBounded
  rw [Nat.forall_lt_succ_right, ht]
private lemma totalExp_bounds_of_prefixOk (hi : 1 ≤ i) (h : VarsInRange 0 i w) {e : ExponentVector} (he : e ∈ w.coeff.support)
    (hw : PrefixBounded H i e) : 0 < exponentSum e ∧ exponentSum e ≤ H (i - 1) := by
  obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
  simpa using ((prefixOk_succ_iff_of_supported (H := H) h he).1 hw).2

private lemma weightedEval_congr {Q : ExponentVector → Prop} (h : ∀ e ∈ w.coeff.support, (P e ↔ Q e)) : evalOn P w = evalOn Q w := by
  rw [weightedEval_eq_sum, weightedEval_eq_sum]
  exact sum_congr rfl fun e he => by simp only [h e he]
private lemma weightedEval_split (Q : ExponentVector → Prop) :
    evalOn P w = evalOn (fun e => P e ∧ Q e) w + evalOn (fun e => P e ∧ ¬ Q e) w := by
  simp only [weightedEval_eq_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases hp : P e <;> by_cases hq : Q e <;> simp [hp, hq]
private lemma dyadic_of_totalExp_le {k : ℤ} (h : ∀ e ∈ w.coeff.support, P e → exponentSum e ≤ k) : IsDyadicMultiple (-k) (evalOn P w) := by
  refine ⟨∑ e ∈ w.coeff.support, if P e then w.coeff e * 2 ^ (k - exponentSum e).toNat else 0, ?_⟩
  rw [weightedEval_eq_sum, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun e he => ?_
  split_ifs with hp
  · have h1 := h e he hp
    push_cast
    rw [show ((2 : ℚ) ^ (k - exponentSum e).toNat) = (2 : ℚ) ^ (k - exponentSum e) by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]]
    rw [mul_left_comm, ← zpow_add₀ two_ne_zero, show -k + (k - exponentSum e) = -exponentSum e by ring]
  · simp
private lemma abs_weightedEval_le_norm_div {k : ℕ} (h : ∀ e ∈ w.coeff.support, P e → (k : ℤ) ≤ exponentSum e) :
    (|evalOn P w| : ℝ) ≤ norm2 D w / 2 ^ k := by
  have h1 : |evalOn P w| ≤ (∑ e ∈ w.coeff.support, |(w.coeff e : ℚ)|) / 2 ^ k := by
    rw [weightedEval_eq_sum, sum_div]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
    split_ifs with hp
    · rw [abs_mul, abs_of_pos (zpow_pos two_pos (-exponentSum e) : (0 : ℚ) < 2 ^ (-exponentSum e)), div_eq_mul_inv, ← zpow_natCast, ← zpow_neg]
      refine mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ one_le_two ?_) (abs_nonneg _)
      have := h e he hp; omega
    · rw [abs_zero]; positivity
  have h2 := (Rat.cast_le (K := ℝ)).2 h1
  push_cast at h2 ⊢
  exact h2.trans (div_le_div_of_nonneg_right sum_abs_coeff_le_norm (by positivity))

lemma abs_truncEval_le_norm (hi : 1 ≤ i) (h : VarsInRange 0 i w) : (|frameEval H i w| : ℝ) ≤ norm2 D w := by
  have := abs_weightedEval_le_norm_div (D := D) (P := PrefixBounded H i) (w := w) (k := 0) fun e he hw => (totalExp_bounds_of_prefixOk hi h he hw).1.le
  unfold frameEval
  simpa using this
lemma truncEval_dyadic (hi : 1 ≤ i) (h : VarsInRange 0 i w) : IsDyadicMultiple (-(H (i - 1) : ℤ)) (frameEval H i w) := by
  exact dyadic_of_totalExp_le fun e he hw => (totalExp_bounds_of_prefixOk hi h he hw).2
lemma truncEval_succ_eq (hi : 1 ≤ i) (h : VarsInRange 0 i w) (hH : H (i - 1) ≤ H i) : frameEval H (i + 1) w = frameEval H i w := by
  unfold frameEval
  refine weightedEval_congr fun e he => ?_
  rw [prefixOk_succ_iff_of_supported (h.mono le_rfl (Nat.le_succ i)) he]
  constructor
  · exact fun h' => h'.1
  · intro hw
    have := totalExp_bounds_of_prefixOk hi h he hw
    exact ⟨hw, this.1, this.2.trans (by exact_mod_cast hH)⟩
lemma truncEval_monomial_intCast (h : 0 < H 0) (z : ℤ) :
    frameEval H 1 (monomialOf (Finsupp.single 0 (H 0)) * (z : LaurentPoly)) = z / 2 ^ H 0 := by
  unfold frameEval monomialOf
  rw [mul_comm, weightedEval_intCast_mul, weightedEval_single, totalExp_single, ite_eq_left ?_]
  · simp [zpow_neg, div_eq_mul_inv]
  · intro j hj
    obtain rfl : j = 0 := by omega
    simp [h]

lemma IsNearInteger.refl2 {ε : ℚ} (h : 0 ≤ ε) (a : ℚ) : IsNearInteger ε a a := ⟨0, by simpa using h⟩
lemma IsNearInteger.trans {ε ε' a b c : ℚ} (h : IsNearInteger ε a b) (h' : IsNearInteger ε' b c) : IsNearInteger (ε + ε') a c := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨z', hz'⟩ := h'
  refine ⟨z + z', ?_⟩
  have := abs_add_le (a - b - z) (b - c - z')
  push_cast
  rw [show a - c - ((z : ℚ) + z') = (a - b - z) + (b - c - z') by ring]
  linarith
lemma IsNearInteger.mono {ε ε' a b : ℚ} (h : IsNearInteger ε a b) (h' : ε ≤ ε') : IsNearInteger ε' a b := by
  obtain ⟨z, hz⟩ := h; exact ⟨z, hz.trans h'⟩
lemma IsNearInteger.add_right2 {ε a b : ℚ} (h : IsNearInteger ε a b) (c : ℚ) : IsNearInteger ε (a + c) (b + c) := by
  obtain ⟨z, hz⟩ := h; exact ⟨z, by rwa [show a + c - (b + c) - (z : ℚ) = a - b - z by ring]⟩

theorem trunc {c s : ℕ} (h : VarsInRange 0 (i + 1) w) (hn : norm2 D w ≤ 2 ^ c) (hH : c + s ≤ H i) :
    IsNearInteger (1 / 2 ^ s) (frameEval H i w) (frameEval H (i + 1) w) := by
  have e1 := weightedEval_split (P := PrefixBounded H i) (w := w) (fun e => exponentSum e ≤ 0)
  have e2 := weightedEval_split (P := fun e => PrefixBounded H i e ∧ ¬ exponentSum e ≤ 0) (w := w) (fun e => exponentSum e ≤ H i)
  have hFilterEq : evalOn (fun e => (PrefixBounded H i e ∧ ¬ exponentSum e ≤ 0) ∧ exponentSum e ≤ H i) w = frameEval H (i + 1) w := by
    unfold frameEval
    refine weightedEval_congr fun e he => ?_
    rw [prefixOk_succ_iff_of_supported h he, not_le]
    tauto
  obtain ⟨z, hz⟩ := dyadic_of_totalExp_le (P := fun e => PrefixBounded H i e ∧ exponentSum e ≤ 0) (w := w) (k := 0) fun e _ he => he.2
  rw [neg_zero, zpow_zero, one_mul] at hz
  have hr := abs_weightedEval_le_norm_div (D := D) (P := fun e => (PrefixBounded H i e ∧ ¬ exponentSum e ≤ 0) ∧ ¬ exponentSum e ≤ H i) (w := w)
    (k := c + s) fun e _ he => by have := he.2; push_cast; omega
  refine ⟨z, ?_⟩
  have key : frameEval H i w - frameEval H (i + 1) w - z =
      evalOn (fun e => (PrefixBounded H i e ∧ ¬ exponentSum e ≤ 0) ∧ ¬ exponentSum e ≤ H i) w := by
    rw [show frameEval H i w = evalOn (PrefixBounded H i) w from rfl, e1, e2, hFilterEq, hz]; ring
  rw [key]
  have h3 : (|evalOn (fun e => (PrefixBounded H i e ∧ ¬ exponentSum e ≤ 0) ∧ ¬ exponentSum e ≤ H i) w| : ℝ) ≤ ((1 / 2 ^ s : ℚ) : ℝ) := by
    refine hr.trans ?_
    rw [div_le_iff₀ (by positivity)]
    push_cast
    calc norm2 D w ≤ 2 ^ c := hn
      _ = 1 / 2 ^ s * 2 ^ (c + s) := by rw [pow_add]; field_simp
  exact_mod_cast h3

lemma AgreesOffVar.refl2 (w : LaurentPoly) : AgreesOffVar i w w := fun _ _ _ => rfl
lemma AgreesOffVar.mul {a' b' : LaurentPoly} (h : AgreesOffVar i a' a) (h' : AgreesOffVar i b' b) : AgreesOffVar i (a' * b') (a * b) := by
  intro P hP L
  calc evalOn P (L * (a' * b')) = evalOn P ((L * b') * a') := by congr 1; ring
    _ = evalOn P ((L * b') * a) := h P hP _
    _ = evalOn P ((L * a) * b') := by congr 1; ring
    _ = evalOn P ((L * a) * b) := h' P hP _
    _ = evalOn P (L * (a * b)) := by congr 1; ring
lemma AgreesOffVar.sum2 {s : Finset ι} {f f' : ι → LaurentPoly} (h : ∀ k ∈ s, AgreesOffVar i (f' k) (f k)) :
    AgreesOffVar i (∑ k ∈ s, f' k) (∑ k ∈ s, f k) := by
  intro P hP L
  rw [mul_sum, mul_sum, weightedEval_sum, weightedEval_sum]
  exact sum_congr rfl fun k hk => h k hk P hP L
lemma AgreesOffVar.abelianProd {s : Finset ι} {f f' : ι → LaurentPoly} (h : ∀ k ∈ s, AgreesOffVar i (f' k) (f k)) :
    AgreesOffVar i (∏ k ∈ s, f' k) (∏ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact AgreesOffVar.refl2 1
  | @insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk]
    exact (h k (mem_insert_self k s)).mul (ih fun k' hk' => h k' (mem_insert_of_mem hk'))
lemma AgreesOffVar.frameEval {a' : LaurentPoly} (h : AgreesOffVar i a' a) (L : LaurentPoly) : frameEval H i (L * a') = frameEval H i (L * a) := by
  exact h (PrefixBounded H i) (fun e k => prefixOk_add_single_iff le_rfl e k) L
private lemma exists_signed_binary_expansion2 : ∀ {c n : ℕ}, n < 2 ^ c → ∃ b : Fin c → SignType, (n : ℤ) = ∑ k, (b k : ℤ) * 2 ^ k.1 := by
  intro c
  induction c with
  | zero => intro n hn; exact ⟨Fin.elim0, by simp at hn; simp [hn]⟩
  | succ c ih =>
    intro n hn
    obtain ⟨b, hb⟩ := ih (n := n / 2) (by rw [pow_succ] at hn; omega)
    refine ⟨Fin.cons (α := fun _ => SignType) (if n % 2 = 1 then 1 else 0) b, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, pow_succ]
    have : ∑ k : Fin c, (b k : ℤ) * (2 ^ k.1 * 2) = 2 * ∑ k : Fin c, (b k : ℤ) * 2 ^ k.1 := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [this, ← hb]
    split_ifs with h2 <;> simp only [SignType.coe_one, SignType.coe_zero] <;> omega
lemma exists_signed_binary_expansion {c : ℕ} {z : ℤ} (h : |z| ≤ 2 ^ c) :
    ∃ b : Fin (c + 1) → SignType, z = ∑ k, (b k : ℤ) * 2 ^ k.1 := by
  obtain ⟨b, hb⟩ := exists_signed_binary_expansion2 (c := c + 1) (n := z.natAbs) (by
    have h1 : (z.natAbs : ℤ) ≤ 2 ^ c := by rw [Int.natCast_natAbs]; exact h
    have h2 : z.natAbs ≤ 2 ^ c := by exact_mod_cast h1
    exact lt_of_le_of_lt h2 (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self c)))
  rcases le_or_gt 0 z with hz | hz
  · exact ⟨b, by rw [← hb, Int.natCast_natAbs, abs_of_nonneg hz]⟩
  · refine ⟨fun k => -b k, ?_⟩
    simp only [SignType.coe_neg, neg_mul, sum_neg_distrib, ← hb]
    rw [Int.natCast_natAbs, abs_of_neg hz, neg_neg]
def exponentVector {R : Type} [Fintype R] (v : R → ℕ) (d : ℕ) (n : R → ℕ) : ExponentVector := ∑ k, Finsupp.single (v k) ((n k : ℤ) - d)
section exponentVector
variable {R : Type} [Fintype R] {v : R → ℕ} {d : ℕ}
private lemma exponentVector_apply (hWitness : v.Injective) (n : R → ℕ) (r : R) : exponentVector v d n (v r) = (n r : ℤ) - d := by
  simp [exponentVector, Finsupp.single_apply, hWitness.eq_iff]
private lemma exponentVector_apply_of_not_mem (n : R → ℕ) (hj : j ∉ Set.range v) : exponentVector v d n j = 0 := by
  simp only [Set.mem_range, not_exists] at hj
  simp [exponentVector, hj]
private lemma exponentVector_injective (hWitness : v.Injective) {N : ℕ} :
    Function.Injective fun n : R → Fin N => exponentVector v d fun r => n r := by
  intro n n' hnn
  funext r
  have := congrArg (fun e : ExponentVector => e (v r)) hnn
  simp only [exponentVector_apply hWitness] at this
  exact Fin.ext (by omega)
private lemma exists_exponentVector_eq (hWitness : v.Injective) {e : ExponentVector} (hl : exponentWeight e ≤ d) (he : ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ n : R → Fin (2 * d + 1), (exponentVector v d fun r => n r) = e := by
  refine ⟨fun r => ⟨(e (v r) + d).toNat, ?_⟩, ?_⟩
  · have := natAbs_le_absExp e (v r); omega
  · ext j
    by_cases hj : j ∈ Set.range v
    · obtain ⟨r, rfl⟩ := hj
      rw [exponentVector_apply hWitness]
      have := natAbs_le_absExp e (v r)
      dsimp only
      omega
    · rw [exponentVector_apply_of_not_mem _ hj]
      by_contra hNonzero
      exact hj (he j (Finsupp.mem_support_iff.2 (Ne.symm hNonzero)))
end exponentVector

private lemma equiv_mono_neg_pow (s : SignType) (k : ℕ) : AgreesOffVar i (mono i (s, -(k : ℤ))) (((s : ℤ) * 2 ^ k : ℤ) : LaurentPoly) := by
  intro P hP L
  rw [weightedEval_mul_of_supported hP (supportedIn_mono _ le_rfl (Nat.lt_succ_self i)), weightedEval_mul_of_supported hP (VarsInRange.intCast2 _), ev_mono,
    ev_intCast]
  push_cast [neg_neg, zpow_natCast]
  ring

theorem dual_core_variant {R : Type} [Fintype R] {v : R → ℕ} (hWitness : v.Injective) {c : ℕ} (hD : 0 < D) (h : norm2 D w ≤ 2 ^ c)
    (hw : ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ b : (R → Fin (2 * (D * c) + 1)) → Fin (c + 1) → SignType,
      AgreesOffVar i (∑ n, ∑ k, monomialOf (exponentVector v (D * c) fun r => n r) * mono i (b n k, -(k.1 : ℤ))) w := by
  have hb : ∀ n : R → Fin (2 * (D * c) + 1), ∃ b : Fin (c + 1) → SignType,
      w.coeff (exponentVector v (D * c) fun r => n r) = ∑ k, (b k : ℤ) * 2 ^ k.1 := fun n => exists_signed_binary_expansion (abs_coeff_le_of_norm h _)
  choose b hb using hb
  refine ⟨b, ?_⟩
  have hsub : w.coeff.support ⊆
      Finset.univ.image (fun n : R → Fin (2 * (D * c) + 1) => (exponentVector v (D * c) fun r => n r)) := by
    intro e he
    obtain ⟨n, hn⟩ := exists_exponentVector_eq hWitness (d := D * c) (stage_sequence_length_le hD h he) (hw e he)
    exact mem_image.2 ⟨n, mem_univ _, hn⟩
  have h1 : ∀ n : R → Fin (2 * (D * c) + 1), ∑ k, monomialOf (exponentVector v (D * c) fun r => n r) * (((b n k : ℤ) * 2 ^ k.1 : ℤ) : LaurentPoly)
      = AddMonoidAlgebra.single (exponentVector v (D * c) fun r => n r) (w.coeff (exponentVector v (D * c) fun r => n r)) := by
    intro n
    rw [← mul_sum, ← Int.cast_sum, ← hb n, intCast_eq_single, monomialOf, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
  have hw' : w = ∑ n : R → Fin (2 * (D * c) + 1), ∑ k, monomialOf (exponentVector v (D * c) fun r => n r) * (((b n k : ℤ) * 2 ^ k.1 : ℤ) : LaurentPoly) := by
    simp only [h1]
    calc w = w.coeff.sum AddMonoidAlgebra.single := (AddMonoidAlgebra.sum_coeff_single w).symm
      _ = ∑ e ∈ Finset.univ.image (fun n : R → Fin (2 * (D * c) + 1) => (exponentVector v (D * c) fun r => n r)),
            AddMonoidAlgebra.single e (w.coeff e) :=
          Finsupp.sum_of_support_subset _ hsub _ (fun _ _ => by simp)
      _ = _ := sum_image fun n _ n' _ hnn => exponentVector_injective hWitness hnn
  conv_rhs => rw [hw']
  exact AgreesOffVar.sum2 fun n _ => AgreesOffVar.sum2 fun k _ => (AgreesOffVar.refl2 _).mul (equiv_mono_neg_pow _ _)

end
end AuxiliaryTheory.SignedSumProduct
