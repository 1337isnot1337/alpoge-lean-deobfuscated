/- Reading edition
Characterizes integral closures by valuation subrings, develops evaluation homomorphisms
on them, and proves closure of polynomial size bounds under ring operations, composition
and field automorphisms.
-/

import P.Siegel.I.IntegralClosureEvaluationNotions

set_option autoImplicit false
noncomputable section
namespace Siegel2.FrobeniusProjectiveFiltration
open MvPolynomial

variable {σ L : Type} [Field L]

theorem mem_ic_iff {s : Set L} {a : L} : a ∈ IC s ↔ ∀ O : ValuationSubring L, (∀ x ∈ s, x ∈ O) → a ∈ O := by
  rw [IC, ← iInf_valuationSubring_superset, Subring.mem_iInf]
  exact ⟨fun h O hO => h ⟨O, hO⟩, fun h O => h O.1 O.2⟩

theorem mem_ic_range_iff {R : Type} [CommRing R] (j : R →+* L) {a : L} :
    a ∈ IC (Set.range j) ↔ j.IsIntegralElem a := by
  have e : Subring.closure (Set.range j) = j.range := by rw [← RingHom.coe_range, Subring.closure_eq]
  unfold IC; rw [e]
  have hc : (algebraMap j.range L).comp j.rangeRestrict = j := rfl
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨q, hq, -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := j.rangeRestrict)
      ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective _ j.rangeRestrict_surjective p)) hp
    refine ⟨q, hm, ?_⟩
    rw [← hq, Polynomial.eval₂_map, hc] at h
    exact h
  · rintro ⟨p, hp, h⟩
    exact ⟨p.map j.rangeRestrict, hp.map _, by rw [Polynomial.eval₂_map, hc]; exact h⟩

theorem mem_all_valuation_iff_integral {R : Type} [CommRing R] (j : R →+* L) {a : L} :
    j.IsIntegralElem a ↔ ∀ O : ValuationSubring L, (∀ x, j x ∈ O) → a ∈ O := by
  rw [← mem_ic_range_iff, mem_ic_iff]; simp only [Set.forall_mem_range]

theorem mem_integral_hull_iff {T : σ → L} {a : L} : a ∈ integralHull T ↔ ∀ O : ValuationSubring L, (∀ i, T i ∈ O) → a ∈ O := by
  rw [integralHull, mem_ic_iff]; simp only [Set.forall_mem_range]

theorem mem_rational_hull_iff {T : σ → L} {a : L} :
    a ∈ integralClosureSubring T ↔ ∀ O : ValuationSubring L, (∀ i, T i ∈ O) → (∀ q : ℚ, (q : L) ∈ O) → a ∈ O := by
  rw [integralClosureSubring, mem_ic_iff]
  refine forall_congr' fun O => ⟨fun h h1 h2 => h ?_, fun h h1 => h (fun i => h1 _ (.inl ⟨i, rfl⟩)) fun q => h1 _ (.inr ⟨q, rfl⟩)⟩
  rintro x (⟨i, rfl⟩ | ⟨q, rfl⟩)
  exacts [h1 i, h2 q]

theorem rational_hull_of_integral {T : σ → L} {a : L} (h : a ∈ integralHull T) : a ∈ integralClosureSubring T := mem_rational_hull_iff.2 fun O h1 _ => mem_integral_hull_iff.1 h O h1
theorem var_mem_integral_hull (T : σ → L) (i : σ) : T i ∈ integralHull T := mem_integral_hull_iff.2 fun _ h => h i
theorem var_mem_rational_hull (T : σ → L) (i : σ) : T i ∈ integralClosureSubring T := rational_hull_of_integral (var_mem_integral_hull T i)
theorem rat_mem_rational_hull (T : σ → L) (q : ℚ) : (q : L) ∈ integralClosureSubring T := mem_rational_hull_iff.2 fun _ _ h => h q

theorem aeval_mem {S : Type} [SetLike S L] [SubringClass S L] (A : S) {x : σ → L} (hx : ∀ i, x i ∈ A)
    (f : MvPolynomial σ ℤ) : aeval x f ∈ A := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem A a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hx i)

@[simp] theorem eval_hom_apply (T : σ → L) (f : MvPolynomial σ ℤ) : intPolyEval T f = aeval T f := rfl

theorem mem_integral_hull_iff_integral {T : σ → L} {a : L} : a ∈ integralHull T ↔ (intPolyEval T).IsIntegralElem a := by
  rw [mem_integral_hull_iff, mem_all_valuation_iff_integral]
  exact forall_congr' fun O => ⟨fun h h1 => h fun i => by simpa using h1 (X i), fun h h1 => h fun f => aeval_mem O h1 f⟩

theorem mem_of_monic_root3 (O : ValuationSubring L) {p : Polynomial L} (hp : p.Monic) (hc : ∀ k, p.coeff k ∈ O) {a : L}
    (h : p.eval a = 0) : a ∈ O := by
  have : O.subtype.IsIntegralElem a := by
    obtain ⟨q, hq, -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := O.subtype)
      ((Polynomial.lifts_iff_coeff_lifts p).2 fun k => ⟨⟨_, hc k⟩, rfl⟩) hp
    exact ⟨q, hm, by rw [← Polynomial.eval_map, hq, h]⟩
  exact (mem_all_valuation_iff_integral _).1 this O fun x => x.2

theorem mem_ic_of_monic_root {s : Set L} {p : Polynomial L} (hp : p.Monic) (hc : ∀ k, p.coeff k ∈ IC s) {a : L}
    (h : p.eval a = 0) : a ∈ IC s :=
  mem_ic_iff.2 fun O hO => mem_of_monic_root3 O hp (fun k => mem_ic_iff.1 (hc k) O hO) h

theorem integral_hull_map {T : σ → L} (g : L →+* L) (hg : ∀ i, g (T i) = T i) {a : L} (h : a ∈ integralHull T) : g a ∈ integralHull T :=
  mem_integral_hull_iff.2 fun O h1 => ValuationSubring.mem_comap.1 <| mem_integral_hull_iff.1 h (O.comap g) fun i =>
    ValuationSubring.mem_comap.2 (by rw [hg]; exact h1 i)

theorem rational_hull_map {T : σ → L} (g : L →+* L) (hg : ∀ i, g (T i) = T i) {a : L} (h : a ∈ integralClosureSubring T) : g a ∈ integralClosureSubring T :=
  mem_rational_hull_iff.2 fun O h1 h2 => ValuationSubring.mem_comap.1 <| mem_rational_hull_iff.1 h (O.comap g)
    (fun i => ValuationSubring.mem_comap.2 (by rw [hg]; exact h1 i))
    fun q => ValuationSubring.mem_comap.2 (by rw [map_ratCast]; exact h2 q)

section val
variable {F : Type} [Field F] {A : Subring L} (φ : A →+* F) {a b : L}
theorem val_of_cleared_denominator (h : a ∈ A) : val φ a = φ ⟨a, h⟩ := dif_pos h
@[simp] theorem val_coe (x : A) : val φ (x : L) = φ x := dif_pos x.2
theorem val_add20 (ha : a ∈ A) (hb : b ∈ A) : val φ (a + b) = val φ a + val φ b := by
  rw [val_of_cleared_denominator φ ha, val_of_cleared_denominator φ hb, ← map_add]; exact val_of_cleared_denominator φ (add_mem ha hb)
theorem val_mul52 (ha : a ∈ A) (hb : b ∈ A) : val φ (a * b) = val φ a * val φ b := by
  rw [val_of_cleared_denominator φ ha, val_of_cleared_denominator φ hb, ← map_mul]; exact val_of_cleared_denominator φ (mul_mem ha hb)
theorem val_sub19 (ha : a ∈ A) (hb : b ∈ A) : val φ (a - b) = val φ a - val φ b := by
  rw [val_of_cleared_denominator φ ha, val_of_cleared_denominator φ hb, ← map_sub]; exact val_of_cleared_denominator φ (sub_mem ha hb)
theorem val_neg2 (ha : a ∈ A) : val φ (-a) = -val φ a := by
  rw [val_of_cleared_denominator φ ha, ← map_neg]; exact val_of_cleared_denominator φ (neg_mem ha)
theorem valuation_pow2 (ha : a ∈ A) (n : ℕ) : val φ (a ^ n) = val φ a ^ n := by
  rw [val_of_cleared_denominator φ ha, ← map_pow]; exact val_of_cleared_denominator φ (pow_mem ha n)
@[simp] theorem val_zero2 : val φ 0 = 0 := by rw [← map_zero φ]; exact val_of_cleared_denominator φ (zero_mem A)
@[simp] theorem val_one2 : val φ 1 = 1 := by rw [← map_one φ]; exact val_of_cleared_denominator φ (one_mem A)
@[simp] theorem val_intCast2 (n : ℤ) : val φ (n : L) = n := by
  rw [← map_intCast φ n]; exact val_of_cleared_denominator φ (intCast_mem A n)
@[simp] theorem val_natCast2 (n : ℕ) : val φ (n : L) = n := by
  rw [← map_natCast φ n]; exact val_of_cleared_denominator φ (natCast_mem A n)
theorem val_sum12 {ι : Type} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, f i ∈ A) :
    val φ (∑ i ∈ s, f i) = ∑ i ∈ s, val φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h' : ∀ k ∈ s, f k ∈ A := fun k hk => h k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, val_add20 φ (h i (Finset.mem_insert_self _ _)) (sum_mem h'), ih h']
theorem val_prod {ι : Type} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, f i ∈ A) :
    val φ (∏ i ∈ s, f i) = ∏ i ∈ s, val φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h' : ∀ k ∈ s, f k ∈ A := fun k hk => h k (Finset.mem_insert_of_mem hk)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, val_mul52 φ (h i (Finset.mem_insert_self _ _)) (prod_mem h'), ih h']
theorem val_aeval6 {x : σ → L} (hx : ∀ i, x i ∈ A) (f : MvPolynomial σ ℤ) :
    val φ (aeval x f) = aeval (fun i => val φ (x i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, val_add20 φ (aeval_mem A hx p) (aeval_mem A hx q), hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, aeval_X, aeval_X, val_mul52 φ (aeval_mem A hx p) (hx i), hp]
end val

theorem bound_mono8 {x B B' ρ : ℝ} {D D' : ℕ} (h0 : 0 ≤ x) (h : x ≤ B * ρ ^ D) (hρ : 1 ≤ ρ) (hD : D ≤ D') (hB : B ≤ B') :
    x ≤ B' * ρ ^ D' := by
  have hp : 0 < ρ ^ D := pow_pos (by linarith) D
  have hB0 : 0 ≤ B := by
    by_contra hn
    have := mul_neg_of_neg_of_pos (not_le.1 hn) hp
    linarith
  exact h.trans (mul_le_mul hB (pow_le_pow_right₀ hρ hD) hp.le (hB0.trans hB))

theorem coeff_degree_bound_mul {x y : ℂ} {B B' ρ : ℝ} {D D' : ℕ} (h : ‖x‖ ≤ B * ρ ^ D) (h' : ‖y‖ ≤ B' * ρ ^ D') :
    ‖x * y‖ ≤ B * B' * ρ ^ (D + D') := by
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul h h' (norm_nonneg _) ((norm_nonneg _).trans h)

namespace HasPermutationExpansion
variable {f g : MvPolynomial σ ℤ} {D D' : ℕ} {B B' : ℝ}
theorem mono (h : HasPermutationExpansion f D B) (hD : D ≤ D') (hB : B ≤ B') : HasPermutationExpansion f D' B' :=
  fun t ρ h1 h2 => bound_mono8 (norm_nonneg _) (h t ρ h1 h2) h1 hD hB
theorem bound_nonneg6 (h : HasPermutationExpansion f D B) : 0 ≤ B := by
  have := (norm_nonneg _).trans (h 0 1 le_rfl (by simp)); simpa using this
theorem add (h : HasPermutationExpansion f D B) (h' : HasPermutationExpansion g D B') : HasPermutationExpansion (f + g) D (B + B') := fun t ρ h1 h2 => by
  rw [map_add, add_mul]; exact (norm_add_le _ _).trans (add_le_add (h t ρ h1 h2) (h' t ρ h1 h2))
theorem sub2 (h : HasPermutationExpansion f D B) (h' : HasPermutationExpansion g D B') : HasPermutationExpansion (f - g) D (B + B') := fun t ρ h1 h2 => by
  rw [map_sub, add_mul]; exact (norm_sub_le _ _).trans (add_le_add (h t ρ h1 h2) (h' t ρ h1 h2))
theorem mul (h : HasPermutationExpansion f D B) (h' : HasPermutationExpansion g D' B') : HasPermutationExpansion (f * g) (D + D') (B * B') := fun t ρ h1 h2 => by
  rw [map_mul]; exact coeff_degree_bound_mul (h t ρ h1 h2) (h' t ρ h1 h2)
theorem X (i : σ) : HasPermutationExpansion (X i) 1 1 := fun t ρ _ h2 => by simpa using h2 i
theorem C (n : ℤ) : HasPermutationExpansion (C n : MvPolynomial σ ℤ) 0 |(n : ℝ)| := fun t ρ _ _ => by simp
theorem one2 : HasPermutationExpansion (1 : MvPolynomial σ ℤ) 0 1 := fun t ρ _ _ => by simp
theorem pow (h : HasPermutationExpansion f D B) (n : ℕ) : HasPermutationExpansion (f ^ n) (n * D) (B ^ n) := by
  induction n with
  | zero => simpa using one2
  | succ n ih => rw [pow_succ, pow_succ, Nat.succ_mul]; exact ih.mul h
theorem sum2 {ι : Type} (s : Finset ι) {f : ι → MvPolynomial σ ℤ} (h : ∀ i ∈ s, HasPermutationExpansion (f i) D B) :
    HasPermutationExpansion (∑ i ∈ s, f i) D (s.card * B) := fun t ρ h1 h2 => by
  rw [map_sum, mul_assoc, ← nsmul_eq_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i hi => h i hi t ρ h1 h2)
theorem comp {τ : Type} {x : σ → MvPolynomial τ ℤ} {E : ℕ} {W : ℝ} (h : HasPermutationExpansion f D B) (hW : 1 ≤ W)
    (hx : ∀ i, HasPermutationExpansion (x i) E W) : HasPermutationExpansion (aeval x f) (E * D) (B * W ^ D) := fun t ρ h1 h2 => by
  have := h (fun i => aeval t (x i)) (W * ρ ^ E) (one_le_mul_of_one_le_of_one_le hW (one_le_pow₀ h1))
    fun i => hx i t ρ h1 h2
  rw [mul_pow, ← pow_mul, ← mul_assoc, ← comp_aeval_apply] at this
  exact this
end HasPermutationExpansion

namespace diagonalEqualizer
variable {T : σ → L} {a b : L} {D D' : ℕ} {B B' : ℝ}
theorem mem_adjoin (h : diagonalEqualizer T a D B) : a ∈ integralClosureSubring T := rational_hull_of_integral h.1
theorem mono (h : diagonalEqualizer T a D B) (hD : D ≤ D') (hB : B ≤ B') : diagonalEqualizer T a D' B' :=
  ⟨h.1, fun φ ρ h1 h2 => bound_mono8 (norm_nonneg _) (h.2 φ ρ h1 h2) h1 hD hB⟩
theorem add (h : diagonalEqualizer T a D B) (h' : diagonalEqualizer T b D B') : diagonalEqualizer T (a + b) D (B + B') :=
  ⟨add_mem h.1 h'.1, fun φ ρ h1 h2 => by
    rw [val_add20 φ h.mem_adjoin h'.mem_adjoin, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.2 φ ρ h1 h2) (h'.2 φ ρ h1 h2))⟩
theorem sub2 (h : diagonalEqualizer T a D B) (h' : diagonalEqualizer T b D B') : diagonalEqualizer T (a - b) D (B + B') :=
  ⟨sub_mem h.1 h'.1, fun φ ρ h1 h2 => by
    rw [val_sub19 φ h.mem_adjoin h'.mem_adjoin, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h.2 φ ρ h1 h2) (h'.2 φ ρ h1 h2))⟩
theorem neg2 (h : diagonalEqualizer T a D B) : diagonalEqualizer T (-a) D B :=
  ⟨neg_mem h.1, fun φ ρ h1 h2 => by rw [val_neg2 φ h.mem_adjoin, norm_neg]; exact h.2 φ ρ h1 h2⟩
theorem mul (h : diagonalEqualizer T a D B) (h' : diagonalEqualizer T b D' B') : diagonalEqualizer T (a * b) (D + D') (B * B') :=
  ⟨mul_mem h.1 h'.1, fun φ ρ h1 h2 => by
    rw [val_mul52 φ h.mem_adjoin h'.mem_adjoin]; exact coeff_degree_bound_mul (h.2 φ ρ h1 h2) (h'.2 φ ρ h1 h2)⟩
theorem one2 : diagonalEqualizer T 1 0 1 := ⟨one_mem _, fun φ ρ _ _ => by simp⟩
theorem diagonalEqualizer_intCast (n : ℤ) : diagonalEqualizer T (n : L) 0 |(n : ℝ)| := ⟨intCast_mem _ n, fun φ ρ _ _ => by simp⟩
theorem natCast (n : ℕ) : diagonalEqualizer T (n : L) 0 n := ⟨natCast_mem _ n, fun φ ρ _ _ => by simp⟩
theorem coord3 (i : σ) : diagonalEqualizer T (T i) 1 1 := ⟨var_mem_integral_hull T i, fun φ ρ _ h2 => by simpa using h2 i⟩
theorem pow (h : diagonalEqualizer T a D B) (n : ℕ) : diagonalEqualizer T (a ^ n) (n * D) (B ^ n) := by
  induction n with
  | zero => simpa using one2
  | succ n ih => rw [pow_succ, pow_succ, Nat.succ_mul]; exact ih.mul h
theorem sum2 {ι : Type} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, diagonalEqualizer T (f i) D B) :
    diagonalEqualizer T (∑ i ∈ s, f i) D (s.card * B) :=
  ⟨sum_mem fun i hi => (h i hi).1, fun φ ρ h1 h2 => by
    rw [val_sum12 φ s fun i hi => (h i hi).mem_adjoin, mul_assoc, ← nsmul_eq_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i hi => (h i hi).2 φ ρ h1 h2)⟩
theorem abelianProd {ι : Type} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, diagonalEqualizer T (f i) D B) :
    diagonalEqualizer T (∏ i ∈ s, f i) (s.card * D) (B ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one2
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ', Nat.succ_mul, add_comm]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
theorem comp {τ : Type} {f : MvPolynomial τ ℤ} {x : τ → L} {E : ℕ} {W : ℝ} (h : HasPermutationExpansion f D B) (hW : 1 ≤ W)
    (hx : ∀ i, diagonalEqualizer T (x i) E W) : diagonalEqualizer T (aeval x f) (E * D) (B * W ^ D) :=
  ⟨aeval_mem _ (fun i => (hx i).1) f, fun φ ρ h1 h2 => by
    have := h (fun i => val φ (x i)) (W * ρ ^ E) (one_le_mul_of_one_le_of_one_le hW (one_le_pow₀ h1))
      fun i => (hx i).2 φ ρ h1 h2
    rw [mul_pow, ← pow_mul, ← mul_assoc] at this
    rw [val_aeval6 φ fun i => (hx i).mem_adjoin]
    exact this⟩
theorem doubleCoverPoly {f : MvPolynomial σ ℤ} (h : HasPermutationExpansion f D B) : diagonalEqualizer T (aeval T f) D B := by
  simpa using comp h le_rfl (coord3 (T := T))
theorem map (h : diagonalEqualizer T a D B) (g : L →+* L) (hg : ∀ i, g (T i) = T i) : diagonalEqualizer T (g a) D B := by
  refine ⟨integral_hull_map g hg h.1, fun φ ρ h1 h2 => ?_⟩
  have e : ∀ b ∈ integralClosureSubring T, val (φ.comp (g.restrict (integralClosureSubring T) (integralClosureSubring T) fun x hx => rational_hull_map g hg hx)) b = val φ (g b) :=
    fun b hb => by rw [val_of_cleared_denominator _ hb, val_of_cleared_denominator _ (rational_hull_map g hg hb)]; rfl
  rw [← e a h.mem_adjoin]
  exact h.2 _ ρ h1 fun i => by rw [e _ (var_mem_rational_hull T i), hg]; exact h2 i
end diagonalEqualizer

section
variable [CharZero L] {T : σ → L}
theorem var_mem_adjoin (T : σ → L) (i : σ) : T i ∈ baseKernel T := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
theorem alg_equiv_fixes_var (g : L ≃ₐ[baseKernel T] L) (i : σ) : g (T i) = T i := g.commutes ⟨T i, var_mem_adjoin T i⟩
theorem diagonalEqualizer.isAut_unipotent_real {a : L} {D : ℕ} {B : ℝ} (h : diagonalEqualizer T a D B) (g : L ≃ₐ[baseKernel T] L) : diagonalEqualizer T (g a) D B :=
  h.map (g : L →+* L) (alg_equiv_fixes_var g)
theorem eval_hom_injective (h : AlgebraicIndependent ℚ T) : Function.Injective (intPolyEval T) :=
  algebraicIndependent_iff_injective_aeval.1 (h.restrictScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int)
end

end Siegel2.FrobeniusProjectiveFiltration
