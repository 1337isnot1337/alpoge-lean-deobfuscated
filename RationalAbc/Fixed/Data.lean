import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.RingTheory.Coprime.Lemmas
import RationalAbc.Fixed.Choices

/-!
# Carrying rational data through the stage system

There are three kinds of vertex. At the origin all coordinates vanish.
A stage vertex carries the given rational point and its specified factors.
A grid vertex carries an integer point, together with the values of the
relations at that point. Its denominator exponents are all zero.

The two tasks are independent. Before choosing p, check the height,
weight and divisibility restrictions on these data. Once p is available,
show how each compatible representative z induces representatives at
all the vertices, and prove the relations vanish at z modulo pⁿ.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open MvPolynomial
open RationalAbcReading.UniformTransfer

noncomputable section

namespace RationalAbcReading.Preliminary

-- Project 11 · P.M09895 · lines 86–103
section Expanded
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
open Classical in
def expandedPoint (n : ℕ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    Vertex ι s (fullGrid ι n s k) → Slot ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => eval z (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => (g m : ℤ)
    | .inr (.inl c) => eval (fun m => (g m : ℤ)) (ρ c)
    | .inr (.inr (.inl (j, f))) => eval (fun m => (g m : ℤ)) (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then (g m : ℤ) else 0
    | .inr (.inr (.inr (.inr _))) => 0
end Expanded

-- Project 11 · P.M58491 · lines 9–36
section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {s k : ℕ}

-- Grid vertices evaluate the relations on the grid. At stage vertices
-- the relation slots are zero.
open Classical in
def expandedNumerator (n : ℕ) (y : ι → ℤ) (w : ℕ → φ → ℤ) (ρ : κ → MvPolynomial ι ℤ)
    (pl : ℕ → φ → ι) : Vertex ι s (fullGrid ι n s k) → Slot ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => w j f
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l =>
    expandedPoint (s := s) (k := k) n 0 ρ (fun j f => X (pl j f)) (.inr (.inr (i, g))) l

-- At a stage the copy indexed by j is present precisely when j ≤ i.
open Classical in
def expandedExponent (n : ℕ) (e : ι → ℕ) (pl : ℕ → φ → ι) :
    Vertex ι s (fullGrid ι n s k) → Slot ι κ φ s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => e (pl j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0

end

-- Project 11 · P.M87160 · lines 29–30
def CongruentPoints (p n : ℕ) {V L : Type} (y y' : V → L → ℤ) : Prop :=
    ∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ n]

-- Project 11 · P.M56978 · lines 8–77
-- Multiply a monomial by one common denominator q^D. The exponent D
-- is chosen large enough for every monomial in the support.
private theorem clear_monomial {ι R : Type} [Fintype ι] [CommMonoid R] (q : R)
    (e d : ι → ℕ) (x : ι → R) (D : ℕ) (hD : ∑ i, e i * d i ≤ D) :
    q ^ D * ∏ i, x i ^ d i = q ^ (D - ∑ i, e i * d i) * ∏ i, (q ^ e i * x i) ^ d i := by
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hD]

private theorem relation_dvd_eval {ι : Type} [Finite ι] (n q p : ℕ) (hp : p.Prime)
    (hpq : ¬ (p : ℤ) ∣ q) (y z : ι → ℤ) (e : ι → ℕ) (P : MvPolynomial ι ℤ)
    (hP : aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) P = 0)
    (hz : ∀ l, (q : ℤ) ^ e l * z l ≡ y l [ZMOD (p : ℤ) ^ n]) : (p : ℤ) ^ n ∣ eval z P := by
  have := Fintype.ofFinite ι
  have hq_ne : (q : ℚ) ≠ 0 := by
    exact_mod_cast fun h : q = 0 => hpq (by simp [h])
  set D : ℕ := P.support.sup fun d => ∑ i, e i * d i
  have hD : ∀ d ∈ P.support, ∑ i, e i * d i ≤ D :=
    fun d hd => Finset.le_sup (f := fun d : ι →₀ ℕ => ∑ i, e i * d i) hd
  set N : ℤ := ∑ d ∈ P.support, P.coeff d * ((q : ℤ) ^ (D - ∑ i, e i * d i) * ∏ i, y i ^ d i)
    with hN
  -- The integer N is q^D times the rational evaluation, hence zero.
  have hN_zero : N = 0 := by
    have h : (N : ℚ) = (q : ℚ) ^ D * aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) P := by
      rw [aeval_def, eval₂_eq', Finset.mul_sum, hN]
      push_cast
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [algebraMap_int_eq, eq_intCast, mul_left_comm ((q : ℚ) ^ D),
        clear_monomial (q : ℚ) e d _ D (hD d hd)]
      simp only [mul_div_cancel₀ _ (pow_ne_zero _ hq_ne)]
    have h0 : (N : ℚ) = 0 := by rw [h, hP, mul_zero]
    exact_mod_cast h0
  -- Compare the same integer to q^D times the evaluation at z.
  have hcong : (q : ℤ) ^ D * eval z P ≡ N [ZMOD (p : ℤ) ^ n] := by
    rw [eval_eq', Finset.mul_sum, hN]
    refine Int.ModEq.sum fun d hd => ?_
    rw [mul_left_comm ((q : ℤ) ^ D), clear_monomial (q : ℤ) e d z D (hD d hd)]
    exact ((Int.ModEq.prod fun i _ => (hz i).pow (d i)).mul_left _).mul_left _
  have hcop : IsCoprime ((p : ℤ) ^ n) ((q : ℤ) ^ D) := by
    refine IsCoprime.pow ?_
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact (Nat.Prime.coprime_iff_not_dvd hp).mpr fun h => hpq (Int.natCast_dvd_natCast.mpr h)
  rw [hN_zero] at hcong
  exact hcop.dvd_of_dvd_mul_left (Int.modEq_zero_iff_dvd.mp hcong)

-- Lift the congruence one vertex at a time and record the divisibility
-- needed later for terminal vanishing.
theorem expanded_representative :
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (pl : ℕ → φ → ι)
      (w : ℕ → φ → ℤ) (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ)
      (q p : ℕ) (z : ι → ℤ),
      p.Prime → ¬ (p : ℤ) ∣ q →
      (∀ i, aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) (ρ i) = 0) →
      (∀ j < s, ∀ f, y (pl j f) = w j f) →
      CompatibleRepresentative q ((p : ℤ) ^ n) y e z →
      (∀ v, CompatibleRepresentative q ((p : ℤ) ^ n) (expandedNumerator (s := s) (k := k) n y w ρ pl v)
          (expandedExponent (s := s) (k := k) n e pl v)
          (expandedPoint (s := s) (k := k) n z ρ (fun j f => X (pl j f)) v)) ∧
        ∀ c, (p : ℤ) ^ n ∣ eval z (ρ c) := by
  intro ι κ φ _ _ _ n s k pl w y e ρ q p z hp hpq hρ hw hz
  refine ⟨fun v => ?_, fun c => relation_dvd_eval n q p hp hpq y z e (ρ c) (hρ c) hz⟩
  intro l
  rcases v with _ | i | ⟨i, g⟩
  · simp [expandedNumerator, expandedExponent, expandedPoint]
  · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact hz m
    · simp [expandedNumerator, expandedExponent, expandedPoint]
    · simp only [expandedNumerator, expandedExponent, expandedPoint, eval_X]
      rw [← hw j j.isLt f]
      exact hz _
    · simp only [expandedNumerator, expandedExponent, expandedPoint]
      split_ifs
      · exact hz m
      · simp
    · simp [expandedNumerator, expandedExponent, expandedPoint]
  · simp only [expandedNumerator, expandedExponent, pow_zero, one_mul]
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _ <;> simp [expandedPoint]

-- Project 11 · P.M87160 · lines 42–45
def EvaluationBound : Prop :=
    ∀ (ι : Type) [Fintype ι] (k Q B : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) (x : ι → ℕ),
  Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) → PolynomialBound k Q J F →
  integerLogHeight (eval (fun m => (x m : ℤ)) F) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))

-- Project 11 · P.M35500 · lines 13–78
private lemma coeff_le_exp {Q : ℕ} {J : ℝ} {c : ℤ} (hQ : 0 < Q)
    (h : Q * integerLogHeight c ≤ J) : |(c : ℝ)| ≤ Real.exp (J / Q) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  calc |(c : ℝ)| ≤ max 1 |(c : ℝ)| := le_max_right _ _
    _ = Real.exp (integerLogHeight c) := (Real.exp_log (lt_max_of_lt_left one_pos)).symm
    _ ≤ Real.exp (J / Q) := Real.exp_le_exp.2 <| (le_div_iff₀ hQ').2 (by linarith)

-- Each exponent is at most k. Embed the support into a product of
-- intervals of size k + 1, with at most k factors.
private lemma support_card_le {ι : Type} [Fintype ι] {k : ℕ} (F : MvPolynomial ι ℤ)
    (hι : Fintype.card ι ≤ k) (hsum : ∀ d ∈ F.support, ∑ i, d i ≤ k) :
    F.support.card ≤ (k + 1) ^ k := by
  classical
  calc F.support.card ≤ (Fintype.piFinset fun _ : ι => Finset.range (k + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun d => ⇑d) (fun d hd => ?_)
          (fun a _ b _ h => DFunLike.coe_injective h)
        simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]
        exact fun i => (Finset.single_le_sum (fun j _ => Nat.zero_le (d j))
          (Finset.mem_univ i)).trans (hsum d hd)
    _ = (k + 1) ^ Fintype.card ι := by simp
    _ ≤ (k + 1) ^ k := Nat.pow_le_pow_right k.succ_pos hι

-- The logarithm of the evaluation is bounded by the coefficient
-- allowance J/Q plus a term depending only on the grid and k.
theorem evaluation_bound : EvaluationBound := by
  intro ι _ k Q B J F x hι hQ hx ⟨hdegree, hc⟩
  have hJ : 0 ≤ J := (mul_nonneg (Nat.cast_nonneg _) (integerLogHeight_nonneg _)).trans (hc 0)
  have hbase : 1 ≤ ((B : ℝ) + 2) * (k + 1) :=
    one_le_mul_of_one_le_of_one_le (by linarith [B.cast_nonneg (α := ℝ)])
      (by linarith [k.cast_nonneg (α := ℝ)])
  have hsum : ∀ d ∈ F.support, ∑ i, d i ≤ k := fun d hd => by
    simpa [Finsupp.sum_fintype] using (le_totalDegree hd).trans hdegree
  have hmono : ∀ d ∈ F.support, ∏ i, (x i : ℝ) ^ d i ≤ ((B : ℝ) + 1) ^ k := fun d hd =>
    calc ∏ i, (x i : ℝ) ^ d i ≤ ∏ i, ((B : ℝ) + 1) ^ d i := by
          gcongr with i
          exact (Nat.cast_le.2 (hx i)).trans (le_add_of_nonneg_right zero_le_one)
      _ = ((B : ℝ) + 1) ^ ∑ i, d i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ ((B : ℝ) + 1) ^ k := pow_le_pow_right₀ (by simp) (hsum d hd)
  have heval : |((eval (fun m => (x m : ℤ)) F : ℤ) : ℝ)|
      ≤ (((B : ℝ) + 2) * (k + 1)) ^ (k + 1) * Real.exp (J / Q) := by
    rw [eval_eq']
    push_cast
    calc |∑ d ∈ F.support, (F.coeff d : ℝ) * ∏ i, (x i : ℝ) ^ d i|
        ≤ ∑ d ∈ F.support, |(F.coeff d : ℝ) * ∏ i, (x i : ℝ) ^ d i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ F.support, Real.exp (J / Q) * ((B : ℝ) + 1) ^ k := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [abs_mul, abs_of_nonneg (a := ∏ i, (x i : ℝ) ^ d i) (by positivity)]
          exact mul_le_mul (coeff_le_exp hQ (hc d)) (hmono d hd) (by positivity)
            (Real.exp_pos _).le
      _ = F.support.card * (((B : ℝ) + 1) ^ k * Real.exp (J / Q)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm (Real.exp _)]
      _ ≤ ((k : ℝ) + 1) ^ k * (((B : ℝ) + 1) ^ k * Real.exp (J / Q)) := by
          gcongr
          exact_mod_cast support_card_le F hι hsum
      _ ≤ (((B : ℝ) + 2) * (k + 1)) ^ (k + 1) * Real.exp (J / Q) := by
          rw [← mul_assoc, ← mul_pow, mul_comm ((k : ℝ) + 1)]
          gcongr
          calc (((B : ℝ) + 1) * (k + 1)) ^ k ≤ (((B : ℝ) + 2) * (k + 1)) ^ k := by
                gcongr; linarith
            _ ≤ (((B : ℝ) + 2) * (k + 1)) ^ (k + 1) := pow_le_pow_right₀ hbase k.le_succ
  have hM : 1 ≤ (((B : ℝ) + 2) * (k + 1)) ^ (k + 1) * Real.exp (J / Q) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hbase) (Real.one_le_exp (by positivity))
  calc integerLogHeight (eval (fun m => (x m : ℤ)) F)
      ≤ Real.log ((((B : ℝ) + 2) * (k + 1)) ^ (k + 1) * Real.exp (J / Q)) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hM heval)
    _ = J / Q + (k + 1) * Real.log ((B + 2) * (k + 1)) := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
        push_cast
        ring

-- Project 11 · P.M14468 · lines 6–57
-- The upward shift of the variable weights covers the loss of 1/R.
theorem exponent_bound {a τ t e R J : ℝ} (hJ : 0 ≤ J) (ha : a ≤ τ * J)
    (ht : τ + e ≤ t) (he : 1 / R ≤ e) :
    a ≤ (t - 1 / R) * J :=
  ha.trans (mul_le_mul_of_nonneg_right (by linarith) hJ)

theorem quarter_bound {a t R J : ℝ} (ht : t = 1) (hJ : 0 ≤ J) (ha : a ≤ J / 4)
    (hR : 24 ≤ R) :
    a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 3 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  nlinarith [mul_le_mul_of_nonneg_right h1 hJ]

theorem twice_quarter_bound {a t R J : ℝ} (ht : t = 1) (hJ : 0 ≤ J)
    (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    2 * a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  nlinarith [mul_le_mul_of_nonneg_right h1 hJ]

theorem zero_height_bound {Q J : ℝ} (hJ : 0 ≤ J) : Q * integerLogHeight 0 ≤ J := by
  rwa [show integerLogHeight 0 = 0 by simp [integerLogHeight], mul_zero]

theorem grid_height_bound {a L Q R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ L) (hL : L + 2 ≤ e * R)
    (he : e ≤ 1 / 12) (hR : 0 < R) (hJ : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h1 : L ≤ R := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left (ha.trans h1) hQ]

-- The relation slots on the grid use both parts of the evaluation bound.
theorem evaluation_height_bound {a L Q Q' R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ J / Q' + L)
    (hQ' : (Q + 1) * R ≤ Q') (hR : 24 ≤ R) (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12)
    (hJ : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have hsize_pos : 0 < R := by linarith
  have hJ_nonneg : 0 ≤ J := by nlinarith
  have hQ'_pos : 0 < Q' := by nlinarith
  have h1 : Q * (J / Q') ≤ J / R := by
    rw [mul_div_assoc', div_le_div_iff₀ hQ'_pos hsize_pos]
    nlinarith [mul_le_mul_of_nonneg_left hQ' hJ_nonneg]
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left hJ_nonneg (by norm_num) hR
  have h3 : L ≤ R / 12 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hQ, mul_le_mul_of_nonneg_left ha hQ]

theorem height_of_grid_coordinate (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    integerLogHeight (a : ℤ) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have hreal : (a : ℝ) ≤ B := by exact_mod_cast h
  have h1 : (1 : ℝ) ≤ ((B : ℝ) + 2) * (k + 1) := by
    nlinarith [(B.cast_nonneg : (0 : ℝ) ≤ B), (k.cast_nonneg : (0 : ℝ) ≤ k)]
  have hmax : max 1 |((a : ℤ) : ℝ)| ≤ ((B : ℝ) + 2) * (k + 1) := by
    refine max_le h1 ?_
    rw [Int.cast_natCast, abs_of_nonneg a.cast_nonneg]
    nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have h2 : integerLogHeight (a : ℤ) ≤ Real.log (((B : ℝ) + 2) * (k + 1)) :=
    Real.log_le_log (one_pos.trans_le (le_max_left _ _)) hmax
  nlinarith [Real.log_nonneg h1, (k.cast_nonneg : (0 : ℝ) ≤ k)]

variable [Parameters]

-- Project 11 · P.M59922 · lines 10–24
theorem size_and_loss_bounds {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
    (hL : LocalBounds ι κ φ n s k) (hk : 1 ≤ k) :
    (24 : ℝ) ≤ Parameters.sz k ∧ 2 / (Parameters.sz k : ℝ) ≤ lossRate k / k ∧ lossRate k /
        k ≤ 1 / 12 ∧
    (k + 1 : ℝ) * Real.log ((recursiveGridSize (Fintype.card ι) n k s + 2) *
        (k + 1)) + 2 ≤ lossRate k / k * Parameters.sz k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hcube : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk'
  have he : lossRate k / k = 1 / (12 * (k : ℝ) ^ 3) := by unfold lossRate; ring
  have hpos : (0 : ℝ) < 12 * (k : ℝ) ^ 3 := by positivity
  have hsize : 24 * (k : ℝ) ^ 3 ≤ Parameters.sz k :=
      by exact_mod_cast (show 24 * k ^ 3 ≤ Parameters.sz k by have := Parameters.size_lower k; omega)
  refine ⟨by nlinarith, ?_, ?_, hL.log⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith

-- Project 11 · P.M65210 · lines 174–192
def Admissibility : Prop := EvaluationBound → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k →
      LocalBounds ι κ φ n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ)
      (M : ℤ) (q : ℕ)
    (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (x : Choices ι φ s k),
    (((Q + 1) * Parameters.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ integerLogHeight (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f'))) →
    ¬ (q : ℤ) ∣ M →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * Parameters.sz k : ℕ) : ℝ) * (integerLogHeight
        (y l) - e l * Real.log q) ≤ J) →
    (∀ i, PolynomialBound k ((Q + 1) * Parameters.sz k) J (ρ i)) → (∀ j < s, ∀ f, y (pl j f) = w j f) →
        Approximates x g τ γ →
    AdmissibleData (stageSystem ι κ φ n s k x) Q J q (expandedNumerator (s := s) (k := k) n y w
        ρ pl) (expandedExponent (s := s) (k := k) n e pl)

-- Project 11 · P.M40343 · lines 12–172
-- If a is negative the new penalty still gives a nonpositive left side.
-- Keep the archive’s unused parameter instance for the type comparison.
set_option linter.unusedSectionVars false in
private theorem weaken_penalty {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (hJ : 0 ≤ J)
    (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith

-- Check all five fields of AdmissibleData. In particular, each factor
-- is coprime to the others and cannot be divisible by q, since it divides M.
theorem expanded_admissibility : Admissibility := by
  intro hEval ι κ φ _ _ _ n s k c1 c2 hφ hn hnk hbounds Q J pl w g τ γ M q y e ρ x hJ hτ hw
      hqM hy hρ
      hfactor hA
  have hk : 1 ≤ k := by omega
  obtain ⟨hsize, hratio, hloss_le, hL⟩ := size_and_loss_bounds hbounds hk
  have hsize_pos : (0 : ℝ) < Parameters.sz k := by linarith
  have hJ' : ((Q : ℝ) + 1) * (Parameters.sz k : ℝ) ≤ J := by exact_mod_cast hJ
  have hQ_nonneg : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hsize_le : (Parameters.sz k : ℝ) ≤ J := by nlinarith
  have hJ_pos : (0 : ℝ) < J := by linarith
  have hJ_nonneg : (0 : ℝ) ≤ J := hJ_pos.le
  have he1 : 1 / (Parameters.sz k : ℝ) ≤ lossRate k / k := by
    have : 1 / (Parameters.sz k : ℝ) ≤ 2 / (Parameters.sz k : ℝ) := by gcongr; norm_num
    linarith
  have hcast : ((Q : ℝ) + 1) * (Parameters.sz k : ℝ) ≤ (((Q + 1) * Parameters.sz k : ℕ) : ℝ) :=
      by push_cast; exact le_rfl
  have hQQ' : (Q : ℝ) ≤ (((Q + 1) * Parameters.sz k : ℕ) : ℝ) := by nlinarith
  have hpenalty_pos : 0 < (Q + 1) * Parameters.sz k := Nat.mul_pos (Nat.succ_pos Q)
      (by have := Parameters.size_lower k; omega)
  have htau_nonneg : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  obtain ⟨-, hA2, -⟩ := hA
  have hvar_lower : ∀ m, 1 / (Parameters.sz k : ℝ) ≤ (variableWeight x m : ℝ) := fun m =>
      by linarith [(hA2 m).1, htau_nonneg m]
  have htT : ∀ l, 1 / (Parameters.sz k : ℝ) ≤ (slotWeight (κ := κ) x l : ℝ) := by
    have h1 : 1 / (Parameters.sz k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_one, div_le_one hsize_pos]; linarith
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact hvar_lower m
    · exact h1
    · exact h1
    · exact hvar_lower m
    · exact h1
  have hgp : ∀ (gp : ι → Fin (fullGrid ι n s k + 1)) m, ((gp m : ℕ)) ≤
      recursiveGridSize (Fintype.card ι) n k s :=
    fun gp m => Nat.lt_succ_iff.mp (gp m).isLt
  have hy_weakened : ∀ l, (Q : ℝ) * (integerLogHeight (y l) - e l * Real.log q) ≤ J := fun l =>
    weaken_penalty hQ_nonneg hQQ' hJ_nonneg (hy l).2
  have hzero : ∀ l : Slot ι κ φ s, ((0 : ℕ) : ℝ) * Real.log q ≤
      ((slotWeight (κ := κ) x l : ℝ) - 1 /
      (Parameters.sz k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) hJ_nonneg
  have hs0 : ∀ a : ℤ, (Q : ℝ) * integerLogHeight a ≤ J → (Q : ℝ) * (integerLogHeight a - ((0 : ℕ) : ℝ) * Real.log q) ≤ J := fun a h =>
      by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have hfactor_exp : ∀ (j : Fin s) (f : φ), (e (pl j f) : ℝ) * Real.log q ≤ J / 4 := fun j f => by
    have h1 := (hy (pl j f)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j f)).2 hJ_nonneg
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    -- Split the height test by vertex and slot.
    change ((expandedExponent (κ := κ) (s := s) (k := k) n e pl v l : ℕ) :
        ℝ) * Real.log q ≤
        ((slotWeight (κ := κ) x l : ℝ) - 1 / (Parameters.sz k : ℝ)) * J ∧
      (Q : ℝ) * (integerLogHeight (expandedNumerator (s := s) (k := k) n y w ρ pl v l) -
        ((expandedExponent (κ := κ) (s := s) (k := k) n e pl v l : ℕ) :
            ℝ) * Real.log q) ≤ J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact ⟨hzero _, hs0 _ (zero_height_bound hJ_nonneg)⟩
    · exact ⟨hzero _, hs0 _ (zero_height_bound hJ_nonneg)⟩
    · exact ⟨hzero _, hs0 _ (zero_height_bound hJ_nonneg)⟩
    · exact ⟨hzero _, hs0 _ (zero_height_bound hJ_nonneg)⟩
    · exact ⟨hzero _, hs0 _ (zero_height_bound hJ_nonneg)⟩
    · exact ⟨exponent_bound hJ_nonneg (hy m).1 (hA2 m).1 he1, hy_weakened m⟩
    · exact ⟨hzero _, hs0 _ (zero_height_bound hJ_nonneg)⟩
    · refine ⟨quarter_bound NNReal.coe_one hJ_nonneg (hfactor_exp j f) hsize, ?_⟩
      have h := hy_weakened (pl j f)
      rw [hfactor j j.2 f] at h
      exact h
    · by_cases hji : j ≤ i
      · have heval : expandedNumerator (s := s) (k := k) n y w ρ pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) = y m :=
          ite_eq_left hji
        have hexp : expandedExponent (κ := κ) (s := s) (k := k) n e pl
            (.inr (.inl i)) (.inr (.inr (.inr (.inl
            (j, m))))) =
            e m := ite_eq_left hji
        rw [heval, hexp]; exact ⟨exponent_bound hJ_nonneg (hy m).1 (hA2 m).1 he1, hy_weakened m⟩
      · have heval : expandedNumerator (s := s) (k := k) n y w ρ pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          ite_eq_right hji
        have hexp : expandedExponent (κ := κ) (s := s) (k := k) n e pl
            (.inr (.inl i)) (.inr (.inr (.inr (.inl
            (j, m))))) =
            0 := ite_eq_right hji
        rw [heval, hexp]; exact ⟨hzero _, hs0 _ (zero_height_bound hJ_nonneg)⟩
    · exact ⟨hzero _, hs0 _ (zero_height_bound hJ_nonneg)⟩
    -- At grid vertices the variables and their copies are bounded by
    -- the grid. Relation slots use the polynomial evaluation bound.
    · exact ⟨hzero _, hs0 _ (grid_height_bound hQ_nonneg
          (height_of_grid_coordinate k (hgp gp m)) hL hloss_le hsize_pos hJ')⟩
    · exact ⟨hzero _, hs0 _ (evaluation_height_bound hQ_nonneg
          (hEval ι k _ (recursiveGridSize (Fintype.card ι) n k s) J (ρ c)
          (fun m =>
        (gp m : ℕ)) c1
        hpenalty_pos (hgp gp) (hρ c)) hcast hsize hL hloss_le hJ')⟩
    · have heval : expandedNumerator (s := s) (k := k) n y w ρ pl
          (.inr (.inr (i, gp))) (.inr (.inr (.inl (j, f)))) =
          ((gp (pl j f) : ℕ) : ℤ) := by
        show eval (fun m => ((gp m : ℕ) : ℤ)) (X (pl j f) : MvPolynomial ι ℤ) = _
        rw [MvPolynomial.eval_X]
      rw [heval]
      exact ⟨hzero _, hs0 _ (grid_height_bound hQ_nonneg
          (height_of_grid_coordinate k (hgp gp _)) hL hloss_le hsize_pos hJ')⟩
    · by_cases hji : j ≤ i
      · have heval : expandedNumerator (s := s) (k := k) n y w ρ pl
            (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl
          (j, m))))) =
            ((gp m : ℕ) : ℤ) := ite_eq_left hji
        rw [heval]; exact ⟨hzero _, hs0 _ (grid_height_bound hQ_nonneg
            (height_of_grid_coordinate k (hgp gp m)) hL hloss_le hsize_pos hJ')⟩
      · have heval : expandedNumerator (s := s) (k := k) n y w ρ pl
            (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl
          (j, m))))) =
            0 := ite_eq_right hji
        rw [heval]; exact ⟨hzero _, hs0 _ (zero_height_bound hJ_nonneg)⟩
    · exact ⟨hzero _, hs0 _ (zero_height_bound hJ_nonneg)⟩
  -- Small vertices have no denominator.
  · intro v hsmall
    rcases v with _ | i | ⟨i, gp⟩
    · funext l; rfl
    · exact absurd rfl (hsmall i)
    · funext l; rfl
  -- Inactive slots have zero numerator at the stage in question.
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change restrictedWeight κ x i l = slotWeight (κ := κ) x l ∨
      (restrictedWeight κ x i l = 0 ∧ expandedNumerator (s := s) (k := k) n y w ρ pl
          (.inr (.inl i)) l = 0)
    unfold restrictedWeight
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [activeSlots]) hl
      · exact absurd (by simp [activeSlots]) hl
      · exact absurd (by simp [activeSlots]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [activeSlots, h])
        exact ite_eq_right hji
      · exact absurd (by simp [activeSlots]) hl
  -- Selected factors form a sublist with no repeated indices.
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, ?_⟩
    · intro pf hpf
      obtain ⟨f, -, rfl⟩ := List.mem_map.1 hpf
      obtain ⟨-, hw0, hdiv, hheight⟩ := (hw i i.2).1 f
      change 0 < w i f ∧ ¬ (q : ℤ) ∣ w i f ∧ 2 * integerLogHeight (w i f) ≤ (((1 : ℝ≥0) : ℝ) - 1 /
          (Parameters.sz k : ℝ)) * J
      exact ⟨hw0, fun hq => hqM (hq.trans hdiv),
          twice_quarter_bound NNReal.coe_one hJ_nonneg hheight hsize⟩
    · refine List.pairwise_map.2 ?_
      exact List.Pairwise.imp (fun hab => (hw i i.2).2 hab) (List.Nodup.filter _
          (Finset.nodup_toList _))

end RationalAbcReading.Preliminary
