/- Reading edition
P.M18932 · Large prime squares in boxes: from n to n + 1 variables

The statement T(n) concerns integer polynomials F in n variables that are squarefree over ℚ,
with total degree at most e and all coefficients at most H in absolute value. For natural
numbers a and b, let z(n, e, H, a, b) be the explicit cutoff, and let X be at least an explicit
threshold. Then in every box B in [−X, X]^n with side lengths at least X^(1/(a + 1)), at most
|B| / (b + 1) points x have p² ∣ F(x) for some prime p > z. The numbers a and b may be zero.

The module proves that T(n) implies T(n + 1). Besides T(n) it assumes four statements: the
estimate of P.M65829, a bound for common prime divisors, and two facts about F. The thresholds
for X depend on the constants C of the height bound behind P.M65829.

Write x = (t, y), where t is the first coordinate and y has n coordinates. The two facts about F
come with explicit bounds for degrees and coefficients.

  F = c(y) F₁(t, y), where c and F₁ are squarefree and coprime over ℚ, and F₁ has no nonconstant
    factor over ℚ that depends on y alone. P.M71127 proves this from the bound for factors in
    P.M17744.
  U F₁ + V ∂F₁/∂t = D(y) for integer polynomials U, V and a nonzero D. Moreover ℓ D is coprime
    to F₁ over ℚ, where ℓ(y) is the leading coefficient of F₁ as a polynomial in t. P.M49527
    proves this from the bound for products in P.M66713.

Suppose that p² ∣ F(x) and p > z. One of four things happens (lines 413–444).

  1. p² ∣ c(y). Here T(n) applies to c, with a larger bound than H for the coefficients
     (lines 235–259).
  2. p divides both c(y) and F₁(x).
  3. p divides both ℓ(y) D(y) and F₁(x).
  4. p² ∣ F₁(x) and p ∤ ℓ(y) D(y).

In cases 2 and 3 the prime p divides the values of two polynomials that are coprime over ℚ. For
this situation the hypothesis EffectiveCommonPrimeSieve bounds the number of points by
E |B| / z, for z ≥ 1 and X above a threshold that depends on z. The number E does not depend on
z (lines 260–276).

In case 4 fix y and look at f(t) = F₁(t, y), a polynomial in one variable (lines 277–376). If
ℓ(y) D(y) = 0, the case is empty. Otherwise f has leading coefficient ℓ(y), and the second fact
becomes U f + V f' = D(y) with y fixed. Let K bound the absolute values of the coefficients of
F₁. As y lies in the box, its coordinates are at most X in absolute value, and the coefficients
of f are at most (e + 1)^n K X^e. The threshold gives (e + 1)^n K ≤ X, so this is at most
X^(e + 1) ≤ (X + 1)^(e + 1) (lines 221–224 and 315–323). P.M65829, applied with X + 1 in place
of X, allows coefficients of that size and bounds the number of t. The side of B in the
direction t has length at least X^(1/(a + 1)), so it contains at least
X^(1/(a + 1)) + 1 ≥ (X + 1)^(1/(a + 1)) integers, as P.M65829 requires (lines 185–189 and
356–360). Summing over y gives the bound for B (lines 377–396).

Each case has at most |B| / (4(b + 1)) points, so together there are at most |B| / (b + 1). For
this reason cases 1 and 4 are applied with 4b + 3 in place of b, since (4b + 3) + 1 = 4(b + 1).
The cutoff z for n + 1 variables is the sum of the four numbers that the cases need
(lines 203–217).

P.M02344 proves T(0), and P.M25550 carries out the induction. P.M37003 uses T(n).
-/

module
public import P.Consequences.E.EffectivePolynomialSieveStatements

@[expose] public section

noncomputable section

namespace ArithmeticResults.PolynomialSieveBounds

open Polynomial Finset

variable {n : ℕ}

private theorem card_box_eq_head_mul_tail2 (a b : Fin (n + 1) → ℤ) :
    #(Icc a b) = #(Icc (a 0) (b 0)) * #(Icc (Fin.tail a) (Fin.tail b)) := by
  simp only [Pi.card_Icc, Fin.prod_univ_succ, Fin.tail]

open Classical in
private theorem card_box_filter_le_sum_fibres2 (a b : Fin (n + 1) → ℤ) (P : ℤ → (Fin n → ℤ) → Prop) :
    #{x ∈ Icc a b | P (x 0) (Fin.tail x)} ≤
      ∑ y ∈ Icc (Fin.tail a) (Fin.tail b), #{t ∈ Icc (a 0) (b 0) | P t y} := by
  calc #{x ∈ Icc a b | P (x 0) (Fin.tail x)}
      ≤ #((Icc (Fin.tail a) (Fin.tail b)).biUnion fun y =>
          ({t ∈ Icc (a 0) (b 0) | P t y}).image fun t => (Fin.cons t y : Fin (n + 1) → ℤ)) := by
        apply card_le_card
        intro x hx
        rw [mem_filter, mem_Icc] at hx
        obtain ⟨⟨hax, hxb⟩, hP⟩ := hx
        rw [mem_biUnion]
        refine ⟨Fin.tail x, ?_, ?_⟩
        · rw [mem_Icc]
          exact ⟨fun i => hax i.succ, fun i => hxb i.succ⟩
        · rw [mem_image]
          refine ⟨x 0, ?_, Fin.cons_self_tail x⟩
          rw [mem_filter, mem_Icc]
          exact ⟨⟨hax 0, hxb 0⟩, hP⟩
    _ ≤ ∑ y ∈ Icc (Fin.tail a) (Fin.tail b),
          #(({t ∈ Icc (a 0) (b 0) | P t y}).image fun t => (Fin.cons t y : Fin (n + 1) → ℤ)) :=
        card_biUnion_le
    _ ≤ _ := sum_le_sum fun y _ => card_image_le

open Classical in
private theorem card_box_tail_filter_le (a b : Fin (n + 1) → ℤ) (Q : (Fin n → ℤ) → Prop) :
    #{x ∈ Icc a b | Q (Fin.tail x)} ≤
      #(Icc (a 0) (b 0)) * #{y ∈ Icc (Fin.tail a) (Fin.tail b) | Q y} := by
  calc #{x ∈ Icc a b | Q (Fin.tail x)}
      ≤ #(({y ∈ Icc (Fin.tail a) (Fin.tail b) | Q y}).biUnion fun y =>
          (Icc (a 0) (b 0)).image fun t => (Fin.cons t y : Fin (n + 1) → ℤ)) := by
        apply card_le_card
        intro x hx
        rw [mem_filter, mem_Icc] at hx
        obtain ⟨⟨hax, hxb⟩, hQ⟩ := hx
        rw [mem_biUnion]
        refine ⟨Fin.tail x, ?_, ?_⟩
        · rw [mem_filter, mem_Icc]
          exact ⟨⟨fun i => hax i.succ, fun i => hxb i.succ⟩, hQ⟩
        · rw [mem_image]
          exact ⟨x 0, mem_Icc.2 ⟨hax 0, hxb 0⟩, Fin.cons_self_tail x⟩
    _ ≤ ∑ y ∈ {y ∈ Icc (Fin.tail a) (Fin.tail b) | Q y},
          #((Icc (a 0) (b 0)).image fun t => (Fin.cons t y : Fin (n + 1) → ℤ)) :=
        card_biUnion_le
    _ ≤ ∑ y ∈ {y ∈ Icc (Fin.tail a) (Fin.tail b) | Q y}, #(Icc (a 0) (b 0)) :=
        sum_le_sum fun y _ => card_image_le
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

open Classical in
private theorem card_filter_le_sum_four {α : Type*} (s : Finset α) (P P₁ P₂ P₃ P₄ : α → Prop)
    (h : ∀ x ∈ s, P x → ((P₁ x ∨ P₂ x) ∨ P₃ x) ∨ P₄ x) :
    #{x ∈ s | P x} ≤ #{x ∈ s | P₁ x} + #{x ∈ s | P₂ x} + #{x ∈ s | P₃ x} + #{x ∈ s | P₄ x} := by
  calc #{x ∈ s | P x}
      ≤ #({x ∈ s | P₁ x} ∪ {x ∈ s | P₂ x} ∪ {x ∈ s | P₃ x} ∪ {x ∈ s | P₄ x}) := by
        apply card_le_card
        intro x hx
        rw [mem_filter] at hx
        simp only [mem_union, mem_filter]
        rcases h x hx.1 hx.2 with ((h | h) | h) | h
        · exact Or.inl (Or.inl (Or.inl ⟨hx.1, h⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hx.1, h⟩))
        · exact Or.inl (Or.inr ⟨hx.1, h⟩)
        · exact Or.inr ⟨hx.1, h⟩
    _ ≤ _ := by
      refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact card_union_le _ _

private theorem abs_eval_le_sum_abs_coeff_mul_pow5 (P : MvPolynomial (Fin n) ℤ) (y : Fin n → ℤ) {X : ℝ} (hX : 1 ≤ X)
    (hy : ∀ i, |(y i : ℝ)| ≤ X) :
    |(MvPolynomial.eval y P : ℝ)| ≤
      (∑ m ∈ P.support, |(P.coeff m : ℝ)|) * X ^ P.totalDegree := by
  rw [MvPolynomial.eval_eq', sum_mul]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  rw [abs_mul]
  gcongr
  rw [abs_prod]
  calc ∏ i, |(y i : ℝ) ^ m i| ≤ ∏ i, X ^ m i := by
        gcongr with i
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hy i) _
    _ = X ^ ∑ i, m i := by rw [prod_pow_eq_pow_sum]
    _ ≤ X ^ P.totalDegree := by
        apply pow_le_pow_right₀ hX
        have := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

private theorem card_support_le_of_total_degree_le7 (P : MvPolynomial (Fin n) ℤ) {e : ℕ} (hP : P.totalDegree ≤ e) :
    #P.support ≤ (e + 1) ^ n := by
  classical
  have hsub : P.support ⊆ (Fintype.piFinset fun _ : Fin n => range (e + 1)).image
      (Finsupp.equivFunOnFinite.symm) := by
    intro m hm
    rw [mem_image]
    refine ⟨⇑m, ?_, Finsupp.equivFunOnFinite_symm_coe m⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [mem_range]
    have h1 := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
    have h2 : m i ≤ ∑ j, m j := single_le_sum (fun j _ => Nat.zero_le (m j)) (mem_univ i)
    omega
  calc #P.support ≤ #((Fintype.piFinset fun _ : Fin n => range (e + 1)).image
        (Finsupp.equivFunOnFinite.symm)) := card_le_card hsub
    _ ≤ #(Fintype.piFinset fun _ : Fin n => range (e + 1)) := card_image_le
    _ = (e + 1) ^ n := by simp [Fintype.card_piFinset]

private theorem abs_eval_le_of_degree_height_bound (P : MvPolynomial (Fin n) ℤ) {e K : ℕ} (hP : DegreeHeightBound e K P)
    (y : Fin n → ℤ) {X : ℝ} (hX : 1 ≤ X) (hy : ∀ i, |(y i : ℝ)| ≤ X) :
    |(MvPolynomial.eval y P : ℝ)| ≤ ((e : ℝ) + 1) ^ n * K * X ^ e := by
  refine (abs_eval_le_sum_abs_coeff_mul_pow5 P y hX hy).trans ?_
  have hsum : ∑ m ∈ P.support, |(P.coeff m : ℝ)| ≤ #P.support * (K : ℝ) := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun m _ => ?_
    exact_mod_cast hP.2 m
  have hcard : (#P.support : ℝ) ≤ ((e : ℝ) + 1) ^ n := by
    exact_mod_cast card_support_le_of_total_degree_le7 P hP.1
  calc (∑ m ∈ P.support, |(P.coeff m : ℝ)|) * X ^ P.totalDegree
      ≤ (#P.support * (K : ℝ)) * X ^ e :=
        mul_le_mul hsum (pow_le_pow_right₀ hX hP.1) (by positivity) (by positivity)
    _ ≤ ((e : ℝ) + 1) ^ n * K * X ^ e := by gcongr

private theorem degree_height_bound_rename {σ τ : Type*} {f : σ → τ} (hf : Function.Injective f) {e K : ℕ}
    {P : MvPolynomial σ ℤ} (hP : DegreeHeightBound e K P) : DegreeHeightBound e K (MvPolynomial.rename f P) := by
  refine ⟨(MvPolynomial.totalDegree_rename_le f P).trans hP.1, fun s => ?_⟩
  by_cases h : (MvPolynomial.rename f P).coeff s = 0
  · rw [h, abs_zero]
    exact Int.natCast_nonneg K
  · obtain ⟨u, rfl, -⟩ := MvPolynomial.coeff_rename_ne_zero f P s h
    rw [MvPolynomial.coeff_rename_mapDomain f hf]
    exact hP.2 u

private theorem DegreeHeightBound.mono5 {σ : Type*} {e e' K K' : ℕ} {P : MvPolynomial σ ℤ}
    (hP : DegreeHeightBound e K P) (he : e ≤ e') (hK : K ≤ K') : DegreeHeightBound e' K' P :=
  ⟨hP.1.trans he, fun s => (hP.2 s).trans (by exact_mod_cast hK)⟩

private theorem degree_height_bound_fin_succ_coeff {e K : ℕ} {G : MvPolynomial (Fin (n + 1)) ℤ}
    (hG : DegreeHeightBound e K G) (i : ℕ) : DegreeHeightBound e K ((MvPolynomial.finSuccEquiv ℤ n G).coeff i) := by
  refine ⟨?_, fun m => ?_⟩
  · by_cases h : (MvPolynomial.finSuccEquiv ℤ n G).coeff i = 0
    · rw [h, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le e
    · have := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le G i h
      have := hG.1
      omega
  · rw [MvPolynomial.finSuccEquiv_coeff_coeff]
    exact hG.2 _

private theorem height_le_disc_height (e K : ℕ) : K ≤ scaledCoefficientBound2 n e K := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exact Nat.zero_le _
  unfold scaledCoefficientBound2 pairEliminationHeight
  have h1 : 1 ≤ (e + 1) ^ n := Nat.one_le_pow _ _ (Nat.succ_pos e)
  have h2 : 1 ≤ ((2 * e + 1) * (2 * e * e + 1) ^ n * (e + 1) * K) ^ (2 * e + 1) :=
    Nat.one_le_pow _ _ (by positivity)
  calc K = 1 * K * 1 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h2

private theorem summands_le_sum_four {A B C D z : ℕ} (h : z = A + B + C + D) :
    A ≤ z ∧ B ≤ z ∧ C ≤ z ∧ D ≤ z := by
  omega

private theorem summands_le_sum_six {A B C D E G z : ℕ} (h : z = A + B + C + D + E + G) :
    A ≤ z ∧ B ≤ z ∧ C ≤ z ∧ D ≤ z ∧ E ≤ z ∧ G ≤ z := by
  omega

private theorem rpow_add_one_le {X η : ℝ} (hX : 0 ≤ X) (hNonneg73 : 0 ≤ η) (hLeOne16 : η ≤ 1) :
    (X + 1) ^ η ≤ X ^ η + 1 := by
  have h := NNReal.coe_le_coe.2 (NNReal.rpow_add_le_add_rpow (Real.toNNReal X) 1 hNonneg73 hLeOne16)
  simpa only [NNReal.coe_rpow, NNReal.coe_add, Real.coe_toNNReal _ hX, NNReal.coe_one,
    Real.one_rpow] using h

theorem polynomial_box_sieve_induction : SquareTailStepFromSieveBounds := by
  classical
  intro C hCommonPrimes hOneVarTail hContent hDerivBezout n hInduction F hF e H hsize a b X hX lo hi hB
  obtain ⟨c, F₁, rfl, hc, hF₁, hcF, hprim, hFOneHeight, hsF⟩ := hContent n F e H hF hsize
  have hT : largeSquareBoxThreshold C (n + 1) e H a b =
      largeSquareBoxThreshold C n e (factorHeightBound (n + 1) e H) a (4 * b + 3) +
      commonPrimeSieveThreshold (n + 1) 2 e (factorHeightBound (n + 1) e H) a (largeSquarePrimeCutoff (n + 1) e H a b) +
      commonPrimeSieveThreshold (n + 1) 2 (discDegree e) (scaledCoefficientBound2 n e (factorHeightBound (n + 1) e H)) a
        (largeSquarePrimeCutoff (n + 1) e H a b) +
      goodPrimeSquareThreshold C e (e + 1) a (4 * b + 3) (largeSquarePrimeCutoff (n + 1) e H a b) +
      (e + 1) ^ (n + 1) * factorHeightBound (n + 1) e H + 2 := by
    rw [largeSquareBoxThreshold]
  have hL : largeSquarePrimeCutoff (n + 1) e H a b =
      largeSquarePrimeCutoff n e (factorHeightBound (n + 1) e H) a (4 * b + 3) +
      4 * (b + 1) * commonPrimeSieveConstant (n + 1) 2 e (factorHeightBound (n + 1) e H) a +
      4 * (b + 1) * commonPrimeSieveConstant (n + 1) 2 (discDegree e)
        (scaledCoefficientBound2 n e (factorHeightBound (n + 1) e H)) a +
      goodPrimeCutoff e (4 * b + 3) := by
    rw [largeSquarePrimeCutoff]
  unfold largePrimeSquareBoxCount
  obtain ⟨z, hz⟩ : ∃ z, largeSquarePrimeCutoff (n + 1) e H a b = z := ⟨_, rfl⟩
  obtain ⟨factorBound, hFactorBound⟩ : ∃ factorBound, factorHeightBound (n + 1) e H = factorBound := ⟨_, rfl⟩
  rw [hz] at hT hL ⊢
  rw [hFactorBound] at hT hL hFOneHeight hsF
  obtain ⟨U, V, D, -, hUV, hDF, hDBound⟩ := hDerivBezout n F₁ e factorBound hF₁ hprim hsF
  obtain ⟨hX₁, hX₂, hX₃, hXLarge, hXFifth, -⟩ := summands_le_sum_six hT
  obtain ⟨hz₁, hz₂, hzGe, hzBound9⟩ := summands_le_sum_four hL
  have hThresholdLeX : ∀ m : ℕ, m ≤ largeSquareBoxThreshold C (n + 1) e H a b → (m : ℝ) ≤ X :=
    fun m hm => le_trans (by exact_mod_cast hm) hX
  have hX2 : (2 : ℝ) ≤ X := hThresholdLeX 2 (by omega)
  have hScaledLeX : ((e : ℝ) + 1) ^ n * factorBound ≤ X := by
    have h : (e + 1) ^ n * factorBound ≤ largeSquareBoxThreshold C (n + 1) e H a b :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos e) (Nat.le_succ n))).trans hXFifth
    exact_mod_cast hThresholdLeX _ h
  have hOneLeCutoff : 1 ≤ goodPrimeCutoff e (4 * b + 3) := by
    unfold goodPrimeCutoff
    exact Nat.succ_le_of_lt (by positivity)
  have hOneLeZ : 1 ≤ z := hOneLeCutoff.trans hzBound9
  have hzpos : (0 : ℝ) < z := by exact_mod_cast hOneLeZ
  have hB0 : (0 : ℝ) ≤ #(Icc lo hi) := Nat.cast_nonneg _
  have hCastEq : (((4 * b + 3 : ℕ) : ℝ) + 1) = 4 * ((b : ℝ) + 1) := by push_cast; ring
  have hBc : (#(Icc lo hi) : ℝ) = #(Icc (lo 0) (hi 0)) * #(Icc (Fin.tail lo) (Fin.tail hi)) := by
    exact_mod_cast card_box_eq_head_mul_tail2 lo hi
  have hBt : IsAdmissibleBox2 X (1 / ((a : ℝ) + 1)) (Fin.tail lo) (Fin.tail hi) := fun i => hB i.succ
  have hS₁ : (#{x ∈ Icc lo hi | ∃ p : ℕ, p.Prime ∧ z < p ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.tail x) c} : ℝ) ≤
        #(Icc lo hi) / (4 * ((b : ℝ) + 1)) := by
    have h := hInduction c hc e factorBound hFOneHeight a (4 * b + 3) X (hThresholdLeX _ hX₁) _ _ hBt
    rw [hCastEq] at h
    have hmono : #{y ∈ Icc (Fin.tail lo) (Fin.tail hi) | ∃ p : ℕ, p.Prime ∧ z < p ∧
        (p : ℤ) ^ 2 ∣ MvPolynomial.eval y c} ≤
          largePrimeSquareBoxCount c (largeSquarePrimeCutoff n e factorBound a (4 * b + 3)) (Fin.tail lo) (Fin.tail hi) := by
      unfold largePrimeSquareBoxCount
      apply card_le_card
      intro y
      simp only [mem_filter]
      rintro ⟨hy, p, hp, hpLarge6, hd⟩
      exact ⟨hy, p, hp, by omega, hd⟩
    calc (#{x ∈ Icc lo hi | ∃ p : ℕ, p.Prime ∧ z < p ∧
          (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.tail x) c} : ℝ)
        ≤ ((#(Icc (lo 0) (hi 0)) * #{y ∈ Icc (Fin.tail lo) (Fin.tail hi) | ∃ p : ℕ, p.Prime ∧
            z < p ∧ (p : ℤ) ^ 2 ∣ MvPolynomial.eval y c} : ℕ) : ℝ) :=
          Nat.cast_le.2 (card_box_tail_filter_le lo hi (fun y => ∃ p : ℕ, p.Prime ∧ z < p ∧
            (p : ℤ) ^ (2 : ℕ) ∣ MvPolynomial.eval y c))
      _ ≤ #(Icc (lo 0) (hi 0)) * (#(Icc (Fin.tail lo) (Fin.tail hi)) / (4 * ((b : ℝ) + 1))) := by
          push_cast
          gcongr
          exact (Nat.cast_le.2 hmono).trans h
      _ = #(Icc lo hi) / (4 * ((b : ℝ) + 1)) := by rw [hBc]; ring
  have hE : ∀ E : ℕ, 4 * (b + 1) * E ≤ z →
      (E : ℝ) / z * #(Icc lo hi) ≤ #(Icc lo hi) / (4 * ((b : ℝ) + 1)) := by
    intro E hE2
    have hEScaledLe : (4 * ((b : ℝ) + 1)) * E ≤ z := by exact_mod_cast hE2
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hzpos (by positivity)]
    nlinarith
  have hS₂ := hCommonPrimes (n + 1) 2 ![MvPolynomial.rename Fin.succ c, F₁] e factorBound hcF
    (Fin.forall_fin_two.2 ⟨degree_height_bound_rename (Fin.succ_injective n) hFOneHeight, hsF⟩) a z hOneLeZ X
    (hThresholdLeX _ hX₂) lo hi hB
  have hCaseThree := hCommonPrimes (n + 1) 2 ![MvPolynomial.rename Fin.succ
      ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D), F₁] (discDegree e)
    (scaledCoefficientBound2 n e factorBound) hDF
    (Fin.forall_fin_two.2 ⟨degree_height_bound_rename (Fin.succ_injective n) hDBound,
      hsF.mono5 (by unfold discDegree pairEliminationDegree; omega) (height_le_disc_height e factorBound)⟩)
    a z hOneLeZ X (hThresholdLeX _ hX₃) lo hi hB
  have hEz := hE _ hz₂
  have hEThird := hE _ hzGe
  have hFiberBound : ∀ y ∈ Icc (Fin.tail lo) (Fin.tail hi), (#{t ∈ Icc (lo 0) (hi 0) | ∃ p : ℕ,
      p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣ MvPolynomial.eval y D *
        MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁} : ℝ) ≤
        #(Icc (lo 0) (hi 0)) / (4 * ((b : ℝ) + 1)) := by
    intro y hy
    rw [mem_Icc] at hy
    have hAbsLe : ∀ i, |(y i : ℝ)| ≤ X := by
      intro i
      obtain ⟨h1, h2, -⟩ := hB i.succ
      have h3 : (lo i.succ : ℝ) ≤ y i := by exact_mod_cast hy.1 i
      have h4 : (y i : ℝ) ≤ hi i.succ := by exact_mod_cast hy.2 i
      rw [abs_le]
      constructor <;> linarith
    by_cases h0 : MvPolynomial.eval y D *
        MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff = 0
    · have hempty : ({t ∈ Icc (lo 0) (hi 0) | ∃ p : ℕ, p.Prime ∧
          z < p ∧ ¬ (p : ℤ) ∣ MvPolynomial.eval y D *
            MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
          (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁}) = ∅ := by
        apply filter_false_of_mem
        rintro t - ⟨p, -, -, hnd, -⟩
        exact hnd (h0 ▸ dvd_zero _)
      rw [hempty, card_empty, Nat.cast_zero]
      positivity
    have hlc : MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ≠ 0 :=
      right_ne_zero_of_mul h0
    have hLeadCoeff : ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y)).leadingCoeff =
        MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff :=
      leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc
    have hMapNeZero : (MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y) ≠ 0 := by
      intro h
      rw [h, leadingCoeff_zero] at hLeadCoeff
      exact hlc hLeadCoeff.symm
    have hMapDegLe : ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y)).natDegree ≤ e :=
      natDegree_map_le.trans (by
        rw [MvPolynomial.natDegree_finSuccEquiv]
        exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans hsF.1)
    have hcoeff : ∀ i, |(((MvPolynomial.finSuccEquiv ℤ n F₁).map
        (MvPolynomial.eval y)).coeff i : ℝ)| ≤ (X + 1) ^ (e + 1) := by
      intro i
      rw [Polynomial.coeff_map]
      calc _ ≤ ((e : ℝ) + 1) ^ n * factorBound * X ^ e :=
            abs_eval_le_of_degree_height_bound _ (degree_height_bound_fin_succ_coeff hsF i) y (by linarith) hAbsLe
        _ ≤ X * X ^ e := by gcongr
        _ = X ^ (e + 1) := by ring
        _ ≤ (X + 1) ^ (e + 1) := by gcongr; linarith
    have hBezoutEval : U.map (MvPolynomial.eval y) *
        (MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y) +
        V.map (MvPolynomial.eval y) *
          derivative ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y)) =
        Polynomial.C (MvPolynomial.eval y D) := by
      rw [derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hUV,
        Polynomial.map_C]
    have hEvalEq : ∀ t : ℤ, ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y)).eval t =
        MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁ :=
      fun t => (MvPolynomial.eval_eq_eval_mv_eval' y t F₁).symm
    obtain ⟨ha0, hBMid, hw0⟩ := hB 0
    have hNonneg73 : (0 : ℝ) ≤ 1 / ((a : ℝ) + 1) := by positivity
    have hLeOne16 : 1 / ((a : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
    have hRpowNonneg : (0 : ℝ) ≤ X ^ (1 / ((a : ℝ) + 1)) := Real.rpow_nonneg (by linarith) _
    have hab : lo 0 ≤ hi 0 := by
      have : (0 : ℝ) ≤ ((hi 0 - lo 0 : ℤ) : ℝ) := hRpowNonneg.trans hw0
      have : (0 : ℤ) ≤ hi 0 - lo 0 := by exact_mod_cast this
      omega
    obtain ⟨headCount, hHeadCount⟩ : ∃ headCount : ℕ, #(Icc (lo 0) (hi 0)) = headCount := ⟨_, rfl⟩
    have hH : (headCount : ℤ) = hi 0 - lo 0 + 1 := by
      rw [← hHeadCount, Int.card_Icc_of_le _ _ (by omega)]
      ring
    have hIntervalCard : (headCount : ℝ) = (hi 0 : ℝ) - lo 0 + 1 := by
      have := congrArg (fun w : ℤ => (w : ℝ)) hH
      push_cast at this
      exact this
    have hIccEqIoc : Icc (lo 0) (hi 0) = Ioc (lo 0 - 1) (lo 0 - 1 + headCount) := by
      ext t
      simp only [mem_Icc, mem_Ioc]
      omega
    have hRootLeCard : (X + 1) ^ (1 / ((a : ℝ) + 1)) ≤ (headCount : ℝ) := by
      calc (X + 1) ^ (1 / ((a : ℝ) + 1)) ≤ X ^ (1 / ((a : ℝ) + 1)) + 1 :=
            rpow_add_one_le (by linarith) hNonneg73 hLeOne16
        _ ≤ ((hi 0 - lo 0 : ℤ) : ℝ) + 1 := by linarith
        _ = headCount := by rw [hIntervalCard]; push_cast; ring
    have key := hOneVarTail e (e + 1) a (4 * b + 3) z hzBound9 (X + 1)
      (by have := hThresholdLeX _ hXLarge; linarith)
      ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y))
      (U.map (MvPolynomial.eval y)) (V.map (MvPolynomial.eval y)) (MvPolynomial.eval y D)
      (lo 0 - 1) headCount hMapNeZero hMapDegLe hcoeff hBezoutEval (by push_cast; linarith)
      (by rw [hIntervalCard]; push_cast; linarith) hRootLeCard
    rw [hCastEq] at key
    rw [hHeadCount]
    refine le_trans ?_ key
    exact_mod_cast card_le_card (by
      rw [hIccEqIoc]
      intro t
      simp only [mem_filter]
      rintro ⟨ht, p, hp, hpLarge6, hnd, hd⟩
      refine ⟨ht, p, hp, hpLarge6, by rwa [hLeadCoeff], ?_⟩
      rwa [hEvalEq])
  have hBadCountLe : (#{x ∈ Icc lo hi | ∃ p : ℕ, p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣
      MvPolynomial.eval (Fin.tail x) D *
        MvPolynomial.eval (Fin.tail x) (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons (x 0) (Fin.tail x) : Fin (n + 1) → ℤ) F₁} : ℝ) ≤
        #(Icc lo hi) / (4 * ((b : ℝ) + 1)) := by
    calc _ ≤ ((∑ y ∈ Icc (Fin.tail lo) (Fin.tail hi), #{t ∈ Icc (lo 0) (hi 0) | ∃ p : ℕ,
            p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣ MvPolynomial.eval y D *
              MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
            (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁} : ℕ) : ℝ) := by
          refine Nat.cast_le.2 (card_box_filter_le_sum_fibres2 lo hi (fun t y => ∃ p : ℕ, p.Prime ∧
            z < p ∧ ¬ (p : ℤ) ∣ MvPolynomial.eval y D *
              MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
            (p : ℤ) ^ (2 : ℕ) ∣ MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁))
      _ ≤ ∑ y ∈ Icc (Fin.tail lo) (Fin.tail hi),
            (#(Icc (lo 0) (hi 0)) : ℝ) / (4 * ((b : ℝ) + 1)) := by
          push_cast
          exact sum_le_sum hFiberBound
      _ = #(Icc lo hi) / (4 * ((b : ℝ) + 1)) := by
          rw [sum_const, nsmul_eq_mul, hBc]
          ring
  have hsplit := card_filter_le_sum_four (Icc lo hi)
    (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval x (MvPolynomial.rename Fin.succ c * F₁))
    (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.tail x) c)
    (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧
      ∀ i, (p : ℤ) ∣ MvPolynomial.eval x (![MvPolynomial.rename Fin.succ c, F₁] i))
    (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧ ∀ i, (p : ℤ) ∣ MvPolynomial.eval x
      (![MvPolynomial.rename Fin.succ
        ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D), F₁] i))
    (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣
      MvPolynomial.eval (Fin.tail x) D *
        MvPolynomial.eval (Fin.tail x) (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons (x 0) (Fin.tail x) : Fin (n + 1) → ℤ) F₁)
    (by
      rintro x - ⟨p, hp, hpLarge6, hdvd⟩
      have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hrc : MvPolynomial.eval x (MvPolynomial.rename Fin.succ c) =
          MvPolynomial.eval (Fin.tail x) c := by
        rw [MvPolynomial.eval_rename]
        rfl
      have hEvalRename : MvPolynomial.eval x (MvPolynomial.rename Fin.succ
          ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D)) =
          MvPolynomial.eval (Fin.tail x) D *
            MvPolynomial.eval (Fin.tail x) (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff := by
        rw [MvPolynomial.eval_rename, map_mul, mul_comm]
        rfl
      rw [map_mul, hrc] at hdvd
      by_cases hpc : (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) c
      · by_cases hDvdF2 : (p : ℤ) ∣ MvPolynomial.eval x F₁
        · refine Or.inl (Or.inl (Or.inr ⟨p, hp, hpLarge6, ?_⟩))
          intro i
          fin_cases i
          · simpa [hrc] using hpc
          · simpa using hDvdF2
        · exact Or.inl (Or.inl (Or.inl ⟨p, hp, hpLarge6, hp'.pow_dvd_of_dvd_mul_right 2 hDvdF2 hdvd⟩))
      · have hp2 : (p : ℤ) ^ 2 ∣ MvPolynomial.eval x F₁ := hp'.pow_dvd_of_dvd_mul_left 2 hpc hdvd
        by_cases hDvd50 : (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) D *
            MvPolynomial.eval (Fin.tail x) (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff
        · refine Or.inl (Or.inr ⟨p, hp, hpLarge6, ?_⟩)
          intro i
          fin_cases i
          · change (p : ℤ) ∣ MvPolynomial.eval x (MvPolynomial.rename Fin.succ
              ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D))
            rw [hEvalRename]
            exact hDvd50
          · simpa using (dvd_pow_self (p : ℤ) two_ne_zero).trans hp2
        · refine Or.inr ⟨p, hp, hpLarge6, hDvd50, ?_⟩
          rwa [Fin.cons_self_tail])
  unfold largeCommonPrimeCount at hS₂ hCaseThree
  have hSplitCast := (Nat.cast_le (α := ℝ)).2 hsplit
  push_cast at hSplitCast
  have hq : (#(Icc lo hi) : ℝ) / (4 * ((b : ℝ) + 1)) = #(Icc lo hi) / ((b : ℝ) + 1) / 4 := by
    rw [div_div, mul_comm]
  linarith

end ArithmeticResults.PolynomialSieveBounds
