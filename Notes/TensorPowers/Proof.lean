import P.Auxiliary.L.LogComplexityFunctionals
import P.Auxiliary.L.LagrangeCoefficientExtraction

/-!
Why polynomial degeneration preserves the order of tensor valuations.
Adapted from the project 11 proofs by Alpöge, Anonymous and Claude.

The tensor operations, valuation laws and scalar interpolation estimates
come from the reading edition. The two target modules enter only in Check.
-/

open Finset Polynomial AuxiliaryTheory AuxiliaryTheory.TensorDegeneration
namespace TensorPowers

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

-- Project 11 · P.M61983 · lines 14–15
noncomputable def transformedEntry (A : ∀ v, X v → Y v → ℚ[X])
    (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) : ℚ[X] :=
  ∑ z : ∀ v, Y v, (∏ v, A v (x v) (z v)) * C (T z)

-- Project 11 · P.M61983 · lines 17–18
noncomputable def degreeBudget (A : ∀ v, X v → Y v → ℚ[X]) : ℕ :=
  ∑ v, univ.sup fun p : X v × Y v => (A v p.1 p.2).natDegree

-- Project 11 · P.M61983 · lines 20–24 · adapted
theorem entryDegree (A : ∀ v, X v → Y v → ℚ[X])
    (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    (transformedEntry A T x).natDegree ≤ degreeBudget A := by
  -- Each summand uses one matrix entry per vertex. The tensor coefficient is constant.
  refine natDegree_sum_le_of_forall_le _ _ fun z _ => ?_
  refine (natDegree_mul_C_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  exact sum_le_sum fun v _ =>
    le_sup (f := fun p : X v × Y v => (A v p.1 p.2).natDegree) (mem_univ (x v, z v))

-- Project 11 · P.M61983 · lines 26–29
omit [∀ v, Fintype (X v)] in
theorem evaluateEntry (A : ∀ v, X v → Y v → ℚ[X])
    (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) (t : ℚ) :
    (transformedEntry A T x).eval t = localApply (fun v a b => (A v a b).eval t) T x := by
  simp only [transformedEntry, localApply, eval_finsetSum, eval_mul, eval_prod, eval_C]

-- Project 11 · P.M61983 · lines 31–38 · adapted
theorem firstProductCoeff {n e : ℕ} (p : Fin n → ℚ[X])
    (low : ∀ i, ∀ d < e, (p i).coeff d = 0) :
    (∏ i, p i).coeff (e * n) = ∏ i, (p i).coeff e := by
  -- Remove the same power of the variable from every factor, even a zero one.
  choose r factor using fun i => X_pow_dvd_iff.2 (low i)
  have product : ∏ i, p i = Polynomial.X ^ (e * n) * ∏ i, r i := by
    simp only [factor, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, pow_mul]
  rw [product, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [factor i, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]

-- Project 11 · P.M61983 · lines 40–43
omit [∀ v, Fintype (X v)] in
theorem scaleOneVertex (o : V) (c : ℚ) (B : ∀ v, X v → Y v → ℚ)
    (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    localApply (fun v a b => (if v = o then c else 1) * B v a b) T x =
      c * localApply B T x := by
  simp only [localApply, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, mul_sum, mul_assoc]

-- Project 11 · P.M61983 · lines 45–63 · adapted
theorem interpolatePower {A : ∀ v, X v → Y v → ℚ[X]} {e : ℕ}
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h : DegeneratesWith A e S T) (n : ℕ) (x : ∀ v, Fin n → X v) :
    tensorPow n S x = ∑ j : Fin (degreeBudget A * n + 1), (lagrangeBasis j).coeff (e * n) *
      localApply (fun v (a : Fin n → X v) (b : Fin n → Y v) =>
        ∏ i, (A v (a i) (b i)).eval (rationalNode j)) (tensorPow n T) x := by
  -- Multiply first. There is only one parameter for the entire tensor power.
  let p (i : Fin n) := transformedEntry A T (fun v => x v i)
  have low : ∀ i, ∀ d < e, (p i).coeff d = 0 := fun i d hd =>
    (h (fun v => x v i) d hd.le).trans (ite_eq_right hd.ne)
  have target : tensorPow n S x = (∏ i, p i).coeff (e * n) := by
    rw [firstProductCoeff p low]
    exact prod_congr rfl fun i _ =>
      ((h (fun v => x v i) e le_rfl).trans (ite_eq_left rfl)).symm
  have degree : (∏ i, p i).natDegree < degreeBudget A * n + 1 := by
    refine Nat.lt_succ_of_le ((natDegree_prod_le _ _).trans ?_)
    refine (sum_le_sum fun i _ => entryDegree A T (fun v => x v i)).trans ?_
    simp [mul_comm]
  rw [target, coeff_eq_sum_lagrange_evals _ degree (e * n)]
  -- At one node all n copies use the same evaluated local maps.
  refine sum_congr rfl fun j _ => ?_
  simp only [p, eval_prod, evaluateEntry]
  rw [tensorPow_eq_bigTensor, ← bigTensor_localApply (X := fun _ : Fin n => X)
    (Y := fun _ : Fin n => Y) (fun _ v a b => (A v a b).eval (rationalNode j))]
  rfl

-- Project 11 · P.M86327 · lines 16–24 · adapted
theorem sumOfRestrictions (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (o : V) :
    ∃ D : ℕ, ∀ n : ℕ,
      ∃ B : Fin (D * n + 1) → ∀ v, (Fin n → X v) → (Fin n → Y v) → ℚ,
        (∀ j v, v ≠ o → ∀ a : X v → Y v → ℚ, (∀ x y, A v x y = C (a x y)) →
          ∀ x y, B j v x y = ∏ i, a (x i) (y i)) ∧
        ∀ S T, DegeneratesWith A e S T → tensorPow n S = ∑ j, localApply (B j) (tensorPow n T) := by
  refine ⟨degreeBudget A, fun n => ?_⟩
  -- Absorb the interpolation weight exactly once, at vertex o.
  refine ⟨fun j v a b => (if v = o then (lagrangeBasis j).coeff (e * n) else 1) *
    ∏ i, (A v (a i) (b i)).eval (rationalNode j), ?_, ?_⟩
  · intro j v away a constant x y
    simp only [ite_eq_right away, constant, eval_C, one_mul]
  · intro S T h
    funext x
    simp only [interpolatePower h n x, Finset.sum_apply, scaleOneVertex]

-- Project 11 · P.M86327 · lines 35–39 · adapted into a separate finite-power estimate
theorem powerBound {P : Type} (F : TensorValuation P) (y : V → P)
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) {D n : ℕ}
    (B : Fin (D * n + 1) → ∀ v, (Fin n → X v) → (Fin n → Y v) → ℚ)
    (decomp : tensorPow n S = ∑ j, localApply (B j) (tensorPow n T)) :
    n * F.val (mkLabeled S y) ≤ n * F.val (mkLabeled T y) + F.g y * Real.log (D * n + 1) := by
  have estimate := F.val_sum_le_log_card (fun j => localApply (B j) (tensorPow n T)) y
    (s := F.val (mkLabeled (tensorPow n T) y))
    (fun j _ => F.val_le_of_ratRestricts ⟨B j, fun _ => rfl⟩ y)
    (decomp ▸ tensorPow_ne_zero hS n)
  rw [← decomp, F.pow, F.pow, Fintype.card_fin] at estimate
  exact_mod_cast estimate

-- Project 11 · P.M86327 · lines 26–39 · adapted
theorem valuationMonotone {P : Type} (F : TensorValuation P)
    {A : ∀ v, X v → Y v → Polynomial ℚ} {e : ℕ}
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h : DegeneratesWith A e S T) (y : V → P) :
    F.val (mkLabeled S y) ≤ F.val (mkLabeled T y) := by
  rcases isEmpty_or_nonempty V with empty | ⟨⟨o⟩⟩
  · rw [F.constLabel_zero S y fun u => empty.elim u,
        F.constLabel_zero T y fun u => empty.elim u]
  by_cases hS : S = 0
  · rw [hS, F.zero]
    exact F.nonneg2 _
  obtain ⟨D, allPowers⟩ := sumOfRestrictions A e o
  -- D does not depend on n. The logarithmic cost disappears in the slope.
  refine le_of_mul_le_mul_add_log2 D (F.g_nonneg2 y) fun n => ?_
  obtain ⟨B, _, decomp⟩ := allPowers n
  exact powerBound F y hS B (decomp S T h)

end TensorPowers
