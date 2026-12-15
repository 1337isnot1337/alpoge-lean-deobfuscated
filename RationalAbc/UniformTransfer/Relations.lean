import RationalAbc.UniformTransfer.Pointwise

/-!
# The extended relations

Each old relation is homogenized with respect to the rounded weights. Each
factor gives two new relations: the homogenized factor equals the value
coordinate times the power coordinate, and the remainder and quotient
coordinates satisfy a division identity. Assume the hypotheses of
`ExtendedRelationsVanish`: the selection input with coefficient bound Q₀
at height J, the cardinalities at most k, 0 < n ≤ k, s ≤ k,
J ≥ (10⁴ k⁸ (Q + 1))², Q + 1 ≤ Q₀ and q a prime with q ≤ 2 (4kJ)^10. Then
all the relations have degree at most 1000 k⁸, and Q times the
logarithmic height of each coefficient is at most 4kJ. The proof bounds
these heights as follows. Homogenized old relations keep their
coefficients (`homogenize_coeff`). The product relation adds at most
log 2 to the height of a coefficient of the factor
(`height_coeff_sub_X_mul_X`). The division relation has coefficients of
height at most 2 log 2 (`height_coeff_division_relation`). All the
relations vanish at the rational point whose coordinates are the extended
point divided by powers of q. `extended_relations_vanish` proves both
conclusions.
-/

open MvPolynomial

noncomputable section

namespace RationalAbcReading.UniformTransfer

-- Project 11 · P.M21381 · lines 7–270
section Height

private theorem integerLogHeight_eq_zero {a : ℤ} (h : |(a : ℝ)| ≤ 1) : integerLogHeight a = 0 := by
  rw [integerLogHeight, max_eq_left h, Real.log_one]

private theorem integerLogHeight_add_le (a b : ℤ) : integerLogHeight (a + b) ≤ integerLogHeight a + integerLogHeight b + Real.log 2 := by
  have ha : (1 : ℝ) ≤ max 1 |(a : ℝ)| := le_max_left _ _
  have hb : (1 : ℝ) ≤ max 1 |(b : ℝ)| := le_max_left _ _
  have ha' := le_max_right 1 |(a : ℝ)|
  have hb' := le_max_right 1 |(b : ℝ)|
  unfold integerLogHeight
  rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_mul (by positivity) two_ne_zero]
  refine Real.log_le_log (by positivity) (max_le (by nlinarith) ?_)
  push_cast
  calc |(a : ℝ) + b| ≤ |(a : ℝ)| + |(b : ℝ)| := abs_add_le _ _
    _ ≤ _ := by nlinarith

private theorem integerLogHeight_sub_le (a b : ℤ) : integerLogHeight (a - b) ≤ integerLogHeight a + integerLogHeight b + Real.log 2 := by
  have h : integerLogHeight (-b) = integerLogHeight b := by rw [integerLogHeight, integerLogHeight, Int.cast_neg, abs_neg]
  rw [sub_eq_add_neg, ← h]
  exact integerLogHeight_add_le a (-b)

variable {σ : Type}

private theorem height_coeff_X_mul_X (i j : σ) (m : σ →₀ ℕ) :
    integerLogHeight ((X i * X j : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply integerLogHeight_eq_zero
  rw [coeff_mul_X', coeff_X]
  split_ifs <;> simp

private theorem height_coeff_one (m : σ →₀ ℕ) : integerLogHeight ((1 : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply integerLogHeight_eq_zero
  rw [coeff_one]
  split_ifs <;> simp

private theorem height_coeff_sub_X_mul_X (F : MvPolynomial σ ℤ) (i j : σ) (m : σ →₀ ℕ) :
    integerLogHeight ((F - X i * X j).coeff m) ≤ integerLogHeight (F.coeff m) + Real.log 2 := by
  have h := integerLogHeight_sub_le (F.coeff m) ((X i * X j : MvPolynomial σ ℤ).coeff m)
  rw [height_coeff_X_mul_X, add_zero] at h
  rwa [coeff_sub]

private theorem height_coeff_division_relation (a b c d : σ) (m : σ →₀ ℕ) :
    integerLogHeight ((X a * X b + X c * X d - 1 : MvPolynomial σ ℤ).coeff m) ≤ 2 * Real.log 2 := by
  have h1 := integerLogHeight_sub_le ((X a * X b + X c * X d : MvPolynomial σ ℤ).coeff m)
    ((1 : MvPolynomial σ ℤ).coeff m)
  have h2 := integerLogHeight_add_le ((X a * X b : MvPolynomial σ ℤ).coeff m) ((X c * X d).coeff m)
  rw [height_coeff_X_mul_X, height_coeff_X_mul_X] at h2
  rw [height_coeff_one] at h1
  rw [coeff_sub]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply] at h1 ⊢
  linarith

private theorem totalDegree_X_mul_X_le (i j : σ) :
    (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])

end Height

section Homogenize
variable {ι φ : Type} {s : ℕ}

private theorem homogenize_eq_sum (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) :
    homogenize (φ := φ) (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X homogenizingVariable ^ (E - Finsupp.weight w a) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

private theorem homogenize_coeff (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ)
    (m : ExtendedVariables ι φ s →₀ ℕ) :
    (homogenize w E U).coeff m = 0 ∨ ∃ a, (homogenize w E U).coeff m = U.coeff a := by
  classical
  unfold homogenize
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hm : ∃ a ∈ U.support, Finsupp.mapDomain Sum.inl a +
      Finsupp.single (homogenizingVariable : ExtendedVariables ι φ s) (E - Finsupp.weight w a) = m
  · obtain ⟨a, ha, rfl⟩ := hm
    refine Or.inr ⟨a, (Finset.sum_eq_single a (fun b _ hba => ite_eq_right fun h => hba ?_)
      (fun h => absurd ha h)).trans (ite_eq_left rfl)⟩
    ext i
    simpa [Finsupp.mapDomain_apply, Sum.inl_injective, homogenizingVariable, Finsupp.single_apply] using
      congrArg (fun m => m (Sum.inl i)) h
  · exact Or.inl (Finset.sum_eq_zero fun a ha => ite_eq_right fun h => hm ⟨a, ha, h⟩)

private theorem totalDegree_homogenize_le {d : ℕ} (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ)
    (hU : U.totalDegree ≤ d) : (homogenize (φ := φ) (s := s) w E U).totalDegree ≤ d + E := by
  rw [homogenize_eq_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · refine (totalDegree_rename_le _ _).trans ?_
    rw [totalDegree_monomial _ (mem_support_iff.mp ha)]
    exact (le_totalDegree ha).trans hU
  · rw [totalDegree_X_pow]
    exact Nat.sub_le _ _

private theorem maxWeight_le_mul {B d : ℕ} (w : ι → ℕ) (hw : ∀ i, w i ≤ B) (U : MvPolynomial ι ℤ)
    (hU : U.totalDegree ≤ d) : maxWeight w U ≤ B * d := by
  refine Finset.sup_le fun a ha =>
    le_trans ?_ (Nat.mul_le_mul le_rfl ((le_totalDegree ha).trans hU))
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul (hw i) le_rfl

private theorem aeval_weighted_monomial {R : Type} [CommRing R] (x : ι → R) (T : R) (w : ι → ℕ)
    (a : ι →₀ ℕ) (c : ℤ) :
    aeval (fun i => x i * T ^ w i) (monomial a c) =
      aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply,
    Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul, Finset.prod_pow_eq_pow_sum,
    mul_comm (w _)]
  ring

private theorem aeval_homogenize {R : Type} [CommRing R] (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι ℤ) (x : ExtendedVariables ι φ s → R) (y : ι → R)
    (hx : ∀ i, x (Sum.inl i) = y i * x homogenizingVariable ^ w i)
    (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (homogenize (φ := φ) (s := s) w E U) = x homogenizingVariable ^ E * aeval y U := by
  have hxl : x ∘ Sum.inl = fun i => y i * x homogenizingVariable ^ w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [homogenize_eq_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, aeval_weighted_monomial, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]

end Homogenize

private theorem aeval_intCast {ι : Type} (z : ι → ℤ) (U : MvPolynomial ι ℤ) :
    aeval (fun i => (z i : ℚ)) U = ((eval z U : ℤ) : ℚ) := by
  induction U using MvPolynomial.induction_on <;> simp [*]

private theorem roundedWeight_le_of {ι : Type} {n k : ℕ} {τ : ι → ℝ} (hτ : ∀ l, τ l ≤ 1 / 4)
    (l : ι) :
    roundedWeight n k τ l ≤ (n + 1) * k ^ 2 := by
  rw [roundedWeight, Nat.ceil_le, weightDenominator]
  push_cast
  have h0 : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith [hτ l]

section Values

private theorem product_relation_identity (q a b E : ℕ) (hq : (q : ℚ) ≠ 0) (v : ℤ) :
    (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) ^ E * (v : ℚ) -
      (v : ℚ) / (q : ℚ) ^ b * ((((q : ℤ) ^ b : ℤ) : ℚ) / (q : ℚ) ^ (a * E)) = 0 := by
  have hb : (q : ℚ) ^ b ≠ 0 := pow_ne_zero _ hq
  rw [Int.cast_one, Int.cast_pow, Int.cast_natCast, div_mul_div_comm,
    mul_comm (v : ℚ) ((q : ℚ) ^ b), mul_div_mul_left _ _ hb, div_pow, one_pow, ← pow_mul]
  ring

private theorem division_relation_identity (q a b : ℕ) (hq : (q : ℚ) ≠ 0) (v : ℤ) (hu : v ≠ 0) :
    ((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) % v : ℤ) : ℚ) / (q : ℚ) ^ (b + 1) *
        (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) +
      ((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1) - (q : ℤ) ^ a * (q : ℤ) ^ (b + 1) % v) / v : ℤ) : ℚ) /
        (q : ℚ) ^ (a + 1) * ((v : ℚ) / (q : ℚ) ^ b) - 1 = 0 := by
  generalize hA : (q : ℤ) ^ a * (q : ℤ) ^ (b + 1) = A
  have hCast : (A : ℚ) = (q : ℚ) ^ a * (q : ℚ) ^ (b + 1) := by
    rw [← hA]
    push_cast
    ring
  rw [Int.emod_def, sub_sub_cancel, Int.mul_ediv_cancel_left _ hu]
  generalize A / v = B
  push_cast
  rw [hCast]
  field_simp
  ring

end Values

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

omit [Fintype ι] [Fintype κ] in
private theorem extended_relations_bounded {Q₀ Q : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ}
    (hk : 1 ≤ k) (hnk : n ≤ k) (hQJ : (Q : ℝ) ≤ J) (hQ : Q ≤ Q₀)
    (hC : SelectionInput s k Q₀ J z ρ u g τ γ) (i : ExtendedRelations κ φ s) :
    PolynomialBound (extendedSize k) Q (heightScale k * J) (extendedRelations n k τ ρ u i) := by
  have hQnonneg : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hLog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hThree : 3 * J ≤ (heightScale k : ℝ) * J := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [heightScale]
    push_cast
    nlinarith
  have hQLog2 : (Q : ℝ) * Real.log 2 ≤ J := (mul_le_mul_of_nonneg_left hLog2 hQnonneg).trans (by linarith)
  have hK8 : k ≤ k ^ 8 := Nat.le_self_pow (by norm_num) k
  have h4 : k ^ 4 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have hDegree : k + (n + 1) * k ^ 2 * k ≤ extendedSize k := by
    have : (n + 1) * k ^ 2 * k ≤ 2 * k ^ 4 := by
      calc (n + 1) * k ^ 2 * k ≤ (2 * k) * k ^ 2 * k := by gcongr; omega
        _ = 2 * k ^ 4 := by ring
    rw [extendedSize]
    omega
  have h2 : 2 ≤ extendedSize k := by
    rw [extendedSize]
    have := Nat.one_le_pow 8 k hk
    omega
  have hhom : ∀ P : MvPolynomial ι ℤ, PolynomialBound k Q₀ J P →
      PolynomialBound (extendedSize k) Q J (homogenize (φ := φ) (s := s) (roundedWeight n k τ)
        (maxWeight (roundedWeight n k τ) P) P) := fun P hP =>
    ⟨(totalDegree_homogenize_le _ _ _ hP.1).trans <| (Nat.add_le_add_left
      (maxWeight_le_mul _ (roundedWeight_le_of fun l => (hC.1 l).2) _ hP.1) k).trans hDegree,
      fun m => by
        rcases homogenize_coeff (roundedWeight n k τ) (maxWeight (roundedWeight n k τ) P) P m
          with h | ⟨a, h⟩
        · rw [h, integerLogHeight_eq_zero (by simp), mul_zero]
          exact hQnonneg.trans hQJ
        · rw [h]
          exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (Real.log_nonneg
            (le_max_left _ _))).trans (hP.2 a)⟩
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · obtain ⟨hd, hc⟩ := hhom _ (hC.2.1 i).1
    exact ⟨hd, fun m => (hc m).trans (by linarith)⟩
  · obtain ⟨hd, hc⟩ := hhom _ ((hC.2.2 j j.isLt).1 f).1
    fin_cases a
    · change PolynomialBound _ _ _ (homogenize _ _ (u j f) - X (factorVariable j f 0) * X (factorVariable
        j f 1))
      refine ⟨(totalDegree_sub _ _).trans (max_le hd ((totalDegree_X_mul_X_le _ _).trans h2)),
        fun m => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (height_coeff_sub_X_mul_X (homogenize (φ := φ) (s := s)
        (roundedWeight n k τ) (maxWeight (roundedWeight n k τ) (u j f)) (u j f))
        (factorVariable j f 0) (factorVariable j f 1) m) hQnonneg
      have := hc m
      nlinarith
    · change PolynomialBound _ _ _ (X (factorVariable j f 2) * X homogenizingVariable +
        X (factorVariable j f 3) * X (factorVariable j f 0) - 1)
      refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le ((totalDegree_X_mul_X_le _ _).trans h2) ((totalDegree_X_mul_X_le _ _).trans h2)))
        (by rw [totalDegree_one]; exact Nat.zero_le _)), fun m => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (height_coeff_division_relation
        (factorVariable j f 2 : ExtendedVariables ι φ s) homogenizingVariable (factorVariable j f 3) (factorVariable j f 0) m)
        hQnonneg
      nlinarith

omit [Fintype ι] [Fintype κ] in
private theorem extended_relations_vanish_at_point {Q₀ : ℕ} {J : ℝ} {z : ι → ℤ}
    {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ}
    {γ : ℕ → ℝ} {q : ℕ} (hq : q ≠ 0) (hC : SelectionInput s k Q₀ J z ρ u g τ γ)
    (i : ExtendedRelations κ φ s) :
    aeval (fun l => (extendedPoint n k q J z u l : ℚ) / (q : ℚ) ^ extendedExponents n k q J τ z u l)
      (extendedRelations n k τ ρ u i) = 0 := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  set x : ExtendedVariables ι φ s → ℚ :=
    fun l => (extendedPoint n k q J z u l : ℚ) / (q : ℚ) ^ extendedExponents n k q J τ z u l
  have hx : ∀ i, x (Sum.inl i) = (z i : ℚ) * x homogenizingVariable ^ roundedWeight n k τ i := fun i => by
    change (z i : ℚ) / (q : ℚ) ^ (exponentScale n k q J * roundedWeight n k τ i) =
      (z i : ℚ) * (((1 : ℤ) : ℚ) / (q : ℚ) ^ exponentScale n k q J) ^ roundedWeight n k τ i
    rw [pow_mul, Int.cast_one, div_pow, one_pow, mul_one_div]
  have hU := fun U => aeval_homogenize (φ := φ) (s := s) (roundedWeight n k τ)
    (maxWeight (roundedWeight n k τ) U) U x (fun i => (z i : ℚ)) hx
    (fun a ha => Finset.le_sup (f := fun a => Finsupp.weight _ a) ha)
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · change aeval x (homogenize _ _ (ρ i)) = 0
    rw [hU, aeval_intCast, (hC.2.1 i).2, Int.cast_zero, mul_zero]
  · fin_cases a
    · change aeval x (homogenize _ _ (u j f) - X (factorVariable j f 0) * X (factorVariable j f 1)) = 0
      rw [map_sub, map_mul, aeval_X, aeval_X, hU, aeval_intCast]
      exact product_relation_identity q _ _ _ hq0 _
    · change aeval x (X (factorVariable j f 2) * X homogenizingVariable +
        X (factorVariable j f 3) * X (factorVariable j f 0) - 1) = 0
      rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one]
      exact division_relation_identity q _ _ hq0 _ ((hC.2.2 j j.isLt).1 f).2.2.1.ne'

-- Project 11 · P.M21381 · lines 272–286
theorem extended_relations_vanish : ExtendedRelationsVanish := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs Q₀ Q J z ρ u g τ γ q hJ hQ hC hq hqJ i
  have hk : 0 < k := by omega
  have hN : Q ≤ (10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2 :=
    (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans
      (Nat.le_self_pow two_ne_zero _))
  exact ⟨extended_relations_bounded hk hnk (le_trans (by exact_mod_cast hN) hJ) (by omega) hC i,
    extended_relations_vanish_at_point hq.ne_zero hC i⟩

end RationalAbcReading.UniformTransfer
