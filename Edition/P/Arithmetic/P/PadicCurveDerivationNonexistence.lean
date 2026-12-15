/- Reading edition
Proves the main result about a derivation on a function field over the completed algebraic
closure of ℚ_p for the curve y² + αxy + y = x³. It combines lexicographic valuation
bookkeeping, Gauss-norm estimates, residue charts and place arguments.
-/

import P.Arithmetic.A.AtlasAndRadiusGraphReductions

noncomputable section

namespace ArithmeticCore.PadicCubicGrowth

open ArithmeticCore.ValuationComplexes
open Classical

namespace curve_derivation_main

open Polynomial IntermediateField Module

def dropOrderHom : ℝ ×ₗ ℤ →+ ℝ ×ₗ ℤ where
  toFun a := toLex ((ofLex a).1, 0)
  map_zero' := rfl
  map_add' a b := by
    show toLex ((ofLex a).1 + (ofLex b).1, (0 : ℤ)) = toLex ((ofLex a).1, (0 : ℤ)) + toLex ((ofLex b).1, (0 : ℤ))
    rfl

def valueGroupEndomorphism : Γ →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative dropOrderHom)

theorem budget_coe (m : Multiplicative (ℝ ×ₗ ℤ)) :
    valueGroupEndomorphism (m : Γ) = ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd m)).1, (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl

theorem budget_monotone : Monotone valueGroupEndomorphism := by
  intro a b h
  induction a using WithZero.recZeroCoe with
  | zero => simp
  | coe m =>
    induction b using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe n =>
      rw [budget_coe, budget_coe, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
        Prod.Lex.toLex_le_toLex]
      rw [WithZero.coe_le_coe] at h
      have h' : Multiplicative.toAdd m ≤ Multiplicative.toAdd n := h
      rcases Prod.Lex.le_iff.1 h' with h1 | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, le_rfl⟩

theorem dim_budget (γ : Γ) : size2 (valueGroupEndomorphism γ) = size2 γ := by
  induction γ using WithZero.recZeroCoe with
  | zero => simp
  | coe m => simp [size2, budget_coe]

theorem valuationOrder_budget_eq_zero (γ : Γ) : secondaryOrder (valueGroupEndomorphism γ) = 0 := by
  induction γ using WithZero.recZeroCoe with
  | zero => simp [secondaryOrder]
  | coe m => simp [secondaryOrder, budget_coe]

theorem budget_eq_zero_iff (γ : Γ) : valueGroupEndomorphism γ = 0 ↔ γ = 0 := by
  induction γ using WithZero.recZeroCoe with
  | zero => simp
  | coe m => simp [budget_coe]

theorem budget_eq_of_dim_eq {γ γ' : Γ} (h0 : γ = 0 ↔ γ' = 0) (h : size2 γ = size2 γ') : valueGroupEndomorphism γ = valueGroupEndomorphism γ' := by
  induction γ using WithZero.recZeroCoe with
  | zero => rw [show γ' = 0 from h0.1 rfl]
  | coe m =>
    induction γ' using WithZero.recZeroCoe with
    | zero => exact absurd (h0.2 rfl) (by simp)
    | coe n =>
      simp only [size2, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at h
      rw [budget_coe, budget_coe, h]

def mapValuation {F : Type} [Field F] (w : Valuation F Γ) : Valuation F Γ := w.map valueGroupEndomorphism budget_monotone

theorem coarsen_apply {F : Type} [Field F] (w : Valuation F Γ) (g : F) : mapValuation w g = valueGroupEndomorphism (w g) := rfl

theorem dim_coarsen {F : Type} [Field F] (w : Valuation F Γ) (g : F) : size2 (mapValuation w g) = size2 (w g) :=
  dim_budget _

theorem valuationOrder_coarsen {F : Type} [Field F] (w : Valuation F Γ) (g : F) : secondaryOrder (mapValuation w g) = 0 :=
  valuationOrder_budget_eq_zero _

theorem coarsen_eq_of_dim_eq {F : Type} [Field F] (w : Valuation F Γ) {a b : F} (h0 : a = 0 ↔ b = 0)
    (h : size2 (w a) = size2 (w b)) : mapValuation w a = mapValuation w b := by
  rw [coarsen_apply, coarsen_apply]
  exact budget_eq_of_dim_eq (by simpa using h0) h

theorem coarsen_eq_of_dim_agree {F : Type} [Field F] (w w' : Valuation F Γ) (h : ∀ g, size2 (w g) = size2 (w' g)) :
    mapValuation w = mapValuation w' := by
  ext g
  rw [coarsen_apply, coarsen_apply]
  exact budget_eq_of_dim_eq (by simp) (h g)

theorem coarsen_lt_one_of_dim_neg {F : Type} [Field F] (w : Valuation F Γ) {g : F} (h : size2 (w g) < 0) :
    mapValuation w g < 1 := by
  rw [coarsen_apply]
  have hg : w g ≠ 0 := by
    intro h0; rw [h0] at h; simp [size2] at h
  induction hγ : w g using WithZero.recZeroCoe with
  | zero => exact absurd hγ hg
  | coe m =>
    rw [hγ] at h
    simp only [size2, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at h
    rw [budget_coe, show (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
      Prod.Lex.toLex_lt_toLex]
    exact Or.inl h

theorem pathApproximation_coarsen {p : ℕ} {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : IsApproximateDerivation2 p w δ) : IsApproximateDerivation2 p (mapValuation w) δ := by
  have hm := budget_monotone
  refine ⟨fun g h' => ?_, fun g h' => ?_, ?_⟩
  · simp only [coarsen_apply]
    rw [← hm.map_max, ← map_mul]
    exact hm (h.add g h')
  · simp only [coarsen_apply]
    rw [← map_mul, ← map_mul]
    exact hm (h.mul g h')
  · simp only [coarsen_apply]
    rw [← map_mul]
    exact hm h.prime

def CurvePoints {p : ℕ} [Fact p.Prime] (α : PadicAlgCl p) : Type :=
  {P : PadicAlgCl p × PadicAlgCl p // P.2 ^ 2 + α * P.1 * P.2 + P.2 = P.1 ^ 3 ∧ ‖P.1‖ ≤ 1 ∧ ‖P.2‖ ≤ 1}

theorem norm_sub_lt_one_trans {p : ℕ} [Fact p.Prime] {a b c : PadicAlgCl p} (h : ‖a - b‖ < 1)
    (h' : ‖b - c‖ < 1) : ‖a - c‖ < 1 := by
  have := IsUltrametricDist.norm_add_le_max (a - b) (b - c)
  rw [sub_add_sub_cancel] at this
  exact lt_of_le_of_lt this (max_lt h h')

def coordinateReductionSetoid {p : ℕ} [Fact p.Prime] (α : PadicAlgCl p) : Setoid (CurvePoints α) where
  r P Q := ‖P.1.1 - Q.1.1‖ < 1 ∧ ‖P.1.2 - Q.1.2‖ < 1
  iseqv := ⟨fun P => by simp, fun h => ⟨by rw [norm_sub_rev]; exact h.1, by rw [norm_sub_rev]; exact h.2⟩,
    fun h h' => ⟨norm_sub_lt_one_trans h.1 h'.1, norm_sub_lt_one_trans h.2 h'.2⟩⟩

abbrev CoordinateFamily {p : ℕ} [Fact p.Prime] (α : PadicAlgCl p) : Type := Option (Quotient (coordinateReductionSetoid α))

def rep {p : ℕ} [Fact p.Prime] {α : PadicAlgCl p} (q : Quotient (coordinateReductionSetoid α)) : PadicAlgCl p × PadicAlgCl p :=
  q.out.1

def localParameter {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F] {α : PadicAlgCl p}
    (x y : F) : CoordinateFamily α → F
  | none => x / y
  | some q => if ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1 then x - algebraMap (PadicAlgCl p) F (rep q).1
      else y - algebraMap (PadicAlgCl p) F (rep q).2

def complementaryCoordinate {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F] {α : PadicAlgCl p}
    (x y : F) : CoordinateFamily α → F
  | none => y⁻¹
  | some q => if ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1 then y - algebraMap (PadicAlgCl p) F (rep q).2
      else x - algebraMap (PadicAlgCl p) F (rep q).1

def residueChartPoly {p : ℕ} [Fact p.Prime] {α : PadicAlgCl p} : CoordinateFamily α → MvPolynomial (Fin 3) (PadicAlgCl p)
  | none => MvPolynomial.X 0 ^ 3 - MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 2 ^ 2
  | some q =>
    if ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1 then
      MvPolynomial.C (-(2 * (rep q).2 + α * (rep q).1 + 1)⁻¹) *
        (MvPolynomial.C (α * (rep q).2 - 3 * (rep q).1 ^ 2) * MvPolynomial.X 0 + MvPolynomial.X 2 ^ 2 +
          MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
          MvPolynomial.C (3 * (rep q).1) * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 ^ 3)
    else
      MvPolynomial.C (-(α * (rep q).2 - 3 * (rep q).1 ^ 2)⁻¹) *
        (MvPolynomial.C (2 * (rep q).2 + α * (rep q).1 + 1) * MvPolynomial.X 0 + MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
          MvPolynomial.C (3 * (rep q).1) * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3)

theorem no_rational_solution_in_x {K : Type} [Field K] (α : K) (P Q : K[X]) (hQ : Q ≠ 0)
    (h : P ^ 2 + (C α * X + 1) * P * Q = X ^ 3 * Q ^ 2) : False := by
  have hR : (X ^ 3 * Q ^ 2 : K[X]).natDegree = 2 * Q.natDegree + 3 := by
    rw [natDegree_X_pow_mul _ (pow_ne_zero _ hQ), natDegree_pow]
  have hL : (C α * X + 1 : K[X]).natDegree ≤ 1 := by compute_degree
  have hM : ((C α * X + 1) * P * Q).natDegree ≤ 1 + P.natDegree + Q.natDegree :=
    natDegree_mul_le.trans (by
      have := natDegree_mul_le (p := C α * X + 1) (q := P)
      omega)
  by_cases hPQ : Q.natDegree + 2 ≤ P.natDegree
  · have hP2 : (P ^ 2).natDegree = 2 * P.natDegree := natDegree_pow _ _
    have h1 := natDegree_add_eq_left_of_natDegree_lt (p := P ^ 2) (q := (C α * X + 1) * P * Q)
      (by omega)
    rw [h, hR, hP2] at h1
    omega
  · have h1 : (P ^ 2 + (C α * X + 1) * P * Q).natDegree ≤ 2 * Q.natDegree + 2 :=
      natDegree_add_le_of_degree_le (natDegree_pow_le.trans (by omega)) (hM.trans (by omega))
    rw [h, hR] at h1
    omega

theorem no_rational_solution_in_y {K : Type} [Field K] (α : K) (P Q : K[X]) (hQ : Q ≠ 0)
    (h : P ^ 3 - C α * X * P * Q ^ 2 = (X ^ 2 + X) * Q ^ 3) : False := by
  have h2 : (X ^ 2 + X : K[X]).natDegree = 2 := by compute_degree!
  have hR : ((X ^ 2 + X) * Q ^ 3 : K[X]).natDegree = 3 * Q.natDegree + 2 := by
    rw [natDegree_mul (by intro h0; rw [h0] at h2; simp at h2) (pow_ne_zero _ hQ), h2,
      natDegree_pow]
    omega
  have hL : (C α * X : K[X]).natDegree ≤ 1 := by compute_degree
  have hM : (C α * X * P * Q ^ 2).natDegree ≤ 1 + P.natDegree + 2 * Q.natDegree :=
    natDegree_mul_le.trans (by
      have := natDegree_mul_le (p := C α * X) (q := P)
      have := natDegree_pow_le (p := Q) (n := 2)
      omega)
  by_cases hPQ : Q.natDegree + 1 ≤ P.natDegree
  · have hPowLe3 : (P ^ 3).natDegree = 3 * P.natDegree := natDegree_pow _ _
    have h1 := natDegree_sub_eq_left_of_natDegree_lt (p := P ^ 3) (q := C α * X * P * Q ^ 2)
      (by omega)
    rw [h, hR, hPowLe3] at h1
    omega
  · have h1 : (P ^ 3 - C α * X * P * Q ^ 2).natDegree ≤ 3 * Q.natDegree + 1 :=
      (natDegree_sub_le _ _).trans
        (max_le (natDegree_pow_le.trans (by omega)) (hM.trans (by omega)))
    rw [h, hR] at h1
    omega

theorem exists_ratfunc_of_mem_adjoin {K F : Type} [Field K] [Field F] [Algebra K F] (u ρ : F)
    (hρ : ρ ∈ K⟮u⟯) : ∃ P Q : K[X], Q ≠ 0 ∧ aeval u Q ≠ 0 ∧ ρ = aeval u P / aeval u Q := by
  obtain ⟨P, Q, h⟩ := (IntermediateField.mem_adjoin_simple_iff K ρ).1 hρ
  by_cases hQ : aeval u Q = 0
  · exact ⟨0, 1, one_ne_zero, by simp, by rw [h, hQ]; simp⟩
  · exact ⟨P, Q, by rintro rfl; simp at hQ, hQ, h⟩

theorem exists_const_of_isAlgebraic3 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {y : F} (hy : IsAlgebraic K y) : ∃ c : K, algebraMap K F c = y :=
  minpoly.mem_range_of_degree_eq_one K y
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hy.isIntegral))

theorem finrank_eq_of_adjoin_pair_top {K F : Type} [Field K] [Field F] [Algebra K F] (u v : F)
    (h : K⟮u, v⟯ = ⊤) : finrank K⟮u⟯ F = finrank K⟮u⟯ (IntermediateField.adjoin K⟮u⟯ {v}) := by
  have h' : IntermediateField.adjoin K⟮u⟯ {v} = ⊤ := by
    apply IntermediateField.restrictScalars_injective K
    rw [IntermediateField.adjoin_simple_adjoin_simple, IntermediateField.restrictScalars_top, h]
  rw [h', IntermediateField.finrank_top']

theorem finrank_over_x_eq_two {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) (u v : F)
    (hu : Transcendental K u) (he : v ^ 2 + algebraMap K F α * u * v + v = u ^ 3) :
    finrank K⟮u⟯ (IntermediateField.adjoin K⟮u⟯ {v}) = 2 := by
  have hgu : algebraMap K⟮u⟯ F (IntermediateField.AdjoinSimple.gen K u) = u :=
    IntermediateField.AdjoinSimple.algebraMap_gen K u
  have hFourK : ∀ t : K, algebraMap K⟮u⟯ F (algebraMap K K⟮u⟯ t) = algebraMap K F t :=
    fun t => (IsScalarTower.algebraMap_apply K K⟮u⟯ F t).symm
  set g := IntermediateField.AdjoinSimple.gen K u with hg
  set q : K⟮u⟯[X] := X ^ 2 + C (algebraMap K K⟮u⟯ α * g + 1) * X - C (g ^ 3) with hq
  have hRoot5 : aeval v q = 0 := by
    simp only [hq, map_sub, map_add, map_pow, aeval_X, aeval_C, map_mul, map_one, hFourK, hgu]
    linear_combination he
  have hMon : q.Monic := by rw [hq]; monicity!
  have hdeg : q.natDegree = 2 := by rw [hq]; compute_degree!
  have hnr : ∀ r : K⟮u⟯, ¬ q.IsRoot r := by
    intro r hr
    have h0 : q.eval r = 0 := hr
    have h1 := congrArg (algebraMap K⟮u⟯ F) h0
    simp only [hq, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one, map_sub,
      map_add, map_mul, map_pow, map_one, map_zero, hFourK, hgu] at h1
    obtain ⟨P, Q, hQ, hPairAux3, hPQ⟩ := exists_ratfunc_of_mem_adjoin (K := K) u (algebraMap K⟮u⟯ F r) r.2
    have e : aeval u (P ^ 2 + (C α * X + 1) * P * Q - X ^ 3 * Q ^ 2) = aeval u Q ^ 2 *
        ((algebraMap K⟮u⟯ F r) ^ 2 + (algebraMap K F α * u + 1) * algebraMap K⟮u⟯ F r - u ^ 3) := by
      rw [hPQ]
      simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one]
      field_simp
    have e0 : aeval u (P ^ 2 + (C α * X + 1) * P * Q - X ^ 3 * Q ^ 2) = 0 := by
      rw [e]
      have : (algebraMap K⟮u⟯ F r) ^ 2 + (algebraMap K F α * u + 1) * algebraMap K⟮u⟯ F r -
          u ^ 3 = 0 := by linear_combination h1
      rw [this, mul_zero]
    exact no_rational_solution_in_x α P Q hQ (sub_eq_zero.1 ((transcendental_iff.1 hu) _ e0))
  have hint : IsIntegral K⟮u⟯ v := ⟨q, hMon, by rw [← aeval_def]; exact hRoot5⟩
  have hirr : Irreducible q :=
    irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) hnr
  rw [IntermediateField.adjoin.finrank hint, ← minpoly.eq_of_irreducible_of_monic hirr hRoot5 hMon,
    hdeg]

theorem finrank_over_y_eq_three {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) (u v : F)
    (hu : Transcendental K u) (he : u ^ 2 + algebraMap K F α * v * u + u = v ^ 3) :
    finrank K⟮u⟯ (IntermediateField.adjoin K⟮u⟯ {v}) = 3 := by
  have hgu : algebraMap K⟮u⟯ F (IntermediateField.AdjoinSimple.gen K u) = u :=
    IntermediateField.AdjoinSimple.algebraMap_gen K u
  have hFourK : ∀ t : K, algebraMap K⟮u⟯ F (algebraMap K K⟮u⟯ t) = algebraMap K F t :=
    fun t => (IsScalarTower.algebraMap_apply K K⟮u⟯ F t).symm
  set g := IntermediateField.AdjoinSimple.gen K u with hg
  set q : K⟮u⟯[X] := X ^ 3 - C (algebraMap K K⟮u⟯ α * g) * X - C (g ^ 2 + g) with hq
  have hRoot5 : aeval v q = 0 := by
    simp only [hq, map_sub, map_add, map_pow, aeval_X, aeval_C, map_mul, map_one, hFourK, hgu]
    linear_combination -he
  have hMon : q.Monic := by rw [hq]; monicity!
  have hdeg : q.natDegree = 3 := by rw [hq]; compute_degree!
  have hnr : ∀ r : K⟮u⟯, ¬ q.IsRoot r := by
    intro r hr
    have h0 : q.eval r = 0 := hr
    have h1 := congrArg (algebraMap K⟮u⟯ F) h0
    simp only [hq, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one, map_sub,
      map_add, map_mul, map_pow, map_one, map_zero, hFourK, hgu] at h1
    obtain ⟨P, Q, hQ, hPairAux3, hPQ⟩ := exists_ratfunc_of_mem_adjoin (K := K) u (algebraMap K⟮u⟯ F r) r.2
    have e : aeval u (P ^ 3 - C α * X * P * Q ^ 2 - (X ^ 2 + X) * Q ^ 3) = aeval u Q ^ 3 *
        ((algebraMap K⟮u⟯ F r) ^ 3 - algebraMap K F α * u * algebraMap K⟮u⟯ F r - (u ^ 2 + u)) := by
      rw [hPQ]
      simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one]
      field_simp
    have e0 : aeval u (P ^ 3 - C α * X * P * Q ^ 2 - (X ^ 2 + X) * Q ^ 3) = 0 := by
      rw [e]
      have : (algebraMap K⟮u⟯ F r) ^ 3 - algebraMap K F α * u * algebraMap K⟮u⟯ F r -
          (u ^ 2 + u) = 0 := by linear_combination h1
      rw [this, mul_zero]
    exact no_rational_solution_in_y α P Q hQ (sub_eq_zero.1 ((transcendental_iff.1 hu) _ e0))
  have hint : IsIntegral K⟮u⟯ v := ⟨q, hMon, by rw [← aeval_def]; exact hRoot5⟩
  have hirr : Irreducible q :=
    irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) hnr
  rw [IntermediateField.adjoin.finrank hint, ← minpoly.eq_of_irreducible_of_monic hirr hRoot5 hMon,
    hdeg]

theorem derivation_y_formula (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (x y : F) (hD : NormalizedWeierstrassModel D α x y) :
    y ≠ 0 ∧ Transcendental (PadicAlgCl p) y ∧ Transcendental (PadicAlgCl p) (x / y) ∧
      finrank (PadicAlgCl p)⟮x⟯ F = 2 ∧ finrank (PadicAlgCl p)⟮y⟯ F = 3 ∧
      finrank (PadicAlgCl p)⟮x / y⟯ F = 2 := by
  have he := hD.eq
  have hy0 : y ≠ 0 := by
    intro h0
    apply hD.free
    have hx : x ^ 3 = 0 := by rw [← he, h0]; ring
    rw [pow_eq_zero_iff (by norm_num)] at hx
    rw [hx]
    exact isAlgebraic_zero
  have hyT : Transcendental (PadicAlgCl p) y := by
    intro hy
    obtain ⟨c, hc⟩ := exists_const_of_isAlgebraic3 hy
    apply hD.free
    refine ⟨X ^ 3 - C (α * c) * X - C (c ^ 2 + c), ?_, ?_⟩
    · have hm : (X ^ 3 - C (α * c) * X - C (c ^ 2 + c) : (PadicAlgCl p)[X]).Monic := by
        monicity!
      exact hm.ne_zero
    · simp only [map_sub, map_mul, map_pow, aeval_X, aeval_C, map_add, hc]
      linear_combination -he
  have hzBound3 : Transcendental (PadicAlgCl p) (x / y) := by
    intro hz
    obtain ⟨c, hc⟩ := exists_const_of_isAlgebraic3 hz
    have hx : x = algebraMap (PadicAlgCl p) F c * y := by rw [hc]; field_simp
    apply hyT
    refine ⟨C (c ^ 3) * X ^ 2 - C (1 + α * c) * X - 1, ?_, ?_⟩
    · intro h0
      have := congrArg (fun P => coeff P 0) h0
      simp at this
    · apply mul_left_cancel₀ hy0
      simp only [map_sub, map_mul, map_pow, aeval_X, aeval_C, map_add, map_one]
      rw [hx] at he
      linear_combination -he
  have hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2 := by
    rw [finrank_eq_of_adjoin_pair_top x y hD.gen]
    exact finrank_over_x_eq_two α x y hD.free he
  have hCubeBound3 : finrank (PadicAlgCl p)⟮y⟯ F = 3 := by
    rw [finrank_eq_of_adjoin_pair_top y x (by rw [Set.pair_comm]; exact hD.gen)]
    exact finrank_over_y_eq_three α y x hyT he
  have hd : finrank (PadicAlgCl p)⟮x / y⟯ F = 2 := by
    have h1 : x / y ∈ (PadicAlgCl p)⟮x / y, y⁻¹⟯ :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have h2 : y⁻¹ ∈ (PadicAlgCl p)⟮x / y, y⁻¹⟯ :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have hgen : (PadicAlgCl p)⟮x / y, y⁻¹⟯ = ⊤ := by
      rw [eq_top_iff, ← hD.gen, IntermediateField.adjoin_le_iff, Set.insert_subset_iff,
        Set.singleton_subset_iff]
      refine ⟨?_, ?_⟩
      · have h3 := div_mem h1 h2
        have h4 : x / y / y⁻¹ = x := by field_simp
        rw [h4] at h3
        exact h3
      · have h3 := inv_mem h2
        rw [inv_inv] at h3
        exact h3
    rw [finrank_eq_of_adjoin_pair_top (x / y) y⁻¹ hgen]
    refine finrank_over_x_eq_two α (x / y) y⁻¹ hzBound3 ?_
    have h5 : y⁻¹ ^ 2 + algebraMap (PadicAlgCl p) F α * (x / y) * y⁻¹ + y⁻¹ - (x / y) ^ 3 =
        (y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / y ^ 3 := by
      field_simp
      ring
    rw [he, sub_self, zero_div, sub_eq_zero] at h5
    exact h5
  exact ⟨hy0, hyT, hzBound3, hx2, hCubeBound3, hd⟩

theorem norm_lincomb_lt_one {K : Type*} [NormedField K] [IsUltrametricDist K] {x y c d : K}
    (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖c * x + d * y‖ < 1 := by
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_mul]
    calc ‖c‖ * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ < 1 := by rwa [one_mul]
  · rw [norm_mul]
    calc ‖d‖ * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg _)
      _ < 1 := by rwa [one_mul]

theorem norm_integer_le_one {p : ℕ} [Fact p.Prime] (c : Valued.integer (PadicAlgCl p)) :
    ‖(c : PadicAlgCl p)‖ ≤ 1 :=
  Valued.integer.mem_iff.1 c.2

theorem norm_lt_one_of_cube {K : Type*} [NormedField K] {x : K} (h : ‖x ^ 3‖ < 1) : ‖x‖ < 1 := by
  rw [norm_pow] at h
  by_contra hx
  push Not at hx
  exact absurd h (not_lt.2 (one_le_pow₀ hx))

theorem curve_reduction_nonsingular (p : ℕ) [Fact p.Prime] (α a b : PadicAlgCl p) (h1 : ‖α‖ ≤ 1)
    (h2 : ‖α ^ 3 - 27‖ = 1) (he : b ^ 2 + α * a * b + b = a ^ 3) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖2 * b + α * a + 1‖ = 1 ∨ ‖α * b - 3 * a ^ 2‖ = 1 := by
  let A : Valued.integer (PadicAlgCl p) := ⟨α, Valued.integer.mem_iff.2 h1⟩
  let A' : Valued.integer (PadicAlgCl p) := ⟨a, Valued.integer.mem_iff.2 ha⟩
  let B : Valued.integer (PadicAlgCl p) := ⟨b, Valued.integer.mem_iff.2 hb⟩
  have hA : (A : PadicAlgCl p) = α := rfl
  have hA' : (A' : PadicAlgCl p) = a := rfl
  have hB : (B : PadicAlgCl p) = b := rfl
  have key : ∀ (c d : Valued.integer (PadicAlgCl p)) (x y : PadicAlgCl p), ‖x‖ < 1 → ‖y‖ < 1 →
      ‖(c : PadicAlgCl p) * x + (d : PadicAlgCl p) * y‖ < 1 := fun c d x y hx hy =>
    norm_lincomb_lt_one (norm_integer_le_one c) (norm_integer_le_one d) hx hy
  by_contra hcon
  push Not at hcon
  obtain ⟨hu1, hv1⟩ := hcon
  have hu : ‖2 * b + α * a + 1‖ < 1 := by
    refine lt_of_le_of_ne ?_ hu1
    have := norm_integer_le_one (((2 : ℕ) : Valued.integer (PadicAlgCl p)) * B + A * A' + 1)
    simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
      Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
    convert this using 2 <;> push_cast <;> ring
  have hWitness : ‖α * b - 3 * a ^ 2‖ < 1 := by
    refine lt_of_le_of_ne ?_ hv1
    have := norm_integer_le_one (A * B + -(((3 : ℕ) : Valued.integer (PadicAlgCl p)) * A' ^ 2))
    simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
      Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
    convert this using 2 <;> push_cast <;> ring
  have h0 : ‖b * (1 - b)‖ < 1 := by
    have := key (-A') (-(((2 : ℕ) : Valued.integer (PadicAlgCl p)) * B)) _ _ hWitness hu
    simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
      Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
    convert this using 2
    linear_combination 3 * he
  have h1b : ‖1 - b‖ ≤ 1 := by
    have := norm_integer_le_one (1 + -B)
    simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
      Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
    rwa [← sub_eq_add_neg] at this
  have hsplit : ‖b‖ < 1 ∨ ‖1 - b‖ < 1 := by
    by_contra hs
    push Not at hs
    rw [norm_mul] at h0
    exact absurd h0 (not_lt.2 (one_le_mul_of_one_le_of_one_le hs.1 hs.2))
  rcases hsplit with hb1 | he1
  · have haLower2 : ‖a ^ 3‖ < 1 := by
      have := key (B + A * A' + 1) 0 _ _ hb1 hb1
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
        Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
      convert this using 2
      linear_combination (-1 : PadicAlgCl p) * he
    have hA7 := norm_lt_one_of_cube haLower2
    have hs : ‖2 * b + α * a + 1 - 2 * b‖ < 1 := by
      have := key 1 (-((2 : ℕ) : Valued.integer (PadicAlgCl p))) _ _ hu hb1
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
        Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
      convert this using 2
      ring
    have hBase4 : ‖(1 : PadicAlgCl p)‖ < 1 := by
      have := key 1 (-A) _ _ hs hA7
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
        Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
      convert this using 2
      ring
    rw [norm_one] at hBase4
    exact lt_irrefl _ hBase4
  · have s1 : ‖α * a + 3‖ < 1 := by
      have := key 1 ((2 : ℕ) : Valued.integer (PadicAlgCl p)) _ _ hu he1
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
        Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
      convert this using 2
      ring
    have s2 : ‖α - 3 * a ^ 2‖ < 1 := by
      have := key 1 A _ _ hWitness he1
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
        Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
      convert this using 2
      ring
    have hSumEstimate3 : ‖a ^ 3 + 1‖ < 1 := by
      have := key 1 (1 + -B + -((3 : ℕ) : Valued.integer (PadicAlgCl p)) + -(A * A')) _ _ s1 he1
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
        Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
      convert this using 2
      linear_combination (-1 : PadicAlgCl p) * he
    have hFrame6 : ‖α ^ 3 - 27‖ < 1 := by
      have := key (A ^ 2 + ((3 : ℕ) : Valued.integer (PadicAlgCl p)) * A' ^ 2 * A +
          ((9 : ℕ) : Valued.integer (PadicAlgCl p)) * A' ^ 4)
        (((27 : ℕ) : Valued.integer (PadicAlgCl p)) * (A' ^ 3 + -1)) _ _ s2 hSumEstimate3
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
        Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
      convert this using 2
      ring
    rw [h2] at hFrame6
    exact lt_irrefl _ hFrame6

theorem norm_sub_le_one {p : ℕ} [Fact p.Prime] (a b : PadicAlgCl p) (ha : ‖a‖ ≤ 1)
    (hb : ‖b‖ ≤ 1) : ‖a - b‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha (by rwa [norm_neg]))

theorem residueChartPoly_none_eq {p : ℕ} [Fact p.Prime] (α : PadicAlgCl p) :
    (residueChartPoly (none : CoordinateFamily α) : MvPolynomial (Fin 3) (PadicAlgCl p)) =
      MvPolynomial.monomial (Finsupp.single 0 3) 1 -
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 2 1) α -
        MvPolynomial.monomial (Finsupp.single 2 2) 1 := by
  show MvPolynomial.X 0 ^ 3 - MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
    MvPolynomial.X 2 ^ 2 = _
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial]
  simp only [MvPolynomial.X, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial,
    mul_one]

theorem residueChartPoly_none_coeff {p : ℕ} [Fact p.Prime] (α : PadicAlgCl p) (m : Fin 3 →₀ ℕ) :
    (residueChartPoly (none : CoordinateFamily α) : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m =
      (if Finsupp.single 0 3 = m then 1 else 0) -
        (if Finsupp.single 0 1 + Finsupp.single 2 1 = m then α else 0) -
        (if Finsupp.single 2 2 = m then 1 else 0) := by
  rw [residueChartPoly_none_eq, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub,
    MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]

theorem chart_derivation_integral {p : ℕ} [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (x y : F)
    (hD : NormalizedWeierstrassModel D α x y) (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2) : y ∉ (PadicAlgCl p)⟮x⟯ := by
  intro hm
  have htop : (PadicAlgCl p)⟮x⟯ = ⊤ := by
    rw [eq_top_iff, ← hD.gen, IntermediateField.adjoin_le_iff]
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    exact ⟨IntermediateField.mem_adjoin_simple_self _ _, hm⟩
  rw [htop, IntermediateField.finrank_top] at hx2
  norm_num at hx2

theorem chart_derivation_eq {p : ℕ} [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (x y : F)
    (hD : NormalizedWeierstrassModel D α x y) (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2) (a b c : PadicAlgCl p)
    (ha : a ≠ 0) (h : algebraMap (PadicAlgCl p) F a * y + algebraMap (PadicAlgCl p) F b * x +
      algebraMap (PadicAlgCl p) F c = 0) : False := by
  apply chart_derivation_integral F D α x y hD hx2
  have hx : x ∈ (PadicAlgCl p)⟮x⟯ := IntermediateField.mem_adjoin_simple_self _ x
  have h1 : algebraMap (PadicAlgCl p) F a * y ∈ (PadicAlgCl p)⟮x⟯ := by
    rw [show algebraMap (PadicAlgCl p) F a * y =
      -(algebraMap (PadicAlgCl p) F b * x + algebraMap (PadicAlgCl p) F c) by
        linear_combination h]
    exact neg_mem (add_mem (mul_mem (IntermediateField.algebraMap_mem _ b) hx)
      (IntermediateField.algebraMap_mem _ c))
  have h2 : algebraMap (PadicAlgCl p) F a ≠ 0 := (_root_.map_ne_zero _).2 ha
  have h3 := mul_mem (inv_mem (IntermediateField.algebraMap_mem ((PadicAlgCl p)⟮x⟯) a)) h1
  rwa [inv_mul_cancel_left₀ h2] at h3

theorem chart_polynomial_relation (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (x y : F) (hD : NormalizedWeierstrassModel D α x y)
    (h1 : ‖α‖ ≤ 1) (hy : y ≠ 0) (hz : Transcendental (PadicAlgCl p) (x / y))
    (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2) (hd : finrank (PadicAlgCl p)⟮x / y⟯ F = 2) :
    IsIntegralAnnulusPresentation (localParameter x y (none : CoordinateFamily α)) (0 : PadicAlgCl p) (complementaryCoordinate x y (none : CoordinateFamily α)) (residueChartPoly (none : CoordinateFamily α)) ∧
      D (localParameter x y (none : CoordinateFamily α)) ≠ 0 := by
  have hCoeff2 : D x ≠ 0 := by
    intro h0
    have hf := hD.field
    rw [h0] at hf
    apply chart_derivation_eq F D α x y hD hx2 2 α 1 two_ne_zero
    simp only [map_ofNat, map_one]
    linear_combination -hf
  have hDerivative := congrArg D hD.eq
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_algebraMap,
    smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one] at hDerivative
  have hDy : D y * D x = (3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y) * D x := by
    linear_combination hDerivative + D y * hD.field
  have hD2 : D y = 3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y := mul_right_cancel₀ hCoeff2 hDy
  refine ⟨?_, ?_⟩
  · show IsIntegralAnnulusPresentation (x / y) (0 : PadicAlgCl p) y⁻¹ (residueChartPoly (none : CoordinateFamily α))
    have hb : ∀ (b : Prop) [Decidable b] (t : PadicAlgCl p), ‖t‖ ≤ 1 →
        ‖(if b then t else 0)‖ ≤ 1 := by
      intro b _ t ht
      split_ifs <;> simp [ht]
    exact
      { thin := by simp
        free := hz
        gen := by
          rw [eq_top_iff, ← hD.gen, IntermediateField.adjoin_le_iff]
          have hz' : x / y ∈ (PadicAlgCl p)⟮x / y, y⁻¹⟯ :=
            IntermediateField.subset_adjoin _ _ (by simp)
          have he : y⁻¹ ∈ (PadicAlgCl p)⟮x / y, y⁻¹⟯ :=
            IntermediateField.subset_adjoin _ _ (by simp)
          simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
          refine ⟨?_, ?_⟩
          · convert div_mem hz' he using 1
            field_simp
          · convert inv_mem he using 1
            exact (inv_inv y).symm
        int := by
          intro m
          rw [residueChartPoly_none_coeff]
          exact norm_sub_le_one _ _
            (norm_sub_le_one _ _ (hb _ _ (by simp)) (hb _ _ h1)) (hb _ _ (by simp))
        zero := by
          rw [residueChartPoly_none_coeff]
          simp
        one := by
          rw [residueChartPoly_none_coeff]
          simp [Finsupp.single_eq_single_iff]
        root := by
          show y⁻¹ = MvPolynomial.aeval ![x / y, algebraMap (PadicAlgCl p) F 0 / (x / y), y⁻¹]
            (MvPolynomial.X 0 ^ 3 - MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
              MvPolynomial.X 2 ^ 2)
          simp only [map_sub, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.head_cons]
          field_simp
          linear_combination hD.eq
        least := by
          rw [hd]
          have e : (X - MvPolynomial.aeval ![C (x / y), C (algebraMap (PadicAlgCl p) F 0 / (x / y)),
              X] (residueChartPoly (none : CoordinateFamily α)) : F[X]) = C 1 * X ^ 2 +
                C (1 + algebraMap (PadicAlgCl p) F α * (x / y)) * X + C (-(x / y) ^ 3) := by
            show X - MvPolynomial.aeval _ (MvPolynomial.X 0 ^ 3 -
              MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 2 ^ 2) = _
            simp only [map_sub, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
              Polynomial.algebraMap_apply]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
              Matrix.head_cons, map_add, map_mul, map_neg, map_one, map_pow]
            ring
          rw [e, natDegree_quadratic one_ne_zero] }
  · show D (x / y) ≠ 0
    intro h0
    have e : x = x / y * y := by field_simp
    have h3 : D x = x / y * D y := by
      conv_lhs => rw [e]
      rw [Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul]
    have h4 : y * D x = x * D y := by
      rw [h3]
      field_simp
    have h5 : y * (y + algebraMap (PadicAlgCl p) F α * x + 2) = 0 := by
      linear_combination -h4 + y * hD.field - x * hD2 + 3 * hD.eq
    rcases mul_eq_zero.1 h5 with h6 | h6
    · exact hy h6
    · apply chart_derivation_eq F D α x y hD hx2 1 α 2 one_ne_zero
      simp only [map_ofNat, map_one, one_mul]
      exact h6

theorem transcendental_sub_algebraMap2 {K F : Type} [Field K] [Field F] [Algebra K F] {x : F}
    (hx : Transcendental K x) (a : K) : Transcendental K (x - algebraMap K F a) := by
  intro h
  apply hx
  simpa using h.add (isAlgebraic_algebraMap (R := K) (A := F) a)

theorem adjoin_sub_algebraMap {K F : Type} [Field K] [Field F] [Algebra K F] (x : F) (a : K) :
    K⟮x - algebraMap K F a⟯ = K⟮x⟯ := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact sub_mem (IntermediateField.mem_adjoin_simple_self K x)
      (IntermediateField.algebraMap_mem _ a)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have := add_mem (IntermediateField.mem_adjoin_simple_self K (x - algebraMap K F a))
      (IntermediateField.algebraMap_mem K⟮x - algebraMap K F a⟯ a)
    simpa using this

theorem mem_of_sub_algebraMap_mem {K F : Type} [Field K] [Field F] [Algebra K F]
    {E : IntermediateField K F} {u : F} (a : K) (h : u - algebraMap K F a ∈ E) : u ∈ E := by
  simpa using add_mem h (E.algebraMap_mem a)

theorem intermediateField_eq_top_of_mem {K F : Type} [Field K] [Field F] [Algebra K F] {x y : F}
    (h : K⟮x, y⟯ = ⊤) {E : IntermediateField K F} (hx : x ∈ E) (hy : y ∈ E) : E = ⊤ := by
  rw [eq_top_iff, ← h, IntermediateField.adjoin_le_iff]
  exact Set.insert_subset_iff.2 ⟨hx, Set.singleton_subset_iff.2 hy⟩

theorem derivation_const_eq_zero (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {x y : F}
    (hD : NormalizedWeierstrassModel D α x y) (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2) :
    y ∉ (PadicAlgCl p)⟮x⟯ := by
  intro hy
  have h := intermediateField_eq_top_of_mem hD.gen (IntermediateField.mem_adjoin_simple_self _ x) hy
  have h1 := IntermediateField.finrank_eq_one_iff_eq_top.2 h
  omega

theorem natCast_ne_zero_in_field (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (n : ℕ) (hn : n ≠ 0) : (n : F) ≠ 0 := by
  have : algebraMap (PadicAlgCl p) F n ≠ 0 :=
    (_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 hn)
  simpa using this

theorem derivation_x_ne_zero (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {x y : F}
    (hD : NormalizedWeierstrassModel D α x y) (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2) : D x ≠ 0 := by
  intro h0
  apply derivation_const_eq_zero p hD hx2
  have h2 : ((2 : ℕ) : F) ≠ 0 := natCast_ne_zero_in_field p 2 (by norm_num)
  have hy : y = algebraMap (PadicAlgCl p) F (-(2 : PadicAlgCl p)⁻¹) *
      (algebraMap (PadicAlgCl p) F α * x + 1) := by
    have := hD.field
    rw [h0] at this
    simp only [map_neg, map_inv₀, map_ofNat]
    push_cast at h2
    field_simp
    linear_combination -this
  rw [hy]
  exact mul_mem (IntermediateField.algebraMap_mem _ _) (add_mem (mul_mem
    (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self _ x))
    (one_mem _))

theorem derivation_y_ne_zero (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {x y : F}
    (hD : NormalizedWeierstrassModel D α x y) (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2) : D y ≠ 0 := by
  have hx := derivation_x_ne_zero p hD hx2
  have hd : D y = 3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y := by
    have h := congrArg D hD.eq
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, D.map_algebraMap,
      smul_eq_mul] at h
    rw [hD.field] at h hx
    apply mul_left_cancel₀ hx
    simp only [nsmul_eq_mul] at h
    push_cast at h
    linear_combination h
  intro h0
  rw [h0] at hd
  apply derivation_const_eq_zero p hD hx2
  have h3 : ((3 : ℕ) : F) ≠ 0 := natCast_ne_zero_in_field p 3 (by norm_num)
  push_cast at h3
  by_cases hα : α = 0
  · exfalso
    apply hD.free
    have : x = 0 := by
      rw [hα, map_zero, zero_mul, sub_zero] at hd
      have : x ^ 2 = 0 := by
        rcases mul_eq_zero.1 hd.symm with h | h
        · exact absurd h h3
        · exact h
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    rw [this]
    exact isAlgebraic_zero
  · have hα' : algebraMap (PadicAlgCl p) F α ≠ 0 := (_root_.map_ne_zero _).2 hα
    have hy : y = algebraMap (PadicAlgCl p) F (3 * α⁻¹) * (x * x) := by
      simp only [map_mul, map_inv₀, map_ofNat]
      field_simp
      linear_combination hd
    rw [hy]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (mul_mem (IntermediateField.mem_adjoin_simple_self _ x)
        (IntermediateField.mem_adjoin_simple_self _ x))

theorem integral_coeff_mul {p : ℕ} [Fact p.Prime] {P Q : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hQ : ∀ m, ‖Q.coeff m‖ ≤ 1) : ∀ m, ‖(P + Q).coeff m‖ ≤ 1 := by
  intro m
  have e : (P + Q).coeff m = P.coeff m + Q.coeff m := by simp
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hP m) (hQ m))

theorem integral_coeff_neg {p : ℕ} [Fact p.Prime] {P : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) : ∀ m, ‖(-P).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_neg, norm_neg]
  exact hP m

theorem integral_coeff_add {p : ℕ} [Fact p.Prime] {P Q : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hQ : ∀ m, ‖Q.coeff m‖ ≤ 1) : ∀ m, ‖(P - Q).coeff m‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact integral_coeff_mul hP (integral_coeff_neg hQ)

theorem integral_coeff_sub {p : ℕ} [Fact p.Prime] {P Q : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hQ : ∀ m, ‖Q.coeff m‖ ≤ 1) : ∀ m, ‖(P * Q).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul]
  calc _ ≤ 1 * 1 := mul_le_mul (hP _) (hQ _) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem integral_coeff_C {p : ℕ} [Fact p.Prime] {c : PadicAlgCl p} (hc : ‖c‖ ≤ 1) :
    ∀ m, ‖(MvPolynomial.C c : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_C]
  split_ifs
  · exact hc
  · simp

theorem integral_coeff_X {p : ℕ} [Fact p.Prime] (i : Fin 3) :
    ∀ m, ‖(MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_X]
  split_ifs
  · simp
  · simp

theorem integral_coeff_X_pow {p : ℕ} [Fact p.Prime] (i : Fin 3) (n : ℕ) :
    ∀ m, ‖(MvPolynomial.X i ^ n : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_X_pow]
  split_ifs
  · simp
  · simp

theorem norm_natCast_le_one3 {p : ℕ} [Fact p.Prime] (n : ℕ) : ‖(n : PadicAlgCl p)‖ ≤ 1 :=
  IsUltrametricDist.norm_natCast_le_one _ n

theorem norm_mul_le_one2 {p : ℕ} [Fact p.Prime] {u v : PadicAlgCl p} (hu : ‖u‖ ≤ 1)
    (hWitness : ‖v‖ ≤ 1) : ‖u * v‖ ≤ 1 := by
  rw [norm_mul]
  calc _ ≤ 1 * 1 := mul_le_mul hu hWitness (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem norm_add_le_one2 {p : ℕ} [Fact p.Prime] {u v : PadicAlgCl p} (hu : ‖u‖ ≤ 1)
    (hWitness : ‖v‖ ≤ 1) : ‖u + v‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu hWitness)

theorem norm_sub_le_one_of_le {p : ℕ} [Fact p.Prime] {u v : PadicAlgCl p} (hu : ‖u‖ ≤ 1)
    (hWitness : ‖v‖ ≤ 1) : ‖u - v‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact norm_add_le_one2 hu (by rwa [norm_neg])

theorem vec3_zero {R : Type} (a b c : R) : (![a, b, c] : Fin 3 → R) 0 = a := rfl

theorem vec3_two {R : Type} (a b c : R) : (![a, b, c] : Fin 3 → R) 2 = c := rfl

theorem chart_derivation_bound (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (x y : F)
    (hD : NormalizedWeierstrassModel D α x y) (h1 : ‖α‖ ≤ 1) (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2)
    (a b : PadicAlgCl p) (he : b ^ 2 + α * a * b + b = a ^ 3) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hf : ‖2 * b + α * a + 1‖ = 1) :
    IsIntegralAnnulusPresentation (x - algebraMap (PadicAlgCl p) F a) (0 : PadicAlgCl p)
      (y - algebraMap (PadicAlgCl p) F b)
      (MvPolynomial.C (-(2 * b + α * a + 1)⁻¹) *
        (MvPolynomial.C (α * b - 3 * a ^ 2) * MvPolynomial.X 0 + MvPolynomial.X 2 ^ 2 +
          MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
          MvPolynomial.C (3 * a) * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 ^ 3)) ∧
      D (x - algebraMap (PadicAlgCl p) F a) ≠ 0 := by
  have hfNeZero2 : 2 * b + α * a + 1 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hf
    exact zero_ne_one hf
  have hι : algebraMap (PadicAlgCl p) F (2 * b + α * a + 1) ≠ 0 := (_root_.map_ne_zero _).2 hfNeZero2
  have heBound2 := congrArg (algebraMap (PadicAlgCl p) F) he
  simp only [map_add, map_mul, map_pow, map_ofNat, map_one] at heBound2 hι
  have hk : ‖-(2 * b + α * a + 1)⁻¹‖ ≤ 1 := by rw [norm_neg, norm_inv, hf, inv_one]
  have h3 : ‖(3 : PadicAlgCl p)‖ ≤ 1 := by exact_mod_cast norm_natCast_le_one3 (p := p) 3
  have haAux6 : ‖a ^ 2‖ ≤ 1 := by rw [pow_two]; exact norm_mul_le_one2 ha ha
  have hfx : ‖α * b - 3 * a ^ 2‖ ≤ 1 :=
    norm_sub_le_one_of_le (norm_mul_le_one2 h1 hb) (norm_mul_le_one2 h3 haAux6)
  have h3a : ‖3 * a‖ ≤ 1 := norm_mul_le_one2 h3 ha
  refine ⟨⟨by simp, transcendental_sub_algebraMap2 hD.free a, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · apply intermediateField_eq_top_of_mem hD.gen
    · exact mem_of_sub_algebraMap_mem a (IntermediateField.mem_adjoin_pair_left _ _ _)
    · exact mem_of_sub_algebraMap_mem b (IntermediateField.mem_adjoin_pair_right _ _ _)
  · exact integral_coeff_sub (integral_coeff_C hk) (integral_coeff_add (integral_coeff_add
      (integral_coeff_mul (integral_coeff_mul (integral_coeff_sub (integral_coeff_C hfx)
      (integral_coeff_X 0)) (integral_coeff_X_pow 2 2)) (integral_coeff_sub
      (integral_coeff_sub (integral_coeff_C h1) (integral_coeff_X 0)) (integral_coeff_X 2)))
      (integral_coeff_sub (integral_coeff_C h3a) (integral_coeff_X_pow 0 2)))
      (integral_coeff_X_pow 0 3))
  · rw [← MvPolynomial.constantCoeff_eq]
    simp
  · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_X_pow,
      MvPolynomial.coeff_mul_X', Finsupp.single_eq_single_iff, mul_assoc]
  · have key : (2 * algebraMap (PadicAlgCl p) F b + algebraMap (PadicAlgCl p) F α *
        algebraMap (PadicAlgCl p) F a + 1) * (y - algebraMap (PadicAlgCl p) F b) +
        ((algebraMap (PadicAlgCl p) F α * algebraMap (PadicAlgCl p) F b -
          3 * algebraMap (PadicAlgCl p) F a ^ 2) * (x - algebraMap (PadicAlgCl p) F a) +
        (y - algebraMap (PadicAlgCl p) F b) ^ 2 + algebraMap (PadicAlgCl p) F α *
          (x - algebraMap (PadicAlgCl p) F a) * (y - algebraMap (PadicAlgCl p) F b) -
        3 * algebraMap (PadicAlgCl p) F a * (x - algebraMap (PadicAlgCl p) F a) ^ 2 -
        (x - algebraMap (PadicAlgCl p) F a) ^ 3) = 0 := by
      linear_combination hD.eq - heBound2
    simp only [map_mul, map_add, map_sub, map_pow, map_neg, map_inv₀, map_ofNat, map_one,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, vec3_zero, vec3_two]
    rw [eq_comm, neg_mul, neg_eq_iff_eq_neg, inv_mul_eq_iff_eq_mul₀ hι]
    linear_combination key
  · rw [adjoin_sub_algebraMap, hx2]
    have hq : (Polynomial.X - MvPolynomial.aeval ![Polynomial.C (x - algebraMap (PadicAlgCl p) F a),
        Polynomial.C (algebraMap (PadicAlgCl p) F 0 / (x - algebraMap (PadicAlgCl p) F a)),
        Polynomial.X]
        (MvPolynomial.C (-(2 * b + α * a + 1)⁻¹) *
        (MvPolynomial.C (α * b - 3 * a ^ 2) * MvPolynomial.X 0 + MvPolynomial.X 2 ^ 2 +
          MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
          MvPolynomial.C (3 * a) * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 ^ 3)) : F[X]) =
        Polynomial.C (-algebraMap (PadicAlgCl p) F (-(2 * b + α * a + 1)⁻¹)) * Polynomial.X ^ 2 +
        Polynomial.C (1 - algebraMap (PadicAlgCl p) F (-(2 * b + α * a + 1)⁻¹) *
          algebraMap (PadicAlgCl p) F α * (x - algebraMap (PadicAlgCl p) F a)) * Polynomial.X +
        Polynomial.C (-algebraMap (PadicAlgCl p) F (-(2 * b + α * a + 1)⁻¹) *
          (algebraMap (PadicAlgCl p) F (α * b - 3 * a ^ 2) * (x - algebraMap (PadicAlgCl p) F a) -
          algebraMap (PadicAlgCl p) F (3 * a) * (x - algebraMap (PadicAlgCl p) F a) ^ 2 -
          (x - algebraMap (PadicAlgCl p) F a) ^ 3)) := by
      simp only [map_mul, map_add, map_sub, map_pow, map_neg, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, Polynomial.algebraMap_apply, Polynomial.C_1,
        vec3_zero, vec3_two]
      ring
    rw [hq]
    refine Polynomial.natDegree_quadratic ?_
    rw [neg_ne_zero, map_neg, neg_ne_zero]
    exact (_root_.map_ne_zero _).2 (inv_ne_zero hfNeZero2)
  · rw [map_sub, D.map_algebraMap, sub_zero]
    exact derivation_x_ne_zero p hD hx2

theorem chart_derivation_residue (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (x y : F)
    (hD : NormalizedWeierstrassModel D α x y) (h1 : ‖α‖ ≤ 1) (hy : Transcendental (PadicAlgCl p) y)
    (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2) (hCubeBound3 : finrank (PadicAlgCl p)⟮y⟯ F = 3)
    (a b : PadicAlgCl p) (he : b ^ 2 + α * a * b + b = a ^ 3) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hf : ‖α * b - 3 * a ^ 2‖ = 1) :
    IsIntegralAnnulusPresentation (y - algebraMap (PadicAlgCl p) F b) (0 : PadicAlgCl p)
      (x - algebraMap (PadicAlgCl p) F a)
      (MvPolynomial.C (-(α * b - 3 * a ^ 2)⁻¹) *
        (MvPolynomial.C (2 * b + α * a + 1) * MvPolynomial.X 0 + MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
          MvPolynomial.C (3 * a) * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3)) ∧
      D (y - algebraMap (PadicAlgCl p) F b) ≠ 0 := by
  have hfNeZero2 : α * b - 3 * a ^ 2 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hf
    exact zero_ne_one hf
  have hι : algebraMap (PadicAlgCl p) F (α * b - 3 * a ^ 2) ≠ 0 :=
    (_root_.map_ne_zero _).2 hfNeZero2
  have heBound2 := congrArg (algebraMap (PadicAlgCl p) F) he
  simp only [map_add, map_mul, map_pow] at heBound2
  simp only [map_sub, map_mul, map_pow, map_ofNat] at hι
  have hk : ‖-(α * b - 3 * a ^ 2)⁻¹‖ ≤ 1 := by rw [norm_neg, norm_inv, hf, inv_one]
  have h2 : ‖(2 : PadicAlgCl p)‖ ≤ 1 := by exact_mod_cast norm_natCast_le_one3 (p := p) 2
  have h3 : ‖(3 : PadicAlgCl p)‖ ≤ 1 := by exact_mod_cast norm_natCast_le_one3 (p := p) 3
  have hfy : ‖2 * b + α * a + 1‖ ≤ 1 := norm_add_le_one2 (norm_add_le_one2
    (norm_mul_le_one2 h2 hb) (norm_mul_le_one2 h1 ha)) norm_one.le
  have h3a : ‖3 * a‖ ≤ 1 := norm_mul_le_one2 h3 ha
  refine ⟨⟨by simp, transcendental_sub_algebraMap2 hy b, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · apply intermediateField_eq_top_of_mem hD.gen
    · exact mem_of_sub_algebraMap_mem a (IntermediateField.mem_adjoin_pair_right _ _ _)
    · exact mem_of_sub_algebraMap_mem b (IntermediateField.mem_adjoin_pair_left _ _ _)
  · exact integral_coeff_sub (integral_coeff_C hk) (integral_coeff_add (integral_coeff_add
      (integral_coeff_mul (integral_coeff_mul (integral_coeff_sub (integral_coeff_C hfy)
      (integral_coeff_X 0)) (integral_coeff_X_pow 0 2)) (integral_coeff_sub
      (integral_coeff_sub (integral_coeff_C h1) (integral_coeff_X 0)) (integral_coeff_X 2)))
      (integral_coeff_sub (integral_coeff_C h3a) (integral_coeff_X_pow 2 2)))
      (integral_coeff_X_pow 2 3))
  · rw [← MvPolynomial.constantCoeff_eq]
    simp
  · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_X_pow,
      MvPolynomial.coeff_mul_X', Finsupp.single_eq_single_iff, mul_assoc]
  · have key : (algebraMap (PadicAlgCl p) F α * algebraMap (PadicAlgCl p) F b -
        3 * algebraMap (PadicAlgCl p) F a ^ 2) * (x - algebraMap (PadicAlgCl p) F a) +
        ((2 * algebraMap (PadicAlgCl p) F b + algebraMap (PadicAlgCl p) F α *
          algebraMap (PadicAlgCl p) F a + 1) * (y - algebraMap (PadicAlgCl p) F b) +
        (y - algebraMap (PadicAlgCl p) F b) ^ 2 + algebraMap (PadicAlgCl p) F α *
          (y - algebraMap (PadicAlgCl p) F b) * (x - algebraMap (PadicAlgCl p) F a) -
        3 * algebraMap (PadicAlgCl p) F a * (x - algebraMap (PadicAlgCl p) F a) ^ 2 -
        (x - algebraMap (PadicAlgCl p) F a) ^ 3) = 0 := by
      linear_combination hD.eq - heBound2
    simp only [map_mul, map_add, map_sub, map_pow, map_neg, map_inv₀, map_ofNat, map_one,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, vec3_zero, vec3_two]
    rw [eq_comm, neg_mul, neg_eq_iff_eq_neg, inv_mul_eq_iff_eq_mul₀ hι]
    linear_combination key
  · rw [adjoin_sub_algebraMap, hCubeBound3]
    have hq : (Polynomial.X - MvPolynomial.aeval ![Polynomial.C (y - algebraMap (PadicAlgCl p) F b),
        Polynomial.C (algebraMap (PadicAlgCl p) F 0 / (y - algebraMap (PadicAlgCl p) F b)),
        Polynomial.X]
        (MvPolynomial.C (-(α * b - 3 * a ^ 2)⁻¹) *
        (MvPolynomial.C (2 * b + α * a + 1) * MvPolynomial.X 0 + MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
          MvPolynomial.C (3 * a) * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3)) : F[X]) =
        Polynomial.C (algebraMap (PadicAlgCl p) F (-(α * b - 3 * a ^ 2)⁻¹)) * Polynomial.X ^ 3 +
        Polynomial.C (algebraMap (PadicAlgCl p) F (-(α * b - 3 * a ^ 2)⁻¹) *
          algebraMap (PadicAlgCl p) F (3 * a)) * Polynomial.X ^ 2 +
        Polynomial.C (1 - algebraMap (PadicAlgCl p) F (-(α * b - 3 * a ^ 2)⁻¹) *
          algebraMap (PadicAlgCl p) F α * (y - algebraMap (PadicAlgCl p) F b)) * Polynomial.X +
        Polynomial.C (-algebraMap (PadicAlgCl p) F (-(α * b - 3 * a ^ 2)⁻¹) *
          (algebraMap (PadicAlgCl p) F (2 * b + α * a + 1) *
            (y - algebraMap (PadicAlgCl p) F b) + (y - algebraMap (PadicAlgCl p) F b) ^ 2)) := by
      simp only [map_mul, map_add, map_sub, map_pow, map_neg, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, Polynomial.algebraMap_apply, Polynomial.C_1,
        vec3_zero, vec3_two]
      ring
    rw [hq]
    refine Polynomial.natDegree_cubic ?_
    rw [map_neg, neg_ne_zero]
    exact (_root_.map_ne_zero _).2 (inv_ne_zero hfNeZero2)
  · rw [map_sub, D.map_algebraMap, sub_zero]
    exact derivation_y_ne_zero p hD hx2

theorem chart_derivation_unit (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (x y : F) (hD : NormalizedWeierstrassModel D α x y)
    (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (q : Quotient (coordinateReductionSetoid α))
    (hy : Transcendental (PadicAlgCl p) y) (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2)
    (hCubeBound3 : finrank (PadicAlgCl p)⟮y⟯ F = 3)
    (hs : ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1 ∨ ‖α * (rep q).2 - 3 * (rep q).1 ^ 2‖ = 1) :
    IsIntegralAnnulusPresentation (localParameter x y (some q : CoordinateFamily α)) (0 : PadicAlgCl p) (complementaryCoordinate x y (some q : CoordinateFamily α)) (residueChartPoly (some q : CoordinateFamily α)) ∧
      D (localParameter x y (some q : CoordinateFamily α)) ≠ 0 := by
  have hq : (rep q).2 ^ 2 + α * (rep q).1 * (rep q).2 + (rep q).2 = (rep q).1 ^ 3 ∧
      ‖(rep q).1‖ ≤ 1 ∧ ‖(rep q).2‖ ≤ 1 := q.out.2
  simp only [localParameter, complementaryCoordinate, residueChartPoly]
  split_ifs with hf
  · exact chart_derivation_bound p F D α x y hD h1 hx2 _ _ hq.1 hq.2.1 hq.2.2 hf
  · exact chart_derivation_residue p F D α x y hD h1 hy hx2 hCubeBound3 _ _ hq.1 hq.2.1 hq.2.2
      (hs.resolve_left hf)

theorem dim_le_of_le2 {γ γ' : Γ} (h0 : γ ≠ 0) (h : γ ≤ γ') : size2 γ ≤ size2 γ' := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe m =>
    induction γ' using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe n =>
      rw [WithZero.coe_le_coe] at h
      have h' : Multiplicative.toAdd m ≤ Multiplicative.toAdd n := h
      simp only [size2, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
      rcases Prod.Lex.le_iff.1 h' with h1 | ⟨h1, _⟩
      · exact h1.le
      · exact h1.le

theorem le_one_of_order_zero_dim_nonpos {γ : Γ} (ho : secondaryOrder γ = 0) (hl : size2 γ ≤ 0) : γ ≤ 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact zero_le'
  | coe m =>
    simp only [size2, secondaryOrder, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_eq_zero] at ho hl
    rw [show (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_le_coe]
    show Multiplicative.toAdd m ≤ toLex ((0 : ℝ), (0 : ℤ))
    rw [Prod.Lex.le_iff]
    rcases hl.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, ho.le⟩

theorem eq_one_of_dim_order_zero5 {γ : Γ} (h0 : γ ≠ 0) (ho : secondaryOrder γ = 0) (hl : size2 γ = 0) : γ = 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe m =>
    simp only [size2, secondaryOrder, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_eq_zero] at ho hl
    rw [show (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_inj]
    exact (Prod.ext hl ho : ofLex (Multiplicative.toAdd m) = ((0 : ℝ), (0 : ℤ)))

theorem lt_one_of_dim_neg2 {γ : Γ} (hl : size2 γ < 0) : γ < 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact zero_lt_one
  | coe m =>
    simp only [size2, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl
    rw [show (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_lt_coe]
    show Multiplicative.toAdd m < toLex ((0 : ℝ), (0 : ℤ))
    rw [Prod.Lex.lt_iff]
    exact Or.inl hl

theorem exists_radius_near (p : ℕ) [Fact p.Prime] (r ε : ℝ) (hr : r < 1) (hε : 0 < ε) :
    ∃ ρ : PadicAlgCl p, ρ ≠ 0 ∧ ‖ρ‖ < 1 ∧ r < ‖ρ‖ ∧ -ε < Real.log ‖ρ‖ := by
  have hqLower : ‖(p : PadicAlgCl p)‖ < 1 := by
    have := PadicAlgCl.norm_extends p (p : ℚ_[p])
    rw [map_natCast] at this
    rw [this]; exact Padic.norm_p_lt_one
  have hqPos2 : 0 < ‖(p : PadicAlgCl p)‖ := by
    rw [norm_pos_iff]; exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hLBound : Real.log ‖(p : PadicAlgCl p)‖ < 0 := Real.log_neg hqPos2 hqLower
  have hRPrimeSign : (0 : ℝ) < max r (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hMaxRLt : max r (1 / 2) < 1 := max_lt hr (by norm_num)
  have hm0 : max (-ε) (Real.log (max r (1 / 2))) < 0 :=
    max_lt (by linarith) (Real.log_neg hRPrimeSign hMaxRLt)
  obtain ⟨n, hn⟩ :=
    exists_nat_gt (Real.log ‖(p : PadicAlgCl p)‖ / max (-ε) (Real.log (max r (1 / 2))))
  have hnpos : (0 : ℝ) < n := lt_trans (div_pos_of_neg_of_neg hLBound hm0) hn
  have hnNonneg : 0 < n := by exact_mod_cast hnpos
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) hnNonneg
  have hRhoPos : ρ ≠ 0 := by
    rintro rfl
    rw [zero_pow hnNonneg.ne'] at hρ
    rw [← hρ, norm_zero] at hqPos2
    exact lt_irrefl _ hqPos2
  have hRhoPos2 : 0 < ‖ρ‖ := norm_pos_iff.2 hRhoPos
  have hlog : Real.log ‖ρ‖ = Real.log ‖(p : PadicAlgCl p)‖ / n := by
    rw [← hρ, norm_pow, Real.log_pow]
    field_simp
  have hlt : max (-ε) (Real.log (max r (1 / 2))) < Real.log ‖ρ‖ := by
    rw [hlog, lt_div_iff₀ hnpos]
    have := (div_lt_iff_of_neg hm0).1 hn
    linarith [mul_comm (n : ℝ) (max (-ε) (Real.log (max r (1 / 2))))]
  refine ⟨ρ, hRhoPos, ?_, ?_, ?_⟩
  · exact (Real.log_neg_iff hRhoPos2).1 (by rw [hlog]; exact div_neg_of_neg_of_pos hLBound hnpos)
  · have h1 : Real.log (max r (1 / 2)) < Real.log ‖ρ‖ := lt_of_le_of_lt (le_max_right _ _) hlt
    have h2 : max r (1 / 2) < ‖ρ‖ := (Real.log_lt_log_iff hRPrimeSign hRhoPos2).1 h1
    exact lt_of_le_of_lt (le_max_left _ _) h2
  · exact lt_of_le_of_lt (le_max_left _ _) hlt

theorem mul_neg_le_of_small (c s ε : ℝ) (hs : s < 0) (hε : -s < ε / (|c| + 1)) : c * s ≤ ε := by
  have h1 : c * s ≤ |c| * -s := by
    have := le_abs_self (c * s)
    rw [abs_mul, abs_of_neg hs] at this
    exact this
  have h2 : 0 < |c| + 1 := by positivity
  have h3 : (|c| + 1) * -s < ε := by rwa [lt_div_iff₀ h2, mul_comm] at hε
  nlinarith [abs_nonneg c]

theorem admissible_zero_center {p : ℕ} [Fact p.Prime] {ρ : PadicAlgCl p} (h0 : ρ ≠ 0) (h1 : ‖ρ‖ < 1) :
    AdmissibleRadius (0 : PadicAlgCl p) 0 ρ :=
  ⟨Or.inr rfl, h0, h1, by rw [norm_zero, max_eq_right (norm_nonneg _)]; exact norm_pos_iff.2 h0⟩

theorem admissible_valuation_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z : F}
    {H : AdmissibleTransformation l D z (0 : PadicAlgCl p)} {w : Valuation F Γ} (hw : H.Germ true w) {g : F}
    (hg : g ≠ 0) :
    ∃ r : ℝ, r < 1 ∧ ∀ ρ : PadicAlgCl p, ρ ≠ 0 → ‖ρ‖ < 1 → r < ‖ρ‖ →
      size2 (H.v 0 ρ g) = size2 (w g) + secondaryOrder (w g) * Real.log ‖ρ‖ := by
  obtain ⟨r, hr, h⟩ := hw.2 g hg
  refine ⟨r, hr, fun ρ h0 h1 h2 => ?_⟩
  simpa using h ρ (admissible_zero_center h0 h1) (by simpa using h2)

theorem admissible_derivation_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z : F}
    {H : AdmissibleTransformation l D z (0 : PadicAlgCl p)} {w : Valuation F Γ} (hw : H.Germ true w) {g : F}
    (hg : g ≠ 0) (M : ℝ) (h : ∀ ρ : PadicAlgCl p, ρ ≠ 0 → ‖ρ‖ < 1 → size2 (H.v 0 ρ g) ≤ M) :
    size2 (w g) ≤ M := by
  obtain ⟨r, hr, hg'⟩ := admissible_valuation_bound hw hg
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨ρ, h0, h1, h2, h3⟩ :=
    exists_radius_near p r (ε / (|((secondaryOrder (w g) : ℤ) : ℝ)| + 1)) hr (by positivity)
  have e := hg' ρ h0 h1 h2
  have hle := h ρ h0 h1
  have hs : Real.log ‖ρ‖ < 0 := Real.log_neg (norm_pos_iff.2 h0) h1
  have := mul_neg_le_of_small (-((secondaryOrder (w g) : ℤ) : ℝ)) (Real.log ‖ρ‖) ε hs
    (by rw [abs_neg]; linarith)
  linarith

theorem admissible_dim_formula {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z : F}
    {H : AdmissibleTransformation l D z (0 : PadicAlgCl p)} {w : Valuation F Γ} (hw : H.Germ true w) {g : F}
    (hg : g ≠ 0) (M N : ℝ)
    (h : ∀ ρ : PadicAlgCl p, ρ ≠ 0 → ‖ρ‖ < 1 → M + N * Real.log ‖ρ‖ ≤ size2 (H.v 0 ρ g)) :
    M ≤ size2 (w g) := by
  obtain ⟨r, hr, hg'⟩ := admissible_valuation_bound hw hg
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨ρ, h0, h1, h2, h3⟩ :=
    exists_radius_near p r (ε / (|((secondaryOrder (w g) : ℤ) : ℝ) - N| + 1)) hr (by positivity)
  have e := hg' ρ h0 h1 h2
  have hle := h ρ h0 h1
  have hs : Real.log ‖ρ‖ < 0 := Real.log_neg (norm_pos_iff.2 h0) h1
  have := mul_neg_le_of_small (((secondaryOrder (w g) : ℤ) : ℝ) - N) (Real.log ‖ρ‖) ε hs (by linarith)
  linarith

theorem admissible_order_formula {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z : F}
    {H : AdmissibleTransformation l D z (0 : PadicAlgCl p)} {w : Valuation F Γ} (hw : H.Germ true w)
    (t : PadicAlgCl p) :
    size2 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ ∧
      secondaryOrder (w (algebraMap (PadicAlgCl p) F t)) = 0 := by
  by_cases ht : t = 0
  · subst ht; simp [size2, secondaryOrder]
  have hg : algebraMap (PadicAlgCl p) F t ≠ 0 := (_root_.map_ne_zero _).2 ht
  have hWitness : ∀ ρ, size2 (H.v 0 ρ (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ :=
    fun ρ => H.norm 0 ρ t
  have hL : size2 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ :=
    le_antisymm (admissible_derivation_bound hw hg _ fun ρ _ _ => (hWitness ρ).le)
      (admissible_dim_formula hw hg _ 0 fun ρ _ _ => by rw [hWitness]; simp)
  refine ⟨hL, ?_⟩
  obtain ⟨r, hr, h⟩ := admissible_valuation_bound hw hg
  obtain ⟨ρ, h0, h1, h2, -⟩ := exists_radius_near p r 1 hr one_pos
  have e := h ρ h0 h1 h2
  rw [hWitness, hL] at e
  have hs : Real.log ‖ρ‖ ≠ 0 := (Real.log_neg (norm_pos_iff.2 h0) h1).ne
  have h' : ((secondaryOrder (w (algebraMap (PadicAlgCl p) F t)) : ℤ) : ℝ) * Real.log ‖ρ‖ = 0 := by linarith
  exact_mod_cast (mul_eq_zero.1 h').resolve_right hs

theorem admissible_gauss_value {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z : F}
    (H : AdmissibleTransformation l D z (0 : PadicAlgCl p)) {ρ : PadicAlgCl p} (h0 : ρ ≠ 0) (h1 : ‖ρ‖ < 1)
    (P : (PadicAlgCl p)[X]) :
    H.v 0 ρ (aeval z P) =
      P.support.sup fun n => H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n)) := by
  have hg := H.coneMetricMatrix 0 ρ (admissible_zero_center h0 h1) (P.comp (C ρ * X))
  have hz : aeval ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap (PadicAlgCl p) F ρ)
      (C ρ * X) = z := by
    have : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (_root_.map_ne_zero _).2 h0
    simp only [map_mul, aeval_C, aeval_X, map_zero, sub_zero]
    field_simp
  rw [aeval_comp, hz] at hg
  rw [hg]
  have hs : (P.comp (C ρ * X)).support = P.support := by
    ext n
    simp [Polynomial.mem_support_iff, comp_C_mul_X_coeff, h0]
  rw [hs]
  simp only [comp_C_mul_X_coeff]

theorem log_norm_mul_pow {p : ℕ} [Fact p.Prime] {t ρ : PadicAlgCl p} (ht : t ≠ 0) (h0 : ρ ≠ 0)
    (n : ℕ) : Real.log ‖t * ρ ^ n‖ = Real.log ‖t‖ + n * Real.log ‖ρ‖ := by
  rw [norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.2 ht)
    (pow_ne_zero _ (norm_ne_zero_iff.2 h0)), Real.log_pow]

theorem admissible_limit_dim {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z : F}
    {H : AdmissibleTransformation l D z (0 : PadicAlgCl p)} {w : Valuation F Γ} (hw : H.Germ true w)
    (P : (PadicAlgCl p)[X]) (hg : aeval z P ≠ 0) (k : ℕ) (hk : k ∈ P.support)
    (hmax : ∀ n ∈ P.support, ‖P.coeff n‖ ≤ ‖P.coeff k‖) :
    size2 (w (aeval z P)) = Real.log ‖P.coeff k‖ := by
  have hP : P ≠ 0 := by rintro rfl; exact hg (by simp)
  have hNonzero := Polynomial.support_nonempty.2 hP
  have hHeightBound : P.coeff k ≠ 0 := Polynomial.mem_support_iff.1 hk
  apply le_antisymm
  · apply admissible_derivation_bound hw hg
    intro ρ h0 h1
    obtain ⟨m, hm, e⟩ := Finset.exists_mem_eq_sup P.support hNonzero
      (fun n => H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n)))
    have hExpFactor : P.coeff m ≠ 0 := Polynomial.mem_support_iff.1 hm
    rw [admissible_gauss_value H h0 h1, e, H.norm, log_norm_mul_pow hExpFactor h0]
    have h2 : Real.log ‖P.coeff m‖ ≤ Real.log ‖P.coeff k‖ :=
      Real.log_le_log (norm_pos_iff.2 hExpFactor) (hmax m hm)
    have h3 : (m : ℝ) * Real.log ‖ρ‖ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (Real.log_nonpos (norm_nonneg _) h1.le)
    linarith
  · apply admissible_dim_formula hw hg _ (P.natDegree : ℝ)
    intro ρ h0 h1
    have hle : H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff k * ρ ^ k)) ≤ H.v 0 ρ (aeval z P) := by
      rw [admissible_gauss_value H h0 h1]
      exact Finset.le_sup
        (f := fun n => H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n))) hk
    have hNeZero : H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff k * ρ ^ k)) ≠ 0 := by
      rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
      exact mul_ne_zero hHeightBound (pow_ne_zero _ h0)
    have h2 := dim_le_of_le2 hNeZero hle
    rw [H.norm, log_norm_mul_pow hHeightBound h0] at h2
    have h3 : (P.natDegree : ℝ) * Real.log ‖ρ‖ ≤ (k : ℝ) * Real.log ‖ρ‖ :=
      mul_le_mul_of_nonpos_right (by exact_mod_cast le_natDegree_of_mem_supp k hk)
        (Real.log_nonpos (norm_nonneg _) h1.le)
    linarith

theorem admissible_limit_order {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p}
    {z : F} {H : AdmissibleTransformation l D z (0 : PadicAlgCl p)} {w : Valuation F Γ} (hw : H.Germ true w)
    (hz : Transcendental (PadicAlgCl p) z) (P : (PadicAlgCl p)[X]) :
    mapValuation w (aeval z P) = P.support.sup fun n => mapValuation w (algebraMap (PadicAlgCl p) F (P.coeff n)) := by
  by_cases hP : P = 0
  · subst hP
    simp [coarsen_apply, (budget_eq_zero_iff 0).2 rfl]
  have hNonzero := Polynomial.support_nonempty.2 hP
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image P.support (fun n => ‖P.coeff n‖) hNonzero
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup P.support hNonzero
    (fun n => mapValuation w (algebraMap (PadicAlgCl p) F (P.coeff n)))
  rw [he]
  have hg : aeval z P ≠ 0 := fun h => hz ⟨P, hP, h⟩
  have hExpFactor : P.coeff m ≠ 0 := Polynomial.mem_support_iff.1 hm
  have hHeightBound : P.coeff k ≠ 0 := Polynomial.mem_support_iff.1 hk
  apply coarsen_eq_of_dim_eq
  · simp [hg, hExpFactor]
  · rw [admissible_limit_dim hw P hg k hk hmax, (admissible_order_formula hw _).1]
    apply le_antisymm
    · have hle : mapValuation w (algebraMap (PadicAlgCl p) F (P.coeff k)) ≤
          mapValuation w (algebraMap (PadicAlgCl p) F (P.coeff m)) :=
        (Finset.le_sup (f := fun n => mapValuation w (algebraMap (PadicAlgCl p) F (P.coeff n))) hk).trans
          he.le
      have h0 : mapValuation w (algebraMap (PadicAlgCl p) F (P.coeff k)) ≠ 0 := by
        rw [coarsen_apply, Ne, budget_eq_zero_iff]
        simp [hHeightBound]
      have := dim_le_of_le2 h0 hle
      rwa [dim_coarsen, dim_coarsen, (admissible_order_formula hw _).1,
        (admissible_order_formula hw _).1] at this
    · exact Real.log_le_log (norm_pos_iff.2 hExpFactor) (hmax m hm)

theorem valuation_x_le_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hWitness : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → v (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (x : Fin 3 → F) (hx : ∀ i, v (x i) < 1) (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (h0 : A.coeff 0 = 0) : v (MvPolynomial.aeval x A) < 1 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  apply Valuation.map_sum_lt v one_ne_zero
  intro d hd
  have hDNeZero : d ≠ 0 := by
    rintro rfl
    exact (MvPolynomial.mem_support_iff.1 hd) h0
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra h
    push Not at h
    exact hDNeZero (Finsupp.ext h)
  rw [map_mul, map_prod, ← Finset.mul_prod_erase Finset.univ (fun j => v (x j ^ d j))
    (Finset.mem_univ i)]
  have h1 : v (x i ^ d i) < 1 := by
    rw [map_pow]
    exact pow_lt_one₀ zero_le' (hx i) hi
  have h2 : ∏ j ∈ Finset.univ.erase i, v (x j ^ d j) ≤ 1 :=
    Finset.prod_le_one fun j _ => by
      rw [map_pow]
      exact pow_le_one' (hx j).le _
  have h3 : v (x i ^ d i) * ∏ j ∈ Finset.univ.erase i, v (x j ^ d j) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h2) h1
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (hWitness _ (hA d))) h3

theorem valuation_y_le_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hWitness : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → v (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (x : Fin 3 → F) (hx : ∀ i, v (x i) < 1) (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) : v (MvPolynomial.aeval x A) ≤ 1 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  apply Valuation.map_sum_le v
  intro d _
  rw [map_mul, map_prod]
  have h2 : ∏ j, v (x j ^ d j) ≤ 1 :=
    Finset.prod_le_one fun j _ => by
      rw [map_pow]
      exact pow_le_one' (hx j).le _
  exact le_trans (mul_le_of_le_one_left' (hWitness _ (hA d))) h2

theorem valuation_chart_le_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ)
    (hWitness : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → v (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (hv1 : ∀ t : PadicAlgCl p, ‖t‖ = 1 → v (algebraMap (PadicAlgCl p) F t) = 1)
    (x : Fin 3 → F) (hx : ∀ i, v (x i) < 1) (B : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (hB0 : ‖B.coeff 0‖ = 1) : v (MvPolynomial.aeval x B) = 1 := by
  have hs : MvPolynomial.aeval x B = algebraMap (PadicAlgCl p) F (B.coeff 0) +
      MvPolynomial.aeval x (B - MvPolynomial.C (B.coeff 0)) := by
    rw [map_sub, MvPolynomial.aeval_C]
    ring
  have hlt : v (MvPolynomial.aeval x (B - MvPolynomial.C (B.coeff 0))) < 1 := by
    apply valuation_x_le_one v hWitness x hx
    · intro m
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C]
      split_ifs with h
      · subst h
        simp
      · simpa using hB m
    · simp
  rw [hs, Valuation.map_add_eq_of_lt_left _ (by rwa [hv1 _ hB0]), hv1 _ hB0]

theorem derivation_chart_regular {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z η : F}
    {H : AdmissibleTransformation l D z (0 : PadicAlgCl p)} (hH : H.toHypotheses2.IsAdapted3 η) {w : Valuation F Γ}
    (hw : H.Germ true w) (g : F) (hg : g ∈ compare_of_coordinate_dependence z (0 : PadicAlgCl p) η) : mapValuation w g ≤ 1 := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := hg
  by_cases hg0 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A /
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B = 0
  · rw [hg0, map_zero]
    exact zero_le'
  rw [coarsen_apply]
  apply le_one_of_order_zero_dim_nonpos (valuationOrder_budget_eq_zero _)
  rw [dim_budget]
  apply admissible_derivation_bound hw hg0 0
  intro ρ h0 h1
  have hWitness : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → H.v 0 ρ (algebraMap (PadicAlgCl p) F t) ≤ 1 :=
    fun t ht => le_one_of_order_zero_dim_nonpos (H.real _ _ _)
      (by rw [H.norm]; exact Real.log_nonpos (norm_nonneg _) ht)
  have hv1 : ∀ t : PadicAlgCl p, ‖t‖ = 1 → H.v 0 ρ (algebraMap (PadicAlgCl p) F t) = 1 := by
    intro t ht
    have hPos12 : t ≠ 0 := by
      rintro rfl
      simp at ht
    refine eq_one_of_dim_order_zero5 ?_ (H.real _ _ _) (by rw [H.norm, ht, Real.log_one])
    rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
    exact hPos12
  have hz : H.v 0 ρ z < 1 := by
    have hg1 := H.coneMetricMatrix 0 ρ (admissible_zero_center h0 h1) X
    simp only [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one, map_zero,
      sub_zero, map_div₀] at hg1
    have hValInv : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) < 1 :=
      lt_one_of_dim_neg2 (by rw [H.norm]; exact Real.log_neg (norm_pos_iff.2 h0) h1)
    have hNonzero : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := by
      rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
      exact h0
    rw [div_eq_one_iff_eq hNonzero] at hg1
    rwa [hg1]
  have hx : ∀ i, H.v 0 ρ (![z, algebraMap (PadicAlgCl p) F 0 / z, η] i) < 1 := by
    intro i
    fin_cases i
    · simpa using hz
    · simp
    · simpa using hH.small 0 ρ (admissible_zero_center h0 h1)
  have hvAux7 := valuation_y_le_one _ hWitness _ hx A hA
  have hBMem := valuation_chart_le_one _ hWitness hv1 _ hx B hB hB0
  rw [map_div₀, hBMem, div_one]
  by_cases hNonneg : H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A) = 0
  · rw [hNonneg]
    simp [size2]
  · refine (dim_le_of_le2 hNonneg hvAux7).trans ?_
    simp only [size2, one_ne_zero, ↓reduceDIte]
    exact le_of_eq rfl

theorem chart_regularity_assembly (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (z η : F)
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (hE : IsIntegralAnnulusPresentation z (0 : PadicAlgCl p) η Φ) (H : AdmissibleTransformation l D z (0 : PadicAlgCl p))
    (hH : H.toHypotheses2.IsAdapted3 η) (w : Valuation F Γ) (hw : H.Germ true w) :
    (∀ t : PadicAlgCl p, size2 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ ∧
        secondaryOrder (w (algebraMap (PadicAlgCl p) F t)) = 0) ∧
      (∀ P : (PadicAlgCl p)[X], mapValuation w (aeval z P) =
        P.support.sup fun n => mapValuation w (algebraMap (PadicAlgCl p) F (P.coeff n))) ∧
      ∀ g ∈ compare_of_coordinate_dependence z (0 : PadicAlgCl p) η, mapValuation w g ≤ 1 := by
  exact ⟨fun t => admissible_order_formula hw t, fun P => admissible_limit_order hw hE.free P,
    fun g hg => derivation_chart_regular hH hw g hg⟩

theorem le_one_of_flat_nonpos {γ : Γ} (ho : secondaryOrder γ = 0) (hl : size2 γ ≤ 0) : γ ≤ 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact zero_le'
  | coe m =>
    simp only [size2, secondaryOrder, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_eq_zero] at hl ho
    rw [← WithZero.coe_one, WithZero.coe_le_coe]
    show Multiplicative.toAdd m ≤ 0
    rw [Prod.Lex.le_iff]
    rcases hl.lt_or_eq with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr ⟨by simpa using h, by simp [ho]⟩

theorem lt_one_of_order_zero_dim_neg {γ : Γ} (ho : secondaryOrder γ = 0) (hl : size2 γ < 0) : γ < 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact zero_lt_one
  | coe m =>
    simp only [size2, secondaryOrder, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_eq_zero] at hl ho
    rw [← WithZero.coe_one, WithZero.coe_lt_coe]
    show Multiplicative.toAdd m < 0
    rw [Prod.Lex.lt_iff]
    exact Or.inl (by simpa using hl)

theorem real_valuation_bound_x {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} (hr : ∀ g, secondaryOrder (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, size2 (v (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    {t : PadicAlgCl p} (ht : ‖t‖ ≤ 1) : v (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
  apply le_one_of_flat_nonpos (hr _)
  rw [hn]
  exact Real.log_nonpos (norm_nonneg _) ht

theorem real_valuation_bound_y {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} (hr : ∀ g, secondaryOrder (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, size2 (v (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    {t : PadicAlgCl p} (ht : ‖t‖ < 1) : v (algebraMap (PadicAlgCl p) F t) < 1 := by
  rcases eq_or_ne t 0 with rfl | h0
  · simp
  · apply lt_one_of_order_zero_dim_neg (hr _)
    rw [hn]
    exact Real.log_neg (norm_pos_iff.2 h0) ht

theorem natCast_norm_le_one {p : ℕ} [Fact p.Prime] (n : ℕ) : ‖(n : PadicAlgCl p)‖ ≤ 1 :=
  IsUltrametricDist.norm_natCast_le_one _ n

theorem gauss_derivation_estimate {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F}
    {l : PadicAlgCl p → PadicAlgCl p} {z η : F} (H : AdmissibleTransformation l D z (0 : PadicAlgCl p))
    (hH : H.toHypotheses2.IsAdapted3 η) (κ c₁ c₂ c₃ : PadicAlgCl p) (hκ : ‖κ‖ = 1) (h₁ : ‖c₁‖ ≤ 1)
    (h₂ : ‖c₂‖ ≤ 1) (h₃ : ‖c₃‖ ≤ 1)
    (hDz : D z = algebraMap (PadicAlgCl p) F κ + algebraMap (PadicAlgCl p) F c₁ * z +
      algebraMap (PadicAlgCl p) F c₂ * η + algebraMap (PadicAlgCl p) F c₃ * η ^ 2) :
    H.normalizedField := by
  have hKappaPos : κ ≠ 0 := by rintro rfl; simp at hκ
  refine ⟨κ, hKappaPos, fun a ρ hadm => ?_⟩
  rw [if_pos rfl, mul_one]
  have hr := H.real a ρ
  have hn := H.norm a ρ
  have hη : H.v a ρ η < 1 := hH.small a ρ hadm
  have ha : ‖a‖ < 1 := by
    rcases hadm.1 with h | rfl
    · exact h.1
    · simp
  have hle : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → H.v a ρ (algebraMap (PadicAlgCl p) F t) ≤ 1 :=
    fun t ht => real_valuation_bound_x hr hn ht
  have hz : H.v a ρ z < 1 := by
    have hg := H.coneMetricMatrix a ρ hadm (C ρ * X + C a)
    have hρ : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by simpa using hadm.2.1
    have he : aeval ((z - algebraMap (PadicAlgCl p) F a) / algebraMap (PadicAlgCl p) F ρ)
        (C ρ * X + C a) = z := by
      simp only [map_add, map_mul, aeval_C, aeval_X]
      field_simp
      ring
    rw [he] at hg
    rw [hg, Finset.sup_lt_iff (bot_lt_iff_ne_bot.2 one_ne_zero)]
    intro n _
    apply real_valuation_bound_y hr hn
    rw [coeff_add, coeff_C_mul_X, coeff_C]
    split_ifs with h1 h0
    · omega
    · simpa using hadm.2.2.1
    · simpa using ha
    · simp
  have key : D z / algebraMap (PadicAlgCl p) F κ - 1 = algebraMap (PadicAlgCl p) F κ⁻¹ *
      (algebraMap (PadicAlgCl p) F c₁ * z + algebraMap (PadicAlgCl p) F c₂ * η +
        algebraMap (PadicAlgCl p) F c₃ * η ^ 2) := by
    have : algebraMap (PadicAlgCl p) F κ ≠ 0 := by simpa using hKappaPos
    rw [hDz, map_inv₀]
    field_simp
    ring
  rw [key, map_mul]
  refine Right.mul_lt_one_of_le_of_lt (hle _ (by rw [norm_inv, hκ, inv_one])) ?_
  refine (H.v a ρ).map_add_lt ((H.v a ρ).map_add_lt ?_ ?_) ?_
  · rw [map_mul]; exact Right.mul_lt_one_of_le_of_lt (hle _ h₁) hz
  · rw [map_mul]; exact Right.mul_lt_one_of_le_of_lt (hle _ h₂) hη
  · rw [map_mul, map_pow, pow_two]
    exact Right.mul_lt_one_of_le_of_lt (hle _ h₃) (Right.mul_lt_one_of_le_of_lt hη.le hη)

theorem gauss_derivation_limit {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {x y : F} (hD : NormalizedWeierstrassModel D α x y)
    (hx : D x ≠ 0) : D y = 3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y := by
  have h := congrArg D hD.eq
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_algebraMap,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h
  have hf := hD.field
  have : D x * (D y - (3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y)) = 0 := by
    rw [hf] at h ⊢
    linear_combination h
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hx)

theorem real_valuation_assembly (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (hl : isApproxLog p l) (hD : NormalizedWeierstrassModel D α x y) (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (hF : RegularDerivationWithConstantKernel D)
    (hE : ∀ i : CoordinateFamily α, IsIntegralAnnulusPresentation (localParameter x y i) (0 : PadicAlgCl p) (complementaryCoordinate x y i) (residueChartPoly i))
    (H : ∀ i : CoordinateFamily α, AdmissibleTransformation l D (localParameter x y i) (0 : PadicAlgCl p)) (hH : ∀ i : CoordinateFamily α, (H i).toHypotheses2.IsAdapted3 (complementaryCoordinate x y i))
    (hP : ∀ i : CoordinateFamily α, HasCoprimeRationalUnitFactorization (localParameter x y i) (0 : PadicAlgCl p) (complementaryCoordinate x y i)) :
    ∀ i, (H i).normalizedField := by
  intro i
  have hx : D x ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := hF.ker x h0
    exact hD.free (hc ▸ isAlgebraic_algebraMap c)
  have hD2 := gauss_derivation_limit hD hx
  have h2n : ‖(2 : PadicAlgCl p)‖ ≤ 1 := by exact_mod_cast natCast_norm_le_one (p := p) 2
  have hTriple5 : ‖(3 : PadicAlgCl p)‖ ≤ 1 := by exact_mod_cast natCast_norm_le_one (p := p) 3
  have hNormSixLe : ‖(6 : PadicAlgCl p)‖ ≤ 1 := by exact_mod_cast natCast_norm_le_one (p := p) 6
  cases i with
  | none =>
    have hy : y ≠ 0 := by
      intro hy0
      have h := hD.eq
      rw [hy0] at h
      have hx0 : x = algebraMap (PadicAlgCl p) F 0 := by
        rw [map_zero]
        exact pow_eq_zero_iff (n := 3) (by norm_num) |>.1 (by rw [← h]; ring)
      exact hD.free (hx0 ▸ isAlgebraic_algebraMap 0)
    refine gauss_derivation_estimate (H none) (hH none) (-1) (-α) (-2) 0 (by simp)
      (by simpa using h1) (by simpa using h2n) (by simp) ?_
    show D (x / y) = _ + _ * (x / y) + _ * y⁻¹ + _ * y⁻¹ ^ 2
    rw [Derivation.leibniz_div, hD.field, hD2]
    simp only [map_neg, map_one, map_zero, smul_eq_mul, map_ofNat, zero_mul, add_zero]
    field_simp
    linear_combination 3 * hD.eq
  | some q =>
    obtain ⟨he, ha, hb⟩ := q.out.2
    by_cases hs : ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1
    · refine gauss_derivation_estimate (H (some q)) (hH (some q)) (2 * (rep q).2 + α * (rep q).1 + 1)
        α 2 0 hs h1 h2n (by simp) ?_
      simp only [localParameter, complementaryCoordinate, if_pos hs]
      rw [map_sub, Derivation.map_algebraMap, sub_zero, hD.field]
      simp only [map_add, map_mul, map_ofNat, map_one, map_zero, zero_mul, add_zero]
      ring
    · have hs' : ‖α * (rep q).2 - 3 * (rep q).1 ^ 2‖ = 1 :=
        (curve_reduction_nonsingular p α (rep q).1 (rep q).2 h1 h2 he ha hb).resolve_left hs
      refine gauss_derivation_estimate (H (some q)) (hH (some q)) (3 * (rep q).1 ^ 2 - α * (rep q).2)
        (-α) (6 * (rep q).1) 3 (by rw [← norm_neg, neg_sub]; exact hs') (by simpa using h1)
        (by rw [norm_mul]; exact mul_le_one₀ hNormSixLe (norm_nonneg _) ha) hTriple5 ?_
      simp only [localParameter, complementaryCoordinate, if_neg hs]
      rw [map_sub, Derivation.map_algebraMap, sub_zero, hD2]
      simp only [map_mul, map_sub, map_neg, map_pow, map_ofNat]
      ring

def isGaussValuationAt {K F : Type} [Field K] [Field F] [Algebra K F] (W : Valuation F Γ)
    (s : F) : Prop :=
  ∀ P : K[X], W (aeval s P) = P.support.sup fun n => W (algebraMap K F (P.coeff n))

theorem mul_lt_mul_right_of_ne_zero {a b c : Γ} (h : a < b) (hc : c ≠ 0) : a * c < b * c :=
  mul_lt_mul_of_pos_right h (zero_lt_iff.2 hc)

theorem gauss_aeval_eq_sup {K F : Type} [Field K] [Field F] [Algebra K F] {W : Valuation F Γ}
    {s : F} (hG : isGaussValuationAt (K := K) W s) (P : K[X]) (n : ℕ) :
    W (algebraMap K F (P.coeff n)) ≤ W (aeval s P) := by
  by_cases h : P.coeff n = 0
  · simp [h]
  · rw [hG P]
    exact Finset.le_sup (f := fun n => W (algebraMap K F (P.coeff n))) (mem_support_iff.2 h)

theorem gauss_le_one_iff {K F : Type} [Field K] [Field F] [Algebra K F] {W : Valuation F Γ}
    {s : F} (hG : isGaussValuationAt (K := K) W s) (r : K) :
    W (s - algebraMap K F r) = max 1 (W (algebraMap K F r)) := by
  have hs : W s = 1 := by
    have := hG X
    rw [aeval_X, support_X, Finset.sup_singleton, coeff_X_one] at this
    simpa using this
  have he : aeval s (X - C r) = s - algebraMap K F r := by simp
  apply le_antisymm
  · exact (W.map_sub _ _).trans (by rw [hs])
  · apply max_le
    · have := gauss_aeval_eq_sup hG (X - C r) 1
      rw [he] at this
      simpa using this
    · have := gauss_aeval_eq_sup hG (X - C r) 0
      rw [he] at this
      simpa using this

theorem valuation_aeval_of_roots {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (W : Valuation F Γ) (s : F) (P : K[X]) :
    W (aeval s P) = W (algebraMap K F P.leadingCoeff) *
      (P.roots.map fun r => W (s - algebraMap K F r)).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))]
  simp [map_multiset_prod, Multiset.map_map]

theorem gauss_transfer {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {W : Valuation F Γ} {s t : F} (hG : isGaussValuationAt (K := K) W s)
    (ht : ∀ r : K, W (t - algebraMap K F r) = max 1 (W (algebraMap K F r))) :
    isGaussValuationAt (K := K) W t := by
  intro P
  rw [← hG P, valuation_aeval_of_roots, valuation_aeval_of_roots]
  congr 2
  apply Multiset.map_congr rfl
  intro r _
  rw [ht, gauss_le_one_iff hG]

theorem gauss_value_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F] {W : Valuation F Γ}
    {z : F} (hG : isGaussValuationAt (K := K) W z) (b : K) (hb : W (algebraMap K F b) ≤ 1)
    (r : K) : W (z + algebraMap K F b - algebraMap K F r) = max 1 (W (algebraMap K F r)) := by
  have he : z + algebraMap K F b - algebraMap K F r = z - algebraMap K F (r - b) := by
    rw [map_sub]; ring
  rw [he, gauss_le_one_iff hG, map_sub]
  by_cases h : W (algebraMap K F r) ≤ 1
  · rw [max_eq_left h, max_eq_left (W.map_sub_le h hb)]
  · rw [not_le] at h
    rw [W.map_sub_eq_of_lt_left (lt_of_le_of_lt hb h)]

theorem gauss_curve_y_bound {K F : Type} [Field K] [Field F] [Algebra K F] {W : Valuation F Γ}
    {x y : F} {α : K} (hG : isGaussValuationAt (K := K) W y)
    (heq : y ^ 2 + algebraMap K F α * x * y + y = x ^ 3) (hα : W (algebraMap K F α) ≤ 1) (r : K) :
    W (x - algebraMap K F r) = max 1 (W (algebraMap K F r)) := by
  have hy : W y = 1 := by simpa using gauss_le_one_iff hG 0
  have hx : W x ≤ 1 := by
    by_contra h
    rw [not_le] at h
    have h0 : W x ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
    have hb : W (y + algebraMap K F α * x + 1) ≤ W x := by
      refine W.map_add_le (W.map_add_le (by rw [hy]; exact h.le) ?_) (by rw [map_one]; exact h.le)
      rw [map_mul]; exact mul_le_of_le_one_left' hα
    have h3 : W x ^ 3 ≤ W x := by
      rw [← map_pow, ← heq, show y ^ 2 + algebraMap K F α * x * y + y =
        y * (y + algebraMap K F α * x + 1) by ring, map_mul, hy, one_mul]
      exact hb
    have h1 : W x < W x ^ 3 := by
      calc W x = 1 * W x := (one_mul _).symm
        _ < W x * W x := mul_lt_mul_right_of_ne_zero h h0
        _ ≤ W x * W x * W x := le_mul_of_one_le_right' h.le
        _ = W x ^ 3 := by rw [pow_succ, pow_two]
    exact absurd (lt_of_lt_of_le h1 h3) (lt_irrefl _)
  by_cases hr : W (algebraMap K F r) ≤ 1
  · rw [max_eq_left hr]
    apply le_antisymm (W.map_sub_le hx hr)
    by_contra h
    rw [not_le] at h
    have key : aeval y (X ^ 2 + C (α * r + 1) * X - C (r ^ 3)) = (x - algebraMap K F r) *
        (x ^ 2 + x * algebraMap K F r + algebraMap K F r ^ 2 - algebraMap K F α * y) := by
      simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one]
      linear_combination heq
    have hLow4 := gauss_aeval_eq_sup hG (X ^ 2 + C (α * r + 1) * X - C (r ^ 3)) 2
    rw [key] at hLow4
    have hc : (X ^ 2 + C (α * r + 1) * X - C (r ^ 3) : K[X]).coeff 2 = 1 := by
      rw [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      simp
    rw [hc, map_one, map_one] at hLow4
    have hs : W (x ^ 2 + x * algebraMap K F r + algebraMap K F r ^ 2 - algebraMap K F α * y) ≤ 1 :=
        by
      refine W.map_sub_le (W.map_add_le (W.map_add_le ?_ ?_) ?_) ?_
      · rw [map_pow]; exact pow_le_one' hx 2
      · rw [map_mul]; exact mul_le_one' hx hr
      · rw [map_pow]; exact pow_le_one' hr 2
      · rw [map_mul, hy, mul_one]; exact hα
    have : W ((x - algebraMap K F r) *
        (x ^ 2 + x * algebraMap K F r + algebraMap K F r ^ 2 - algebraMap K F α * y)) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hs) h
    exact absurd hLow4 (not_le.2 this)
  · rw [not_le] at hr
    rw [max_eq_right hr.le, W.map_sub_eq_of_lt_right (lt_of_le_of_lt hx hr)]

theorem gauss_curve_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F] {W : Valuation F Γ}
    {x y : F} {α : K} (hy0 : y ≠ 0) (hG : isGaussValuationAt (K := K) W (x / y))
    (hη : W y⁻¹ ≤ 1) (heq : y ^ 2 + algebraMap K F α * x * y + y = x ^ 3)
    (hα : W (algebraMap K F α) ≤ 1) (r : K) :
    W (x - algebraMap K F r) = max 1 (W (algebraMap K F r)) := by
  have hrel : (x / y) ^ 3 = y⁻¹ ^ 2 + y⁻¹ + algebraMap K F α * (x / y) * y⁻¹ := by
    have : (x / y) ^ 3 - (y⁻¹ ^ 2 + y⁻¹ + algebraMap K F α * (x / y) * y⁻¹) =
        (x ^ 3 - (y ^ 2 + algebraMap K F α * x * y + y)) / y ^ 3 := by
      field_simp
      ring
    rw [heq, sub_self, zero_div, sub_eq_zero] at this
    exact this
  have hz : W (x / y) = 1 := by simpa using gauss_le_one_iff hG 0
  have hEtaLe : W y⁻¹ = 1 := by
    apply le_antisymm hη
    by_contra h
    rw [not_le] at h
    have hb : W (y⁻¹ + 1 + algebraMap K F α * (x / y)) ≤ 1 :=
      W.map_add_le (W.map_add_le hη (by rw [map_one])) (by rw [map_mul, hz, mul_one]; exact hα)
    have : W ((x / y) ^ 3) < 1 := by
      rw [hrel, show y⁻¹ ^ 2 + y⁻¹ + algebraMap K F α * (x / y) * y⁻¹ =
        y⁻¹ * (y⁻¹ + 1 + algebraMap K F α * (x / y)) by ring, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hb) h
    rw [map_pow, hz, one_pow] at this
    exact lt_irrefl _ this
  have hy1 : W y = 1 := by
    rw [map_inv₀] at hEtaLe
    exact inv_eq_one.1 hEtaLe
  have hxe : x - algebraMap K F r = (x / y - algebraMap K F r * y⁻¹) * y := by
    field_simp
  rw [hxe, map_mul, hy1, mul_one]
  by_cases hr : W (algebraMap K F r) ≤ 1
  · rw [max_eq_left hr]
    apply le_antisymm (W.map_sub_le hz.le (by rw [map_mul, hEtaLe, mul_one]; exact hr))
    by_contra h
    rw [not_le] at h
    rcases hr.lt_or_eq with hlt | h1
    · have : W (x / y - algebraMap K F r * y⁻¹ + algebraMap K F r * y⁻¹) < 1 :=
        W.map_add_lt h (by rw [map_mul, hEtaLe, mul_one]; exact hlt)
      rw [sub_add_cancel, hz] at this
      exact lt_irrefl _ this
    · set e := x / y - algebraMap K F r * y⁻¹ with he
      have key : aeval (x / y) (-C (r ^ 2) * X ^ 3 + C (1 + r * α) * X ^ 2 + C r * X) =
          e * (x / y + x / y - e + algebraMap K F r +
            algebraMap K F r * algebraMap K F α * (x / y)) := by
        simp only [map_add, map_mul, map_pow, map_neg, aeval_X, aeval_C, map_one, he]
        linear_combination (-(algebraMap K F r) ^ 2) * hrel
      have hLow4 := gauss_aeval_eq_sup hG
        (-C (r ^ 2) * X ^ 3 + C (1 + r * α) * X ^ 2 + C r * X) 3
      rw [key] at hLow4
      have hc : (-C (r ^ 2) * X ^ 3 + C (1 + r * α) * X ^ 2 + C r * X : K[X]).coeff 3 = -r ^ 2 := by
        rw [coeff_add, coeff_add, neg_mul, coeff_neg, coeff_C_mul, coeff_C_mul, coeff_C_mul,
          coeff_X_pow, coeff_X_pow, coeff_X]
        simp
      rw [hc, map_neg, W.map_neg, map_pow, map_pow, h1, one_pow] at hLow4
      have hs : W (x / y + x / y - e + algebraMap K F r +
          algebraMap K F r * algebraMap K F α * (x / y)) ≤ 1 := by
        refine W.map_add_le (W.map_add_le (W.map_sub_le (W.map_add_le hz.le hz.le) h.le) hr) ?_
        rw [map_mul, map_mul, hz, mul_one]
        exact mul_le_one' hr hα
      have : W (e * (x / y + x / y - e + algebraMap K F r +
          algebraMap K F r * algebraMap K F α * (x / y))) < 1 := by
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' hs) h
      exact absurd hLow4 (not_le.2 this)
  · rw [not_le] at hr
    rw [max_eq_right hr.le, W.map_sub_eq_of_lt_right (by rw [map_mul, hEtaLe, mul_one, hz]; exact hr),
      map_mul, hEtaLe, mul_one]

theorem sup_coeff_le {K : Type} [Field K] (v : Valuation K Γ) (a : K[X]) (m : Γ) (hm : m ≠ 0)
    (ha : (a.support.sup fun n => v (a.coeff n)) = m) :
    ∃ d, v (a.coeff d) = m ∧ (∀ n, v (a.coeff n) ≤ m) ∧ ∀ n, d < n → v (a.coeff n) < m := by
  have hle : ∀ n, v (a.coeff n) ≤ m := by
    intro n
    by_cases h : a.coeff n = 0
    · rw [h, map_zero]; exact zero_le
    · rw [← ha]; exact Finset.le_sup (f := fun n => v (a.coeff n)) (mem_support_iff.2 h)
  have hNonzero : a.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sup_empty] at ha
    exact hm (ha.symm.trans rfl)
  obtain ⟨i, hi, his2⟩ := Finset.exists_mem_eq_sup a.support hNonzero (fun n => v (a.coeff n))
  have hS : (a.support.filter fun n => v (a.coeff n) = m).Nonempty :=
    ⟨i, Finset.mem_filter.2 ⟨hi, his2.symm.trans ha⟩⟩
  refine ⟨_, (Finset.mem_filter.1 (Finset.max'_mem _ hS)).2, hle, fun n hn => ?_⟩
  rcases (hle n).lt_or_eq with h | h
  · exact h
  · exfalso
    have hnNonneg : a.coeff n ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact hm h.symm
    have hmem : n ∈ a.support.filter fun n => v (a.coeff n) = m :=
      Finset.mem_filter.2 ⟨mem_support_iff.2 hnNonneg, h⟩
    exact absurd (Finset.le_max' _ n hmem) (not_le.2 hn)

theorem sup_coeff_mul_bound {K : Type} [Field K] (v : Valuation K Γ) (a b : K[X]) (hMeasA2 hMeasB : Γ)
    (hLe4 : hMeasA2 ≠ 0) (hmb : hMeasB ≠ 0) (hDA2 hDistBound5 : ℕ) (hA7 : v (a.coeff hDA2) = hMeasA2)
    (haAux6 : ∀ n, v (a.coeff n) ≤ hMeasA2) (haLower2 : ∀ n, hDA2 < n → v (a.coeff n) < hMeasA2)
    (hb1 : v (b.coeff hDistBound5) = hMeasB) (hb2 : ∀ n, v (b.coeff n) ≤ hMeasB)
    (hBBound : ∀ n, hDistBound5 < n → v (b.coeff n) < hMeasB) :
    (∀ k, hDA2 + hDistBound5 < k → v ((a * b).coeff k) < hMeasA2 * hMeasB) ∧ v ((a * b).coeff (hDA2 + hDistBound5)) = hMeasA2 * hMeasB := by
  have hUpper : ∀ i j, (hDA2 < i ∨ hDistBound5 < j) → v (a.coeff i * b.coeff j) < hMeasA2 * hMeasB := by
    intro i j hij
    rw [map_mul]
    rcases hij with hi | hj
    · calc v (a.coeff i) * v (b.coeff j) ≤ v (a.coeff i) * hMeasB := mul_le_mul' le_rfl (hb2 j)
        _ < hMeasA2 * hMeasB := mul_lt_mul_right_of_ne_zero (haLower2 i hi) hmb
    · calc v (a.coeff i) * v (b.coeff j) ≤ hMeasA2 * v (b.coeff j) := mul_le_mul' (haAux6 i) le_rfl
        _ = v (b.coeff j) * hMeasA2 := mul_comm _ _
        _ < hMeasB * hMeasA2 := mul_lt_mul_right_of_ne_zero (hBBound j hj) hLe4
        _ = hMeasA2 * hMeasB := mul_comm _ _
  constructor
  · intro k hk
    rw [coeff_mul]
    apply v.map_sum_lt (mul_ne_zero hLe4 hmb)
    rintro ⟨i, j⟩ hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    apply hUpper
    by_contra h
    push Not at h
    omega
  · rw [coeff_mul]
    have hmem : (hDA2, hDistBound5) ∈ Finset.HasAntidiagonal.antidiagonal (hDA2 + hDistBound5) :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
    rw [v.map_sum_eq_of_lt hmem, map_mul, hA7, hb1]
    rintro ⟨i, j⟩ hij
    rw [Finset.mem_sdiff, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_singleton] at hij
    simp only at hij
    show v (a.coeff i * b.coeff j) < v (a.coeff hDA2 * b.coeff hDistBound5)
    rw [map_mul v (a.coeff hDA2), hA7, hb1]
    apply hUpper
    rcases lt_trichotomy i hDA2 with h | h | h
    · right; omega
    · exfalso; apply hij.2; rw [Prod.mk.injEq]; omega
    · left; exact h

theorem sup_coeff_curve_bound {K : Type} [Field K] (v : Valuation K Γ) (α : K) (hα : v α ≤ 1)
    (a b : K[X]) (m : Γ) (hm : m ≠ 0) (ha : (a.support.sup fun n => v (a.coeff n)) = m)
    (hb : (b.support.sup fun n => v (b.coeff n)) = m) :
    ∃ k, v ((a * a - (C α * X + 1) * (a * b) - X ^ 3 * (b * b)).coeff k) = m * m := by
  obtain ⟨hDA2, hA7, haAux6, haLower2⟩ := sup_coeff_le v a m hm ha
  obtain ⟨hDistBound5, hb1, hb2, hBBound⟩ := sup_coeff_le v b m hm hb
  have hcf : ∀ j, (a * a - (C α * X + 1) * (a * b) - X ^ 3 * (b * b)).coeff (j + 3) =
      (a * a).coeff (j + 3) - (α * (a * b).coeff (j + 2) + (a * b).coeff (j + 3)) -
        (b * b).coeff j := by
    intro j
    rw [coeff_sub, coeff_sub, coeff_X_pow_mul,
      show (C α * X + 1) * (a * b) = C α * (X * (a * b)) + a * b by ring, coeff_add, coeff_C_mul,
      show j + 3 = (j + 2) + 1 from rfl, coeff_X_mul]
  have P := sup_coeff_mul_bound v a a m m hm hm hDA2 hDA2 hA7 haAux6 haLower2 hA7 haAux6 haLower2
  have Q := sup_coeff_mul_bound v a b m m hm hm hDA2 hDistBound5 hA7 haAux6 haLower2 hb1 hb2 hBBound
  have R := sup_coeff_mul_bound v b b m m hm hm hDistBound5 hDistBound5 hb1 hb2 hBBound hb1 hb2 hBBound
  rcases le_or_gt (hDistBound5 + 2) hDA2 with h | h
  · obtain ⟨j, hj⟩ : ∃ j, hDA2 + hDA2 = j + 3 := ⟨hDA2 + hDA2 - 3, by omega⟩
    refine ⟨j + 3, ?_⟩
    rw [hcf]
    have t1 : v ((a * a).coeff (j + 3)) = m * m := by rw [← hj]; exact P.2
    have t2 : v ((a * b).coeff (j + 2)) < m * m := Q.1 _ (by omega)
    have hEstimate13 : v ((a * b).coeff (j + 3)) < m * m := Q.1 _ (by omega)
    have zilber_pink_of_orthogonal_to_both : v ((b * b).coeff j) < m * m := R.1 _ (by omega)
    have all_statements_of_orthogonal_to_both : v (α * (a * b).coeff (j + 2) + (a * b).coeff (j + 3)) < m * m :=
      v.map_add_lt (by rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hα) t2) hEstimate13
    have both_finiteness_of_orthogonality : v ((a * a).coeff (j + 3) - (α * (a * b).coeff (j + 2) + (a * b).coeff (j + 3))) =
        m * m := by rw [v.map_sub_eq_of_lt_left (by rw [t1]; exact all_statements_of_orthogonal_to_both), t1]
    rw [v.map_sub_eq_of_lt_left (by rw [both_finiteness_of_orthogonality]; exact zilber_pink_of_orthogonal_to_both), both_finiteness_of_orthogonality]
  · refine ⟨hDistBound5 + hDistBound5 + 3, ?_⟩
    rw [hcf]
    have t1 : v ((a * a).coeff (hDistBound5 + hDistBound5 + 3)) < m * m := P.1 _ (by omega)
    have t2 : v ((a * b).coeff (hDistBound5 + hDistBound5 + 2)) < m * m := Q.1 _ (by omega)
    have hEstimate13 : v ((a * b).coeff (hDistBound5 + hDistBound5 + 3)) < m * m := Q.1 _ (by omega)
    have zilber_pink_of_orthogonal_to_both : v ((b * b).coeff (hDistBound5 + hDistBound5)) = m * m := R.2
    have all_statements_of_orthogonal_to_both : v (α * (a * b).coeff (hDistBound5 + hDistBound5 + 2) + (a * b).coeff (hDistBound5 + hDistBound5 + 3)) < m * m :=
      v.map_add_lt (by rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hα) t2) hEstimate13
    rw [v.map_sub_eq_of_lt_right (by rw [zilber_pink_of_orthogonal_to_both]; exact (v.map_sub _ _).trans_lt (max_lt t1 all_statements_of_orthogonal_to_both)), zilber_pink_of_orthogonal_to_both]

theorem cubic_poly_valuation {K F : Type} [Field K] [Field F] [Algebra K F] {W : Valuation F Γ}
    {x y : F} {α : K} (hG : isGaussValuationAt (K := K) W x)
    (heq : y ^ 2 + algebraMap K F α * x * y + y = x ^ 3) (hα : W (algebraMap K F α) ≤ 1)
    (a b : K[X]) : W (aeval x a + aeval x b * y) = max (W (aeval x a)) (W (aeval x b)) := by
  have hx : W x = 1 := by simpa using gauss_le_one_iff hG 0
  have hαx : W (algebraMap K F α * x + 1) ≤ 1 :=
    W.map_add_le (by rw [map_mul, hx, mul_one]; exact hα) (by rw [map_one])
  have hy : W y = 1 := by
    have hfac : W y * W (y + (algebraMap K F α * x + 1)) = 1 := by
      rw [← map_mul, show y * (y + (algebraMap K F α * x + 1)) = x ^ 3 by linear_combination heq,
        map_pow, hx, one_pow]
    rcases lt_trichotomy (W y) 1 with h | h | h
    · exfalso
      have : W y * W (y + (algebraMap K F α * x + 1)) < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_right' (W.map_add_le h.le hαx)) h
      rw [hfac] at this
      exact lt_irrefl _ this
    · exact h
    · exfalso
      rw [W.map_add_eq_of_lt_left (lt_of_le_of_lt hαx h)] at hfac
      have h0 : W y ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
      have : 1 * W y < W y * W y := mul_lt_mul_right_of_ne_zero h h0
      rw [one_mul, hfac] at this
      exact absurd (lt_trans h this) (lt_irrefl _)
  have hBAuxiliary : W (aeval x b * y) = W (aeval x b) := by rw [map_mul, hy, mul_one]
  rcases lt_trichotomy (W (aeval x a)) (W (aeval x b)) with h | h | h
  · rw [W.map_add_eq_of_lt_right (by rw [hBAuxiliary]; exact h), hBAuxiliary, max_eq_right h.le]
  · rw [← h, max_self]
    apply le_antisymm (W.map_add_le le_rfl (by rw [hBAuxiliary, h]))
    by_contra hlt
    rw [not_le] at hlt
    by_cases hm : W (aeval x a) = 0
    · rw [hm] at hlt; exact not_lt_zero hlt
    have hy' : W (-(algebraMap K F α * x + 1) - y) ≤ 1 :=
      W.map_sub_le (by rw [W.map_neg]; exact hαx) hy.le
    have hN : (aeval x a + aeval x b * y) *
        (aeval x a + aeval x b * (-(algebraMap K F α * x + 1) - y)) =
        aeval x (a * a - (C α * X + 1) * (a * b) - X ^ 3 * (b * b)) := by
      simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one]
      linear_combination (-(aeval x b * aeval x b)) * heq
    have hA' : W (aeval x a + aeval x b * (-(algebraMap K F α * x + 1) - y)) ≤ W (aeval x a) :=
      W.map_add_le le_rfl (by rw [map_mul, ← h]; exact mul_le_of_le_one_right' hy')
    have hStrict : W (aeval x (a * a - (C α * X + 1) * (a * b) - X ^ 3 * (b * b))) <
        W (aeval x a) * W (aeval x a) := by
      rw [← hN, map_mul]
      calc _ ≤ W (aeval x a + aeval x b * y) * W (aeval x a) := mul_le_mul' le_rfl hA'
        _ < W (aeval x a) * W (aeval x a) := mul_lt_mul_right_of_ne_zero hlt hm
    obtain ⟨k, hk⟩ := sup_coeff_curve_bound (W.comap (algebraMap K F)) α hα a b (W (aeval x a)) hm
      (by rw [hG a]; rfl) (by rw [h, hG b]; rfl)
    have := gauss_aeval_eq_sup hG (a * a - (C α * X + 1) * (a * b) - X ^ 3 * (b * b)) k
    rw [← Valuation.comap_apply, hk] at this
    exact absurd hStrict (not_lt.2 this)
  · rw [W.map_add_eq_of_lt_left (by rw [hBAuxiliary]; exact h), max_eq_left h.le]

theorem cubic_generator_valuation {K F : Type} [Field K] [Field F] [Algebra K F] (W : Valuation F Γ)
    {x y : F} {α : K} (hG : isGaussValuationAt (K := K) W x)
    (heq : y ^ 2 + algebraMap K F α * x * y + y = x ^ 3) (hα : W (algebraMap K F α) ≤ 1)
    (hgen : K⟮x, y⟯ = ⊤) (g : F) :
    ∃ a b c : K[X], aeval x c ≠ 0 ∧ g = (aeval x a + aeval x b * y) / aeval x c := by
  have hg : g ∈ K⟮x, y⟯ := by rw [hgen]; exact IntermediateField.mem_top
  refine IntermediateField.adjoin_induction K
    (p := fun g _ => ∃ a b c : K[X], aeval x c ≠ 0 ∧ g = (aeval x a + aeval x b * y) / aeval x c)
    ?_ ?_ ?_ ?_ ?_ hg
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨X, 0, 1, by simp, by simp⟩
    · exact ⟨0, 1, 1, by simp, by simp⟩
  · intro t
    exact ⟨C t, 0, 1, by simp, by simp⟩
  · rintro _ _ _ _ ⟨a1, b1, c1, hc1, rfl⟩ ⟨a2, b2, c2, hcBound3, rfl⟩
    refine ⟨a1 * c2 + a2 * c1, b1 * c2 + b2 * c1, c1 * c2,
      by rw [map_mul]; exact mul_ne_zero hc1 hcBound3, ?_⟩
    rw [div_add_div _ _ hc1 hcBound3]
    simp only [map_add, map_mul]
    ring
  · rintro _ _ ⟨a, b, c, hc, rfl⟩
    by_cases h0 : aeval x a + aeval x b * y = 0
    · exact ⟨0, 0, 1, by simp, by rw [h0, zero_div, inv_zero]; simp⟩
    have heq' : (-(algebraMap K F α * x + 1) - y) ^ 2 +
        algebraMap K F α * x * (-(algebraMap K F α * x + 1) - y) +
        (-(algebraMap K F α * x + 1) - y) = x ^ 3 := by linear_combination heq
    have hNonzero : aeval x a + aeval x b * (-(algebraMap K F α * x + 1) - y) ≠ 0 := by
      intro h'
      have hc := cubic_poly_valuation hG heq' hα a b
      rw [h', map_zero] at hc
      have hA : aeval x a = 0 := (W.zero_iff).1 (le_antisymm (hc ▸ le_max_left _ _) zero_le)
      have hB : aeval x b = 0 := (W.zero_iff).1 (le_antisymm (hc ▸ le_max_right _ _) zero_le)
      apply h0
      rw [hA, hB, zero_mul, add_zero]
    have hN : (aeval x a + aeval x b * y) *
        (aeval x a + aeval x b * (-(algebraMap K F α * x + 1) - y)) =
        aeval x (a * a - (C α * X + 1) * (a * b) - X ^ 3 * (b * b)) := by
      simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one]
      linear_combination (-(aeval x b * aeval x b)) * heq
    refine ⟨c * a - c * b * (C α * X + 1), -(c * b),
      a * a - (C α * X + 1) * (a * b) - X ^ 3 * (b * b),
      by rw [← hN]; exact mul_ne_zero h0 hNonzero, ?_⟩
    rw [← hN, inv_div]
    rw [div_eq_div_iff h0 (mul_ne_zero h0 hNonzero)]
    simp only [map_sub, map_add, map_mul, map_neg, aeval_X, aeval_C, map_one]
    ring
  · rintro _ _ _ _ ⟨a1, b1, c1, hc1, rfl⟩ ⟨a2, b2, c2, hcBound3, rfl⟩
    refine ⟨a1 * a2 + b1 * b2 * X ^ 3, a1 * b2 + a2 * b1 - b1 * b2 * (C α * X + 1), c1 * c2,
      by rw [map_mul]; exact mul_ne_zero hc1 hcBound3, ?_⟩
    rw [div_mul_div_comm]
    congr 1
    · simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one]
      linear_combination (aeval x b1 * aeval x b2) * heq
    · rw [map_mul]

theorem valuation_eq_of_const_values (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ)
    (h : ∀ t : PadicAlgCl p, size2 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (t : PadicAlgCl p) (ht : ‖t‖ ≤ 1) : mapValuation w (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
  rw [coarsen_apply]
  by_cases h0 : t = 0
  · simp [h0]
  have hNonzero : w (algebraMap (PadicAlgCl p) F t) ≠ 0 := by simp [h0]
  have hl := h t
  induction hγ : w (algebraMap (PadicAlgCl p) F t) using WithZero.recZeroCoe with
  | zero => exact absurd hγ hNonzero
  | coe m =>
    rw [hγ] at hl
    simp only [size2, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl
    rw [budget_coe, show (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
      Prod.Lex.toLex_le_toLex]
    have : Real.log ‖t‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) ht
    rcases this.lt_or_eq with h1 | h1
    · exact Or.inl (by rw [hl]; exact h1)
    · exact Or.inr ⟨by rw [hl]; exact h1, le_rfl⟩

theorem valuations_eq_of_agree (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w w' : Valuation F Γ)
    (h : ∀ t : PadicAlgCl p, size2 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (h' : ∀ t : PadicAlgCl p, size2 (w' (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (t : PadicAlgCl p) :
    mapValuation w (algebraMap (PadicAlgCl p) F t) = mapValuation w' (algebraMap (PadicAlgCl p) F t) := by
  rw [coarsen_apply, coarsen_apply]
  exact budget_eq_of_dim_eq (by simp) (by rw [h t, h' t])

theorem derivation_place_assembly (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (hl : isApproxLog p l) (hD : NormalizedWeierstrassModel D α x y) (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (hF : RegularDerivationWithConstantKernel D)
    (hE : ∀ i : CoordinateFamily α, IsIntegralAnnulusPresentation (localParameter x y i) (0 : PadicAlgCl p) (complementaryCoordinate x y i) (residueChartPoly i))
    (H : ∀ i : CoordinateFamily α, AdmissibleTransformation l D (localParameter x y i) (0 : PadicAlgCl p)) (hH : ∀ i : CoordinateFamily α, (H i).toHypotheses2.IsAdapted3 (complementaryCoordinate x y i))
    (hP : ∀ i : CoordinateFamily α, HasCoprimeRationalUnitFactorization (localParameter x y i) (0 : PadicAlgCl p) (complementaryCoordinate x y i))
    (w : CoordinateFamily α → Valuation F Γ) (hw : ∀ i : CoordinateFamily α, (H i).Germ true (w i)) (hwa : ∀ i : CoordinateFamily α, IsApproximateDerivation2 p (w i) ((H i).δ 0))
    (hwv : ∀ (i : CoordinateFamily α) g, ∃ t : PadicAlgCl p, size2 (w i g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0))
    (hwr : ∀ (i : CoordinateFamily α) g, w i g ≤ 1 → ∃ t : PadicAlgCl p, w i (g - algebraMap (PadicAlgCl p) F t) < 1) :
    ∀ i j g, size2 (w i g) = size2 (w j g) := by
  intro i j g
  have hExpMul := fun i : CoordinateFamily α => chart_regularity_assembly p F D l (localParameter x y i) (complementaryCoordinate x y i) (residueChartPoly i) (hE i) (H i)
    (hH i) (w i) (hw i)
  have hcst : ∀ i t, size2 (w i (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ :=
    fun i t => ((hExpMul i).1 t).1
  have hBoundOne4 : ∀ i, mapValuation (w i) (algebraMap (PadicAlgCl p) F α) ≤ 1 :=
    fun i => valuation_eq_of_const_values p (w i) (hcst i) α h1
  have hy0 : y ≠ 0 := (derivation_y_formula p F D α x y hD).1
  have hGAtX : ∀ i : CoordinateFamily α, isGaussValuationAt (K := PadicAlgCl p) (mapValuation (w i)) x := by
    rintro (_ | q)
    · have hG : isGaussValuationAt (K := PadicAlgCl p) (mapValuation (w none)) (x / y) := (hExpMul none).2.1
      have hη : mapValuation (w none) y⁻¹ ≤ 1 := by
        refine (hExpMul none).2.2 (complementaryCoordinate x y (none : CoordinateFamily α))
          ⟨MvPolynomial.X 2, 1, fun m => ?_, fun m => ?_, by simp, by simp [complementaryCoordinate]⟩
        · rw [MvPolynomial.coeff_X']; split_ifs <;> simp
        · rw [MvPolynomial.coeff_one]; split_ifs <;> simp
      exact gauss_transfer hG (gauss_curve_ratio_bound hy0 hG hη hD.eq (hBoundOne4 none))
    · have hG := (hExpMul (some q)).2.1
      by_cases hq : ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1
      · have e : localParameter x y (some q : CoordinateFamily α) = x - algebraMap (PadicAlgCl p) F (rep q).1 := by
          simp [localParameter, hq]
        rw [e] at hG
        refine gauss_transfer hG (fun r => ?_)
        have := gauss_value_ne_zero hG (rep q).1
          (valuation_eq_of_const_values p (w (some q)) (hcst _) _ q.out.2.2.1) r
        rwa [sub_add_cancel] at this
      · have e : localParameter x y (some q : CoordinateFamily α) = y - algebraMap (PadicAlgCl p) F (rep q).2 := by
          simp [localParameter, hq]
        rw [e] at hG
        have hyEq3 : isGaussValuationAt (K := PadicAlgCl p) (mapValuation (w (some q))) y := by
          refine gauss_transfer hG (fun r => ?_)
          have := gauss_value_ne_zero hG (rep q).2
            (valuation_eq_of_const_values p (w (some q)) (hcst _) _ q.out.2.2.2) r
          rwa [sub_add_cancel] at this
        exact gauss_transfer hyEq3 (gauss_curve_y_bound hyEq3 hD.eq (hBoundOne4 _))
  obtain ⟨a, b, c, hc, rfl⟩ :=
    cubic_generator_valuation (mapValuation (w none)) (hGAtX none) hD.eq (hBoundOne4 none) hD.gen g
  have hP : ∀ (k : CoordinateFamily α) (P : (PadicAlgCl p)[X]),
      mapValuation (w k) (aeval x P) = mapValuation (w none) (aeval x P) := by
    intro k P
    rw [hGAtX k P, hGAtX none P]
    exact Finset.sup_congr rfl
      (fun n _ => valuations_eq_of_agree p (w k) (w none) (hcst k) (hcst none) _)
  rw [← dim_coarsen (w i), ← dim_coarsen (w j), Valuation.map_div, Valuation.map_div,
    cubic_poly_valuation (hGAtX i) hD.eq (hBoundOne4 i), cubic_poly_valuation (hGAtX j) hD.eq (hBoundOne4 j),
    hP i a, hP i b, hP i c, hP j a, hP j b, hP j c]

theorem finsum_comm_of_locally_finite {I A : Type} (S : Set A) (f : I → ℤ) (e : I → A → ℤ)
    (hloc : ∀ i, {a | a ∈ S ∧ e i a ≠ 0}.Finite ∧ f i = ∑ᶠ (a : A) (_ : a ∈ S), e i a)
    (hMulHeight : {q : I × A | q.2 ∈ S ∧ e q.1 q.2 ≠ 0}.Finite ∧
      ∑ᶠ (q : I × A) (_ : q.2 ∈ S), e q.1 q.2 = 0) :
    {i | f i ≠ 0}.Finite ∧ ∑ᶠ i, f i = 0 := by
  set E : I × A → ℤ := fun q => if q.2 ∈ S then e q.1 q.2 else 0 with hE
  have hsupp : Function.support E = {q : I × A | q.2 ∈ S ∧ e q.1 q.2 ≠ 0} := by
    ext q
    simp only [Function.mem_support, hE, Set.mem_ofPred_eq]
    split_ifs with h <;> simp [h]
  have hfin : (Function.support E).Finite := by rw [hsupp]; exact hMulHeight.1
  have hf : ∀ i, f i = ∑ᶠ a, E (i, a) := by
    intro i
    rw [(hloc i).2]
    refine finsum_congr fun a => ?_
    rw [finsum_eq_if]
  constructor
  · refine (hfin.image Prod.fst).subset fun i hi => ?_
    have hNonzero : ∑ᶠ a, E (i, a) ≠ 0 := by rw [← hf i]; exact hi
    by_contra hno
    apply hNonzero
    refine finsum_eq_zero_of_forall_eq_zero fun a => ?_
    by_contra ha
    exact hno ⟨(i, a), ha, rfl⟩
  · have h1 : ∑ᶠ i, f i = ∑ᶠ (i : I) (a : A), E (i, a) := finsum_congr hf
    rw [h1, ← finsum_curry E hfin]
    rw [← hMulHeight.2]
    refine finsum_congr fun q => ?_
    rw [finsum_eq_if]

theorem sum_order_zero (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p)
    (x y : F) (H : ∀ i : CoordinateFamily α, AdmissibleTransformation l D (localParameter x y i) (0 : PadicAlgCl p))
    (w : CoordinateFamily α → Valuation F Γ)
    (hloc : ∀ (i : CoordinateFamily α) (g : F), g ≠ 0 →
      {a : PadicAlgCl p | InOpenDiscOrAnnulus (0 : PadicAlgCl p) a ∧ secondaryOrder ((H i).u a g) ≠ 0}.Finite ∧
        secondaryOrder (w i g) = ∑ᶠ (a : PadicAlgCl p) (_ : InOpenDiscOrAnnulus (0 : PadicAlgCl p) a), secondaryOrder ((H i).u a g))
    (hMulHeight : ∀ g : F, g ≠ 0 →
      {q : CoordinateFamily α × PadicAlgCl p | InOpenDiscOrAnnulus (0 : PadicAlgCl p) q.2 ∧ secondaryOrder ((H q.1).u q.2 g) ≠ 0}.Finite ∧
        ∑ᶠ (q : CoordinateFamily α × PadicAlgCl p) (_ : InOpenDiscOrAnnulus (0 : PadicAlgCl p) q.2), secondaryOrder ((H q.1).u q.2 g) = 0) :
    ∀ g, {i | secondaryOrder (w i g) ≠ 0}.Finite ∧ ∑ᶠ i, secondaryOrder (w i g) = 0 := by
  intro g
  by_cases hg : g = 0
  · subst hg
    have h0 : secondaryOrder (0 : Γ) = 0 := by simp [secondaryOrder]
    simp [h0]
  · exact finsum_comm_of_locally_finite {a : PadicAlgCl p | InOpenDiscOrAnnulus (0 : PadicAlgCl p) a} (fun i => secondaryOrder (w i g))
      (fun i a => secondaryOrder ((H i).u a g)) (fun i => hloc i g hg) (hMulHeight g hg)

theorem dim_order_one3 : size2 (1 : Γ) = 0 ∧ secondaryOrder (1 : Γ) = 0 := by
  show size2 (((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ)))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = 0 ∧
    secondaryOrder (((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ)))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = 0
  simp [size2, secondaryOrder]

theorem eq_one_of_zero_parts {γ : Γ} (h0 : γ ≠ 0) (hl : size2 γ = 0) (ho : secondaryOrder γ = 0) : γ = 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe m =>
    simp only [size2, secondaryOrder, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_eq_zero] at hl ho
    have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    have h2 : (m : Γ) = ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd m)).1,
      (ofLex (Multiplicative.toAdd m)).2)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    rw [h1, h2, hl, ho]

theorem lt_one_of_dim_zero_order_pos {γ : Γ} (hl : size2 γ = 0) (ho : 0 < secondaryOrder γ) : γ < 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact zero_lt_one
  | coe m =>
    simp only [size2, secondaryOrder, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl ho
    have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    have h2 : (m : Γ) = ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd m)).1,
      (ofLex (Multiplicative.toAdd m)).2)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    rw [h1, h2, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨hl, by omega⟩

theorem dim_mono3 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : size2 a ≤ size2 b := by
  induction a using WithZero.recZeroCoe with
  | zero => exact absurd rfl ha
  | coe m =>
    induction b using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe n =>
      simp only [size2, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
      have h' : Multiplicative.toAdd m ≤ Multiplicative.toAdd n := WithZero.coe_le_coe.1 h
      rcases Prod.Lex.le_iff.1 h' with h1 | ⟨h1, _⟩
      · exact h1.le
      · exact h1.le

theorem dim_order_mul3 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    size2 (a * b) = size2 a + size2 b ∧ secondaryOrder (a * b) = secondaryOrder a + secondaryOrder b := by
  induction a using WithZero.recZeroCoe with
  | zero => exact absurd rfl ha
  | coe m =>
    induction b using WithZero.recZeroCoe with
    | zero => exact absurd rfl hb
    | coe n =>
      rw [← WithZero.coe_mul]
      simp only [size2, secondaryOrder, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_mul,
        ofLex_add, Prod.fst_add, Prod.snd_add]
      constructor <;> first | trivial | ring | simp | (simp; ring)

theorem dim_order_inv2 (a : Γ) : size2 a⁻¹ = -size2 a ∧ secondaryOrder a⁻¹ = -secondaryOrder a := by
  induction a using WithZero.recZeroCoe with
  | zero => simp [size2, secondaryOrder]
  | coe m =>
    rw [← WithZero.coe_inv]
    simp only [size2, secondaryOrder, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_inv,
      ofLex_neg, Prod.fst_neg, Prod.snd_neg]
    constructor <;> first | trivial | rfl | ring | simp

theorem dim_order_multiset_prod (s : Multiset Γ) (hs : ∀ γ ∈ s, γ ≠ 0) :
    s.prod ≠ 0 ∧ size2 s.prod = (s.map size2).sum ∧ secondaryOrder s.prod = (s.map secondaryOrder).sum := by
  induction s using Multiset.induction_on with
  | empty => simpa using dim_order_one3
  | cons a s ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    obtain ⟨h0, h1, h2⟩ := ih fun γ hγ => hs γ (Multiset.mem_cons_of_mem hγ)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.sum_cons]
    obtain ⟨e1, e2⟩ := dim_order_mul3 ha h0
    exact ⟨mul_ne_zero ha h0, by rw [e1, h1], by rw [e2, h2]⟩

theorem valuation_aeval_roots {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (z : F) (P : (PadicAlgCl p)[X]) :
    v (aeval z P) = v (algebraMap (PadicAlgCl p) F P.leadingCoeff) *
      (P.roots.map fun r => v (z - algebraMap (PadicAlgCl p) F r)).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))]
  rw [map_mul, aeval_C, map_mul, map_multiset_prod, map_multiset_prod, Multiset.map_map,
    Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun r _ => ?_
  simp

theorem sum_indicator_eq_count {K : Type} [DecidableEq K] (a : K) (s : Multiset K) :
    (s.map fun r => if r = a then (1 : ℤ) else 0).sum = (s.count a : ℤ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases h : b = a
    · subst h; simp; ring
    · simp [h, Ne.symm h]

theorem place_order_x {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : IsGeometricValuation (PadicAlgCl p) u)
    {c : PadicAlgCl p} (hc : c ≠ 0) : u (algebraMap (PadicAlgCl p) F c) = 1 :=
  eq_one_of_zero_parts ((Valuation.ne_zero_iff u).2 ((_root_.map_ne_zero _).2 hc)) (hu.1 _)
    (hu.2 c)

theorem place_order_y {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : IsGeometricValuation (PadicAlgCl p) u) (z : F)
    (a : PadicAlgCl p) (ha : secondaryOrder (u (z - algebraMap (PadicAlgCl p) F a)) = 1) (r : PadicAlgCl p) :
    u (z - algebraMap (PadicAlgCl p) F r) ≠ 0 ∧
      secondaryOrder (u (z - algebraMap (PadicAlgCl p) F r)) = if r = a then 1 else 0 := by
  by_cases hr : r = a
  · subst hr
    refine ⟨fun h => ?_, by simp [ha]⟩
    rw [h] at ha
    simp [secondaryOrder] at ha
  · have hc := place_order_x hu (sub_ne_zero.2 (Ne.symm hr))
    have hlt : u (z - algebraMap (PadicAlgCl p) F a) < u (algebraMap (PadicAlgCl p) F (a - r)) := by
      rw [hc]
      exact lt_one_of_dim_zero_order_pos (hu.1 _) (by rw [ha]; norm_num)
    have he : z - algebraMap (PadicAlgCl p) F r =
        (z - algebraMap (PadicAlgCl p) F a) + algebraMap (PadicAlgCl p) F (a - r) := by
      rw [map_sub]; ring
    rw [he, Valuation.map_add_eq_of_lt_right _ hlt, hc]
    simp [hr, dim_order_one3.2]

theorem place_order_chart {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : IsGeometricValuation (PadicAlgCl p) u) (z : F)
    (a : PadicAlgCl p) (ha : secondaryOrder (u (z - algebraMap (PadicAlgCl p) F a)) = 1)
    (P : (PadicAlgCl p)[X]) (hP : P ≠ 0) :
    u (aeval z P) ≠ 0 ∧ secondaryOrder (u (aeval z P)) = (P.roots.count a : ℤ) := by
  rw [valuation_aeval_roots]
  have hc : u (algebraMap (PadicAlgCl p) F P.leadingCoeff) ≠ 0 :=
    (Valuation.ne_zero_iff u).2 ((_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 hP))
  have hm := dim_order_multiset_prod (P.roots.map fun r => u (z - algebraMap (PadicAlgCl p) F r))
    (by
      intro γ hγ
      obtain ⟨r, _, rfl⟩ := Multiset.mem_map.1 hγ
      exact (place_order_y hu z a ha r).1)
  obtain ⟨_, e2⟩ := dim_order_mul3 hc hm.1
  refine ⟨mul_ne_zero hc hm.1, ?_⟩
  rw [e2, hm.2.2, hu.2, zero_add, Multiset.map_map, ← sum_indicator_eq_count]
  congr 1
  exact Multiset.map_congr rfl fun r _ => (place_order_y hu z a ha r).2

theorem place_derivation_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : Hypotheses2 D z (0 : PadicAlgCl p)) (ρ : PadicAlgCl p) (hρ : ρ ≠ 0) (hRhoIneq : ‖ρ‖ < 1)
    (r : PadicAlgCl p) :
    H.v 0 ρ (z - algebraMap (PadicAlgCl p) F r) ≠ 0 ∧
      size2 (H.v 0 ρ (z - algebraMap (PadicAlgCl p) F r)) = Real.log (max ‖ρ‖ ‖r‖) := by
  have hA : AdmissibleRadius (0 : PadicAlgCl p) 0 ρ := ⟨Or.inr rfl, hρ, hRhoIneq, by simpa [norm_pos_iff] using hρ⟩
  have hg := H.coneMetricMatrix 0 ρ hA (C ρ * X - C r)
  have hι : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (_root_.map_ne_zero _).2 hρ
  have hl : aeval ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap (PadicAlgCl p) F ρ)
      (C ρ * X - C r) = z - algebraMap (PadicAlgCl p) F r := by
    simp only [map_sub, map_mul, aeval_C, aeval_X, map_zero, sub_zero]
    rw [mul_div_cancel₀ _ hι]
  rw [hl] at hg
  have hdeg : (C ρ * X - C r).natDegree < 2 := by
    have : (C ρ * X - C r).natDegree ≤ 1 := by compute_degree
    omega
  have hsup : (C ρ * X - C r).support.sup
      (fun n => H.v 0 ρ (algebraMap (PadicAlgCl p) F ((C ρ * X - C r).coeff n))) =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (-r)) ⊔ H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro n hn
      have hn2 := Finset.mem_range.1 (supp_subset_range hdeg hn)
      interval_cases n <;> simp
    · apply sup_le
      · by_cases hr : r = 0
        · simp [hr]
        · have h0 : (0 : ℕ) ∈ (C ρ * X - C r).support := by
            rw [Polynomial.mem_support_iff]; simp [hr]
          have := Finset.le_sup
            (f := fun n => H.v 0 ρ (algebraMap (PadicAlgCl p) F ((C ρ * X - C r).coeff n))) h0
          simpa using this
      · have h1 : (1 : ℕ) ∈ (C ρ * X - C r).support := by
          rw [Polynomial.mem_support_iff]; simp [hρ]
        have := Finset.le_sup
          (f := fun n => H.v 0 ρ (algebraMap (PadicAlgCl p) F ((C ρ * X - C r).coeff n))) h1
        simpa using this
  rw [hsup] at hg
  rw [hg]
  have hvRho : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 hι
  have hRhoPos2 : 0 < ‖ρ‖ := norm_pos_iff.2 hρ
  refine ⟨ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hvRho) le_sup_right), ?_⟩
  by_cases hr : r = 0
  · subst hr
    simp [H.norm]
  · have hrPos : 0 < ‖r‖ := norm_pos_iff.2 hr
    have hvAux2 : H.v 0 ρ (algebraMap (PadicAlgCl p) F (-r)) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 (neg_ne_zero.2 hr))
    rcases le_total (H.v 0 ρ (algebraMap (PadicAlgCl p) F (-r)))
      (H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ)) with h | h
    · rw [sup_eq_right.2 h, H.norm]
      have h' := dim_mono3 hvAux2 h
      rw [H.norm, H.norm, norm_neg] at h'
      rw [max_eq_left ((Real.log_le_log_iff hrPos hRhoPos2).1 h')]
    · rw [sup_eq_left.2 h, H.norm, norm_neg]
      have h' := dim_mono3 hvRho h
      rw [H.norm, H.norm, norm_neg] at h'
      rw [max_eq_right ((Real.log_le_log_iff hRhoPos2 hrPos).1 h')]

theorem place_derivation_order {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : Hypotheses2 D z (0 : PadicAlgCl p)) (ρ : PadicAlgCl p) (hρ : ρ ≠ 0) (hRhoIneq : ‖ρ‖ < 1)
    (P : (PadicAlgCl p)[X]) (hP : P ≠ 0) :
    H.v 0 ρ (aeval z P) ≠ 0 ∧ size2 (H.v 0 ρ (aeval z P)) =
      Real.log ‖P.leadingCoeff‖ + (P.roots.map fun r => Real.log (max ‖ρ‖ ‖r‖)).sum := by
  rw [valuation_aeval_roots]
  have hc : H.v 0 ρ (algebraMap (PadicAlgCl p) F P.leadingCoeff) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 hP))
  have hm := dim_order_multiset_prod
    (P.roots.map fun r => H.v 0 ρ (z - algebraMap (PadicAlgCl p) F r))
    (by
      intro γ hγ
      obtain ⟨r, _, rfl⟩ := Multiset.mem_map.1 hγ
      exact (place_derivation_bound H ρ hρ hRhoIneq r).1)
  obtain ⟨e1, _⟩ := dim_order_mul3 hc hm.1
  refine ⟨mul_ne_zero hc hm.1, ?_⟩
  rw [e1, hm.2.1, H.norm, Multiset.map_map]
  congr 2
  exact Multiset.map_congr rfl fun r _ => (place_derivation_bound H ρ hρ hRhoIneq r).2

theorem multiset_norm_gap {K : Type} [NormedField K] (s : Multiset K) (R : ℝ) (hR1 : R < 1)
    (hs : ∀ r ∈ s, ‖r‖ < 1 → ‖r‖ < R) :
    (s.map fun r => Real.log (max R ‖r‖)).sum =
      ((s.filter fun r => ‖r‖ < 1).card : ℝ) * Real.log R +
        ((s.filter fun r => ¬ ‖r‖ < 1).map fun r => Real.log ‖r‖).sum := by
  conv_lhs => rw [← Multiset.filter_add_not (fun r => ‖r‖ < 1) s]
  rw [Multiset.map_add, Multiset.sum_add]
  congr 1
  · rw [Multiset.map_congr rfl (g := fun _ => Real.log R) (fun r hr => by
        have h := Multiset.mem_filter.1 hr
        rw [max_eq_left (hs r h.1 h.2).le])]
    rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
  · refine congrArg Multiset.sum (Multiset.map_congr rfl fun r hr => ?_)
    have h := Multiset.mem_filter.1 hr
    rw [max_eq_right (by linarith [not_lt.1 h.2])]

theorem exists_norm_gap_below_one {K : Type} [NormedField K] (s : Multiset K) :
    ∃ t : ℝ, t < 1 ∧ ∀ r ∈ s, ‖r‖ < 1 → ‖r‖ ≤ t := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by norm_num, by simp⟩
  | cons b s ih =>
    obtain ⟨t, ht, htSpec⟩ := ih
    by_cases hb : ‖b‖ < 1
    · refine ⟨max t ‖b‖, max_lt ht hb, fun r hr hr1 => ?_⟩
      rcases Multiset.mem_cons.1 hr with rfl | hr
      · exact le_max_right _ _
      · exact (htSpec r hr hr1).trans (le_max_left _ _)
    · refine ⟨t, ht, fun r hr hr1 => ?_⟩
      rcases Multiset.mem_cons.1 hr with rfl | hr
      · exact absurd hr1 hb
      · exact htSpec r hr hr1

theorem exists_two_radii_above (p : ℕ) [Fact p.Prime] (t : ℝ) (ht : t < 1) :
    ∃ ρ₁ ρ₂ : PadicAlgCl p, ρ₁ ≠ 0 ∧ ρ₂ ≠ 0 ∧ t < ‖ρ₁‖ ∧ ‖ρ₁‖ < ‖ρ₂‖ ∧ ‖ρ₂‖ < 1 := by
  have hp1 : ‖(p : PadicAlgCl p)‖ < 1 := by
    have := PadicAlgCl.norm_extends p (p : ℚ_[p])
    rw [map_natCast] at this
    rw [this]; exact Padic.norm_p_lt_one
  have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpos : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.2 hp0
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (max_lt ht (by norm_num : (0 : ℝ) < 1))
  have hnNonneg : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, pow_zero] at hn; linarith
    · exact h
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) hnNonneg
  have hRhoBound3 : ‖ρ‖ ^ n = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hρ]
  have hRhoPos : ρ ≠ 0 := by
    rintro rfl; rw [zero_pow hnNonneg.ne'] at hρ; exact hp0 hρ.symm
  have hRhoPos2 : 0 < ‖ρ‖ := norm_pos_iff.2 hRhoPos
  have hRhoIneq : ‖ρ‖ < 1 := by
    by_contra h
    have : 1 ≤ ‖ρ‖ ^ n := one_le_pow₀ (not_lt.1 h)
    linarith
  have hRhoT : max t 0 < ‖ρ‖ := by
    by_contra h
    have : ‖ρ‖ ^ n ≤ (max t 0) ^ n := pow_le_pow_left₀ hRhoPos2.le (not_lt.1 h) n
    linarith
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq ρ (by norm_num : 0 < 2)
  have hSigmaAux6 : ‖σ‖ ^ 2 = ‖ρ‖ := by rw [← norm_pow, hσ]
  have hSigma : σ ≠ 0 := by
    rintro rfl; rw [zero_pow (by norm_num)] at hσ; exact hRhoPos hσ.symm
  have hStrictPos : 0 < ‖σ‖ := norm_pos_iff.2 hSigma
  have hσ1 : ‖σ‖ < 1 := by nlinarith
  refine ⟨ρ, σ, hRhoPos, hSigma, lt_of_le_of_lt (le_max_left _ _) hRhoT, by nlinarith, hσ1⟩

theorem finsum_count_eq_card {K : Type} (s : Multiset K) : ∑ᶠ a, (s.count a : ℤ) = s.card := by
  rw [finsum_eq_sum_of_support_subset _ (s := s.toFinset) (by
    intro a ha
    rw [Function.mem_support, Nat.cast_ne_zero, Multiset.count_ne_zero] at ha
    exact Multiset.mem_toFinset.2 ha)]
  rw [← Nat.cast_sum, Multiset.toFinset_sum_count_eq]

theorem place_degree_count {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z : F}
    (H : AdmissibleTransformation l D z (0 : PadicAlgCl p)) (w : Valuation F Γ) (hw : H.Germ true w) (g : F)
    (hg : g ≠ 0) :
    {a : PadicAlgCl p | InOpenDiscOrAnnulus (0 : PadicAlgCl p) a ∧ secondaryOrder (H.u a g) ≠ 0}.Finite ∧
      secondaryOrder (w g) = ∑ᶠ (a : PadicAlgCl p) (_ : InOpenDiscOrAnnulus (0 : PadicAlgCl p) a), secondaryOrder (H.u a g) := by
  obtain ⟨P, Q, hWitness, hu⟩ := H.split g hg
  have hp1 : ‖(p : PadicAlgCl p)‖ < 1 := by
    have := PadicAlgCl.norm_extends p (p : ℚ_[p])
    rw [map_natCast] at this
    rw [this]; exact Padic.norm_p_lt_one
  have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hNonneg : AdmissibleRadius (0 : PadicAlgCl p) 0 (p : PadicAlgCl p) :=
    ⟨Or.inr rfl, hp0, hp1, by simpa [norm_pos_iff] using hp0⟩
  have hPz : aeval z P ≠ 0 := by
    intro h0
    have h := hWitness 0 _ hNonneg
    rw [h0] at h
    simp at h
  have hQz : aeval z Q ≠ 0 := by
    intro h0
    have h := hWitness 0 _ hNonneg
    rw [h0] at h
    simp at h
  have hP : P ≠ 0 := fun h => hPz (by simp [h])
  have hQ : Q ≠ 0 := fun h => hQz (by simp [h])
  have hgk : g = g * aeval z Q / aeval z P * aeval z P * (aeval z Q)⁻¹ := by
    field_simp
  have hValEq : ∀ a, InOpenDiscOrAnnulus (0 : PadicAlgCl p) a →
      secondaryOrder (H.u a g) = (P.roots.count a : ℤ) - Q.roots.count a := by
    intro a ha
    obtain ⟨hLabelBound, hz⟩ := H.place a ha
    obtain ⟨t, ht, hut⟩ := hu a ha
    have h1t : (1 + t) ≠ 0 := by
      intro h
      have : t = -1 := by linear_combination h
      rw [this, norm_neg, norm_one] at ht
      exact lt_irrefl _ ht
    have hc := place_order_x hLabelBound h1t
    have hkBound5 : H.u a (g * aeval z Q / aeval z P) = 1 := by
      have he : g * aeval z Q / aeval z P = algebraMap (PadicAlgCl p) F (1 + t) +
          (g * aeval z Q / aeval z P - 1 - algebraMap (PadicAlgCl p) F t) := by
        rw [map_add, map_one]; ring
      rw [he, Valuation.map_add_eq_of_lt_left _ (by rw [hc]; exact hut), hc]
    obtain ⟨hPrimePowLe, hPderivDegree⟩ := place_order_chart hLabelBound z a hz P hP
    obtain ⟨hQAux6, hOpenAux3⟩ := place_order_chart hLabelBound z a hz Q hQ
    rw [hgk, map_mul, map_mul, map_inv₀, hkBound5, one_mul,
      (dim_order_mul3 hPrimePowLe (inv_ne_zero hQAux6)).2, (dim_order_inv2 _).2, hPderivDegree, hOpenAux3]
    ring
  have hIn : ∀ a : PadicAlgCl p, InOpenDiscOrAnnulus (0 : PadicAlgCl p) a ↔ ‖a‖ < 1 := by
    intro a; simp [InOpenDiscOrAnnulus]
  refine ⟨?_, ?_⟩
  · refine (Multiset.toFinset (P.roots + Q.roots)).finite_toSet.subset ?_
    rintro a ⟨ha, hNonzero⟩
    rw [hValEq a ha] at hNonzero
    rw [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_add]
    by_contra hno
    push_neg at hno
    apply hNonzero
    rw [Multiset.count_eq_zero.2 hno.1, Multiset.count_eq_zero.2 hno.2]
    simp
  ·
    set P' := P.roots.filter fun r => ‖r‖ < 1 with hP'
    set Q' := Q.roots.filter fun r => ‖r‖ < 1 with hQ'
    have hsum : ∑ᶠ (a : PadicAlgCl p) (_ : InOpenDiscOrAnnulus (0 : PadicAlgCl p) a), secondaryOrder (H.u a g) =
        (P'.card : ℤ) - Q'.card := by
      have h1 : ∑ᶠ (a : PadicAlgCl p) (_ : InOpenDiscOrAnnulus (0 : PadicAlgCl p) a), secondaryOrder (H.u a g) =
          ∑ᶠ a : PadicAlgCl p, ((P'.count a : ℤ) - Q'.count a) := by
        refine finsum_congr fun a => ?_
        rw [finsum_eq_if, hP', hQ', Multiset.count_filter, Multiset.count_filter]
        by_cases ha : InOpenDiscOrAnnulus (0 : PadicAlgCl p) a
        · rw [if_pos ha, hValEq a ha, if_pos ((hIn a).1 ha), if_pos ((hIn a).1 ha)]
        · rw [if_neg ha, if_neg (fun h => ha ((hIn a).2 h)), if_neg (fun h => ha ((hIn a).2 h))]
          simp
      have hfin : ∀ s : Multiset (PadicAlgCl p),
          (Function.support fun a => (s.count a : ℤ)).Finite := by
        intro s
        refine s.toFinset.finite_toSet.subset ?_
        intro a ha
        rw [Function.mem_support, Nat.cast_ne_zero, Multiset.count_ne_zero] at ha
        exact Multiset.mem_toFinset.2 ha
      rw [h1, finsum_sub_distrib (hfin P') (hfin Q'), finsum_count_eq_card,
        finsum_count_eq_card]
    rw [hsum]
    obtain ⟨hrZeroCond, hr0, hGerm3⟩ := hw.2 g hg
    obtain ⟨eval_monomial_sum_zero_iff, htP, hTop2⟩ := exists_norm_gap_below_one P.roots
    obtain ⟨bound_mul_of_mem_span_pow, hLocalAux4, hPowLeT⟩ := exists_norm_gap_below_one Q.roots
    obtain ⟨ρ₁, ρ₂, h1, h2, htLower, h12, h21⟩ :=
      exists_two_radii_above p (max hrZeroCond (max eval_monomial_sum_zero_iff bound_mul_of_mem_span_pow)) (max_lt hr0 (max_lt htP hLocalAux4))
    have key : ∀ ρ : PadicAlgCl p, ρ ≠ 0 → max hrZeroCond (max eval_monomial_sum_zero_iff bound_mul_of_mem_span_pow) < ‖ρ‖ → ‖ρ‖ < 1 →
        size2 (w g) + secondaryOrder (w g) * Real.log ‖ρ‖ =
          (Real.log ‖P.leadingCoeff‖ +
              ((P.roots.filter fun r => ¬ ‖r‖ < 1).map fun r => Real.log ‖r‖).sum) -
            (Real.log ‖Q.leadingCoeff‖ +
              ((Q.roots.filter fun r => ¬ ‖r‖ < 1).map fun r => Real.log ‖r‖).sum) +
            ((P'.card : ℝ) - Q'.card) * Real.log ‖ρ‖ := by
      intro ρ hρ hRhoT hRhoIneq
      have hA : AdmissibleRadius (0 : PadicAlgCl p) 0 ρ :=
        ⟨Or.inr rfl, hρ, hRhoIneq, by simpa [norm_pos_iff] using hρ⟩
      have hG := hGerm3 ρ hA (by simp; exact lt_of_le_of_lt (le_max_left _ _) hRhoT)
      simp only [if_true] at hG
      rw [← hG]
      have hkBound5 : H.v 0 ρ (g * aeval z Q / aeval z P) = 1 := by
        have := Valuation.map_eq_of_sub_lt (H.v 0 ρ) (x := 1) (y := g * aeval z Q / aeval z P)
          (by rw [map_one]; exact hWitness 0 ρ hA)
        rw [this, map_one]
      obtain ⟨hPrimePowLe, hPl⟩ := place_derivation_order H.toHypotheses2 ρ hρ hRhoIneq P hP
      obtain ⟨hQAux6, hQl⟩ := place_derivation_order H.toHypotheses2 ρ hρ hRhoIneq Q hQ
      rw [hgk, map_mul, map_mul, map_inv₀, hkBound5, one_mul,
        (dim_order_mul3 hPrimePowLe (inv_ne_zero hQAux6)).1, (dim_order_inv2 _).1, hPl, hQl,
        multiset_norm_gap P.roots ‖ρ‖ hRhoIneq
          (fun r hr hr1 => lt_of_le_of_lt (hTop2 r hr hr1)
            (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hRhoT)),
        multiset_norm_gap Q.roots ‖ρ‖ hRhoIneq
          (fun r hr hr1 => lt_of_le_of_lt (hPowLeT r hr hr1)
            (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hRhoT))]
      ring
    have k1_2 := key ρ₁ h1 htLower (h12.trans h21)
    have k2 := key ρ₂ h2 (htLower.trans h12) h21
    have hL : Real.log ‖ρ₁‖ < Real.log ‖ρ₂‖ := Real.log_lt_log (norm_pos_iff.2 h1) h12
    have reduction_main2 : (secondaryOrder (w g) : ℝ) = (P'.card : ℝ) - Q'.card := by
      have e : ((secondaryOrder (w g) : ℝ) - ((P'.card : ℝ) - Q'.card)) *
          (Real.log ‖ρ₂‖ - Real.log ‖ρ₁‖) = 0 := by
        linear_combination k2 - k1_2
      rcases mul_eq_zero.1 e with h | h
      · linarith
      · linarith
    exact_mod_cast reduction_main2

theorem place_divisor_sum (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F)
    (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (H : ∀ i : CoordinateFamily α, AdmissibleTransformation l D (localParameter x y i) (0 : PadicAlgCl p))
    (w : CoordinateFamily α → Valuation F Γ) (hw : ∀ i : CoordinateFamily α, (H i).Germ true (w i))
    (hMulHeight : ∀ g : F, g ≠ 0 →
      {q : CoordinateFamily α × PadicAlgCl p | InOpenDiscOrAnnulus (0 : PadicAlgCl p) q.2 ∧ secondaryOrder ((H q.1).u q.2 g) ≠ 0}.Finite ∧
        ∑ᶠ (q : CoordinateFamily α × PadicAlgCl p) (_ : InOpenDiscOrAnnulus (0 : PadicAlgCl p) q.2), secondaryOrder ((H q.1).u q.2 g) = 0) :
    ∀ g, {i | secondaryOrder (w i g) ≠ 0}.Finite ∧ ∑ᶠ i, secondaryOrder (w i g) = 0 :=
  sum_order_zero p F D l α x y H w (fun i g hg => place_degree_count (H i) (w i) (hw i) g hg)
    hMulHeight

theorem place_degree_assembly (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F)
    (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (H : ∀ i : CoordinateFamily α, AdmissibleTransformation l D (localParameter x y i) (0 : PadicAlgCl p))
    (hinj : ∀ (i j : CoordinateFamily α) (a b : PadicAlgCl p), InOpenDiscOrAnnulus (0 : PadicAlgCl p) a →
      InOpenDiscOrAnnulus (0 : PadicAlgCl p) b → (∀ f, (H i).u a f ≤ 1 ↔ (H j).u b f ≤ 1) → i = j ∧ a = b)
    (imported_bound_spec : ∀ u : Valuation F Γ, IsGeometricValuation (PadicAlgCl p) u → (∃ g, secondaryOrder (u g) ≠ 0) →
      ∃ (i : CoordinateFamily α) (a : PadicAlgCl p), InOpenDiscOrAnnulus (0 : PadicAlgCl p) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1)
    (hdeg : ∀ (T : Type) (u : T → Valuation F Γ), (∀ t, IsGeometricValuation (PadicAlgCl p) (u t)) →
      (∀ t, ∃ f, secondaryOrder (u t f) = 1) → (∀ t t', (∀ f, u t f ≤ 1 ↔ u t' f ≤ 1) → t = t') →
      (∀ v : Valuation F Γ, IsGeometricValuation (PadicAlgCl p) v → (∃ f, secondaryOrder (v f) ≠ 0) →
        ∃ t, ∀ f, v f ≤ 1 ↔ u t f ≤ 1) →
      ∀ g : F, g ≠ 0 → {t | secondaryOrder (u t g) ≠ 0}.Finite ∧ ∑ᶠ t, secondaryOrder (u t g) = 0) :
    ∀ g : F, g ≠ 0 →
      {q : CoordinateFamily α × PadicAlgCl p | InOpenDiscOrAnnulus (0 : PadicAlgCl p) q.2 ∧ secondaryOrder ((H q.1).u q.2 g) ≠ 0}.Finite ∧
        ∑ᶠ (q : CoordinateFamily α × PadicAlgCl p) (_ : InOpenDiscOrAnnulus (0 : PadicAlgCl p) q.2), secondaryOrder ((H q.1).u q.2 g) = 0 := by
  intro g hg
  have hd := hdeg {q : CoordinateFamily α × PadicAlgCl p // InOpenDiscOrAnnulus (0 : PadicAlgCl p) q.2}
    (fun t => (H t.1.1).u t.1.2) (fun t => ((H t.1.1).place t.1.2 t.2).1)
    (fun t => ⟨_, ((H t.1.1).place t.1.2 t.2).2⟩)
    (by
      rintro ⟨⟨i, a⟩, ha⟩ ⟨⟨j, b⟩, hb⟩ h
      obtain ⟨rfl, rfl⟩ := hinj i j a b ha hb h
      rfl)
    (by
      intro v hWitness hNonzero
      obtain ⟨i, a, ha, h⟩ := imported_bound_spec v hWitness hNonzero
      exact ⟨⟨(i, a), ha⟩, h⟩)
    g hg
  refine ⟨?_, ?_⟩
  · refine (hd.1.image Subtype.val).subset ?_
    rintro q ⟨hq, hNonzero⟩
    exact ⟨⟨q, hq⟩, hNonzero, rfl⟩
  · rw [← finsum_subtype_eq_finsum_cond (f := fun q : CoordinateFamily α × PadicAlgCl p => secondaryOrder ((H q.1).u q.2 g))
      (fun q : CoordinateFamily α × PadicAlgCl p => InOpenDiscOrAnnulus (0 : PadicAlgCl p) q.2)]
    exact hd.2

theorem le_one_iff_order_nonneg2 {γ : Γ} (h0 : γ ≠ 0) (hl : size2 γ = 0) : γ ≤ 1 ↔ 0 ≤ secondaryOrder γ := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe m =>
    simp only [size2, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl
    simp only [secondaryOrder, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    have h2 : (m : Γ) = ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd m)).1,
      (ofLex (Multiplicative.toAdd m)).2)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    rw [h1, h2, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex, hl]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact absurd h (lt_irrefl _)
      · omega
    · intro h
      exact Or.inr ⟨rfl, by omega⟩

theorem valuations_eq_of_dim_zero {F : Type} [Field F] (u u' : Valuation F Γ)
    (hu : ∀ g, size2 (u g) = 0) (hu' : ∀ g, size2 (u' g) = 0) (h : ∀ f, u f ≤ 1 ↔ u' f ≤ 1)
    (π π' : F) (hπ : secondaryOrder (u π) = 1) (hπ' : secondaryOrder (u' π') = 1) : ∀ f, secondaryOrder (u f) = secondaryOrder (u' f) := by
  have hnz : ∀ (v : Valuation F Γ) (f : F), f ≠ 0 → v f ≠ 0 :=
    fun v f hf => (Valuation.ne_zero_iff v).2 hf
  have hmul : ∀ (v : Valuation F Γ) (f g : F), f ≠ 0 → g ≠ 0 →
      secondaryOrder (v (f * g)) = secondaryOrder (v f) + secondaryOrder (v g) := fun v f g hf hg => by
    rw [map_mul]; exact (dim_order_mul3 (hnz v f hf) (hnz v g hg)).2
  have hinv : ∀ (v : Valuation F Γ) (f : F), secondaryOrder (v f⁻¹) = -secondaryOrder (v f) := fun v f => by
    rw [map_inv₀]; exact (dim_order_inv2 _).2
  have hPowBound8 : ∀ (v : Valuation F Γ) (f : F), f ≠ 0 → ∀ n : ℕ, secondaryOrder (v (f ^ n)) = n * secondaryOrder (v f) := by
    intro v f hf n
    induction n with
    | zero => simp [dim_order_one3.2]
    | succ n ih => rw [pow_succ, hmul v _ _ (pow_ne_zero _ hf) hf, ih]; push_cast; ring
  have hOrdZpow : ∀ (v : Valuation F Γ) (f : F), f ≠ 0 → ∀ n : ℤ, secondaryOrder (v (f ^ n)) = n * secondaryOrder (v f) := by
    intro v f hf n
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · rw [zpow_natCast, hPowBound8 v f hf k]
    · rw [zpow_neg, zpow_natCast, hinv, hPowBound8 v f hf k]; ring
  have hnn : ∀ f, f ≠ 0 → (0 ≤ secondaryOrder (u f) ↔ 0 ≤ secondaryOrder (u' f)) := fun f hf => by
    rw [← le_one_iff_order_nonneg2 (hnz u f hf) (hu f),
      ← le_one_iff_order_nonneg2 (hnz u' f hf) (hu' f)]
    exact h f
  have hPiNeZero : π ≠ 0 := fun h0 => by rw [h0, map_zero] at hπ; simp [secondaryOrder] at hπ
  have hPiPrimeNe : π' ≠ 0 := fun h0 => by rw [h0, map_zero] at hπ'; simp [secondaryOrder] at hπ'
  have hpos : ∀ f, f ≠ 0 → (0 < secondaryOrder (u f) ↔ 0 < secondaryOrder (u' f)) := fun f hf => by
    have h1 := hnn f⁻¹ (inv_ne_zero hf)
    rw [hinv, hinv] at h1
    constructor
    · intro hf1
      by_contra hn
      have : 0 ≤ -secondaryOrder (u' f) := by omega
      have := h1.2 this
      omega
    · intro hf1
      by_contra hn
      have : 0 ≤ -secondaryOrder (u f) := by omega
      have := h1.1 this
      omega
  have hn1 : 0 < secondaryOrder (u' π) := (hpos π hPiNeZero).1 (by rw [hπ]; norm_num)
  have hOneLeN2 : 0 < secondaryOrder (u π') := (hpos π' hPiPrimeNe).2 (by rw [hπ']; norm_num)
  have hBase4 : secondaryOrder (u' π) = 1 := by
    set n := secondaryOrder (u' π) with hn
    have hq : π' ^ n / π ≠ 0 := div_ne_zero (zpow_ne_zero _ hPiPrimeNe) hPiNeZero
    have hAtZero : secondaryOrder (u' (π' ^ n / π)) = 0 := by
      rw [div_eq_mul_inv, hmul u' _ _ (zpow_ne_zero _ hPiPrimeNe) (inv_ne_zero hPiNeZero), hinv,
        hOrdZpow u' π' hPiPrimeNe, hπ']
      ring
    have hControl4 := (hnn _ hq).2 (by rw [hAtZero])
    have hle : 0 ≤ secondaryOrder (u (π' ^ n / π)⁻¹) :=
      (hnn _ (inv_ne_zero hq)).2 (by rw [hinv, hAtZero]; norm_num)
    rw [hinv] at hle
    have h0 : secondaryOrder (u (π' ^ n / π)) = 0 := by omega
    rw [div_eq_mul_inv, hmul u _ _ (zpow_ne_zero _ hPiPrimeNe) (inv_ne_zero hPiNeZero), hinv,
      hOrdZpow u π' hPiPrimeNe, hπ] at h0
    have : n * secondaryOrder (u π') = 1 := by omega
    rcases Int.eq_one_or_neg_one_of_mul_eq_one this with h | h
    · exact h
    · omega
  intro f
  by_cases hf : f = 0
  · subst hf; simp [secondaryOrder]
  set k := secondaryOrder (u f) with hk
  have hq : f / π ^ k ≠ 0 := div_ne_zero hf (zpow_ne_zero _ hPiNeZero)
  have h0 : secondaryOrder (u (f / π ^ k)) = 0 := by
    rw [div_eq_mul_inv, hmul u _ _ hf (inv_ne_zero (zpow_ne_zero _ hPiNeZero)), hinv,
      hOrdZpow u π hPiNeZero, hπ]
    ring
  have hControl4 := (hnn _ hq).1 (by rw [h0])
  have hle := (hnn _ (inv_ne_zero hq)).1 (by rw [hinv, h0]; norm_num)
  rw [hinv] at hle
  have hAtZero : secondaryOrder (u' (f / π ^ k)) = 0 := by omega
  rw [div_eq_mul_inv, hmul u' _ _ hf (inv_ne_zero (zpow_ne_zero _ hPiNeZero)), hinv,
    hOrdZpow u' π hPiNeZero, hBase4] at hAtZero
  omega

theorem lt_one_iff_order_pos {γ : Γ} (h0 : γ ≠ 0) (hl : size2 γ = 0) : γ < 1 ↔ 0 < secondaryOrder γ := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe m =>
    simp only [size2, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl
    simp only [secondaryOrder, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    have h2 : (m : Γ) = ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd m)).1,
      (ofLex (Multiplicative.toAdd m)).2)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    rw [h1, h2, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex, hl]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact absurd h (lt_irrefl _)
      · omega
    · intro h
      exact Or.inr ⟨rfl, by omega⟩

theorem places_eq_of_le_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u u' : Valuation F Γ} (hu : IsGeometricValuation (PadicAlgCl p) u)
    (hu' : IsGeometricValuation (PadicAlgCl p) u') (h : ∀ f, u f ≤ 1 ↔ u' f ≤ 1) {f : F} (hf : u f < 1) :
    u' f < 1 := by
  by_cases h0 : f = 0
  · rw [h0, map_zero]; exact zero_lt_one
  have hn : ∀ v : Valuation F Γ, v f ≠ 0 := fun v => (Valuation.ne_zero_iff v).2 h0
  have hni : ∀ v : Valuation F Γ, v f⁻¹ ≠ 0 := fun v => (Valuation.ne_zero_iff v).2 (inv_ne_zero h0)
  rw [lt_one_iff_order_pos (hn u) (hu.1 f)] at hf
  rw [lt_one_iff_order_pos (hn u') (hu'.1 f)]
  have h1 : ¬ u f⁻¹ ≤ 1 := by
    rw [le_one_iff_order_nonneg2 (hni u) (hu.1 _), map_inv₀, (dim_order_inv2 _).2]
    omega
  rw [h, le_one_iff_order_nonneg2 (hni u') (hu'.1 _), map_inv₀, (dim_order_inv2 _).2] at h1
  omega

theorem place_center_unique {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : IsGeometricValuation (PadicAlgCl p) u) {f : F}
    {c₁ c₂ : PadicAlgCl p} (h₁ : u (f - algebraMap (PadicAlgCl p) F c₁) < 1)
    (h₂ : u (f - algebraMap (PadicAlgCl p) F c₂) < 1) : c₁ = c₂ := by
  by_contra hNonzero
  have hc := place_order_x hu (sub_ne_zero.2 (Ne.symm hNonzero))
  have he : algebraMap (PadicAlgCl p) F (c₂ - c₁) =
      (f - algebraMap (PadicAlgCl p) F c₁) + -(f - algebraMap (PadicAlgCl p) F c₂) := by
    rw [map_sub]; ring
  have hlt : u (algebraMap (PadicAlgCl p) F (c₂ - c₁)) < 1 := by
    rw [he]
    exact Valuation.map_add_lt _ h₁ (by rw [Valuation.map_neg]; exact h₂)
  rw [hc] at hlt
  exact lt_irrefl _ hlt

theorem place_center_exists {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : IsGeometricValuation (PadicAlgCl p) u) {y : F}
    (hy : y ≠ 0) {c t : PadicAlgCl p} (hc : ‖c‖ ≤ 1) (ht : ‖t‖ < 1)
    (h₁ : u (y - algebraMap (PadicAlgCl p) F c) < 1)
    (h₂ : u (y⁻¹ - algebraMap (PadicAlgCl p) F t) < 1) : False := by
  by_cases hc0 : c = 0
  · subst hc0
    rw [map_zero, sub_zero] at h₁
    have hyi : u y⁻¹ ≤ 1 := by
      have he : y⁻¹ = (y⁻¹ - algebraMap (PadicAlgCl p) F t) + algebraMap (PadicAlgCl p) F t := by
        ring
      rw [he]
      refine (Valuation.map_add _ _ _).trans (max_le h₂.le ?_)
      by_cases hPos12 : t = 0
      · rw [hPos12, map_zero, map_zero]; exact zero_le'
      · rw [place_order_x hu hPos12]
    have hn : u y ≠ 0 := (Valuation.ne_zero_iff u).2 hy
    rw [lt_one_iff_order_pos hn (hu.1 y)] at h₁
    rw [le_one_iff_order_nonneg2 ((Valuation.ne_zero_iff u).2 (inv_ne_zero hy)) (hu.1 _),
      map_inv₀, (dim_order_inv2 _).2] at hyi
    omega
  · have hcu := place_order_x hu hc0
    have hι : algebraMap (PadicAlgCl p) F c ≠ 0 := (_root_.map_ne_zero _).2 hc0
    have hY2 : u y = 1 := by
      have he : y = algebraMap (PadicAlgCl p) F c + (y - algebraMap (PadicAlgCl p) F c) := by ring
      rw [he, Valuation.map_add_eq_of_lt_left _ (by rw [hcu]; exact h₁), hcu]
    have h₃ : u (y⁻¹ - algebraMap (PadicAlgCl p) F c⁻¹) < 1 := by
      have he : y⁻¹ - algebraMap (PadicAlgCl p) F c⁻¹ =
          -(y - algebraMap (PadicAlgCl p) F c) * (y⁻¹ * (algebraMap (PadicAlgCl p) F c)⁻¹) := by
        rw [map_inv₀]; field_simp; ring
      rw [he, map_mul, Valuation.map_neg, map_mul, map_inv₀, map_inv₀, hY2, hcu]
      simpa using h₁
    have htc := place_center_unique hu h₂ h₃
    have : ‖t‖ * ‖c‖ = 1 := by rw [htc, ← norm_mul, inv_mul_cancel₀ hc0, norm_one]
    have h0 : 0 ≤ ‖t‖ := norm_nonneg _
    nlinarith [norm_nonneg c]

theorem place_derivation_regular {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F}
    {l : PadicAlgCl p → PadicAlgCl p} {z : F} (H : AdmissibleTransformation l D z (0 : PadicAlgCl p))
    (a : PadicAlgCl p) (ha : InOpenDiscOrAnnulus (0 : PadicAlgCl p) a) :
    H.u a (z - algebraMap (PadicAlgCl p) F a) < 1 := by
  obtain ⟨hLabelBound, hz⟩ := H.place a ha
  exact lt_one_of_dim_zero_order_pos (hLabelBound.1 _) (by rw [hz]; norm_num)

theorem place_derivation_const {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F}
    {l : PadicAlgCl p → PadicAlgCl p} {α : PadicAlgCl p} {x y : F} (q : Quotient (coordinateReductionSetoid α))
    (H : AdmissibleTransformation l D (localParameter x y (some q : CoordinateFamily α)) (0 : PadicAlgCl p))
    (hH : H.toHypotheses2.IsAdapted3 (complementaryCoordinate x y (some q : CoordinateFamily α))) (a : PadicAlgCl p)
    (ha : InOpenDiscOrAnnulus (0 : PadicAlgCl p) a) :
    ∃ hcLe2 constantFamily2 : PadicAlgCl p, ‖hcLe2 - (rep q).1‖ < 1 ∧ ‖constantFamily2 - (rep q).2‖ < 1 ∧
      H.u a (x - algebraMap (PadicAlgCl p) F hcLe2) < 1 ∧
      H.u a (y - algebraMap (PadicAlgCl p) F constantFamily2) < 1 := by
  have hLt := place_derivation_regular H a ha
  obtain ⟨t, ht, hη⟩ := hH.value a ha
  simp only [localParameter] at hLt
  simp only [complementaryCoordinate] at hη
  split_ifs at hLt hη with hk
  · refine ⟨(rep q).1 + a, (rep q).2 + t, by simpa using ha.1, by simpa using ht, ?_, ?_⟩
    · have e : x - algebraMap (PadicAlgCl p) F ((rep q).1 + a) =
          x - algebraMap (PadicAlgCl p) F (rep q).1 - algebraMap (PadicAlgCl p) F a := by
        rw [map_add]; ring
      rw [e]; exact hLt
    · have e : y - algebraMap (PadicAlgCl p) F ((rep q).2 + t) =
          y - algebraMap (PadicAlgCl p) F (rep q).2 - algebraMap (PadicAlgCl p) F t := by
        rw [map_add]; ring
      rw [e]; exact hη
  · refine ⟨(rep q).1 + t, (rep q).2 + a, by simpa using ht, by simpa using ha.1, ?_, ?_⟩
    · have e : x - algebraMap (PadicAlgCl p) F ((rep q).1 + t) =
          x - algebraMap (PadicAlgCl p) F (rep q).1 - algebraMap (PadicAlgCl p) F t := by
        rw [map_add]; ring
      rw [e]; exact hη
    · have e : y - algebraMap (PadicAlgCl p) F ((rep q).2 + a) =
          y - algebraMap (PadicAlgCl p) F (rep q).2 - algebraMap (PadicAlgCl p) F a := by
        rw [map_add]; ring
      rw [e]; exact hLt

theorem place_regularity_assembly (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F)
    (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F) (hy : y ≠ 0)
    (H : ∀ i : CoordinateFamily α, AdmissibleTransformation l D (localParameter x y i) (0 : PadicAlgCl p))
    (hH : ∀ i : CoordinateFamily α, (H i).toHypotheses2.IsAdapted3 (complementaryCoordinate x y i)) :
    ∀ (i j : CoordinateFamily α) (a b : PadicAlgCl p), InOpenDiscOrAnnulus (0 : PadicAlgCl p) a →
      InOpenDiscOrAnnulus (0 : PadicAlgCl p) b → (∀ f, (H i).u a f ≤ 1 ↔ (H j).u b f ≤ 1) → i = j ∧ a = b := by
  intro i j a b ha hb h
  have hpi := ((H i).place a ha).1
  have hpj := ((H j).place b hb).1
  have hb1 : ∀ (q : Quotient (coordinateReductionSetoid α)) (c : PadicAlgCl p), ‖c - (rep q).2‖ < 1 → ‖c‖ ≤ 1 := by
    intro q c hc
    have := IsUltrametricDist.norm_add_le_max (c - (rep q).2) (rep q).2
    rw [sub_add_cancel] at this
    exact this.trans (max_le hc.le q.out.2.2.2)
  have hij : i = j := by
    rcases i with _ | q <;> rcases j with _ | q'
    · rfl
    · exfalso
      obtain ⟨t, ht, h2⟩ := (hH none).value a ha
      obtain ⟨hcLe2, constantFamily2, -, hCoeff3, -, h1⟩ := place_derivation_const q' (H (some q')) (hH (some q')) b hb
      have hFirst := places_eq_of_le_one hpj hpi (fun f => (h f).symm) h1
      exact place_center_exists hpi hy (hb1 q' constantFamily2 hCoeff3) ht hFirst h2
    · exfalso
      obtain ⟨t, ht, h2⟩ := (hH none).value b hb
      obtain ⟨hcLe2, constantFamily2, -, hCoeff3, -, h1⟩ := place_derivation_const q (H (some q)) (hH (some q)) a ha
      have hFirst := places_eq_of_le_one hpi hpj h h1
      exact place_center_exists hpj hy (hb1 q constantFamily2 hCoeff3) ht hFirst h2
    · congr 1
      obtain ⟨hcLe2, constantFamily2, hx, hy1, h1, h2⟩ := place_derivation_const q (H (some q)) (hH (some q)) a ha
      obtain ⟨hChart, hFirstCoord, hx', hyAux16, hFirst, h2'⟩ :=
        place_derivation_const q' (H (some q')) (hH (some q')) b hb
      have e1 := place_center_unique hpi h1
        (places_eq_of_le_one hpj hpi (fun f => (h f).symm) hFirst)
      have e2 := place_center_unique hpi h2
        (places_eq_of_le_one hpj hpi (fun f => (h f).symm) h2')
      subst e1 e2
      apply Quotient.out_equiv_out.1
      exact ⟨norm_sub_lt_one_trans (by rw [norm_sub_rev]; exact hx) hx',
        norm_sub_lt_one_trans (by rw [norm_sub_rev]; exact hy1) hyAux16⟩
  subst hij
  refine ⟨rfl, ?_⟩
  have h1 := place_derivation_regular (H i) a ha
  have h2 := place_derivation_regular (H i) b hb
  exact place_center_unique hpi h1 (places_eq_of_le_one hpj hpi (fun f => (h f).symm) h2)

theorem place_constancy_assembly (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F)
    (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F) (hy : y ≠ 0)
    (H : ∀ i : CoordinateFamily α, AdmissibleTransformation l D (localParameter x y i) (0 : PadicAlgCl p))
    (hH : ∀ i : CoordinateFamily α, (H i).toHypotheses2.IsAdapted3 (complementaryCoordinate x y i))
    (w : CoordinateFamily α → Valuation F Γ) (hw : ∀ i : CoordinateFamily α, (H i).Germ true (w i))
    (imported_bound_spec : ∀ u : Valuation F Γ, IsGeometricValuation (PadicAlgCl p) u → (∃ g, secondaryOrder (u g) ≠ 0) →
      ∃ (i : CoordinateFamily α) (a : PadicAlgCl p), InOpenDiscOrAnnulus (0 : PadicAlgCl p) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1)
    (hdeg : ∀ (T : Type) (u : T → Valuation F Γ), (∀ t, IsGeometricValuation (PadicAlgCl p) (u t)) →
      (∀ t, ∃ f, secondaryOrder (u t f) = 1) → (∀ t t', (∀ f, u t f ≤ 1 ↔ u t' f ≤ 1) → t = t') →
      (∀ v : Valuation F Γ, IsGeometricValuation (PadicAlgCl p) v → (∃ f, secondaryOrder (v f) ≠ 0) →
        ∃ t, ∀ f, v f ≤ 1 ↔ u t f ≤ 1) →
      ∀ g : F, g ≠ 0 → {t | secondaryOrder (u t g) ≠ 0}.Finite ∧ ∑ᶠ t, secondaryOrder (u t g) = 0) :
    ∀ g, {i | secondaryOrder (w i g) ≠ 0}.Finite ∧ ∑ᶠ i, secondaryOrder (w i g) = 0 :=
  place_divisor_sum p F D l α x y H w hw
    (place_degree_assembly p F D l α x y H (place_regularity_assembly p F D l α x y hy H hH) imported_bound_spec hdeg)

theorem eq_one_of_trivial_parts {γ : Γ} (h0 : γ ≠ 0) (hl : size2 γ = 0) (ho : secondaryOrder γ = 0) : γ = 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe m =>
    simp only [size2, secondaryOrder, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_eq_zero] at hl ho
    have hm : ofLex (Multiplicative.toAdd m) = ((0 : ℝ), (0 : ℤ)) := Prod.ext hl ho
    show ((Multiplicative.ofAdd (toLex (ofLex (Multiplicative.toAdd m))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ)
    rw [hm]

theorem place_algebraMap_eq_one3 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : IsGeometricValuation K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 :=
  eq_one_of_trivial_parts ((Valuation.ne_zero_iff u).2 ((_root_.map_ne_zero _).2 hc)) (hu.1 _)
    (hu.2 c)

theorem place_algebraMap_le_one {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : IsGeometricValuation K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (place_algebraMap_eq_one3 hu hc).le

theorem place_residue_exists {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : IsGeometricValuation K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1) :
    ∀ n : ℕ, ∀ P : Polynomial K, P.natDegree = n → P ≠ 0 → u (Polynomial.aeval x P) = 1 := by
  intro n
  induction n with
  | zero =>
    intro P h hP
    rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.aeval_C]
    refine place_algebraMap_eq_one3 hu ?_
    intro h0
    apply hP
    rw [Polynomial.eq_C_of_natDegree_eq_zero h, h0, map_zero]
  | succ n ih =>
    intro P h hP
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (by
      rw [Polynomial.degree_eq_natDegree hP, h]; exact_mod_cast n.succ_ne_zero)
    have hDivEq2 := Polynomial.mul_divByMonic_eq_iff_isRoot.2 hr
    have hQ : P /ₘ (Polynomial.X - Polynomial.C r) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hDivEq2; exact hP hDivEq2.symm
    have hdeg : (P /ₘ (Polynomial.X - Polynomial.C r)).natDegree = n := by
      rw [Polynomial.natDegree_divByMonic P (Polynomial.monic_X_sub_C r), h,
        Polynomial.natDegree_X_sub_C]
      rfl
    rw [← hDivEq2, map_mul, map_mul, ih _ hdeg hQ]
    simp [hx]

theorem place_residue_unique {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : IsGeometricValuation K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1)
    (c : F) (hc : c ∈ K⟮x⟯) : u c ≤ 1 := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K c).1 hc
  by_cases hs : Polynomial.aeval x s = 0
  · simp [hs]
  · have hs' : s ≠ 0 := by rintro rfl; simp at hs
    rw [map_div₀, place_residue_exists   hu hx _ s rfl hs', div_one]
    by_cases hr : r = 0
    · simp [hr]
    · exact (place_residue_exists        hu hx _ r rfl hr).le

theorem lt_mul_of_one_lt {a b : Γ} (ha : 1 < a) (hb : b ≠ 0) : b < a * b := by
  by_contra h
  push Not at h
  have := mul_le_mul_left h b⁻¹
  rw [mul_assoc, mul_inv_cancel₀ hb, mul_one] at this
  exact absurd this (not_le.2 ha)

theorem place_residue_curve {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : IsGeometricValuation K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1)
    (hfin : Module.Finite K⟮x⟯ F) (f : F) : u f ≤ 1 := by
  by_contra hf
  push Not at hf
  have hint : IsIntegral K⟮x⟯ f := IsIntegral.of_finite _ f
  have hm := minpoly.monic hint
  have h0 := minpoly.aeval K⟮x⟯ f
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul] at h0
  have hNonzero : u (f ^ (minpoly K⟮x⟯ f).natDegree) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hf))
  have hlt := Valuation.map_sum_lt u (s := Finset.range (minpoly K⟮x⟯ f).natDegree)
    (f := fun i => (minpoly K⟮x⟯ f).coeff i • f ^ i) hNonzero (by
      intro i hi
      rw [Algebra.smul_def, map_mul, IntermediateField.algebraMap_apply, map_pow, map_pow]
      calc u ((minpoly K⟮x⟯ f).coeff i : F) * u f ^ i ≤ u f ^ i :=
            mul_le_of_le_one_left' (place_residue_unique hu hx _ ((minpoly K⟮x⟯ f).coeff i).2)
        _ < u f ^ (minpoly K⟮x⟯ f).natDegree := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
          rw [hk, add_assoc, pow_add, mul_comm]
          exact lt_mul_of_one_lt (one_lt_pow' hf k.succ_ne_zero)
            (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hf))))
  rw [eq_neg_of_add_eq_zero_right h0, Valuation.map_neg] at hlt
  exact lt_irrefl _ hlt

theorem place_residue_root {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : IsGeometricValuation K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1)
    (hfin : Module.Finite K⟮x⟯ F) (g : F) : secondaryOrder (u g) = 0 := by
  by_cases hg : g = 0
  · simp [hg, secondaryOrder]
  · have h1 : u g * u g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hg, map_one]
    have hle := place_residue_curve hu           hx hfin g
    have hle' := place_residue_curve             hu hx hfin g⁻¹
    have heq : u g = 1 := by
      by_contra hNonzero
      have := mul_lt_one_of_lt_of_le (lt_of_le_of_ne hle hNonzero) hle'
      rw [h1] at this
      exact lt_irrefl _ this
    rw [heq]
    simp [secondaryOrder]
    rfl

theorem lt_one_of_mul_lt_mul {a b : Γ} (h : a * b < 1 * b) : a < 1 := lt_of_mul_lt_mul_right' h

theorem lt_one_or_lt_one_of_mul {a b : Γ} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b < 1) : a < 1 ∨ b < 1 := by
  by_contra hc
  push Not at hc
  rw [le_antisymm ha hc.1, le_antisymm hb hc.2, one_mul] at h
  exact lt_irrefl _ h

theorem exists_two_y_roots {K : Type} [Field K] [IsAlgClosed K] [CharZero K] (α a : K) :
    ∃ b b' : K, b ^ 2 + (α * a + 1) * b = a ^ 3 ∧ b' ^ 2 + (α * a + 1) * b' = a ^ 3 ∧
      b + b' = -(α * a + 1) ∧ b * b' = -a ^ 3 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((α * a + 1) ^ 2 + 4 * a ^ 3) (n := 2)
    (by norm_num)
  refine ⟨(s - (α * a + 1)) / 2, -(α * a + 1) - (s - (α * a + 1)) / 2, ?_, ?_, ?_, ?_⟩
  · linear_combination (1 / 4 : K) * hs
  · linear_combination (1 / 4 : K) * hs
  · ring
  · linear_combination (-1 / 4 : K) * hs

theorem place_curve_assembly (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (hl : isApproxLog p l) (hD : NormalizedWeierstrassModel D α x y) (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (hF : RegularDerivationWithConstantKernel D)
    (hE : ∀ i : CoordinateFamily α, IsIntegralAnnulusPresentation (localParameter x y i) (0 : PadicAlgCl p) (complementaryCoordinate x y i) (residueChartPoly i))
    (H : ∀ i : CoordinateFamily α, AdmissibleTransformation l D (localParameter x y i) (0 : PadicAlgCl p)) (hH : ∀ i : CoordinateFamily α, (H i).toHypotheses2.IsAdapted3 (complementaryCoordinate x y i))
    (hP : ∀ i : CoordinateFamily α, HasCoprimeRationalUnitFactorization (localParameter x y i) (0 : PadicAlgCl p) (complementaryCoordinate x y i)) :
    ∀ u : Valuation F Γ, IsGeometricValuation (PadicAlgCl p) u → (∃ g, secondaryOrder (u g) ≠ 0) →
      ∃ (i : CoordinateFamily α) (a : PadicAlgCl p), InOpenDiscOrAnnulus (0 : PadicAlgCl p) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1 := by
  intro u hu hnt
  have hinf : ∀ t0 t : PadicAlgCl p, ‖t0‖ < 1 → ‖t‖ < 1 →
      u (x / y - algebraMap (PadicAlgCl p) F t0) < 1 →
      u (y⁻¹ - algebraMap (PadicAlgCl p) F t) < 1 →
      ∃ (i : CoordinateFamily α) (a : PadicAlgCl p), InOpenDiscOrAnnulus (0 : PadicAlgCl p) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1 :=
    fun t0 t h0 ht hz hη => ⟨none, t0, ⟨h0, Or.inl rfl⟩,
      (hH none).only t0 u t ⟨h0, Or.inl rfl⟩ hu hz ht hη⟩
  have hα := place_algebraMap_le_one hu α
  have heq := hD.eq
  by_cases hx : u x ≤ 1
  · obtain ⟨a, ha⟩ : ∃ a : PadicAlgCl p, u (x - algebraMap (PadicAlgCl p) F a) < 1 := by
      by_contra hNonzero
      push Not at hNonzero
      have hx' : ∀ a : PadicAlgCl p, u (x - algebraMap (PadicAlgCl p) F a) = 1 := fun a =>
        le_antisymm ((Valuation.map_sub _ _ _).trans (max_le hx (place_algebraMap_le_one hu a)))
          (hNonzero a)
      have hfin : Module.Finite (PadicAlgCl p)⟮x⟯ F :=
        Module.finite_of_finrank_pos (by rw [(derivation_y_formula p F D α x y hD).2.2.2.1]; norm_num)
      obtain ⟨g, hg⟩ := hnt
      exact hg (place_residue_root hu hx' hfin g)
    have hLin2 : u (algebraMap (PadicAlgCl p) F α * x + 1) ≤ 1 :=
      (Valuation.map_add _ _ _).trans
        (max_le (by rw [map_mul]; exact mul_le_one' hα hx) (by rw [map_one]))
    have hy : u y ≤ 1 := by
      by_contra hy
      push Not at hy
      have e : y ^ 2 = x ^ 3 - (algebraMap (PadicAlgCl p) F α * x + 1) * y := by
        linear_combination heq
      have h2 : u (x ^ 3 - (algebraMap (PadicAlgCl p) F α * x + 1) * y) ≤ u y :=
        (Valuation.map_sub _ _ _).trans
          (max_le (by rw [map_pow]; exact (pow_le_one' hx 3).trans hy.le)
          (by rw [map_mul]; exact mul_le_of_le_one_left' hLin2))
      rw [← e, map_pow, sq] at h2
      exact absurd h2 (not_le.2 (lt_mul_of_one_lt hy (ne_of_gt (lt_trans zero_lt_one hy))))
    obtain ⟨b1, b2, hb1, hb2, hsum, hProdMem9⟩ := exists_two_y_roots α a
    have hS := congrArg (algebraMap (PadicAlgCl p) F) hsum
    simp only [map_add, map_neg, map_mul, map_one] at hS
    have hP := congrArg (algebraMap (PadicAlgCl p) F) hProdMem9
    simp only [map_mul, map_neg, map_pow] at hP
    have hProdBound : (y - algebraMap (PadicAlgCl p) F b1) * (y - algebraMap (PadicAlgCl p) F b2) =
        (x - algebraMap (PadicAlgCl p) F a) * (x ^ 2 + x * algebraMap (PadicAlgCl p) F a +
          algebraMap (PadicAlgCl p) F a ^ 2 - algebraMap (PadicAlgCl p) F α * y) := by
      linear_combination heq - y * hS + hP
    have hRest : u (x ^ 2 + x * algebraMap (PadicAlgCl p) F a +
        algebraMap (PadicAlgCl p) F a ^ 2 - algebraMap (PadicAlgCl p) F α * y) ≤ 1 := by
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
        · refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
          · rw [map_pow]; exact pow_le_one' hx 2
          · rw [map_mul]; exact mul_le_one' hx (place_algebraMap_le_one hu a)
        · rw [← map_pow]; exact place_algebraMap_le_one hu _
      · rw [map_mul]; exact mul_le_one' hα hy
    have hlt : u ((y - algebraMap (PadicAlgCl p) F b1) *
        (y - algebraMap (PadicAlgCl p) F b2)) < 1 := by
      rw [hProdBound, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hRest) ha
    have hyb : ∀ b : PadicAlgCl p, u (y - algebraMap (PadicAlgCl p) F b) ≤ 1 := fun b =>
      (Valuation.map_sub _ _ _).trans (max_le hy (place_algebraMap_le_one hu b))
    obtain ⟨b, hb, hImage5⟩ : ∃ b : PadicAlgCl p, b ^ 2 + (α * a + 1) * b = a ^ 3 ∧
        u (y - algebraMap (PadicAlgCl p) F b) < 1 := by
      rw [map_mul] at hlt
      rcases lt_one_or_lt_one_of_mul (hyb b1) (hyb b2) hlt with h | h
      · exact ⟨b1, hb1, h⟩
      · exact ⟨b2, hb2, h⟩
    by_cases hab : ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1
    · let P : CurvePoints α := ⟨(a, b), by linear_combination hb, hab.1, hab.2⟩
      let q : Quotient (coordinateReductionSetoid α) := Quotient.mk (coordinateReductionSetoid α) P
      have hq : ‖(rep q).1 - a‖ < 1 ∧ ‖(rep q).2 - b‖ < 1 := Quotient.mk_out (s := coordinateReductionSetoid α) P
      have ha' : ‖a - (rep q).1‖ < 1 := by rw [norm_sub_rev]; exact hq.1
      have hb' : ‖b - (rep q).2‖ < 1 := by rw [norm_sub_rev]; exact hq.2
      have ex : x - algebraMap (PadicAlgCl p) F (rep q).1 -
          algebraMap (PadicAlgCl p) F (a - (rep q).1) = x - algebraMap (PadicAlgCl p) F a := by
        rw [map_sub]; ring
      have hScale8 : y - algebraMap (PadicAlgCl p) F (rep q).2 -
          algebraMap (PadicAlgCl p) F (b - (rep q).2) = y - algebraMap (PadicAlgCl p) F b := by
        rw [map_sub]; ring
      by_cases hs : ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1
      · refine ⟨some q, a - (rep q).1, ⟨ha', Or.inl rfl⟩,
          (hH (some q)).only _ u (b - (rep q).2) ⟨ha', Or.inl rfl⟩ hu ?_ hb' ?_⟩
        · simp only [localParameter, hs, ↓reduceIte]
          rw [ex]; exact ha
        · simp only [complementaryCoordinate, hs, ↓reduceIte]
          rw [hScale8]; exact hImage5
      · refine ⟨some q, b - (rep q).2, ⟨hb', Or.inl rfl⟩,
          (hH (some q)).only _ u (a - (rep q).1) ⟨hb', Or.inl rfl⟩ hu ?_ ha' ?_⟩
        · simp only [localParameter, hs, ↓reduceIte]
          rw [hScale8]; exact hImage5
        · simp only [complementaryCoordinate, hs, ↓reduceIte]
          rw [ex]; exact ha
    · have hn : ‖a‖ ^ 3 ≤ max (‖b‖ ^ 2) (max ‖a‖ 1 * ‖b‖) := by
        rw [← norm_pow, ← hb]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (norm_pow _ _).le ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ (by simp))
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) h1
      have hB : max ‖a‖ 1 < ‖b‖ := by
        by_contra hc
        push Not at hc
        have hM : 0 ≤ max ‖a‖ 1 := le_max_of_le_right zero_le_one
        have hb2 : max (‖b‖ ^ 2) (max ‖a‖ 1 * ‖b‖) ≤ max ‖a‖ 1 ^ 2 :=
          max_le (pow_le_pow_left₀ (norm_nonneg _) hc 2)
            (by rw [sq]; exact mul_le_mul_of_nonneg_left hc hM)
        rcases le_or_gt ‖a‖ 1 with hA7 | hA7
        · exact hab ⟨hA7, hc.trans (max_le hA7 le_rfl)⟩
        · rw [max_eq_left hA7.le] at hb2 hn
          nlinarith [hn.trans hb2, mul_pos (pow_pos (lt_trans one_pos hA7) 2) (sub_pos.2 hA7)]
      have hNormLe2 : 1 < ‖b‖ := lt_of_le_of_lt (le_max_right _ _) hB
      have hNonneg6 : b ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hNormLe2; exact absurd hNormLe2 (not_lt.2 zero_le_one)
      have hUpperBound7 : u (algebraMap (PadicAlgCl p) F b) = 1 := place_algebraMap_eq_one3 hu hNonneg6
      have hib : algebraMap (PadicAlgCl p) F b ≠ 0 := (_root_.map_ne_zero _).2 hNonneg6
      have huy : u y = 1 := by
        rw [show y = (y - algebraMap (PadicAlgCl p) F b) + algebraMap (PadicAlgCl p) F b by ring,
          u.map_add_eq_of_lt_right (by rw [hUpperBound7]; exact hImage5), hUpperBound7]
      have hy0 : y ≠ 0 := by
        intro h0; rw [h0, map_zero] at huy; exact zero_ne_one huy
      refine hinf (a / b) b⁻¹ ?_ ?_ ?_ ?_
      · rw [norm_div, div_lt_one (lt_trans zero_lt_one hNormLe2)]
        exact lt_of_le_of_lt (le_max_left _ _) hB
      · rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hNormLe2
      · have e : x / y - algebraMap (PadicAlgCl p) F (a / b) =
            ((x - algebraMap (PadicAlgCl p) F a) * algebraMap (PadicAlgCl p) F b -
              algebraMap (PadicAlgCl p) F a * (y - algebraMap (PadicAlgCl p) F b)) /
              (y * algebraMap (PadicAlgCl p) F b) := by
          rw [map_div₀]; field_simp; ring
        rw [e, map_div₀, map_mul, huy, hUpperBound7, one_mul, div_one]
        refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ?_)
        · rw [map_mul, hUpperBound7, mul_one]; exact ha
        · rw [map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left' (place_algebraMap_le_one hu a)) hImage5
      · have e : y⁻¹ - algebraMap (PadicAlgCl p) F b⁻¹ =
            (algebraMap (PadicAlgCl p) F b - y) / (y * algebraMap (PadicAlgCl p) F b) := by
          rw [map_inv₀]; field_simp
        rw [e, map_div₀, map_mul, huy, hUpperBound7, one_mul, div_one, Valuation.map_sub_swap]
        exact hImage5
  · push Not at hx
    have hx0 : u x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
    have hLin2 : u (algebraMap (PadicAlgCl p) F α * x + 1) ≤ u x :=
      (Valuation.map_add _ _ _).trans (max_le (by rw [map_mul]; exact mul_le_of_le_one_left' hα)
        (by rw [map_one]; exact hx.le))
    have hxy : u x < u y := by
      by_contra hc
      push Not at hc
      have e : x ^ 3 = y ^ 2 + (algebraMap (PadicAlgCl p) F α * x + 1) * y := by
        linear_combination (-1 : F) * heq
      have h2 : u (y ^ 2 + (algebraMap (PadicAlgCl p) F α * x + 1) * y) ≤ u x * u x :=
        (Valuation.map_add _ _ _).trans (max_le (by rw [map_pow, sq]; exact mul_le_mul' hc hc)
          (by rw [map_mul]; exact mul_le_mul' hLin2 hc))
      rw [← e, map_pow, show u x ^ 3 = u x * (u x * u x) by rw [pow_succ', sq]] at h2
      exact absurd h2 (not_le.2 (lt_mul_of_one_lt hx (mul_ne_zero hx0 hx0)))
    have hy1 : 1 < u y := lt_trans hx hxy
    have hy0 : y ≠ 0 := by
      intro h0; rw [h0, map_zero] at hy1; simp at hy1
    refine hinf 0 0 (by simp) (by simp) ?_ ?_
    · rw [map_zero, sub_zero]
      apply lt_one_of_mul_lt_mul (b := u y)
      rw [← map_mul, div_mul_cancel₀ x hy0, one_mul]; exact hxy
    · rw [map_zero, sub_zero]
      apply lt_one_of_mul_lt_mul (b := u y)
      rw [← map_mul, inv_mul_cancel₀ hy0, map_one, one_mul]; exact hy1

namespace no_regular_curve_derivation

theorem exists_place_of_nonconstant {K F : Type} [Field K] [IsAlgClosed K] [Field F]
    [Algebra K F] (g : F) (hg : g ∉ Set.range (algebraMap K F)) : Transcendental K g := by
  intro halg
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible halg.isIntegral)
  obtain ⟨c, hc⟩ := RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one K g hdeg)
  exact hg ⟨c, hc⟩

theorem finrank_pos_of_algebraic {K F : Type} [Field K] [Field F] [Algebra K F] (x : F)
    (hx : Transcendental K x) (halg : Algebra.IsAlgebraic K⟮x⟯ F) :
    Algebra.trdeg K F = 1 := by
  have hind : AlgebraicIndependent K (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.2 hx
  have hb : IsTranscendenceBasis K (fun _ : Unit => x) := by
    refine hind.isTranscendenceBasis_iff_isAlgebraic.2 ?_
    rw [Set.range_const]
    exact IntermediateField.isAlgebraic_adjoin_iff_top.1 halg
  rw [← hb.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Fintype.card_unit, Nat.cast_one]

theorem finiteDimensional_of_algebraic {K F : Type} [Field K] [Field F] [Algebra K F] (x : F)
    (hx : Transcendental K x) (halg : Algebra.IsAlgebraic K⟮x⟯ F) (g : F)
    (hg : Transcendental K g) : Algebra.IsAlgebraic K⟮g⟯ F := by
  have hind : AlgebraicIndependent K (fun _ : Unit => g) :=
    algebraicIndependent_unique_type_iff.2 hg
  have hb : IsTranscendenceBasis K (fun _ : Unit => g) :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite (by
      rw [finrank_pos_of_algebraic x hx halg, Cardinal.mk_fintype, Fintype.card_unit,
        Nat.cast_one])
  have := hb.isAlgebraic_field
  rwa [Set.range_const] at this

theorem exists_place_pole {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (x : F)
    (hx : Transcendental K x) (hfin : FiniteDimensional K⟮x⟯ F) (g : F)
    (hg : g ∉ Set.range (algebraMap K F)) :
    Transcendental K g ∧ FiniteDimensional K⟮g⟯ F := by
  have hgt := exists_place_of_nonconstant g hg
  refine ⟨hgt, ?_⟩
  have halg : Algebra.IsAlgebraic K⟮x⟯ F := Algebra.IsAlgebraic.of_finite K⟮x⟯ F
  have hAlg3 := finiteDimensional_of_algebraic x hx halg g hgt
  let M : IntermediateField K⟮g⟯ F := IntermediateField.adjoin K⟮g⟯ {x}
  have hMLe2 : FiniteDimensional K⟮g⟯ M :=
    IntermediateField.adjoin.finiteDimensional (hAlg3.isAlgebraic x).isIntegral
  have hle : K⟮x⟯ ≤ M.restrictScalars K := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.mem_adjoin_simple_self K⟮g⟯ x
  letI : Algebra K⟮x⟯ M := ((IntermediateField.inclusion hle).toRingHom : K⟮x⟯ →+* M).toAlgebra
  haveI : IsScalarTower K⟮x⟯ M F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FiniteDimensional M F := Module.Finite.of_restrictScalars_finite K⟮x⟯ M F
  exact Module.Finite.trans M F

theorem finrank_adjoin_pos {K F : Type} [Field K] [Field F] [Algebra K F] (z : F) (hz : Transcendental K z)
    (hfin : FiniteDimensional K⟮z⟯ F) :
    ∃ φ : RatFunc K →+* F, φ RatFunc.X = z ∧ (∀ c : K, φ (algebraMap K (RatFunc K) c) = algebraMap K F c) ∧
      letI := φ.toAlgebra
      FiniteDimensional (RatFunc K) F ∧ finrank (RatFunc K) F = finrank K⟮z⟯ F := by
  let e := RatFunc.algEquivOfTranscendental z hz
  let φ : RatFunc K →+* F := (algebraMap K⟮z⟯ F).comp e.toRingEquiv.toRingHom
  refine ⟨φ, ?_, ?_, ?_⟩
  · show ((e RatFunc.X : K⟮z⟯) : F) = z
    exact RatFunc.algEquivOfTranscendental_X z hz
  · intro c
    show ((e (algebraMap K (RatFunc K) c) : K⟮z⟯) : F) = algebraMap K F c
    rw [e.commutes]
    rfl
  · letI := φ.toAlgebra
    have hr : finrank (RatFunc K) F = finrank K⟮z⟯ F :=
      Algebra.finrank_eq_of_equiv_equiv e.toRingEquiv (RingEquiv.refl F) rfl
    exact ⟨Module.finite_of_finrank_pos (hr ▸ Module.finrank_pos), hr⟩

theorem ratfunc_place_exists {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K[X] F] [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F]
    [FunctionField K F] (P : Ideal (FunctionField.ringOfIntegers K F))
    (hP : P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(X : K[X])})
      (FunctionField.ringOfIntegers K F)) :
    (Ideal.span {(X : K[X])}).inertiaDeg' P = 1 := by
  have hp0 : Ideal.span {(X : K[X])} ≠ ⊥ := by simp [X_ne_zero]
  have hmax : (Ideal.span {(X : K[X])}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
  haveI : Module.IsTorsionFree K[X] (FunctionField.ringOfIntegers K F) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (FunctionField.ringOfIntegers.algebraMap_injective K F)
  obtain ⟨hPp, hPl⟩ := (IsDedekindDomain.mem_primesOverFinset_iff hp0 _).mp hP
  haveI := hPp
  haveI := hPl
  have hPm : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P (Ideal.span {(X : K[X])})
  rw [Ideal.inertiaDeg'_algebraMap]
  letI := Ideal.Quotient.field (Ideal.span {(X : K[X])})
  letI := Ideal.Quotient.field P
  have e : (K[X] ⧸ Ideal.span {(X : K[X])}) ≃+* K :=
    (Ideal.quotEquivOfEq (by simp)).trans (quotientSpanXSubCAlgEquiv (0 : K)).toRingEquiv
  haveI : IsAlgClosed (K[X] ⧸ Ideal.span {(X : K[X])}) := IsAlgClosed.of_ringEquiv K _ e.symm
  exact Module.finrank_of_bijective_algebraMap IsAlgClosed.algebraMap_bijective_of_isIntegral

theorem ratfunc_place_order {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K[X] F]
    [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [FunctionField K F] :
    ∑ P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(X : K[X])}) (FunctionField.ringOfIntegers K F),
      (Ideal.span {(X : K[X])}).ramificationIdx' P = finrank (RatFunc K) F := by
  have hp0 : Ideal.span {(X : K[X])} ≠ ⊥ := by simp [X_ne_zero]
  have hmax : (Ideal.span {(X : K[X])}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
  haveI : Module.Finite K[X] (FunctionField.ringOfIntegers K F) :=
    IsIntegralClosure.finite K[X] (RatFunc K) F _
  rw [← Ideal.sum_ramification_inertia (FunctionField.ringOfIntegers K F) (RatFunc K) F hp0]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [ratfunc_place_exists P hP, mul_one]

def embedOrderHom : ℤ →+ ℝ ×ₗ ℤ where
  toFun k := toLex ((0 : ℝ), k)
  map_zero' := rfl
  map_add' a b := by
    show toLex ((0 : ℝ), a + b) = toLex ((0 : ℝ) + 0, a + b)
    rw [add_zero]

def intValuationEmbed : WithZero (Multiplicative ℤ) →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative embedOrderHom)

theorem intValuationEmbed_exp (k : ℤ) :
    intValuationEmbed (WithZero.exp k) =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl

theorem intValuationEmbed_le_iff (a b : WithZero (Multiplicative ℤ)) :
    intValuationEmbed a ≤ intValuationEmbed b ↔ a ≤ b := by
  induction a using WithZero.recZeroCoe with
  | zero => simp [intValuationEmbed]
  | coe m =>
    induction b using WithZero.recZeroCoe with
    | zero => simp [intValuationEmbed]
    | coe n =>
      have hm : (m : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd m) := rfl
      have hn : (n : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd n) := rfl
      rw [hm, hn, intValuationEmbed_exp, intValuationEmbed_exp, WithZero.exp_le_exp,
        WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
      simp

theorem order_intValuationEmbed_exp (k : ℤ) : secondaryOrder (intValuationEmbed (WithZero.exp k)) = -k := by
  simp [secondaryOrder, intValuationEmbed_exp]

theorem dim_intValuationEmbed (γ : WithZero (Multiplicative ℤ)) :
    size2 (intValuationEmbed γ) = 0 := by
  induction γ using WithZero.recZeroCoe with
  | zero => simp [size2, intValuationEmbed]
  | coe m =>
    have hm : (m : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd m) := rfl
    rw [hm]
    simp [size2, intValuationEmbed_exp]

theorem ratfunc_place_is_place {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] [Algebra K[X] F]
    [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FunctionField K F]
    (P : IsDedekindDomain.HeightOneSpectrum (FunctionField.ringOfIntegers K F)) :
    ∃ v : Valuation F Γ, IsGeometricValuation K v ∧ (∃ f, secondaryOrder (v f) = 1) ∧
      (∀ r : FunctionField.ringOfIntegers K F, v r ≤ 1) ∧ (∀ r : FunctionField.ringOfIntegers K F, v r < 1 ↔ r ∈ P.asIdeal) ∧
      secondaryOrder (v (algebraMap K[X] F X)) = (Ideal.span {(X : K[X])}).ramificationIdx' P.asIdeal := by
  classical
  have hmono : Monotone intValuationEmbed :=
    fun a b h => (intValuationEmbed_le_iff a b).2 h
  refine ⟨(P.valuation F).map intValuationEmbed hmono, ⟨fun g => ?_, fun c => ?_⟩, ?_,
    fun r => ?_, fun r => ?_, ?_⟩
  · rw [Valuation.map_apply]
    exact dim_intValuationEmbed _
  · by_cases hc : c = 0
    · simp [hc, secondaryOrder]
    · have hR : algebraMap K F c = algebraMap (FunctionField.ringOfIntegers K F) F
          (algebraMap K[X] (FunctionField.ringOfIntegers K F) (Polynomial.C c)) := by
        rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply K[X] (RatFunc K) F,
          IsScalarTower.algebraMap_apply K (RatFunc K) F, RatFunc.algebraMap_C,
          RatFunc.algebraMap_eq_C]
      have hu : IsUnit (algebraMap K[X] (FunctionField.ringOfIntegers K F) (Polynomial.C c)) :=
        (Polynomial.isUnit_C.2 (Ne.isUnit hc)).map _
      have hnot : algebraMap K[X] (FunctionField.ringOfIntegers K F) (Polynomial.C c) ∉
          P.asIdeal := fun h => P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)
      rw [hR, Valuation.map_apply, (P.valuation_eq_one_iff_notMem (K := F)).2 hnot]
      show secondaryOrder (intValuationEmbed (WithZero.exp 0)) = 0
      rw [order_intValuationEmbed_exp, neg_zero]
  · obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer F
    exact ⟨π, by rw [Valuation.map_apply, hπ, order_intValuationEmbed_exp, neg_neg]⟩
  · have hr : (r : F) = algebraMap (FunctionField.ringOfIntegers K F) F r := rfl
    rw [hr, Valuation.map_apply, ← map_one intValuationEmbed]
    exact hmono (P.valuation_le_one (K := F) r)
  · have hr : (r : F) = algebraMap (FunctionField.ringOfIntegers K F) F r := rfl
    rw [hr, Valuation.map_apply, ← map_one intValuationEmbed, ← not_le,
      intValuationEmbed_le_iff, not_le]
    exact P.valuation_lt_one_iff_mem (K := F) r
  · have hX : algebraMap K[X] F X = algebraMap (FunctionField.ringOfIntegers K F) F
        (algebraMap K[X] (FunctionField.ringOfIntegers K F) X) :=
      IsScalarTower.algebraMap_apply _ _ _ _
    have hr0 : algebraMap K[X] (FunctionField.ringOfIntegers K F) X ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (FunctionField.ringOfIntegers.algebraMap_injective K F)]
      exact Polynomial.X_ne_zero
    obtain ⟨n, hWitness⟩ : ∃ n : ℕ,
        P.intValuation (algebraMap K[X] (FunctionField.ringOfIntegers K F) X) =
          WithZero.exp (-(n : ℤ)) := ⟨_, P.intValuation_if_neg hr0⟩
    rw [hX, Valuation.map_apply, P.valuation_of_algebraMap, hWitness, order_intValuationEmbed_exp, neg_neg]
    have he : (Ideal.span {(X : K[X])}).ramificationIdx' P.asIdeal = n := by
      apply Ideal.ramificationIdx'_spec
      · rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem,
          ← P.intValuation_le_pow_iff_mem, hWitness]
      · rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem,
          ← P.intValuation_le_pow_iff_mem, hWitness, WithZero.exp_le_exp]
        push_cast
        omega
    rw [he]

theorem ratfunc_place_center {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] [Algebra K[X] F]
    [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FunctionField K F]
    (u : Valuation F Γ) (hu : IsGeometricValuation K u) (hNonzero : ∃ f, secondaryOrder (u f) ≠ 0)
    (P : IsDedekindDomain.HeightOneSpectrum (FunctionField.ringOfIntegers K F))
    (hR : ∀ r : FunctionField.ringOfIntegers K F, u r ≤ 1) (hPEq2 : ∀ r : FunctionField.ringOfIntegers K F, u r < 1 ↔ r ∈ P.asIdeal) :
    ∀ f, u f ≤ 1 ↔ ∃ a b : FunctionField.ringOfIntegers K F, b ∉ P.asIdeal ∧ f = a / b := by
  intro f
  have hunit : ∀ b : FunctionField.ringOfIntegers K F, b ∉ P.asIdeal → u b = 1 := fun b hb =>
    le_antisymm (hR b) (not_lt.mp fun h => hb ((hPEq2 b).mp h))
  have hNeZero : ∀ b : FunctionField.ringOfIntegers K F, b ∉ P.asIdeal → (b : F) ≠ 0 := by
    intro b hb h0
    apply hb
    have hNonneg6 : b = 0 := by exact_mod_cast h0
    rw [hNonneg6]
    exact P.asIdeal.zero_mem
  have e : ∀ r : FunctionField.ringOfIntegers K F,
      algebraMap (FunctionField.ringOfIntegers K F) F r = (r : F) := fun r => rfl
  constructor
  · intro hf
    obtain ⟨n, d, hnd | hnd⟩ :=
      IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq (K := F) P f
    · rw [e, e] at hnd
      exact ⟨n, d, d.2, eq_div_of_mul_eq (hNeZero _ d.2) hnd⟩
    · rw [e, e] at hnd
      by_cases hn : n ∈ P.asIdeal
      · exfalso
        have h1 := congrArg u hnd
        rw [map_mul, hunit _ d.2] at h1
        have h2 : u f * u n < 1 :=
          calc u f * u n ≤ 1 * u n := by gcongr
            _ = u n := one_mul _
            _ < 1 := (hPEq2 n).mpr hn
        rw [h1] at h2
        exact lt_irrefl _ h2
      · exact ⟨d, n, hn, eq_div_of_mul_eq (hNeZero _ hn) hnd⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [map_div₀, hunit b hb, div_one]
    exact hR a

theorem ratfunc_valuation_eq {K F : Type} [Field K] [Field F] [Algebra K F] [Algebra K[X] F]
    [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    (u : Valuation F Γ) (hu : IsGeometricValuation K u) (hX : u (algebraMap K[X] F X) ≤ 1) (q : K[X]) :
    u (algebraMap K[X] F q) ≤ 1 := by
  induction q using Polynomial.induction_on with
  | C a =>
    have e : algebraMap K[X] F (Polynomial.C a) = algebraMap K F a := by
      rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) F,
        IsScalarTower.algebraMap_apply K (RatFunc K) F, RatFunc.algebraMap_C,
        RatFunc.algebraMap_eq_C]
    rw [e]; exact place_algebraMap_le_one hu a
  | add p q hp hq => rw [map_add]; exact (Valuation.map_add _ _ _).trans (max_le hp hq)
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul]; exact mul_le_one' h hX

theorem valuation_eq_of_poly_values {K F : Type} [Field K] [Field F] [Algebra K[X] F]
    (u : Valuation F Γ) (mem_closure_int : ∀ q : K[X], u (algebraMap K[X] F q) ≤ 1) (f : F)
    (hf : IsIntegral K[X] f) : u f ≤ 1 := by
  by_contra hf1
  push Not at hf1
  obtain ⟨p, hm, h0⟩ := hf
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, map_one,
    one_mul] at h0
  have hfNeZero2 : u f ≠ 0 := ne_of_gt (lt_trans zero_lt_one hf1)
  have hNonzero : u (f ^ p.natDegree) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero _ hfNeZero2
  have hlt := Valuation.map_sum_lt u (s := Finset.range p.natDegree)
    (f := fun i => algebraMap K[X] F (p.coeff i) * f ^ i) hNonzero (by
      intro i hi
      rw [map_mul, map_pow, map_pow]
      calc u (algebraMap K[X] F (p.coeff i)) * u f ^ i ≤ u f ^ i :=
            mul_le_of_le_one_left' (mem_closure_int _)
        _ < u f ^ p.natDegree := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
          rw [hk, add_assoc, pow_add, mul_comm]
          exact lt_mul_of_one_lt (one_lt_pow' hf1 k.succ_ne_zero)
            (pow_ne_zero _ hfNeZero2))
  rw [eq_neg_of_add_eq_zero_right h0, Valuation.map_neg] at hlt
  exact lt_irrefl _ hlt


theorem ratfunc_place_extend {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] [Algebra K[X] F]
    [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FunctionField K F]
    (u : Valuation F Γ) (hu : IsGeometricValuation K u) (hNonzero : ∃ f, secondaryOrder (u f) ≠ 0)
    (hX : u (algebraMap K[X] F X) ≤ 1) :
    (∀ r : FunctionField.ringOfIntegers K F, u r ≤ 1) ∧
      ∃ P : IsDedekindDomain.HeightOneSpectrum (FunctionField.ringOfIntegers K F), ∀ r : FunctionField.ringOfIntegers K F, u r < 1 ↔ r ∈ P.asIdeal := by
  have mem_closure_int := ratfunc_valuation_eq u hu hX
  have hR : ∀ r : FunctionField.ringOfIntegers K F, u r ≤ 1 :=
    fun r => valuation_eq_of_poly_values u mem_closure_int r r.2
  refine ⟨hR, ?_⟩
  obtain ⟨g, hg0, hg⟩ : ∃ g : F, g ≠ 0 ∧ u g < 1 := by
    obtain ⟨f, hf⟩ := hNonzero
    have hfNeZero2 : f ≠ 0 := by rintro rfl; simp [secondaryOrder] at hf
    have hf1 : u f ≠ 1 := by intro h; rw [h] at hf; exact hf dim_order_one3.2
    rcases lt_or_gt_of_ne hf1 with h | h
    · exact ⟨f, hfNeZero2, h⟩
    · refine ⟨f⁻¹, inv_ne_zero hfNeZero2, ?_⟩
      apply lt_one_of_mul_lt_mul (b := u f)
      rw [← map_mul, inv_mul_cancel₀ hfNeZero2, map_one, one_mul]
      exact h
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (FunctionField.ringOfIntegers K F)) g
  have hNonneg6 : (b : FunctionField.ringOfIntegers K F) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  have hbF : ((b : FunctionField.ringOfIntegers K F) : F) ≠ 0 := by
    intro h; apply hNonneg6; exact Subtype.ext h
  have hab' : g * ((b : FunctionField.ringOfIntegers K F) : F) = (a : F) := hab
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hg0
    have : g * ((b : FunctionField.ringOfIntegers K F) : F) = 0 := by rw [hab']; rfl
    exact (mul_eq_zero.1 this).resolve_right hbF
  have ha : u (a : F) < 1 := by
    rw [← hab', map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (hR _)) hg
  let P : Ideal (FunctionField.ringOfIntegers K F) :=
    { carrier := {r | u (r : F) < 1}
      add_mem' := fun {x y} hx hy => by
        show u ((x : F) + (y : F)) < 1
        exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)
      zero_mem' := by show u ((0 : FunctionField.ringOfIntegers K F) : F) < 1; simp
      smul_mem' := fun c x hx => by
        show u ((c : F) * (x : F)) < 1
        rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hR c)) hx }
  have hPBound : P.IsPrime :=
    { ne_top' := by
        rw [Ideal.ne_top_iff_one]
        show ¬ u ((1 : FunctionField.ringOfIntegers K F) : F) < 1
        simp
      mem_or_mem' := fun {x y} hxy => by
        have h : u (x : F) * u (y : F) < 1 := by
          rw [← map_mul]; exact hxy
        exact lt_one_or_lt_one_of_mul (hR x) (hR y) h }
  have hPb : P ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨a, ha, ha0⟩
  exact ⟨⟨P, hPBound, hPb⟩, fun r => Iff.rfl⟩

theorem valuations_eq_of_le {F : Type} [Field F] (u v : Valuation F Γ)
    (hu : ∀ g, size2 (u g) = 0) (hWitness : ∀ g, size2 (v g) = 0) (h : ∀ f, u f ≤ 1 ↔ v f ≤ 1)
    (π π' : F) (hπ : secondaryOrder (u π) = 1) (hπ' : secondaryOrder (v π') = 1) (f : F) : u f < 1 ↔ v f < 1 := by
  by_cases hf : f = 0
  · simp [hf]
  rw [lt_one_iff_order_pos ((Valuation.ne_zero_iff u).2 hf) (hu f),
    lt_one_iff_order_pos ((Valuation.ne_zero_iff v).2 hf) (hWitness f),
    valuations_eq_of_dim_zero u v hu hWitness h π π' hπ hπ' f]

theorem place_exists_over_point {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] [Algebra K[X] F]
    [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FunctionField K F]
    (T : Type) (u : T → Valuation F Γ) (hP : ∀ t, IsGeometricValuation K (u t))
    (h1 : ∀ t, ∃ f, secondaryOrder (u t f) = 1) (hd : ∀ t t', (∀ f, u t f ≤ 1 ↔ u t' f ≤ 1) → t = t')
    (hc : ∀ v : Valuation F Γ, IsGeometricValuation K v → (∃ f, secondaryOrder (v f) ≠ 0) → ∃ t, ∀ f, v f ≤ 1 ↔ u t f ≤ 1) :
    {t | u t (algebraMap K[X] F X) < 1}.Finite ∧
      ∑ᶠ (t : T) (_ : u t (algebraMap K[X] F X) < 1), secondaryOrder (u t (algebraMap K[X] F X)) =
        (finrank (RatFunc K) F : ℤ) := by
  classical
  set extendPoints : F := algebraMap K[X] F X with hDep
  set I : Ideal K[X] := Ideal.span {(X : K[X])} with hI
  have hIm : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
  have hINeBot : I ≠ ⊥ := by
    rw [hI, Ne, Ideal.span_singleton_eq_bot]; exact Polynomial.X_ne_zero
  have hDenomNe6 : extendPoints ≠ 0 := by
    rw [hDep, IsScalarTower.algebraMap_apply K[X] (RatFunc K) F]
    exact (_root_.map_ne_zero _).2 ((_root_.map_ne_zero_iff _
      (IsFractionRing.injective K[X] (RatFunc K))).2 Polynomial.X_ne_zero)
  have hInjective23 : Function.Injective (algebraMap K[X] F) := by
    rw [IsScalarTower.algebraMap_eq K[X] (RatFunc K) F, RingHom.coe_comp]
    exact (algebraMap (RatFunc K) F).injective.comp (IsFractionRing.injective K[X] (RatFunc K))
  haveI : FaithfulSMul K[X] F := (faithfulSMul_iff_algebraMap_injective K[X] F).2 hInjective23
  haveI : Module.IsTorsionFree K[X] F := inferInstance
  haveI : Module.IsTorsionFree K[X] (FunctionField.ringOfIntegers K F) :=
    Subalgebra.instIsTorsionFree _
  have hNonzero : ∀ t, ∃ f, secondaryOrder (u t f) ≠ 0 := fun t => by
    obtain ⟨f, hf⟩ := h1 t; exact ⟨f, by rw [hf]; exact one_ne_zero⟩
  have hF : ∀ t, u t extendPoints < 1 → (∀ r : FunctionField.ringOfIntegers K F, u t r ≤ 1) ∧
      ∃ P : IsDedekindDomain.HeightOneSpectrum (FunctionField.ringOfIntegers K F),
        ∀ r : FunctionField.ringOfIntegers K F, u t r < 1 ↔ r ∈ P.asIdeal :=
    fun t ht => ratfunc_place_extend (u t) (hP t) (hNonzero t) ht.le
  choose P hPAux using fun t (ht : u t extendPoints < 1) => (hF t ht).2
  let IntegralPermutationRatioCriterion : FunctionField.ringOfIntegers K F := algebraMap K[X] _ X
  have hXR : ((IntegralPermutationRatioCriterion : FunctionField.ringOfIntegers K F) : F) = extendPoints := rfl
  have hMemIdeal4 : ∀ t (ht : u t extendPoints < 1), IntegralPermutationRatioCriterion ∈ (P t ht).asIdeal := fun t ht =>
    (hPAux t ht IntegralPermutationRatioCriterion).1 (by rw [hXR]; exact ht)
  have hmem : ∀ t (ht : u t extendPoints < 1),
      (P t ht).asIdeal ∈
        IsDedekindDomain.primesOverFinset I (FunctionField.ringOfIntegers K F) := by
    intro t ht
    rw [IsDedekindDomain.mem_primesOverFinset_iff hINeBot]
    refine ⟨(P t ht).isPrime, ⟨?_⟩⟩
    refine hIm.eq_of_le ((P t ht).isPrime.comap _).ne_top ?_
    rw [hI, Ideal.span_le, Set.singleton_subset_iff]
    exact hMemIdeal4 t ht
  have hMulEq : ∀ t (ht : u t extendPoints < 1) f, u t f ≤ 1 ↔ ∃ a b : FunctionField.ringOfIntegers K F,
      b ∉ (P t ht).asIdeal ∧ f = a / b := fun t ht =>
    ratfunc_place_center (u t) (hP t) (hNonzero t) (P t ht) (hF t ht).1 (hPAux t ht)
  have reduction_main2 : ∀ t (ht : u t extendPoints < 1),
      secondaryOrder (u t extendPoints) = (I.ramificationIdx' (P t ht).asIdeal : ℤ) := by
    intro t ht
    obtain ⟨v, symplecticPoly, ⟨hAtZero3, hfNeZero2⟩, hvAux3, hQEval2, hvSpec5⟩ := ratfunc_place_is_place (K := K) (F := F) (P t ht)
    have hVal7 := ratfunc_place_center v symplecticPoly ⟨hAtZero3, by rw [hfNeZero2]; exact one_ne_zero⟩ (P t ht) hvAux3 hQEval2
    have hAgreement : ∀ f, u t f ≤ 1 ↔ v f ≤ 1 := fun f => by rw [hMulEq t ht f, hVal7 f]
    obtain ⟨π, hπ⟩ := h1 t
    rw [valuations_eq_of_dim_zero (u t) v (hP t).1 symplecticPoly.1 hAgreement π hAtZero3 hπ hfNeZero2 extendPoints, hvSpec5]
  let g : T → Ideal (FunctionField.ringOfIntegers K F) :=
    fun t => if ht : u t extendPoints < 1 then (P t ht).asIdeal else ⊥
  have hg : ∀ t (ht : u t extendPoints < 1), g t = (P t ht).asIdeal := fun t ht => by
    simp only [g, dif_pos ht]
  have hinj : ∀ t (ht : u t extendPoints < 1) t' (ht' : u t' extendPoints < 1), g t = g t' → t = t' := by
    intro t ht t' ht' he
    rw [hg t ht, hg t' ht'] at he
    apply hd
    intro f
    rw [hMulEq t ht f, hMulEq t' ht' f, he]
  have hfin : {t | u t extendPoints < 1}.Finite := by
    refine Set.Finite.of_finite_image (f := g) ((IsDedekindDomain.primesOverFinset I
      (FunctionField.ringOfIntegers K F)).finite_toSet.subset ?_) ?_
    · rintro _ ⟨t, ht, rfl⟩
      rw [Finset.mem_coe, hg t ht]; exact hmem t ht
    · intro t ht t' ht' he; exact hinj t ht t' ht' he
  refine ⟨hfin, ?_⟩
  have hC := congrArg (Nat.cast : ℕ → ℤ) (ratfunc_place_order (K := K) (F := F))
  push_cast at hC
  rw [← hC]
  change ∑ᶠ t ∈ {t | u t extendPoints < 1}, secondaryOrder (u t extendPoints) = _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Finset.sum_bij (fun t _ => g t) ?_ ?_ ?_ ?_
  · intro t ht
    have ht' : u t extendPoints < 1 := hfin.mem_toFinset.1 ht
    rw [hg t ht']; exact hmem t ht'
  · intro t ht t' ht' he
    exact hinj t (hfin.mem_toFinset.1 ht) t' (hfin.mem_toFinset.1 ht') he
  · intro Q hQ
    have hOpenAux3 := (IsDedekindDomain.mem_primesOverFinset_iff hINeBot _).1 hQ
    haveI hQp : Q.IsPrime := hOpenAux3.1
    have hQl : I = Q.under K[X] := hOpenAux3.2.1
    have hXLe3 : IntegralPermutationRatioCriterion ∈ Q := by
      have : (X : K[X]) ∈ Q.under K[X] := by
        rw [← hQl, hI]; exact Ideal.subset_span rfl
      exact this
    have hQb : Q ≠ ⊥ := by
      intro h0; rw [h0, Ideal.mem_bot] at hXLe3
      apply hDenomNe6; rw [← hXR, hXLe3]; rfl
    let Q' : IsDedekindDomain.HeightOneSpectrum (FunctionField.ringOfIntegers K F) := ⟨Q, hQp, hQb⟩
    obtain ⟨v, symplecticPoly, ⟨hAtZero3, hfNeZero2⟩, hvAux3, hQEval2, -⟩ := ratfunc_place_is_place (K := K) (F := F) Q'
    obtain ⟨t, ht⟩ := hc v symplecticPoly ⟨hAtZero3, by rw [hfNeZero2]; exact one_ne_zero⟩
    obtain ⟨π, hπ⟩ := h1 t
    have hlt := valuations_eq_of_le v (u t) symplecticPoly.1 (hP t).1 ht hAtZero3 π hfNeZero2 hπ
    have htX : u t extendPoints < 1 := by rw [← hlt, ← hXR]; exact (hQEval2 IntegralPermutationRatioCriterion).2 hXLe3
    refine ⟨t, hfin.mem_toFinset.2 htX, ?_⟩
    show g t = Q
    rw [hg t htX]
    ext r
    rw [← hPAux t htX r, ← hlt]
    exact hQEval2 r
  · intro t ht
    rw [hg t (hfin.mem_toFinset.1 ht)]
    exact reduction_main2 t (hfin.mem_toFinset.1 ht)

theorem adjoin_inv_eq2 {K F : Type} [Field K] [Field F] [Algebra K F] (g : F) :
    K⟮g⁻¹⟯ = K⟮g⟯ := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact inv_mem (IntermediateField.mem_adjoin_simple_self K g)
  · rw [IntermediateField.adjoin_simple_le_iff]
    simpa using inv_mem (IntermediateField.mem_adjoin_simple_self K g⁻¹)

theorem place_exists_at_infinity {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (x : F) (hx : Transcendental K x) (hfin : FiniteDimensional K⟮x⟯ F) (T : Type)
    (u : T → Valuation F Γ) (hP : ∀ t, IsGeometricValuation K (u t)) (h1 : ∀ t, ∃ f, secondaryOrder (u t f) = 1)
    (hd : ∀ t t', (∀ f, u t f ≤ 1 ↔ u t' f ≤ 1) → t = t')
    (hc : ∀ v : Valuation F Γ, IsGeometricValuation K v → (∃ f, secondaryOrder (v f) ≠ 0) → ∃ t, ∀ f, v f ≤ 1 ↔ u t f ≤ 1)
    (z : F) (hz : z ∉ Set.range (algebraMap K F)) :
    {t | u t z < 1}.Finite ∧
      ∑ᶠ (t : T) (_ : u t z < 1), secondaryOrder (u t z) = (finrank K⟮z⟯ F : ℤ) := by
  obtain ⟨hzt, hzf⟩ := exists_place_pole x hx hfin z hz
  obtain ⟨φ, hPhiAux3, hφc, hφ⟩ := finrank_adjoin_pos z hzt hzf
  letI : Algebra (RatFunc K) F := φ.toAlgebra
  obtain ⟨hfd, hrk⟩ := hφ
  letI : Algebra K[X] F :=
    ((algebraMap (RatFunc K) F).comp (algebraMap K[X] (RatFunc K))).toAlgebra
  haveI : IsScalarTower K[X] (RatFunc K) F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower K (RatFunc K) F :=
    IsScalarTower.of_algebraMap_eq (fun c => (hφc c).symm)
  haveI : FunctionField K F := hfd
  have hX : algebraMap K[X] F X = z := by
    show φ (algebraMap K[X] (RatFunc K) X) = z
    rw [RatFunc.algebraMap_X, hPhiAux3]
  have hG := place_exists_over_point T u hP h1 hd hc
  rw [hX, hrk] at hG
  exact hG

theorem place_exists_at_point {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x) (hfin : FiniteDimensional K⟮x⟯ F) (T : Type)
    (u : T → Valuation F Γ) (hP : ∀ t, IsGeometricValuation K (u t)) (h1 : ∀ t, ∃ f, secondaryOrder (u t f) = 1)
    (hd : ∀ t t', (∀ f, u t f ≤ 1 ↔ u t' f ≤ 1) → t = t')
    (hc : ∀ v : Valuation F Γ, IsGeometricValuation K v → (∃ f, secondaryOrder (v f) ≠ 0) → ∃ t, ∀ f, v f ≤ 1 ↔ u t f ≤ 1) :
    ∀ g : F, g ≠ 0 → {t | secondaryOrder (u t g) ≠ 0}.Finite ∧ ∑ᶠ t, secondaryOrder (u t g) = 0 := by
  intro g hg0
  by_cases hSign5 : g ∈ Set.range (algebraMap K F)
  · obtain ⟨c, rfl⟩ := hSign5
    have h0 : ∀ t, secondaryOrder (u t (algebraMap K F c)) = 0 := fun t => (hP t).2 c
    simp [h0]
  have hInvNotRange : g⁻¹ ∉ Set.range (algebraMap K F) := by
    rintro ⟨c, hc'⟩
    exact hSign5 ⟨c⁻¹, by rw [map_inv₀, hc', inv_inv]⟩
  obtain ⟨hA, hsA⟩ := place_exists_at_infinity x hx hfin T u hP h1 hd hc g hSign5
  obtain ⟨hB, hsB⟩ := place_exists_at_infinity x hx hfin T u hP h1 hd hc g⁻¹ hInvNotRange
  rw [adjoin_inv_eq2] at hsB
  have hinv : ∀ t, secondaryOrder (u t g⁻¹) = -secondaryOrder (u t g) := fun t => by
    rw [map_inv₀]; exact (dim_order_inv2 _).2
  have hlt : ∀ t, u t g < 1 ↔ 0 < secondaryOrder (u t g) := fun t =>
    lt_one_iff_order_pos ((Valuation.ne_zero_iff _).2 hg0) ((hP t).1 g)
  have hlt' : ∀ t, u t g⁻¹ < 1 ↔ secondaryOrder (u t g) < 0 := fun t => by
    rw [lt_one_iff_order_pos ((Valuation.ne_zero_iff _).2 (inv_ne_zero hg0)) ((hP t).1 _),
      hinv]
    omega
  have hLevelSet : {t | secondaryOrder (u t g) ≠ 0} = {t | u t g < 1} ∪ {t | u t g⁻¹ < 1} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_union, hlt, hlt']
    omega
  refine ⟨hLevelSet ▸ hA.union hB, ?_⟩
  have hdis : Disjoint {t | u t g < 1} {t | u t g⁻¹ < 1} := by
    rw [Set.disjoint_left]
    intro t h h'
    have a := (hlt t).1 h
    have b := (hlt' t).1 h'
    omega
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq' _ _ ({t | u t g < 1} ∪ {t | u t g⁻¹ < 1})
    (fun t ht => by simp only [Set.mem_univ, true_iff, ← hLevelSet]; exact ht),
    finsum_mem_union hdis hA hB]
  have eB : ∑ᶠ t ∈ {t | u t g⁻¹ < 1}, secondaryOrder (u t g) = -∑ᶠ t ∈ {t | u t g⁻¹ < 1}, secondaryOrder (u t g⁻¹) := by
    rw [← finsum_mem_neg_distrib _ hB]
    exact finsum_mem_congr rfl (fun t _ => by rw [hinv, neg_neg])
  rw [eB]
  simp only [Set.mem_ofPred_eq]
  rw [hsA, hsB]
  ring

end no_regular_curve_derivation


theorem no_regular_curve_derivation (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (hl : isApproxLog p l) (hD : NormalizedWeierstrassModel D α x y) (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (hF : RegularDerivationWithConstantKernel D)
    (hE : ∀ i : CoordinateFamily α, IsIntegralAnnulusPresentation (localParameter x y i) (0 : PadicAlgCl p) (complementaryCoordinate x y i) (residueChartPoly i))
    (H : ∀ i : CoordinateFamily α, AdmissibleTransformation l D (localParameter x y i) (0 : PadicAlgCl p)) (hH : ∀ i : CoordinateFamily α, (H i).toHypotheses2.IsAdapted3 (complementaryCoordinate x y i))
    (hP : ∀ i : CoordinateFamily α, HasCoprimeRationalUnitFactorization (localParameter x y i) (0 : PadicAlgCl p) (complementaryCoordinate x y i))
    (w : CoordinateFamily α → Valuation F Γ) (hw : ∀ i : CoordinateFamily α, (H i).Germ true (w i)) (hwa : ∀ i : CoordinateFamily α, IsApproximateDerivation2 p (w i) ((H i).δ 0))
    (hwv : ∀ (i : CoordinateFamily α) g, ∃ t : PadicAlgCl p, size2 (w i g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0))
    (hwr : ∀ (i : CoordinateFamily α) g, w i g ≤ 1 → ∃ t : PadicAlgCl p, w i (g - algebraMap (PadicAlgCl p) F t) < 1) :
    ∀ g, {i | secondaryOrder (w i g) ≠ 0}.Finite ∧ ∑ᶠ i, secondaryOrder (w i g) = 0 := by
  have hA := derivation_y_formula p F D α x y hD
  exact place_constancy_assembly p F D l α x y hA.1 H hH w hw
    (place_curve_assembly p F D l α x y hl hD h1 h2 hF hE H hH hP)
    (fun T u hPEq2 hExpLog3 hdu hcu => no_regular_curve_derivation.place_exists_at_point x hD.free
      (Module.finite_of_finrank_eq_succ hA.2.2.2.1) T u hPEq2 hExpLog3 hdu hcu)

theorem le_one_iff_dim_order {γ : Γ} (h : γ ≠ 0) :
    γ ≤ 1 ↔ size2 γ < 0 ∨ (size2 γ = 0 ∧ 0 ≤ secondaryOrder γ) := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h
  | coe m =>
    simp only [size2, secondaryOrder, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    rw [show (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_le_coe]
    change Multiplicative.toAdd m ≤ (0 : ℝ ×ₗ ℤ) ↔ _
    rw [Prod.Lex.le_iff]
    change _ < (0 : ℝ) ∨ _ = (0 : ℝ) ∧ _ ≤ (0 : ℤ) ↔ _
    constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h1, by omega⟩
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h1, by omega⟩

theorem lt_one_iff_dim_order2 {γ : Γ} (h : γ ≠ 0) :
    γ < 1 ↔ size2 γ < 0 ∨ (size2 γ = 0 ∧ 0 < secondaryOrder γ) := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h
  | coe m =>
    simp only [size2, secondaryOrder, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    rw [show (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_lt_coe]
    change Multiplicative.toAdd m < (0 : ℝ ×ₗ ℤ) ↔ _
    rw [Prod.Lex.lt_iff]
    change _ < (0 : ℝ) ∨ _ = (0 : ℝ) ∧ _ < (0 : ℤ) ↔ _
    constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h1, by omega⟩
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h1, by omega⟩

theorem constants_of_regular_derivation (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (hl : isApproxLog p l) (hD : NormalizedWeierstrassModel D α x y) (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (hF : RegularDerivationWithConstantKernel D)
    (hE : ∀ i : CoordinateFamily α, IsIntegralAnnulusPresentation (localParameter x y i) (0 : PadicAlgCl p) (complementaryCoordinate x y i) (residueChartPoly i))
    (H : ∀ i : CoordinateFamily α, AdmissibleTransformation l D (localParameter x y i) (0 : PadicAlgCl p)) (hH : ∀ i : CoordinateFamily α, (H i).toHypotheses2.IsAdapted3 (complementaryCoordinate x y i))
    (hP : ∀ i : CoordinateFamily α, HasCoprimeRationalUnitFactorization (localParameter x y i) (0 : PadicAlgCl p) (complementaryCoordinate x y i))
    (w : CoordinateFamily α → Valuation F Γ) (hw : ∀ i : CoordinateFamily α, (H i).Germ true (w i)) (hwa : ∀ i : CoordinateFamily α, IsApproximateDerivation2 p (w i) ((H i).δ 0))
    (hwv : ∀ (i : CoordinateFamily α) g, ∃ t : PadicAlgCl p, size2 (w i g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0))
    (hwr : ∀ (i : CoordinateFamily α) g, w i g ≤ 1 → ∃ t : PadicAlgCl p, w i (g - algebraMap (PadicAlgCl p) F t) < 1) :
    ∀ g, (∀ i, w i g ≤ 1) → ∃ c : PadicAlgCl p, mapValuation (w none) (g - algebraMap (PadicAlgCl p) F c) < 1 := by
  have hEIndep := fun i => chart_regularity_assembly p F D l (localParameter x y i) (complementaryCoordinate x y i) (residueChartPoly i) (hE i) (H i) (hH i) (w i)
    (hw i)
  have hG := derivation_place_assembly p F D l α x y hl hD h1 h2 hF hE H hH hP w hw hwa hwv hwr
  have hS := no_regular_curve_derivation p F D l α x y hl hD h1 h2 hF hE H hH hP w hw hwa hwv hwr
  intro g hg
  by_cases hlt : size2 (w none g) < 0
  · refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]
    exact coarsen_lt_one_of_dim_neg (w none) hlt
  obtain ⟨t, ht⟩ := hwr none g (hg none)
  refine ⟨t, ?_⟩
  by_cases h0 : g - algebraMap (PadicAlgCl p) F t = 0
  · rw [h0, coarsen_apply, map_zero, map_zero]
    exact zero_lt_one
  apply coarsen_lt_one_of_dim_neg
  by_contra hnl
  have hnNonneg : w none (g - algebraMap (PadicAlgCl p) F t) ≠ 0 := ((w none).ne_zero_iff).2 h0
  obtain ⟨hLowerBound, reduction_main2⟩ : size2 (w none (g - algebraMap (PadicAlgCl p) F t)) = 0 ∧
      0 < secondaryOrder (w none (g - algebraMap (PadicAlgCl p) F t)) := by
    rcases (lt_one_iff_dim_order2 hnNonneg).1 ht with h3 | h3
    · exact absurd h3 hnl
    · exact h3
  have htBound6 : w none (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    have := (w none).map_sub g (g - algebraMap (PadicAlgCl p) F t)
    rw [sub_sub_cancel] at this
    exact this.trans (max_le (hg none) ht.le)
  have hti : ∀ i, w i (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    intro i
    by_cases hPos12 : algebraMap (PadicAlgCl p) F t = 0
    · rw [hPos12, map_zero]; exact zero_le
    have hn1 : w none (algebraMap (PadicAlgCl p) F t) ≠ 0 := ((w none).ne_zero_iff).2 hPos12
    have hni : w i (algebraMap (PadicAlgCl p) F t) ≠ 0 := ((w i).ne_zero_iff).2 hPos12
    have hle : size2 (w none (algebraMap (PadicAlgCl p) F t)) ≤ 0 := by
      rcases (le_one_iff_dim_order hn1).1 htBound6 with h3 | h3
      · exact h3.le
      · exact h3.1.le
    have heq : size2 (w i (algebraMap (PadicAlgCl p) F t)) =
        size2 (w none (algebraMap (PadicAlgCl p) F t)) := by
      rw [((hEIndep i).1 t).1, ((hEIndep none).1 t).1]
    rw [le_one_iff_dim_order hni, heq, ((hEIndep i).1 t).2]
    rcases hle.lt_or_eq with h3 | h3
    · exact Or.inl h3
    · exact Or.inr ⟨h3, le_rfl⟩
  have hnn : ∀ i, 0 ≤ secondaryOrder (w i (g - algebraMap (PadicAlgCl p) F t)) := by
    intro i
    have hle : w i (g - algebraMap (PadicAlgCl p) F t) ≤ 1 :=
      ((w i).map_sub _ _).trans (max_le (hg i) (hti i))
    have hni : w i (g - algebraMap (PadicAlgCl p) F t) ≠ 0 := ((w i).ne_zero_iff).2 h0
    have hli : size2 (w i (g - algebraMap (PadicAlgCl p) F t)) = 0 := by
      rw [hG i none]; exact hLowerBound
    rcases (le_one_iff_dim_order hni).1 hle with h3 | h3
    · rw [hli] at h3; exact absurd h3 (lt_irrefl 0)
    · exact h3.2
  have hpos := finsum_pos (f := fun i => secondaryOrder (w i (g - algebraMap (PadicAlgCl p) F t))) hnn
    ⟨none, reduction_main2⟩ (hS _).1
  rw [(hS _).2] at hpos
  exact lt_irrefl 0 hpos

theorem eq_ofAdd_dim_order (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (size2 γ, -secondaryOrder γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h
  | coe m =>
    simp only [size2, secondaryOrder, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_neg]
    rfl

theorem place_const_eq_one2 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : IsGeometricValuation K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 := by
  have h0 : u (algebraMap K F c) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).2 hc
  rw [eq_ofAdd_dim_order _ h0, hu.1, hu.2 c, neg_zero]
  rfl

theorem place_const_le_one {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : IsGeometricValuation K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (place_const_eq_one2 hu hc).le

theorem place_unit_order_zero {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : IsGeometricValuation K u) {g : F} (reduction_main2 : secondaryOrder (u g) = 1) : u g < 1 := by
  have h0 : u g ≠ 0 := by
    intro h; rw [h] at reduction_main2; simp [secondaryOrder] at reduction_main2
  rw [eq_ofAdd_dim_order _ h0, hu.1 g, reduction_main2, show (1 : Γ) = ((Multiplicative.ofAdd
    (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_lt_coe,
    Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨rfl, by norm_num⟩

theorem val_mul_lt_one {F : Type} [Field F] {u : Valuation F Γ} {a b : F} (ha : u a < 1)
    (hb : u b ≤ 1) : u (a * b) < 1 := by
  rw [map_mul]
  calc u a * u b ≤ u a * 1 := mul_le_mul_right hb _
    _ < 1 := by rw [mul_one]; exact ha

theorem val_sub_lt_one {F : Type} [Field F] {u : Valuation F Γ} {a b : F} (ha : u a < 1)
    (hb : u b < 1) : u (a - b) < 1 := by
  rw [sub_eq_add_neg]
  exact u.map_add_lt ha (by rwa [Valuation.map_neg])

theorem val_add_le_one {F : Type} [Field F] {u : Valuation F Γ} {a b : F} (ha : u a ≤ 1)
    (hb : u b ≤ 1) : u (a + b) ≤ 1 :=
  (u.map_add a b).trans (max_le ha hb)

theorem val_mul_le_one {F : Type} [Field F] {u : Valuation F Γ} {a b : F} (ha : u a ≤ 1)
    (hb : u b ≤ 1) : u (a * b) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' ha hb

theorem val_residue_congr {F : Type} [Field F] {u : Valuation F Γ} {s t : F} (hs : u s ≤ 1)
    (ht : u t ≤ 1) (h : u (s - t) < 1) : ∀ n : ℕ, u (s ^ n - t ^ n) < 1
  | 0 => by simp
  | n + 1 => by
    have e : s ^ (n + 1) - t ^ (n + 1) = (s ^ n - t ^ n) * s + (s - t) * t ^ n := by ring
    rw [e]
    refine u.map_add_lt (val_mul_lt_one (val_residue_congr hs ht h n) hs)
      (val_mul_lt_one h ?_)
    rw [map_pow]; exact pow_le_one' ht n

theorem place_residue_unique_const {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : IsGeometricValuation K u) {s : F} {s1 : K} (h : u (s - algebraMap K F s1) < 1) (q : K[X]) :
    u (aeval s q - algebraMap K F (q.eval s1)) < 1 := by
  have hs : u s ≤ 1 := by
    have e : s = (s - algebraMap K F s1) + algebraMap K F s1 := by ring
    rw [e]; exact val_add_le_one h.le (place_const_le_one hu s1)
  induction q using Polynomial.induction_on' with
  | add P Q hP hQ =>
    have e : aeval s (P + Q) - algebraMap K F ((P + Q).eval s1) =
        (aeval s P - algebraMap K F (P.eval s1)) + (aeval s Q - algebraMap K F (Q.eval s1)) := by
      rw [map_add, eval_add, map_add]; ring
    rw [e]; exact u.map_add_lt hP hQ
  | monomial n c =>
    rw [aeval_monomial, eval_monomial, map_mul, map_pow, ← mul_sub, mul_comm]
    exact val_mul_lt_one (val_residue_congr hs (place_const_le_one hu s1) h n)
      (place_const_le_one hu c)

theorem place_residue_sub_lt_one {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : IsGeometricValuation K u) {s : F} {s1 : K} (h : u (s - algebraMap K F s1) < 1)
    (q : K[X]) : u (aeval s q) ≤ 1 := by
  have e : aeval s q = (aeval s q - algebraMap K F (q.eval s1)) + algebraMap K F (q.eval s1) := by
    ring
  rw [e]
  exact val_add_le_one (place_residue_unique_const hu h q).le (place_const_le_one hu _)

theorem order_eq_zero_of_unit {F : Type} [Field F] {u : Valuation F Γ} {g : F} (h1 : u g ≤ 1)
    (h2 : u g⁻¹ ≤ 1) : secondaryOrder (u g) = 0 := by
  by_cases hg : g = 0
  · simp [hg, secondaryOrder]
  have hp : u g * u g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hg, map_one]
  have h3 : u g = 1 := by
    apply le_antisymm h1
    by_contra hlt
    push Not at hlt
    have h4 := mul_le_mul_right h2 (u g)
    rw [hp, mul_one] at h4
    exact lt_irrefl _ (lt_of_le_of_lt h4 hlt)
  rw [h3]
  rfl

theorem exists_poly_relation {K F : Type} [Field K] [Field F] [Algebra K F] (s : F)
    (hs : 0 < Module.finrank K⟮s⟯ F) (h : F) :
    ∃ R : Finset K, ∀ u : Valuation F Γ, IsGeometricValuation K u → ∀ s1 : K, s1 ∉ R →
      u (s - algebraMap K F s1) < 1 → u h ≤ 1 := by
  have : Module.Finite K⟮s⟯ F := Module.finite_of_finrank_pos hs
  have hi : IsIntegral K⟮s⟯ h := IsIntegral.of_finite K⟮s⟯ h
  have hMon : (minpoly K⟮s⟯ h).Monic := minpoly.monic hi
  have hRealization : aeval h (minpoly K⟮s⟯ h) = 0 := minpoly.aeval _ _
  have hn : 0 < (minpoly K⟮s⟯ h).natDegree := minpoly.natDegree_pos hi
  have hRatioBound : ∀ j, ∃ r q : K[X], (((minpoly K⟮s⟯ h).coeff j : K⟮s⟯) : F) = aeval s r / aeval s q :=
    fun j => (IntermediateField.mem_adjoin_simple_iff K _).1 ((minpoly K⟮s⟯ h).coeff j).2
  choose r q hrq using hRatioBound
  refine ⟨(Finset.range (minpoly K⟮s⟯ h).natDegree).biUnion fun j => (q j).roots.toFinset, ?_⟩
  intro u hu s1 hs1 hu1
  have hCoeffBound : ∀ j ∈ Finset.range (minpoly K⟮s⟯ h).natDegree,
      u (algebraMap K⟮s⟯ F ((minpoly K⟮s⟯ h).coeff j)) ≤ 1 := by
    intro j hj
    rw [IntermediateField.algebraMap_apply, hrq j, map_div₀]
    by_cases hq : q j = 0
    · simp [hq]
    have hNonzero : (q j).eval s1 ≠ 0 := by
      intro h0
      exact hs1 (Finset.mem_biUnion.2 ⟨j, hj, Multiset.mem_toFinset.2 ((mem_roots hq).2 h0)⟩)
    have hqLower : u (aeval s (q j)) = 1 := by
      rw [← place_const_eq_one2 hu hNonzero]
      refine u.map_eq_of_sub_lt ?_
      rw [place_const_eq_one2 hu hNonzero]
      exact place_residue_unique_const hu hu1 _
    rw [hqLower, div_one]
    exact place_residue_sub_lt_one hu hu1 _
  by_contra hgt
  push Not at hgt
  rw [hMon.as_sum] at hRealization
  simp only [map_add, map_sum, map_mul, map_pow, aeval_X, aeval_C] at hRealization
  set n := (minpoly K⟮s⟯ h).natDegree with hnd
  have hsum : u (∑ i ∈ Finset.range n, algebraMap K⟮s⟯ F ((minpoly K⟮s⟯ h).coeff i) * h ^ i) ≤
      u h ^ (n - 1) := by
    apply u.map_sum_le
    intro i hi
    rw [map_mul, map_pow]
    calc _ ≤ 1 * u h ^ i := mul_le_mul_left (hCoeffBound i hi) _
      _ = u h ^ i := one_mul _
      _ ≤ u h ^ (n - 1) := pow_le_pow_right₀ hgt.le (by have := Finset.mem_range.1 hi; omega)
  have heq := eq_neg_of_add_eq_zero_left hRealization
  have h5 : u h ^ (n - 1) * u h ≤ u h ^ (n - 1) * 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hn, mul_one, ← map_pow, heq, Valuation.map_neg]
    exact hsum
  have h6 : u h ^ (n - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hgt))
  exact absurd (le_of_mul_le_mul_left h5 (zero_lt_iff.2 h6)) (not_le.2 hgt)

theorem place_curve_residues {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : IsGeometricValuation K u) {α x1 one_le_y : K} {x y : F}
    (he : y ^ 2 + algebraMap K F α * x * y + y = x ^ 3)
    (hx : u (x - algebraMap K F x1) < 1) (hy : u (y - algebraMap K F one_le_y) < 1) :
    one_le_y ^ 2 + α * x1 * one_le_y + one_le_y = x1 ^ 3 := by
  by_contra hNonzero
  have hc : one_le_y ^ 2 + α * x1 * one_le_y + one_le_y - x1 ^ 3 ≠ 0 := sub_ne_zero.2 hNonzero
  have h1 := place_const_eq_one2 hu hc
  have hle := place_const_le_one (F := F) hu
  have hxl : u x ≤ 1 := by
    have e : x = (x - algebraMap K F x1) + algebraMap K F x1 := by ring
    rw [e]; exact val_add_le_one hx.le (hle x1)
  have general_type_specialization_of_inputs : u y ≤ 1 := by
    have e : y = (y - algebraMap K F one_le_y) + algebraMap K F one_le_y := by ring
    rw [e]; exact val_add_le_one hy.le (hle one_le_y)
  have e : algebraMap K F (one_le_y ^ 2 + α * x1 * one_le_y + one_le_y - x1 ^ 3) =
      -((y - algebraMap K F one_le_y) * (y + algebraMap K F one_le_y) +
        ((x - algebraMap K F x1) * y + (y - algebraMap K F one_le_y) * algebraMap K F x1) *
          algebraMap K F α + (y - algebraMap K F one_le_y) -
        (x - algebraMap K F x1) * (x ^ 2 + x * algebraMap K F x1 + algebraMap K F x1 ^ 2)) := by
    simp only [map_sub, map_add, map_mul, map_pow]
    linear_combination he
  have hlt : u (algebraMap K F (one_le_y ^ 2 + α * x1 * one_le_y + one_le_y - x1 ^ 3)) < 1 := by
    rw [e, Valuation.map_neg]
    refine val_sub_lt_one (u.map_add_lt (u.map_add_lt ?_ ?_) hy) ?_
    · exact val_mul_lt_one hy (val_add_le_one general_type_specialization_of_inputs (hle one_le_y))
    · exact val_mul_lt_one (u.map_add_lt (val_mul_lt_one hx general_type_specialization_of_inputs)
        (val_mul_lt_one hy (hle x1))) (hle α)
    · refine val_mul_lt_one hx (val_add_le_one (val_add_le_one ?_
        (val_mul_le_one hxl (hle x1))) ?_)
      · rw [map_pow]; exact pow_le_one' hxl 2
      · rw [map_pow]; exact pow_le_one' (hle x1) 2
  rw [h1] at hlt
  exact lt_irrefl _ hlt

theorem kernel_of_derivation_assembly (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (hl : isApproxLog p l) (hD : NormalizedWeierstrassModel D α x y) (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (hF : RegularDerivationWithConstantKernel D)
    (hE : ∀ i : CoordinateFamily α, IsIntegralAnnulusPresentation (localParameter x y i) (0 : PadicAlgCl p) (complementaryCoordinate x y i) (residueChartPoly i))
    (H : ∀ i : CoordinateFamily α, AdmissibleTransformation l D (localParameter x y i) (0 : PadicAlgCl p)) (hH : ∀ i : CoordinateFamily α, (H i).toHypotheses2.IsAdapted3 (complementaryCoordinate x y i))
    (hP : ∀ i : CoordinateFamily α, HasCoprimeRationalUnitFactorization (localParameter x y i) (0 : PadicAlgCl p) (complementaryCoordinate x y i)) :
    ∀ g : F, {i : CoordinateFamily α | ∃ a, InOpenDiscOrAnnulus (0 : PadicAlgCl p) a ∧ secondaryOrder ((H i).u a g) ≠ 0}.Finite := by
  intro g
  obtain ⟨-, -, -, hx2, hCubeBound3, -⟩ := derivation_y_formula p F D α x y hD
  obtain ⟨leftSet2, hOneLeAux⟩ := exists_poly_relation x (by rw [hx2]; norm_num) g
  obtain ⟨rightSet2, hxWitness⟩ := exists_poly_relation x (by rw [hx2]; norm_num) g⁻¹
  obtain ⟨lowerSet, hYSpec23⟩ := exists_poly_relation y (by rw [hCubeBound3]; norm_num) g
  obtain ⟨upperSet, hyWitness⟩ := exists_poly_relation y (by rw [hCubeBound3]; norm_num) g⁻¹
  let f : PadicAlgCl p × PadicAlgCl p → CoordinateFamily α := fun P =>
    if h : P.2 ^ 2 + α * P.1 * P.2 + P.2 = P.1 ^ 3 ∧ ‖P.1‖ ≤ 1 ∧ ‖P.2‖ ≤ 1 then
      some (Quotient.mk (coordinateReductionSetoid α) ⟨P, h⟩) else none
  refine Set.Finite.subset ((((leftSet2 ∪ rightSet2) ×ˢ (lowerSet ∪ upperSet) : Finset _).finite_toSet.image f).insert
    none) ?_
  rintro (_ | q) ⟨a, ha, reduction_main2⟩
  · exact Set.mem_insert _ _
  apply Set.mem_insert_of_mem
  have hLabelBound := ((H (some q)).place a ha).1
  have key : ∀ x1 one_le_y : PadicAlgCl p,
      (H (some q)).u a (x - algebraMap (PadicAlgCl p) F x1) < 1 →
      (H (some q)).u a (y - algebraMap (PadicAlgCl p) F one_le_y) < 1 →
      ‖x1 - (rep q).1‖ < 1 → ‖one_le_y - (rep q).2‖ < 1 →
      some q ∈ f '' ↑((leftSet2 ∪ rightSet2) ×ˢ (lowerSet ∪ upperSet)) := by
    intro x1 one_le_y hx hy hx0 hy0
    have hx1 : x1 ∈ leftSet2 ∪ rightSet2 := by
      by_contra hn
      rw [Finset.mem_union, not_or] at hn
      exact reduction_main2 (order_eq_zero_of_unit (hOneLeAux _ hLabelBound x1 hn.1 hx) (hxWitness _ hLabelBound x1 hn.2 hx))
    have hy1 : one_le_y ∈ lowerSet ∪ upperSet := by
      by_contra hn
      rw [Finset.mem_union, not_or] at hn
      exact reduction_main2 (order_eq_zero_of_unit (hYSpec23 _ hLabelBound one_le_y hn.1 hy) (hyWitness _ hLabelBound one_le_y hn.2 hy))
    have hc := place_curve_residues hLabelBound hD.eq hx hy
    have hnx : ‖x1‖ ≤ 1 := by
      calc ‖x1‖ = ‖(x1 - (rep q).1) + (rep q).1‖ := by rw [sub_add_cancel]
        _ ≤ max ‖x1 - (rep q).1‖ ‖(rep q).1‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ 1 := max_le hx0.le q.out.2.2.1
    have hny : ‖one_le_y‖ ≤ 1 := by
      calc ‖one_le_y‖ = ‖(one_le_y - (rep q).2) + (rep q).2‖ := by rw [sub_add_cancel]
        _ ≤ max ‖one_le_y - (rep q).2‖ ‖(rep q).2‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ 1 := max_le hy0.le q.out.2.2.2
    refine ⟨(x1, one_le_y), Finset.mem_coe.2 (Finset.mem_product.2 ⟨hx1, hy1⟩), ?_⟩
    have hWitness : (one_le_y ^ 2 + α * x1 * one_le_y + one_le_y = x1 ^ 3 ∧ ‖x1‖ ≤ 1 ∧ ‖one_le_y‖ ≤ 1) := ⟨hc, hnx, hny⟩
    have hrel : (coordinateReductionSetoid α).r ⟨(x1, one_le_y), hWitness⟩ q.out := ⟨hx0, hy0⟩
    have hq : Quotient.mk (coordinateReductionSetoid α) ⟨(x1, one_le_y), hWitness⟩ = q :=
      (Quotient.sound hrel).trans (Quotient.out_eq q)
    dsimp only [f]
    rw [dif_pos hWitness, hq]
  obtain ⟨t, ht, hut⟩ := (hH (some q)).value a ha
  have hz : (H (some q)).u a (localParameter x y (some q : CoordinateFamily α) - algebraMap (PadicAlgCl p) F a) < 1 :=
    place_unit_order_zero hLabelBound ((H (some q)).place a ha).2
  by_cases hc : ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1
  · have hSplit5 : localParameter x y (some q : CoordinateFamily α) = x - algebraMap (PadicAlgCl p) F (rep q).1 := by
      simp only [localParameter, if_pos hc]
    have eη : complementaryCoordinate x y (some q : CoordinateFamily α) = y - algebraMap (PadicAlgCl p) F (rep q).2 := by
      simp only [complementaryCoordinate, if_pos hc]
    refine key ((rep q).1 + a) ((rep q).2 + t) ?_ ?_ ?_ ?_
    · have e : x - algebraMap (PadicAlgCl p) F ((rep q).1 + a) =
          localParameter x y (some q : CoordinateFamily α) - algebraMap (PadicAlgCl p) F a := by
        rw [hSplit5, map_add, sub_sub]
      rw [e]; exact hz
    · have e : y - algebraMap (PadicAlgCl p) F ((rep q).2 + t) =
          complementaryCoordinate x y (some q : CoordinateFamily α) - algebraMap (PadicAlgCl p) F t := by
        rw [eη, map_add, sub_sub]
      rw [e]; exact hut
    · rw [add_sub_cancel_left]; exact ha.1
    · rw [add_sub_cancel_left]; exact ht
  · have hSplit5 : localParameter x y (some q : CoordinateFamily α) = y - algebraMap (PadicAlgCl p) F (rep q).2 := by
      simp only [localParameter, if_neg hc]
    have eη : complementaryCoordinate x y (some q : CoordinateFamily α) = x - algebraMap (PadicAlgCl p) F (rep q).1 := by
      simp only [complementaryCoordinate, if_neg hc]
    refine key ((rep q).1 + t) ((rep q).2 + a) ?_ ?_ ?_ ?_
    · have e : x - algebraMap (PadicAlgCl p) F ((rep q).1 + t) =
          complementaryCoordinate x y (some q : CoordinateFamily α) - algebraMap (PadicAlgCl p) F t := by
        rw [eη, map_add, sub_sub]
      rw [e]; exact hut
    · have e : y - algebraMap (PadicAlgCl p) F ((rep q).2 + a) =
          localParameter x y (some q : CoordinateFamily α) - algebraMap (PadicAlgCl p) F a := by
        rw [hSplit5, map_add, sub_sub]
      rw [e]; exact hz
    · rw [add_sub_cancel_left]; exact ht
    · rw [add_sub_cancel_left]; exact ha.1

theorem eq_one_of_vanishing_parts {γ : Γ} (h0 : γ ≠ 0) (hl : size2 γ = 0) (ho : secondaryOrder γ = 0) : γ = 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe m =>
    simp only [size2, secondaryOrder, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_eq_zero] at hl ho
    have hm : ofLex (Multiplicative.toAdd m) = ((0 : ℝ), (0 : ℤ)) := Prod.ext hl ho
    show ((Multiplicative.ofAdd (toLex (ofLex (Multiplicative.toAdd m))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ)
    rw [hm]

theorem place_scalar_eq_one {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : IsGeometricValuation K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 :=
  eq_one_of_vanishing_parts ((Valuation.ne_zero_iff u).2 ((_root_.map_ne_zero _).2 hc)) (hu.1 _)
    (hu.2 c)

theorem place_scalar_le_one {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : IsGeometricValuation K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (place_scalar_eq_one hu hc).le

theorem place_residue_exists_alt {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : IsGeometricValuation K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1) :
    ∀ n : ℕ, ∀ P : Polynomial K, P.natDegree = n → P ≠ 0 → u (Polynomial.aeval x P) = 1 := by
  intro n
  induction n with
  | zero =>
    intro P h hP
    rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.aeval_C]
    refine place_scalar_eq_one hu ?_
    intro h0
    apply hP
    rw [Polynomial.eq_C_of_natDegree_eq_zero h, h0, map_zero]
  | succ n ih =>
    intro P h hP
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (by
      rw [Polynomial.degree_eq_natDegree hP, h]; exact_mod_cast n.succ_ne_zero)
    have hDivEq2 := Polynomial.mul_divByMonic_eq_iff_isRoot.2 hr
    have hQ : P /ₘ (Polynomial.X - Polynomial.C r) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hDivEq2; exact hP hDivEq2.symm
    have hdeg : (P /ₘ (Polynomial.X - Polynomial.C r)).natDegree = n := by
      rw [Polynomial.natDegree_divByMonic P (Polynomial.monic_X_sub_C r), h,
        Polynomial.natDegree_X_sub_C]
      rfl
    rw [← hDivEq2, map_mul, map_mul, ih _ hdeg hQ]
    simp [hx]

theorem place_residue_unique_alt {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : IsGeometricValuation K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1)
    (c : F) (hc : c ∈ K⟮x⟯) : u c ≤ 1 := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K c).1 hc
  by_cases hs : Polynomial.aeval x s = 0
  · simp [hs]
  · have hs' : s ≠ 0 := by rintro rfl; simp at hs
    rw [map_div₀, place_residue_exists_alt   hu hx _ s rfl hs', div_one]
    by_cases hr : r = 0
    · simp [hr]
    · exact (place_residue_exists_alt        hu hx _ r rfl hr).le

theorem lt_mul_of_one_lt_alt {a b : Γ} (ha : 1 < a) (hb : b ≠ 0) : b < a * b := by
  by_contra h
  push Not at h
  have := mul_le_mul_left h b⁻¹
  rw [mul_assoc, mul_inv_cancel₀ hb, mul_one] at this
  exact absurd this (not_le.2 ha)

theorem place_residue_curve_alt {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : IsGeometricValuation K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1)
    (hfin : Module.Finite K⟮x⟯ F) (f : F) : u f ≤ 1 := by
  by_contra hf
  push Not at hf
  have hint : IsIntegral K⟮x⟯ f := IsIntegral.of_finite _ f
  have hm := minpoly.monic hint
  have h0 := minpoly.aeval K⟮x⟯ f
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul] at h0
  have hNonzero : u (f ^ (minpoly K⟮x⟯ f).natDegree) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hf))
  have hlt := Valuation.map_sum_lt u (s := Finset.range (minpoly K⟮x⟯ f).natDegree)
    (f := fun i => (minpoly K⟮x⟯ f).coeff i • f ^ i) hNonzero (by
      intro i hi
      rw [Algebra.smul_def, map_mul, IntermediateField.algebraMap_apply, map_pow, map_pow]
      calc u ((minpoly K⟮x⟯ f).coeff i : F) * u f ^ i ≤ u f ^ i :=
            mul_le_of_le_one_left' (place_residue_unique_alt hu hx _ ((minpoly K⟮x⟯ f).coeff i).2)
        _ < u f ^ (minpoly K⟮x⟯ f).natDegree := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
          rw [hk, add_assoc, pow_add, mul_comm]
          exact lt_mul_of_one_lt_alt (one_lt_pow' hf k.succ_ne_zero)
            (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hf))))
  rw [eq_neg_of_add_eq_zero_right h0, Valuation.map_neg] at hlt
  exact lt_irrefl _ hlt

theorem place_residue_root_alt {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : IsGeometricValuation K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1)
    (hfin : Module.Finite K⟮x⟯ F) (g : F) : secondaryOrder (u g) = 0 := by
  by_cases hg : g = 0
  · simp [hg, secondaryOrder]
  · have h1 : u g * u g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hg, map_one]
    have hle := place_residue_curve_alt hu           hx hfin g
    have hle' := place_residue_curve_alt hu          hx hfin g⁻¹
    have heq : u g = 1 := by
      by_contra hNonzero
      have := mul_lt_one_of_lt_of_le (lt_of_le_of_ne hle hNonzero) hle'
      rw [h1] at this
      exact lt_irrefl _ this
    rw [heq]
    simp [secondaryOrder]
    rfl

theorem lt_one_of_mul_lt_mul_alt {a b : Γ} (h : a * b < 1 * b) : a < 1 := lt_of_mul_lt_mul_right' h

theorem lt_one_or_lt_one_of_mul_alt {a b : Γ} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b < 1) : a < 1 ∨ b < 1 := by
  by_contra hc
  push Not at hc
  rw [le_antisymm ha hc.1, le_antisymm hb hc.2, one_mul] at h
  exact lt_irrefl _ h

theorem exists_two_y_roots_alt {K : Type} [Field K] [IsAlgClosed K] [CharZero K] (α a : K) :
    ∃ b b' : K, b ^ 2 + (α * a + 1) * b = a ^ 3 ∧ b' ^ 2 + (α * a + 1) * b' = a ^ 3 ∧
      b + b' = -(α * a + 1) ∧ b * b' = -a ^ 3 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((α * a + 1) ^ 2 + 4 * a ^ 3) (n := 2)
    (by norm_num)
  refine ⟨(s - (α * a + 1)) / 2, -(α * a + 1) - (s - (α * a + 1)) / 2, ?_, ?_, ?_, ?_⟩
  · linear_combination (1 / 4 : K) * hs
  · linear_combination (1 / 4 : K) * hs
  · ring
  · linear_combination (-1 / 4 : K) * hs

theorem derivation_field_assembly (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (hl : isApproxLog p l) (hD : NormalizedWeierstrassModel D α x y) (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (hF : RegularDerivationWithConstantKernel D)
    (hE : ∀ i : CoordinateFamily α, IsIntegralAnnulusPresentation (localParameter x y i) (0 : PadicAlgCl p) (complementaryCoordinate x y i) (residueChartPoly i))
    (H : ∀ i : CoordinateFamily α, AdmissibleTransformation l D (localParameter x y i) (0 : PadicAlgCl p)) (hH : ∀ i : CoordinateFamily α, (H i).toHypotheses2.IsAdapted3 (complementaryCoordinate x y i))
    (hP : ∀ i : CoordinateFamily α, HasCoprimeRationalUnitFactorization (localParameter x y i) (0 : PadicAlgCl p) (complementaryCoordinate x y i)) :
    ∀ u : Valuation F Γ, IsGeometricValuation (PadicAlgCl p) u → (∃ g, secondaryOrder (u g) ≠ 0) →
      ∃ (i : CoordinateFamily α) (a : PadicAlgCl p), InOpenDiscOrAnnulus (0 : PadicAlgCl p) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1 := by
  intro u hu hnt
  have hinf : ∀ t0 t : PadicAlgCl p, ‖t0‖ < 1 → ‖t‖ < 1 →
      u (x / y - algebraMap (PadicAlgCl p) F t0) < 1 →
      u (y⁻¹ - algebraMap (PadicAlgCl p) F t) < 1 →
      ∃ (i : CoordinateFamily α) (a : PadicAlgCl p), InOpenDiscOrAnnulus (0 : PadicAlgCl p) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1 :=
    fun t0 t h0 ht hz hη => ⟨none, t0, ⟨h0, Or.inl rfl⟩,
      (hH none).only t0 u t ⟨h0, Or.inl rfl⟩ hu hz ht hη⟩
  have hα := place_scalar_le_one hu α
  have heq := hD.eq
  by_cases hx : u x ≤ 1
  · obtain ⟨a, ha⟩ : ∃ a : PadicAlgCl p, u (x - algebraMap (PadicAlgCl p) F a) < 1 := by
      by_contra hNonzero
      push Not at hNonzero
      have hx' : ∀ a : PadicAlgCl p, u (x - algebraMap (PadicAlgCl p) F a) = 1 := fun a =>
        le_antisymm ((Valuation.map_sub _ _ _).trans (max_le hx (place_scalar_le_one hu a)))
          (hNonzero a)
      have hfin : Module.Finite (PadicAlgCl p)⟮x⟯ F :=
        Module.finite_of_finrank_pos (by rw [(derivation_y_formula p F D α x y hD).2.2.2.1]; norm_num)
      obtain ⟨g, hg⟩ := hnt
      exact hg (place_residue_root_alt hu hx' hfin g)
    have hLin2 : u (algebraMap (PadicAlgCl p) F α * x + 1) ≤ 1 :=
      (Valuation.map_add _ _ _).trans
        (max_le (by rw [map_mul]; exact mul_le_one' hα hx) (by rw [map_one]))
    have hy : u y ≤ 1 := by
      by_contra hy
      push Not at hy
      have e : y ^ 2 = x ^ 3 - (algebraMap (PadicAlgCl p) F α * x + 1) * y := by
        linear_combination heq
      have h2 : u (x ^ 3 - (algebraMap (PadicAlgCl p) F α * x + 1) * y) ≤ u y :=
        (Valuation.map_sub _ _ _).trans
          (max_le (by rw [map_pow]; exact (pow_le_one' hx 3).trans hy.le)
          (by rw [map_mul]; exact mul_le_of_le_one_left' hLin2))
      rw [← e, map_pow, sq] at h2
      exact absurd h2 (not_le.2 (lt_mul_of_one_lt_alt hy (ne_of_gt (lt_trans zero_lt_one hy))))
    obtain ⟨b1, b2, hb1, hb2, hsum, hProdMem9⟩ := exists_two_y_roots_alt α a
    have hS := congrArg (algebraMap (PadicAlgCl p) F) hsum
    simp only [map_add, map_neg, map_mul, map_one] at hS
    have hP := congrArg (algebraMap (PadicAlgCl p) F) hProdMem9
    simp only [map_mul, map_neg, map_pow] at hP
    have hProdBound : (y - algebraMap (PadicAlgCl p) F b1) * (y - algebraMap (PadicAlgCl p) F b2) =
        (x - algebraMap (PadicAlgCl p) F a) * (x ^ 2 + x * algebraMap (PadicAlgCl p) F a +
          algebraMap (PadicAlgCl p) F a ^ 2 - algebraMap (PadicAlgCl p) F α * y) := by
      linear_combination heq - y * hS + hP
    have hRest : u (x ^ 2 + x * algebraMap (PadicAlgCl p) F a +
        algebraMap (PadicAlgCl p) F a ^ 2 - algebraMap (PadicAlgCl p) F α * y) ≤ 1 := by
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
        · refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
          · rw [map_pow]; exact pow_le_one' hx 2
          · rw [map_mul]; exact mul_le_one' hx (place_scalar_le_one hu a)
        · rw [← map_pow]; exact place_scalar_le_one hu _
      · rw [map_mul]; exact mul_le_one' hα hy
    have hlt : u ((y - algebraMap (PadicAlgCl p) F b1) *
        (y - algebraMap (PadicAlgCl p) F b2)) < 1 := by
      rw [hProdBound, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hRest) ha
    have hyb : ∀ b : PadicAlgCl p, u (y - algebraMap (PadicAlgCl p) F b) ≤ 1 := fun b =>
      (Valuation.map_sub _ _ _).trans (max_le hy (place_scalar_le_one hu b))
    obtain ⟨b, hb, hImage5⟩ : ∃ b : PadicAlgCl p, b ^ 2 + (α * a + 1) * b = a ^ 3 ∧
        u (y - algebraMap (PadicAlgCl p) F b) < 1 := by
      rw [map_mul] at hlt
      rcases lt_one_or_lt_one_of_mul_alt (hyb b1) (hyb b2) hlt with h | h
      · exact ⟨b1, hb1, h⟩
      · exact ⟨b2, hb2, h⟩
    by_cases hab : ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1
    · let P : CurvePoints α := ⟨(a, b), by linear_combination hb, hab.1, hab.2⟩
      let q : Quotient (coordinateReductionSetoid α) := Quotient.mk (coordinateReductionSetoid α) P
      have hq : ‖(rep q).1 - a‖ < 1 ∧ ‖(rep q).2 - b‖ < 1 := Quotient.mk_out (s := coordinateReductionSetoid α) P
      have ha' : ‖a - (rep q).1‖ < 1 := by rw [norm_sub_rev]; exact hq.1
      have hb' : ‖b - (rep q).2‖ < 1 := by rw [norm_sub_rev]; exact hq.2
      have ex : x - algebraMap (PadicAlgCl p) F (rep q).1 -
          algebraMap (PadicAlgCl p) F (a - (rep q).1) = x - algebraMap (PadicAlgCl p) F a := by
        rw [map_sub]; ring
      have hScale8 : y - algebraMap (PadicAlgCl p) F (rep q).2 -
          algebraMap (PadicAlgCl p) F (b - (rep q).2) = y - algebraMap (PadicAlgCl p) F b := by
        rw [map_sub]; ring
      by_cases hs : ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1
      · refine ⟨some q, a - (rep q).1, ⟨ha', Or.inl rfl⟩,
          (hH (some q)).only _ u (b - (rep q).2) ⟨ha', Or.inl rfl⟩ hu ?_ hb' ?_⟩
        · simp only [localParameter, hs, ↓reduceIte]
          rw [ex]; exact ha
        · simp only [complementaryCoordinate, hs, ↓reduceIte]
          rw [hScale8]; exact hImage5
      · refine ⟨some q, b - (rep q).2, ⟨hb', Or.inl rfl⟩,
          (hH (some q)).only _ u (a - (rep q).1) ⟨hb', Or.inl rfl⟩ hu ?_ ha' ?_⟩
        · simp only [localParameter, hs, ↓reduceIte]
          rw [hScale8]; exact hImage5
        · simp only [complementaryCoordinate, hs, ↓reduceIte]
          rw [ex]; exact ha
    · have hn : ‖a‖ ^ 3 ≤ max (‖b‖ ^ 2) (max ‖a‖ 1 * ‖b‖) := by
        rw [← norm_pow, ← hb]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (norm_pow _ _).le ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ (by simp))
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) h1
      have hB : max ‖a‖ 1 < ‖b‖ := by
        by_contra hc
        push Not at hc
        have hM : 0 ≤ max ‖a‖ 1 := le_max_of_le_right zero_le_one
        have hb2 : max (‖b‖ ^ 2) (max ‖a‖ 1 * ‖b‖) ≤ max ‖a‖ 1 ^ 2 :=
          max_le (pow_le_pow_left₀ (norm_nonneg _) hc 2)
            (by rw [sq]; exact mul_le_mul_of_nonneg_left hc hM)
        rcases le_or_gt ‖a‖ 1 with hA7 | hA7
        · exact hab ⟨hA7, hc.trans (max_le hA7 le_rfl)⟩
        · rw [max_eq_left hA7.le] at hb2 hn
          nlinarith [hn.trans hb2, mul_pos (pow_pos (lt_trans one_pos hA7) 2) (sub_pos.2 hA7)]
      have hNormLe2 : 1 < ‖b‖ := lt_of_le_of_lt (le_max_right _ _) hB
      have hNonneg6 : b ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hNormLe2; exact absurd hNormLe2 (not_lt.2 zero_le_one)
      have hUpperBound7 : u (algebraMap (PadicAlgCl p) F b) = 1 := place_scalar_eq_one hu hNonneg6
      have hib : algebraMap (PadicAlgCl p) F b ≠ 0 := (_root_.map_ne_zero _).2 hNonneg6
      have huy : u y = 1 := by
        rw [show y = (y - algebraMap (PadicAlgCl p) F b) + algebraMap (PadicAlgCl p) F b by ring,
          u.map_add_eq_of_lt_right (by rw [hUpperBound7]; exact hImage5), hUpperBound7]
      have hy0 : y ≠ 0 := by
        intro h0; rw [h0, map_zero] at huy; exact zero_ne_one huy
      refine hinf (a / b) b⁻¹ ?_ ?_ ?_ ?_
      · rw [norm_div, div_lt_one (lt_trans zero_lt_one hNormLe2)]
        exact lt_of_le_of_lt (le_max_left _ _) hB
      · rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hNormLe2
      · have e : x / y - algebraMap (PadicAlgCl p) F (a / b) =
            ((x - algebraMap (PadicAlgCl p) F a) * algebraMap (PadicAlgCl p) F b -
              algebraMap (PadicAlgCl p) F a * (y - algebraMap (PadicAlgCl p) F b)) /
              (y * algebraMap (PadicAlgCl p) F b) := by
          rw [map_div₀]; field_simp; ring
        rw [e, map_div₀, map_mul, huy, hUpperBound7, one_mul, div_one]
        refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ?_)
        · rw [map_mul, hUpperBound7, mul_one]; exact ha
        · rw [map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left' (place_scalar_le_one hu a)) hImage5
      · have e : y⁻¹ - algebraMap (PadicAlgCl p) F b⁻¹ =
            (algebraMap (PadicAlgCl p) F b - y) / (y * algebraMap (PadicAlgCl p) F b) := by
          rw [map_inv₀]; field_simp
        rw [e, map_div₀, map_mul, huy, hUpperBound7, one_mul, div_one, Valuation.map_sub_swap]
        exact hImage5
  · push Not at hx
    have hx0 : u x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
    have hLin2 : u (algebraMap (PadicAlgCl p) F α * x + 1) ≤ u x :=
      (Valuation.map_add _ _ _).trans (max_le (by rw [map_mul]; exact mul_le_of_le_one_left' hα)
        (by rw [map_one]; exact hx.le))
    have hxy : u x < u y := by
      by_contra hc
      push Not at hc
      have e : x ^ 3 = y ^ 2 + (algebraMap (PadicAlgCl p) F α * x + 1) * y := by
        linear_combination (-1 : F) * heq
      have h2 : u (y ^ 2 + (algebraMap (PadicAlgCl p) F α * x + 1) * y) ≤ u x * u x :=
        (Valuation.map_add _ _ _).trans (max_le (by rw [map_pow, sq]; exact mul_le_mul' hc hc)
          (by rw [map_mul]; exact mul_le_mul' hLin2 hc))
      rw [← e, map_pow, show u x ^ 3 = u x * (u x * u x) by rw [pow_succ', sq]] at h2
      exact absurd h2 (not_le.2 (lt_mul_of_one_lt_alt hx (mul_ne_zero hx0 hx0)))
    have hy1 : 1 < u y := lt_trans hx hxy
    have hy0 : y ≠ 0 := by
      intro h0; rw [h0, map_zero] at hy1; simp at hy1
    refine hinf 0 0 (by simp) (by simp) ?_ ?_
    · rw [map_zero, sub_zero]
      apply lt_one_of_mul_lt_mul_alt (b := u y)
      rw [← map_mul, div_mul_cancel₀ x hy0, one_mul]; exact hxy
    · rw [map_zero, sub_zero]
      apply lt_one_of_mul_lt_mul_alt (b := u y)
      rw [← map_mul, inv_mul_cancel₀ hy0, map_one, one_mul]; exact hy1

theorem main_theorem3 : UnitDiscriminantChartDataReduction := by
  intro hC hG hU hFAux5 p _ F _ _ D l α x y hl hD h1 h2
  have hPow27 : α ^ 3 ≠ 27 := by
    intro h; rw [h, sub_self, norm_zero] at h2; exact zero_ne_one h2
  have hFlow : RegularDerivationWithConstantKernel D := hFAux5 p F D α x y hD hPow27
  obtain ⟨hy0, hDenom2, hzt, hx2, hCubeBound3, hz2⟩ := derivation_y_formula p F D α x y hD
  have hLimit : ∀ i : CoordinateFamily α, IsIntegralAnnulusPresentation (localParameter x y i) (0 : PadicAlgCl p) (complementaryCoordinate x y i) (residueChartPoly i) ∧ D (localParameter x y i) ≠ 0 := by
    rintro (_ | q)
    · exact chart_polynomial_relation p F D α x y hD h1 hy0 hzt hx2 hz2
    · exact chart_derivation_unit p F D α x y hD h1 h2 q hDenom2 hx2 hCubeBound3
        (curve_reduction_nonsingular p α _ _ h1 h2 q.out.2.1 q.out.2.2.1 q.out.2.2.2)
  have hch : ∀ i : CoordinateFamily α, ∃ H : AdmissibleTransformation l D (localParameter x y i) (0 : PadicAlgCl p),
      H.toHypotheses2.IsAdapted3 (complementaryCoordinate x y i) ∧ HasCoprimeRationalUnitFactorization (localParameter x y i) (0 : PadicAlgCl p) (complementaryCoordinate x y i) :=
    fun i => hC p F D l (localParameter x y i) 0 (complementaryCoordinate x y i) (residueChartPoly i) hl (hLimit i).1 (hLimit i).2
  choose H hHeightAux17 hHp using hch
  have hgm : ∀ i : CoordinateFamily α, ∃ w, (H i).Germ true w ∧ IsApproximateDerivation2 p w ((H i).δ 0) ∧
      (∀ g, ∃ t : PadicAlgCl p, size2 (w g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0)) ∧
      ∀ g, w g ≤ 1 → ∃ t : PadicAlgCl p, w (g - algebraMap (PadicAlgCl p) F t) < 1 :=
    fun i => hG p F D l (localParameter x y i) 0 (H i) true (fun h => absurd h (by simp))
  choose w hGauge hwa hwv hwr using hgm
  have hEBound := fun i => (hLimit i).1
  have hControl4 := fun i => chart_regularity_assembly p F D l (localParameter x y i) (complementaryCoordinate x y i) (residueChartPoly i) (hEBound i) (H i) (hHeightAux17 i) (w i) (hGauge i)
  have hsize := derivation_place_assembly p F D l α x y hl hD h1 h2 hFlow hEBound H hHeightAux17 hHp w hGauge hwa hwv hwr
  have hSizeEq3 : ∀ i, mapValuation (w i) = mapValuation (w none) := fun i => coarsen_eq_of_dim_agree _ _ (hsize i none)
  have hsum := no_regular_curve_derivation p F D l α x y hl hD h1 h2 hFlow hEBound H hHeightAux17 hHp w hGauge hwa hwv hwr
  have hreg := constants_of_regular_derivation p F D l α x y hl hD h1 h2 hFlow hEBound H hHeightAux17 hHp w hGauge hwa hwv hwr
  have hMain22 := real_valuation_assembly p F D l α x y hl hD h1 h2 hFlow hEBound H hHeightAux17 hHp
  have hFew := kernel_of_derivation_assembly p F D l α x y hl hD h1 h2 hFlow hEBound H hHeightAux17 hHp
  have imported_bound_spec := derivation_field_assembly p F D l α x y hl hD h1 h2 hFlow hEBound H hHeightAux17 hHp
  have hPathApprox4 : IsApproximateDerivation2 p (mapValuation (w none)) ((H none).δ 0) := pathApproximation_coarsen (hwa none)
  have hUpper : mapValuation (w none) (p : F) < 1 := by
    apply coarsen_lt_one_of_dim_neg
    have hp := ((hControl4 none).1 (p : PadicAlgCl p)).1
    rw [map_natCast] at hp
    rw [hp]
    have hlt : ‖(p : PadicAlgCl p)‖ < 1 := by
      have := PadicAlgCl.norm_extends p (p : ℚ_[p])
      rw [map_natCast] at this
      rw [this]; exact Padic.norm_p_lt_one
    have hpos : 0 < ‖(p : PadicAlgCl p)‖ := by
      rw [norm_pos_iff]; exact_mod_cast (Fact.out : p.Prime).ne_zero
    exact Real.log_neg hpos hlt
  have hMapCompat : ∀ i : CoordinateFamily α, ∃ φ : F, ∀ g, mapValuation (w none) ((H i).δ 0 g - (H none).δ 0 g - φ * D g) ≤
      mapValuation (w none) (p : F) * mapValuation (w none) g := by
    intro i
    have hPathCompat : IsApproximateDerivation2 p (mapValuation (w none)) ((H i).δ 0) := by
      rw [← hSizeEq3 i]; exact pathApproximation_coarsen (hwa i)
    exact hU p F D (localParameter x y none) (complementaryCoordinate x y none) (residueChartPoly none) (mapValuation (w none)) ((H none).δ 0) ((H i).δ 0)
      (hLimit none).1 (hHp none) (hLimit none).2 (valuationOrder_coarsen _)
      (fun t => by rw [dim_coarsen]; exact ((hControl4 none).1 t).1) (hControl4 none).2.1 (hControl4 none).2.2
      hPathApprox4 hPathCompat (fun t => by rw [(H none).constants5, (H i).constants5])
  let S0 : DirectionalValuationSystem p (PadicAlgCl p) F D :=
    { projectedUnitValuation := mapValuation (w none)
      δ0 := (H none).δ 0
      Dir := CoordinateFamily α
      w := w
      δ := fun i => (H i).δ 0
      small := hUpper
      real2 := valuationOrder_coarsen _
      size := fun i g => by rw [dim_coarsen]; exact hsize i none g
      const := fun i c => ((hControl4 i).1 c).2
      scale := fun g => by
        obtain ⟨t, ht, hPos12⟩ := hwv none g
        refine ⟨t, coarsen_eq_of_dim_eq _ ?_ ?_⟩
        · rw [← hPos12]; simp
        · rw [ht, ((hControl4 none).1 t).1]
      value := hwr
      fin := fun g => (hsum g).1
      sum := fun g => (hsum g).2
      regular := hreg
      alpha_grade_zero_projection := hPathApprox4
      ap := hwa
      compat := hMapCompat }
  refine ⟨{ V := Unit
            finite := inferInstance
            root := ()
            S := fun _ => S0
            I := CoordinateFamily α
            z := localParameter x y
            c := fun _ => 0
            H := H
            mkLabeled := fun e => (e.2, true)
            inj := ?_
            jet_block_map_eq_top := ?_
            germ := fun e => ⟨hGauge e.2, rfl⟩
            one4 := hMain22
            two := fun _ => ⟨fun _ => none, fun _ h => absurd rfl h⟩
            conn := fun _ => Relation.ReflTransGen.refl
            unmatched_card_bound_of_mixing := hFew
            all := imported_bound_spec }, fun i => ⟨complementaryCoordinate x y i, residueChartPoly i, (hLimit i).1, hHeightAux17 i, hHp i⟩⟩
  · rintro ⟨⟨⟩, d⟩ ⟨⟨⟩, d'⟩ h
    simp only [Prod.mk.injEq, and_true] at h
    subst h
    rfl
  · intro i b hb
    cases b
    · exact absurd rfl (hb rfl)
    · exact ⟨⟨(), i⟩, rfl⟩

end curve_derivation_main

theorem curve_derivation_main : UnitDiscriminantChartDataReduction := by
  exact curve_derivation_main.main_theorem3

end ArithmeticCore.PadicCubicGrowth
