/- Reading edition
Combines coefficient and exact weight filtrations to bound Witt product coordinates by
products of evaluated homogeneous submodules and bounded weight submodules.
-/

import P.ExplicitBounds.W.WittGeometricFactorWeightEstimates

open scoped BigOperators
noncomputable section

namespace ArithBounds.WittRegularity

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section TechnicalResults

variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

private theorem C_mem_exactWeight_zero (ω : ι → ℝ) (x : K) : (C x : CoordPolynomial K dep) ∈ exactWeight p dep K ω 0 :=
  mem_exactWeight_iff.2 fun a ha => by
    rw [eq_zero_of_mem_const_support ha]
    simp [indexWeight]

private theorem variable_mem_exact_weight [Nontrivial K] (v : CoordIndex dep) :
    (X v : CoordPolynomial K dep) ∈ exactWeight p dep K 1 (coordWeight p v) :=
  mem_exactWeight_iff.2 fun a ha => by
    classical
    rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
    subst ha
    simp [indexWeight, Finsupp.weight_single]

private theorem variable_coeff_weight_le_zero {σ : Type} (ω : ι → ℝ) (v : σ) (a : σ →₀ ℕ) :
    (X v : MvPolynomial σ (CoordPolynomial K dep)).coeff a ∈ weightAtMost p dep K ω 0 := by
  classical
  rw [MvPolynomial.coeff_X]
  split_ifs
  · exact one_mem_weight_at_most le_rfl
  · exact zero_mem _

variable (p K dep) in
private def coeffWeightAtMost (σ : Type) (ω : ι → ℝ) (t : ℝ) :
    AddSubgroup (MvPolynomial σ (CoordPolynomial K dep)) where
  carrier := {P | ∀ a, P.coeff a ∈ weightAtMost p dep K ω t}
  add_mem' hP hQ a := by simpa using add_mem (hP a) (hQ a)
  zero_mem' a := by simp
  neg_mem' hP a := by simpa using neg_mem (hP a)

omit [Fact p.Prime] in
private theorem mem_coeff_weight_at_most_iff {σ : Type} {ω : ι → ℝ} {t : ℝ} {P : MvPolynomial σ (CoordPolynomial K dep)} :
    P ∈ coeffWeightAtMost p K dep σ ω t ↔ ∀ a, P.coeff a ∈ weightAtMost p dep K ω t := Iff.rfl

variable (p K dep) in
private def coeffWeightFiltration (σ : Type) (ω : ι → ℝ) (c : ℝ) :
    WittAuxiliary.Filtration2 (MvPolynomial σ (CoordPolynomial K dep)) where
  F k := coeffWeightAtMost p K dep σ ω (c * k)
  one := mem_coeff_weight_at_most_iff.2 fun a => by
    classical
    rw [← MvPolynomial.C_1, MvPolynomial.coeff_C]
    split_ifs
    · simpa using one_mem_weight_at_most (p := p) (K := K) (dep := dep) (ω := ω) le_rfl
    · exact zero_mem _
  mul := by
    classical
    intro x y P Q hP hQ
    refine mem_coeff_weight_at_most_iff.2 fun a => ?_
    rw [MvPolynomial.coeff_mul]
    refine sum_mem fun b _ => ?_
    have h := mul_mem_weightAtMost (mem_coeff_weight_at_most_iff.1 hP b.1) (mem_coeff_weight_at_most_iff.1 hQ b.2)
    rwa [← mul_add, ← Int.cast_add] at h

variable (p) in
private def exactWeightFiltration2 (R : Type) [CommRing R] (dep : ι → ℕ) (c : ℝ) :
    WittAuxiliary.Filtration2 (CoordPolynomial R dep) where
  F k := (exactWeight p dep R 1 (c * k)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup, Int.cast_zero, mul_zero, ← MvPolynomial.C_1]
    exact C_mem_exactWeight_zero 1 1
  mul hP hQ := by
    have h := weightedHomog_mul_mem ((Submodule.mem_toAddSubgroup _).1 hP) ((Submodule.mem_toAddSubgroup _).1 hQ)
    rwa [Submodule.mem_toAddSubgroup, Int.cast_add, mul_add]

private theorem mem_exact_weight_filtration_iff {R : Type} [CommRing R] {c : ℝ} {k : ℤ} {P : CoordPolynomial R dep} :
    P ∈ (exactWeightFiltration2 p R dep c).F k ↔ P ∈ exactWeight p dep R 1 (c * k) :=
  Submodule.mem_toAddSubgroup _

end TechnicalResults

section Universal

variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ}

private theorem witt_variables_coeff_degree_zero (N m : ℕ) (ω : ι → ℝ) (c : ℝ) (i : κ) :
    WittAuxiliary.HasWittDegreeBound (coeffWeightFiltration p K dep (CoordIndex fun _ : κ => N) ω c) 0 m
      (wittVariables p (fun _ : κ => N) (CoordPolynomial K dep) i) := by
  classical
  intro k _
  refine mem_coeff_weight_at_most_iff.2 fun a => ?_
  simp only [wittVariables, WittVector.coeff_mk]
  split_ifs
  · simpa using variable_coeff_weight_le_zero (p := p) (K := K) (dep := dep) ω _ a
  · simp

private theorem witt_variables_exact_degree_one [Nontrivial K] (N m : ℕ) (i : κ) :
    WittAuxiliary.HasWittDegreeBound (exactWeightFiltration2 p K (fun _ : κ => N) ((p : ℝ) / (p : ℝ) ^ N)) 1 m
      (wittVariables p (fun _ : κ => N) K i) := by
  intro k _
  rw [mem_exact_weight_filtration_iff]
  simp only [wittVariables, WittVector.coeff_mk]
  split_ifs with h
  · have e : coordWeight (dep := fun _ : κ => N) p ⟨(i, k), h⟩ =
        (p : ℝ) / (p : ℝ) ^ N * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) := by
      simp only [coordWeight]
      push_cast
      ring
    rw [← e]
    exact variable_mem_exact_weight _
  · exact zero_mem _

private theorem map_constant_exact_degree_zero {R : Type} [CommRing R] (m : ℕ) (c : ℝ)
    (Z : WittVector p R) :
    WittAuxiliary.HasWittDegreeBound (exactWeightFiltration2 p R dep c) 0 m (WittVector.map (C : R →+* CoordPolynomial R dep) Z) := by
  intro k _
  rw [mem_exact_weight_filtration_iff, WittVector.map_coeff]
  simpa using C_mem_exactWeight_zero (p := p) (dep := dep) 1 (Z.coeff k)

end Universal

section Evaluation

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type}

private theorem map_constant_coeff_degree_one (m : ℕ) (σ : Type) (ω : ι → ℝ) (γ : ℝ)
    (Z : WittVector p (Construction6.TruncWittPoly K (m + 1) ι))
    (hDataZ : ∀ k < m + 1, Z.coeff k ∈ weightAtMost p _ K ω (γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)))) :
    WittAuxiliary.HasWittDegreeBound
      (coeffWeightFiltration p K (fun _ : ι => m + 1) σ ω (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)))) 1 m
      (WittVector.map (C : Construction6.TruncWittPoly K (m + 1) ι →+* MvPolynomial σ
          (Construction6.TruncWittPoly K (m + 1) ι)) Z) := by
  classical
  intro k hk
  refine mem_coeff_weight_at_most_iff.2 fun a => ?_
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs
  · convert hDataZ k (by omega) using 2
    push_cast
    ring
  · exact zero_mem _

private theorem eval_mem_exact_mul_weight {n : ℕ} (r : CoordinateFamily p κ (Construction6.TruncWittPoly K n ι))
    (ω : ι → ℝ) (w γ : ℝ) (P : CoordPolynomial (Construction6.TruncWittPoly K n ι) fun _ : κ => n)
    (h1 : ∀ a, P.coeff a ∈ weightAtMost p (fun _ : ι => n) K ω γ)
    (h2 : P ∈ exactWeight p (fun _ : κ => n) (Construction6.TruncWittPoly K n ι) 1 w) :
    MvPolynomial.eval (fun v : CoordIndex (fun _ : κ => n) => (r v.1.1).coeff v.1.2) P ∈
      evaluatedExactWeight p K n w r * weightAtMost p _ K ω γ := by
  classical
  rw [MvPolynomial.eval_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mul_comm (P.coeff a)]
  refine Submodule.mul_mem_mul ⟨monomial a 1, mem_exactWeight_iff.2 fun b hb => ?_, ?_⟩ (h1 a)
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact mem_exactWeight_iff.1 h2 a ha
  · change MvPolynomial.aeval (fun v : CoordIndex (fun _ : κ => n) => (r v.1.1).coeff v.1.2)
      (monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

private theorem coeff_mul_eq_eval_wittVariables {m : ℕ} (r : CoordinateFamily p κ (Construction6.TruncWittPoly K (m + 1) ι)) (i : κ)
    (Z : WittVector p (Construction6.TruncWittPoly K (m + 1) ι)) {j : ℕ} (hj : j ≤ m) :
    (r i * Z).coeff j =
      MvPolynomial.eval (fun v : CoordIndex (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
        ((wittVariables p (fun _ : κ => m + 1) (Construction6.TruncWittPoly K (m + 1) ι) i *
          WittVector.map (C : Construction6.TruncWittPoly K (m + 1) ι →+*
            CoordPolynomial (Construction6.TruncWittPoly K (m + 1) ι) fun _ : κ => m + 1) Z).coeff
            j) := by
  set e := MvPolynomial.eval fun v : CoordIndex (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2
  rw [← WittVector.map_coeff, map_mul]
  have hDataZ : WittVector.map e (WittVector.map C Z) = Z := by
    ext k
    simp [e, WittVector.map_coeff]
  have hY : ∀ k ≤ m, (r i).coeff k =
      (WittVector.map e
        (wittVariables p (fun _ : κ => m + 1) (Construction6.TruncWittPoly K (m + 1) ι) i)).coeff k := by
    intro k hk
    have hk' : k < m + 1 := by omega
    rw [WittVector.map_coeff]
    change (r i).coeff k = e (if h : k < m + 1 then
      (X (⟨(i, k), h⟩ : CoordIndex fun _ : κ => m + 1) :
        CoordPolynomial (Construction6.TruncWittPoly K (m + 1) ι) fun _ : κ => m + 1) else 0)
    simp only [hk', ↓reduceDIte]
    exact (MvPolynomial.eval_X (f := fun v : CoordIndex (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (⟨(i, k), hk'⟩ : CoordIndex fun _ : κ => m + 1)).symm
  rw [hDataZ]
  refine WittAuxiliary.truncate_eq_iff_coeff.1 ?_ j hj
  rw [map_mul, map_mul, WittAuxiliary.truncate_eq_iff_coeff.2 hY]

end Evaluation

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

omit [CharP K p] in
theorem witt_mul_coeff_mem_exact_mul_weight {ι κ : Type}
    (r : CoordinateFamily p κ (Construction6.TruncWittPoly K n ι)) (i : κ)
    {Z : WittVector p (Construction6.TruncWittPoly K n ι)} {ω : ι → ℝ} {γ : ℝ}
    (hDataZ : ∀ j < n, Z.coeff j ∈ weightAtMost p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)))
    {j : ℕ} (hj : j < n) :
    (r i * Z).coeff j ∈ evaluatedExactWeight p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) r *
      weightAtMost p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have h1 := (witt_variables_coeff_degree_zero (p := p) (K := K) (dep := fun _ : ι => m + 1) (m + 1)
    m ω (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (map_constant_coeff_degree_one m (CoordIndex fun _ : κ => m + 1) ω γ Z hDataZ) j hj'
  have h2 := (witt_variables_exact_degree_one (p := p) (K := Construction6.TruncWittPoly K (m + 1) ι)
      (m + 1) m i).mul
    (map_constant_exact_degree_zero (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1)) Z)
    j hj'
  rw [coeff_mul_eq_eval_wittVariables r i Z hj']
  refine eval_mem_exact_mul_weight r ω _ _ _ (fun a => ?_) ?_
  · convert mem_coeff_weight_at_most_iff.1 h1 a using 2
    push_cast
    ring
  · convert mem_exact_weight_filtration_iff.1 h2 using 2
    push_cast
    ring

theorem direction_coeff_mem_relation_product {α β : Type}
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) {c : ℕ}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) (l : β) {j : ℕ}
    (hj : j < n) :
    (denominatorCorrection p K n den num (.inr l)).coeff j ∈
      evaluatedExactWeight p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) (Construction6.clearedFractionVector p K n den num)
          *
        weightAtMost p _ K 1 (((n : ℝ) - 1) * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  have hD : ∀ j < n, (denominatorWittVector p K n (β := β) den).coeff j ∈
      weightAtMost p _ K (1 : α ⊕ β → ℝ) ((c : ℝ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := fun j hj => by
    simpa using denominator_coeff_weight_le (n := n) (β := β) den (τ := 1) hden zero_le_one
      (fun _ => ⟨zero_le_one, le_rfl⟩) hj
  exact witt_mul_coeff_mem_exact_mul_weight _ _
    (fun j hj => neg_geometric_factor_coeff_weight_le hD hj) hj

end ArithBounds.WittRegularity
