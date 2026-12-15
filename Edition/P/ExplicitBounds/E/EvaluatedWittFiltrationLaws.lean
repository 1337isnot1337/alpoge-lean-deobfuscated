/- Reading edition
Derives arithmetic and substitution laws for evaluated Witt filtrations by rescaling the
filtration and applying degree bounds for Witt vector operations.
-/

import P.ExplicitBounds.W.WittFiltrationAndChartReductionStatements
import P.ExplicitBounds.W.WeightedFiltrationEvaluation
import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt

section

noncomputable section

namespace ArithBounds.WittChartReduction

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
  {x : η → WittVector p S}

variable (p K n x) in
theorem monotone4 : Monotone (evaluatedFiltration p K n x) := fun _ _ hab =>
  Submodule.map_mono fun _ hQ => mem_weightAtMost_iff.2 fun d hd => (mem_weightAtMost_iff.1 hQ d hd).trans hab

variable (p n x) in
theorem algebraMap_mem2 (c : K) : algebraMap K S c ∈ evaluatedFiltration p K n x 0 := by
  classical
  refine ⟨MvPolynomial.C c, mem_weightAtMost_iff.2 fun d hd => ?_, by simp⟩
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hd
  obtain rfl : 0 = d := by by_contra h; simp [h] at hd
  simp [indexWeight]

variable (p K n x) in
theorem one_mem3 : (1 : S) ∈ evaluatedFiltration p K n x 0 := by
  simpa using algebraMap_mem2 p n x (1 : K)

theorem mul_mem3 {a b : ℝ} {y z : S} (hy : y ∈ evaluatedFiltration p K n x a)
    (hz : z ∈ evaluatedFiltration p K n x b) : y * z ∈ evaluatedFiltration p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, mul_mem_weightAtMost hQ hR, by simp⟩

theorem pow_mem2 {a : ℝ} {y : S} (hy : y ∈ evaluatedFiltration p K n x a) (e : ℕ) :
    y ^ e ∈ evaluatedFiltration p K n x (e * a) := by
  induction e with
  | zero => simpa using one_mem3 p K n x
  | succ e ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact mul_mem3 ih hy

theorem intCast_mul_mem (m : ℤ) {k : ℝ} {y : S} (hy : y ∈ evaluatedFiltration p K n x k) :
    (m : S) * y ∈ evaluatedFiltration p K n x k := by
  rw [← zsmul_eq_mul]
  exact zsmul_mem hy m

theorem aeval_mem3 {σ : Type} (g : σ → S) (u : σ → ℝ) (hg : ∀ v, g v ∈ evaluatedFiltration p K n x (u v))
    (P : MvPolynomial σ K) {k : ℝ} (hP : ∀ d ∈ P.support, Finsupp.weight u d ≤ k) :
    MvPolynomial.aeval g P ∈ evaluatedFiltration p K n x k :=
  ArithBounds.WeightedFiltration2.aeval_mem_filtration_of_weight_le _ (monotone4 p K n x) (one_mem3 p K n x)
    (fun _ _ _ _ => mul_mem3) u g hg P k hP

variable (p K) in
theorem X_mem_weightAtMost3 (v : CoordIndex fun _ : η => n) :
    (MvPolynomial.X v : CoordPolynomial K fun _ : η => n) ∈ weightAtMost p (fun _ : η => n) K 1 (coordWeight p v) :=
  mem_weightAtMost_iff.2 fun d hd => by
    rw [MvPolynomial.support_X, Finset.mem_singleton] at hd
    simp [hd, indexWeight, Finsupp.weight_single]

variable (K x) in
theorem coeff_mem2 (v : CoordIndex fun _ : η => n) :
    (x v.1.1).coeff v.1.2 ∈ evaluatedFiltration p K n x (coordWeight p v) :=
  ⟨MvPolynomial.X v, X_mem_weightAtMost3 p K v, by simp [ev]⟩

variable (K n x) in
theorem witt_weight_at_most_one_generator (l : η) : wittWeightAtMost p K n x 1 (x l) := fun j hj => by
  rw [one_mul]
  exact coeff_mem2 K x ⟨(l, j), hj⟩

variable (K n x) in
theorem witt_weight_at_most_zero_int_cast (m : ℤ) : wittWeightAtMost p K n x 0 (m : WittVector p S) := fun j _ => by
  rw [← map_intCast (WittVector.map (p := p) (algebraMap K S)) m, WittVector.map_coeff, zero_mul,
    zero_div]
  exact algebraMap_mem2 p n x _

variable (p K n x) in
private def rescaledEvaluatedFiltration2 : WittAuxiliary.Filtration2 S where
  F z := (evaluatedFiltration p K n x (z / (p : ℝ) ^ (n - 1))).toAddSubgroup
  one := by simpa using one_mem3 p K n x
  mul ha hb := by simpa [add_div] using mul_mem3 ha hb

private theorem witt_weight_iff_degree_bound {c : ℕ} {a : WittVector p S} (hn : 0 < n) :
    wittWeightAtMost p K n x c a ↔ WittAuxiliary.HasWittDegreeBound (rescaledEvaluatedFiltration2 p K n x) c (n - 1) a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key (j : ℕ) : (c : ℝ) * p ^ (j + 1) / p ^ n = ((c * p ^ j : ℤ) : ℝ) / p ^ (n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    field_simp
    push_cast
    ring
  refine forall_congr' fun j => ?_
  rw [key]
  exact ⟨fun h hj => h (by omega), fun h hj => h (by omega)⟩

omit [Fact p.Prime] in
private theorem wittWeightAtMost.of_pos_imp {c : ℝ} {a : WittVector p S}
    (h : 0 < n → wittWeightAtMost p K n x c a) : wittWeightAtMost p K n x c a :=
  fun j hj => h (by omega) j hj

section CharP

variable [CharP K p]

theorem wittWeightAtMost.add {c : ℕ} {a b : WittVector p S} (ha : wittWeightAtMost p K n x c a)
    (hb : wittWeightAtMost p K n x c b) : wittWeightAtMost p K n x c (a + b) :=
  .of_pos_imp fun hn => (witt_weight_iff_degree_bound hn).2
    (((witt_weight_iff_degree_bound hn).1 ha).add ((witt_weight_iff_degree_bound hn).1 hb))

theorem wittWeightAtMost.neg2 {c : ℕ} {a : WittVector p S} (ha : wittWeightAtMost p K n x c a) :
    wittWeightAtMost p K n x c (-a) :=
  .of_pos_imp fun hn => (witt_weight_iff_degree_bound hn).2 ((witt_weight_iff_degree_bound hn).1 ha).neg2

theorem wittWeightAtMost.mul {c c' : ℕ} {a b : WittVector p S} (ha : wittWeightAtMost p K n x c a)
    (hb : wittWeightAtMost p K n x c' b) : wittWeightAtMost p K n x (c + c' : ℕ) (a * b) :=
  .of_pos_imp fun hn => (witt_weight_iff_degree_bound hn).2
    ((((witt_weight_iff_degree_bound hn).1 ha).mul ((witt_weight_iff_degree_bound hn).1 hb)).of_eq2 (by push_cast; rfl))

theorem evaluated_filtration_le_of_witt_weight {η' : Type} {y : η' → WittVector p S} {c : ℕ}
    (hy : ∀ l, wittWeightAtMost p K n x c (y l)) (k : ℝ) :
    evaluatedFiltration p K n y k ≤ evaluatedFiltration p K n x (c * k) := by
  rintro _ ⟨Q, hQ, rfl⟩
  refine aeval_mem3 (fun v : CoordIndex fun _ : η' => n => (y v.1.1).coeff v.1.2)
    (fun v => c * coordWeight p v) (fun v => ?_) Q fun d hd => ?_
  · simpa [mul_div_assoc, coordWeight] using hy v.1.1 v.1.2 v.2
  · have hw : Finsupp.weight (fun v : CoordIndex fun _ : η' => n => (c : ℝ) * coordWeight p v) d =
        c * indexWeight p 1 d := by
      simp [indexWeight, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]
    rw [hw]
    exact mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 hQ d hd) c.cast_nonneg

end CharP

theorem filtration_laws : filtrationLawsStatement := fun p _ K _ _ n _ _ _ _ x =>
  ⟨monotone4 p K n x, one_mem3 p K n x, fun _ _ _ _ => mul_mem3,
    witt_weight_at_most_one_generator K n x, witt_weight_at_most_zero_int_cast K n x, fun _ _ _ ha hb => ⟨ha.add hb, ha.neg2⟩,
    fun _ _ _ _ => wittWeightAtMost.mul, fun _ _ _ k hy => evaluated_filtration_le_of_witt_weight hy k⟩

end ArithBounds.WittChartReduction
