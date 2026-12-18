/- Reading edition
Proves homogenizeToWeight is linear, multiplicative on tupleWeightAtMost, maps weight
≤ N to tupleWeightExact N, and recovers G there from dehomogenize G. Controls unit
and auxiliary weights and equates liftedWeight ≤ E with tupleWeight ≤ p^(n-1) * E.
-/

import P.ExplicitBounds.W.WeightedWittHomogenizationData

open scoped BigOperators
noncomputable section
namespace ArithBounds.WeightedHomogenization
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section
variable {ι φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k : ℕ} {hn : 0 < n}
  {τ : ι → ℝ}

omit [Fact p.Prime] in
private theorem totalWeight_single_homog (m : ℕ) :
    tupleWeight (φ := φ) (s := s) p n k τ (Finsupp.single (homogenizingCoord n hn) m) = m := by
  rw [tupleWeight, Finsupp.weight_single]
  simp [homogenizingCoord, homogVar, tupleSlotWeight]

omit [Fact p.Prime] in
private theorem totalWeight_add (a b : WittMultiIndex (fun _ : LiftedVar ι φ s => n)) :
    tupleWeight p n k τ (a + b) = tupleWeight p n k τ a + tupleWeight p n k τ b :=
  map_add _ a b

omit [Fact p.Prime] in
private theorem homogenizeWitt_eq_sum_of_subset (N : ℕ) (F : CoordPolynomial K (fun _ : LiftedVar ι φ s => n))
    {S : Finset (WittMultiIndex (fun _ : LiftedVar ι φ s => n))} (hS : F.support ⊆ S) :
    homogenizeToWeight p K n k hn τ N F = ∑ a ∈ S,
      monomial (a + Finsupp.single (homogenizingCoord n hn) (N - tupleWeight p n k τ a)) (F.coeff a) :=
  Finset.sum_subset hS fun a _ ha => by rw [notMem_support_iff.mp ha, monomial_zero]

omit [Fact p.Prime] in
theorem homogenizeWitt_add (N : ℕ) (F G : CoordPolynomial K (fun _ : LiftedVar ι φ s => n)) :
    homogenizeToWeight p K n k hn τ N (F + G) =
      homogenizeToWeight p K n k hn τ N F + homogenizeToWeight p K n k hn τ N G := by
  classical
  have hS : (F + G).support ⊆ F.support ∪ G.support := fun a ha => by
    contrapose! ha
    simp_all [Finset.mem_union, not_or]
  rw [homogenizeWitt_eq_sum_of_subset N _ hS,
    homogenizeWitt_eq_sum_of_subset N F Finset.subset_union_left,
    homogenizeWitt_eq_sum_of_subset N G Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => map_add _ _ _

omit [Fact p.Prime] in
theorem homogenizeWitt_smul (N : ℕ) (c : K) (F : CoordPolynomial K (fun _ : LiftedVar ι φ s => n)) :
    homogenizeToWeight p K n k hn τ N (c • F) = c • homogenizeToWeight p K n k hn τ N F := by
  rw [homogenizeWitt_eq_sum_of_subset N _ support_smul, homogenizeToWeight, Finset.smul_sum]
  simp only [coeff_smul, smul_monomial]

private def homogenizeLinear (N : ℕ) :
    CoordPolynomial K (fun _ : LiftedVar ι φ s => n) →ₗ[K] CoordPolynomial K (fun _ : LiftedVar ι φ s => n) where
  toFun := homogenizeToWeight p K n k hn τ N
  map_add' := homogenizeWitt_add N
  map_smul' := homogenizeWitt_smul N

omit [Fact p.Prime] in
private theorem homogenizeToWeight_sum {α : Type*} (N : ℕ) (S : Finset α)
    (f : α → CoordPolynomial K (fun _ : LiftedVar ι φ s => n)) :
    homogenizeToWeight p K n k hn τ N (∑ i ∈ S, f i) = ∑ i ∈ S, homogenizeToWeight p K n k hn τ N (f i) :=
  map_sum (homogenizeLinear (p := p) (k := k) (hn := hn) (τ := τ) N) f S

omit [Fact p.Prime] in
private theorem homogenizeToWeight_monomial (N : ℕ) (b : WittMultiIndex (fun _ : LiftedVar ι φ s => n)) (c : K) :
    homogenizeToWeight p K n k hn τ N (monomial b c) =
      monomial (b + Finsupp.single (homogenizingCoord n hn) (N - tupleWeight p n k τ b)) c := by
  classical
  rw [homogenizeWitt_eq_sum_of_subset N _ support_monomial_subset, Finset.sum_singleton]
  simp

omit [Fact p.Prime] in
private theorem homogenizeWitt_mem_restrict (N : ℕ) (F : CoordPolynomial K (fun _ : LiftedVar ι φ s => n))
    {S : Set (WittMultiIndex (fun _ : LiftedVar ι φ s => n))}
    (h : ∀ a ∈ F.support,
      a + Finsupp.single (homogenizingCoord n hn) (N - tupleWeight p n k τ a) ∈ S) :
    homogenizeToWeight p K n k hn τ N F ∈ restrictSupport K S :=
  Submodule.sum_mem _ fun a ha => (mem_restrictSupport_iff K).mpr fun x hx => by
    rw [Finset.mem_singleton.mp (support_monomial_subset (Finset.mem_coe.mp hx))]
    exact h a ha

omit [Fact p.Prime] in
private theorem totalWeight_le_of_mem {N : ℕ}
    {F : CoordPolynomial K (fun _ : LiftedVar ι φ s => n)} (hF : F ∈ tupleWeightAtMost p K n k τ N)
    {a : WittMultiIndex (fun _ : LiftedVar ι φ s => n)} (ha : a ∈ F.support) :
    tupleWeight p n k τ a ≤ N :=
  (mem_restrictSupport_iff K).mp hF (Finset.mem_coe.mpr ha)

omit [Fact p.Prime] in
theorem homogenizeWitt_mul {N N' : ℕ} {F G : CoordPolynomial K (fun _ : LiftedVar ι φ s => n)}
    (hF : F ∈ tupleWeightAtMost p K n k τ N) (hG : G ∈ tupleWeightAtMost p K n k τ N') :
    homogenizeToWeight p K n k hn τ (N + N') (F * G) =
      homogenizeToWeight p K n k hn τ N F * homogenizeToWeight p K n k hn τ N' G := by
  have hFG : F * G =
      ∑ a ∈ F.support, ∑ b ∈ G.support, monomial (a + b) (F.coeff a * G.coeff b) := by
    conv_lhs => rw [F.as_sum, G.as_sum]
    simp only [Finset.sum_mul_sum, monomial_mul_monomial]
  rw [hFG, homogenizeWitt_eq_sum_of_subset N F subset_rfl,
    homogenizeWitt_eq_sum_of_subset N' G subset_rfl, Finset.sum_mul_sum, homogenizeToWeight_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [homogenizeToWeight_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [homogenizeToWeight_monomial]
  have := totalWeight_le_of_mem hF ha
  have := totalWeight_le_of_mem hG hb
  rw [monomial_mul_monomial, totalWeight_add,
    show N + N' - (tupleWeight p n k τ a + tupleWeight p n k τ b) =
      (N - tupleWeight p n k τ a) + (N' - tupleWeight p n k τ b) by omega,
    Finsupp.single_add, add_add_add_comm]

omit [Fact p.Prime] in
theorem homogenizeWitt_one (N : ℕ) :
    homogenizeToWeight (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (homogenizingCoord n hn) ^ N := by
  rw [← C_1, C_apply, homogenizeToWeight_monomial, X_pow_eq_monomial]
  simp [tupleWeight]

omit [Fact p.Prime] in
theorem homogenizeWitt_mem_homogeneous {N : ℕ} {F : CoordPolynomial K (fun _ : LiftedVar ι φ s => n)}
    (hF : F ∈ tupleWeightAtMost p K n k τ N) :
    homogenizeToWeight p K n k hn τ N F ∈ tupleWeightExact p K n k τ N := by
  refine homogenizeWitt_mem_restrict N F fun a ha => ?_
  have := totalWeight_le_of_mem hF ha
  simp only [Set.mem_ofPred_eq, totalWeight_add, totalWeight_single_homog]
  omega

private theorem indexWeight_add_single (ω : LiftedVar ι φ s → ℝ)
    (a : WittMultiIndex (fun _ : LiftedVar ι φ s => n)) (m : ℕ) :
    indexWeight p ω (a + Finsupp.single (homogenizingCoord n hn) m) =
      indexWeight p ω a + m * (ω homogVar / (p : ℝ) ^ (n - 1)) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  have hWeightEqInvPow : coordWeight p (homogenizingCoord (ι := ι) (φ := φ) (s := s) n hn) = 1 / (p : ℝ) ^ (n - 1) := by
    simp only [coordWeight, homogenizingCoord, zero_add, pow_one, hpn]
    field_simp
  rw [indexWeight, indexWeight, map_add, Finsupp.weight_single, nsmul_eq_mul, hWeightEqInvPow, mul_one_div]
  rfl

theorem homogenizeWitt_degree_bound {N : ℕ} {F : CoordPolynomial K (fun _ : LiftedVar ι φ s => n)} {d : ℝ}
    (hF : F ∈ weightAtMost p _ K 1 d) :
    homogenizeToWeight p K n k hn τ N F ∈ weightAtMost p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) := by
  refine homogenizeWitt_mem_restrict N F fun a ha => ?_
  have h1 : indexWeight p 1 a ≤ d := (mem_restrictSupport_iff K).mp hF (Finset.mem_coe.mpr ha)
  have h2 : ((N - tupleWeight p n k τ a : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
  simp only [Set.mem_ofPred_eq, indexWeight_add_single, Pi.one_apply, mul_one_div]
  gcongr

theorem homogenizeWitt_aux_weight {N : ℕ} {F : CoordPolynomial K (fun _ : LiftedVar ι φ s => n)}
    {d : ℝ}
    (hF : F ∈ weightAtMost p _ K (auxiliaryWeight (ι := ι) (φ := φ) (s := s)) d) :
    homogenizeToWeight p K n k hn τ N F ∈ weightAtMost p _ K auxiliaryWeight d := by
  refine homogenizeWitt_mem_restrict N F fun a ha => ?_
  rw [Set.mem_ofPred_eq, indexWeight_add_single]
  simpa [auxiliaryWeight, homogVar] using
    (mem_restrictSupport_iff K).mp hF (Finset.mem_coe.mpr ha)

omit [Fact p.Prime] in
private theorem realWeight_eq_natWeight (l : LiftedVar ι φ s) :
    liftedWeight n k τ l = tupleSlotWeight n k τ l := by
  rcases l with l | _ | _ <;> simp [liftedWeight, tupleSlotWeight]

private theorem indexWeight_eq_div (a : WittMultiIndex (fun _ : LiftedVar ι φ s => n)) :
    indexWeight p (liftedWeight n k τ) a = (tupleWeight p n k τ a : ℝ) / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [indexWeight, tupleWeight, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.zero_lt_of_lt hj)]
  simp only [coordWeight, realWeight_eq_natWeight, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, hpn, pow_succ]
  field_simp
  push_cast
  ring

theorem mem_weightAtMost_iff2 (E : ℕ) (F : CoordPolynomial K (fun _ : LiftedVar ι φ s => n)) :
    F ∈ weightAtMost p _ K (liftedWeight n k τ) E ↔ F ∈ tupleWeightAtMost p K n k τ (p ^ (n - 1) * E) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  have hWeightSetEq : {a : WittMultiIndex (fun _ : LiftedVar ι φ s => n) | indexWeight p (liftedWeight n k τ) a ≤ E} =
      {a | tupleWeight p n k τ a ≤ p ^ (n - 1) * E} := by
    ext a
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, indexWeight_eq_div, div_le_iff₀ hp, mul_comm]
    exact_mod_cast Iff.rfl
  rw [weightAtMost, tupleWeightAtMost, hWeightSetEq]

omit [Fact p.Prime] in
private theorem dehomogenize_monomial (e : WittMultiIndex (fun _ : LiftedVar ι φ s => n))
    (he : e (homogenizingCoord n hn) = 0) (m : ℕ) (c : K) :
    dehomogenize K n hn (monomial (e + Finsupp.single (homogenizingCoord n hn) m) c) = monomial e c := by
  have h1 : dehomogenize K n hn (X (homogenizingCoord (ι := ι) (φ := φ) (s := s) n hn)) = 1 := by
    simp [dehomogenize]
  rw [monomial_add_single, map_mul, map_pow, h1, one_pow, mul_one, dehomogenize, aeval_monomial,
    monomial_eq, algebraMap_eq]
  congr 1
  refine Finsupp.prod_congr fun v hvMemSupport => ?_
  have : v ≠ homogenizingCoord n hn := by rintro rfl; exact Finsupp.mem_support_iff.mp hvMemSupport he
  simp [this]

omit [Fact p.Prime] in
theorem homogenize_dehomogenize {N : ℕ} {G : CoordPolynomial K (fun _ : LiftedVar ι φ s => n)}
    (hG : G ∈ tupleWeightExact p K n k τ N) :
    homogenizeToWeight p K n k hn τ N (dehomogenize K n hn G) = G := by
  classical
  conv_rhs => rw [G.as_sum]
  conv_lhs => rw [G.as_sum, map_sum, homogenizeToWeight_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hw : tupleWeight p n k τ b = N :=
    (mem_restrictSupport_iff K).mp hG (Finset.mem_coe.mpr hb)
  have hsplit := Finsupp.erase_add_single (homogenizingCoord n hn) b
  rw [← hsplit, totalWeight_add, totalWeight_single_homog] at hw
  conv_lhs => rw [← hsplit]
  rw [dehomogenize_monomial _ Finsupp.erase_same, homogenizeToWeight_monomial,
    show N - tupleWeight p n k τ (b.erase (homogenizingCoord n hn)) = b (homogenizingCoord n hn) by omega,
    hsplit]

end

end ArithBounds.WeightedHomogenization
