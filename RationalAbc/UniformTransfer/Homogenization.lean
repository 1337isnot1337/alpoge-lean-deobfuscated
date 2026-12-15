import RationalAbc.Auxiliary.Divisibility
import RationalAbc.Membership.Weights
import RationalAbc.UniformTransfer.Descent

/-!
# Homogenizing in the extended coordinates

Let p be prime, K a field and 0 < n. Homogenization to weighted degree N
is additive and K-linear (`homogenizeWitt_add`, `homogenizeWitt_smul`).
It sends 1 to the N-th power of the homogenizing coordinate
(`homogenizeWitt_one`). For F of weighted degree at most N and G at most
N', the homogenization of F G to degree N + N' is the product of the
homogenizations of F to N and G to N' (`homogenizeWitt_mul`). It sends a
polynomial of weighted degree at most N to a homogeneous polynomial of degree
N (`homogenizeWitt_mem_homogeneous`). It raises the unit weight by at most
N / p^(n-1) (`homogenizeWitt_degree_bound`) and does not raise the
factor-coordinate weight (`homogenizeWitt_aux_weight`). A polynomial has
weight at most E ∈ ℕ for the coordinate weights exactly when its weighted
degree is at most p^(n-1) E (`mem_weightAtMost_iff_weightedDegree`).
Homogenizing after setting the homogenizing coordinate to one recovers
any weighted-homogeneous polynomial of degree N (`homogenize_dehomogenize`).
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support RationalAbcReading.WeightedPoint
open RationalAbcReading.Membership

noncomputable section

namespace RationalAbcReading.UniformTransfer

section
variable {ι φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k : ℕ} {hn : 0 < n}
  {τ : ι → ℝ}

-- Project 11 · P.M05615 · lines 12–16
omit [Fact p.Prime] in
private theorem totalWeight_single_homog (m : ℕ) :
    weightedDegree (φ := φ) (s := s) p n k τ (Finsupp.single (homogenizingCoordinate n hn) m) = m := by
  rw [weightedDegree, Finsupp.weight_single]
  simp [homogenizingCoordinate, homogenizingVariable, coordinateDegrees]

-- Project 11 · P.M05615 · lines 18–21
omit [Fact p.Prime] in
private theorem totalWeight_add (a b : WittMultiIndex (fun _ : ExtendedVariables ι φ s => n)) :
    weightedDegree p n k τ (a + b) = weightedDegree p n k τ a + weightedDegree p n k τ b :=
  map_add _ a b

-- Project 11 · P.M05615 · lines 23–28
omit [Fact p.Prime] in
private theorem homogenizeWitt_eq_sum_of_subset (N : ℕ) (F : WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n))
    {S : Finset (WittMultiIndex (fun _ : ExtendedVariables ι φ s => n))} (hS : F.support ⊆ S) :
    homogenizeToDegree p K n k hn τ N F = ∑ a ∈ S,
      monomial (a + Finsupp.single (homogenizingCoordinate n hn) (N - weightedDegree p n k τ a)) (F.coeff a) :=
  Finset.sum_subset hS fun a _ ha => by rw [notMem_support_iff.mp ha, monomial_zero]

-- Project 11 · P.M05615 · lines 30–41
omit [Fact p.Prime] in
theorem homogenizeWitt_add (N : ℕ) (F G : WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n)) :
    homogenizeToDegree p K n k hn τ N (F + G) =
      homogenizeToDegree p K n k hn τ N F + homogenizeToDegree p K n k hn τ N G := by
  classical
  have hS : (F + G).support ⊆ F.support ∪ G.support := fun a ha => by
    contrapose! ha
    simp_all [Finset.mem_union, not_or]
  rw [homogenizeWitt_eq_sum_of_subset N _ hS,
    homogenizeWitt_eq_sum_of_subset N F Finset.subset_union_left,
    homogenizeWitt_eq_sum_of_subset N G Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => map_add _ _ _

-- Project 11 · P.M05615 · lines 43–47
omit [Fact p.Prime] in
theorem homogenizeWitt_smul (N : ℕ) (c : K) (F : WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n)) :
    homogenizeToDegree p K n k hn τ N (c • F) = c • homogenizeToDegree p K n k hn τ N F := by
  rw [homogenizeWitt_eq_sum_of_subset N _ support_smul, homogenizeToDegree, Finset.smul_sum]
  simp only [coeff_smul, smul_monomial]

-- Project 11 · P.M05615 · lines 49–53
private def homogenizeLinear (N : ℕ) :
    WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n) →ₗ[K] WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n) where
  toFun := homogenizeToDegree p K n k hn τ N
  map_add' := homogenizeWitt_add N
  map_smul' := homogenizeWitt_smul N

-- Project 11 · P.M05615 · lines 55–59
omit [Fact p.Prime] in
private theorem homogenizeToWeight_sum {α : Type*} (N : ℕ) (S : Finset α)
    (f : α → WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n)) :
    homogenizeToDegree p K n k hn τ N (∑ i ∈ S, f i) = ∑ i ∈ S, homogenizeToDegree p K n k hn τ N (f i) :=
  map_sum (homogenizeLinear (p := p) (k := k) (hn := hn) (τ := τ) N) f S

-- Project 11 · P.M05615 · lines 61–67
omit [Fact p.Prime] in
private theorem homogenizeToWeight_monomial (N : ℕ) (b : WittMultiIndex (fun _ : ExtendedVariables ι φ s => n)) (c : K) :
    homogenizeToDegree p K n k hn τ N (monomial b c) =
      monomial (b + Finsupp.single (homogenizingCoordinate n hn) (N - weightedDegree p n k τ b)) c := by
  classical
  rw [homogenizeWitt_eq_sum_of_subset N _ support_monomial_subset, Finset.sum_singleton]
  simp

-- Project 11 · P.M05615 · lines 69–77
omit [Fact p.Prime] in
private theorem homogenizeWitt_mem_restrict (N : ℕ) (F : WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n))
    {S : Set (WittMultiIndex (fun _ : ExtendedVariables ι φ s => n))}
    (h : ∀ a ∈ F.support,
      a + Finsupp.single (homogenizingCoordinate n hn) (N - weightedDegree p n k τ a) ∈ S) :
    homogenizeToDegree p K n k hn τ N F ∈ restrictSupport K S :=
  Submodule.sum_mem _ fun a ha => (mem_restrictSupport_iff K).mpr fun x hx => by
    rw [Finset.mem_singleton.mp (support_monomial_subset (Finset.mem_coe.mp hx))]
    exact h a ha

-- Project 11 · P.M05615 · lines 79–84
omit [Fact p.Prime] in
private theorem totalWeight_le_of_mem {N : ℕ}
    {F : WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n)} (hF : F ∈ weightedDegreeAtMost p K n k τ N)
    {a : WittMultiIndex (fun _ : ExtendedVariables ι φ s => n)} (ha : a ∈ F.support) :
    weightedDegree p n k τ a ≤ N :=
  (mem_restrictSupport_iff K).mp hF (Finset.mem_coe.mpr ha)

-- Project 11 · P.M05615 · lines 86–106
omit [Fact p.Prime] in
theorem homogenizeWitt_mul {N N' : ℕ} {F G : WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n)}
    (hF : F ∈ weightedDegreeAtMost p K n k τ N) (hG : G ∈ weightedDegreeAtMost p K n k τ N') :
    homogenizeToDegree p K n k hn τ (N + N') (F * G) =
      homogenizeToDegree p K n k hn τ N F * homogenizeToDegree p K n k hn τ N' G := by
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
    show N + N' - (weightedDegree p n k τ a + weightedDegree p n k τ b) =
      (N - weightedDegree p n k τ a) + (N' - weightedDegree p n k τ b) by omega,
    Finsupp.single_add, add_add_add_comm]

-- Project 11 · P.M05615 · lines 108–112
omit [Fact p.Prime] in
theorem homogenizeWitt_one (N : ℕ) :
    homogenizeToDegree (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (homogenizingCoordinate n hn) ^ N := by
  rw [← C_1, C_apply, homogenizeToWeight_monomial, X_pow_eq_monomial]
  simp [weightedDegree]

-- Project 11 · P.M05615 · lines 114–121
omit [Fact p.Prime] in
theorem homogenizeWitt_mem_homogeneous {N : ℕ} {F : WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n)}
    (hF : F ∈ weightedDegreeAtMost p K n k τ N) :
    homogenizeToDegree p K n k hn τ N F ∈ weightedDegreeExact p K n k τ N := by
  refine homogenizeWitt_mem_restrict N F fun a ha => ?_
  have := totalWeight_le_of_mem hF ha
  simp only [Set.mem_ofPred_eq, totalWeight_add, totalWeight_single_homog]
  omega

-- Project 11 · P.M05615 · lines 123–133
private theorem indexWeight_add_single (ω : ExtendedVariables ι φ s → ℝ)
    (a : WittMultiIndex (fun _ : ExtendedVariables ι φ s => n)) (m : ℕ) :
    indexWeight p ω (a + Finsupp.single (homogenizingCoordinate n hn) m) =
      indexWeight p ω a + m * (ω homogenizingVariable / (p : ℝ) ^ (n - 1)) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  have hWeightEqInvPow : coordWeight p (homogenizingCoordinate (ι := ι) (φ := φ) (s := s) n hn) = 1 / (p : ℝ) ^ (n - 1) := by
    simp only [coordWeight, homogenizingCoordinate, zero_add, pow_one, hpn]
    field_simp
  rw [indexWeight, indexWeight, map_add, Finsupp.weight_single, nsmul_eq_mul, hWeightEqInvPow, mul_one_div]
  rfl

-- Project 11 · P.M05615 · lines 135–142
theorem homogenizeWitt_degree_bound {N : ℕ} {F : WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n)} {d : ℝ}
    (hF : F ∈ weightAtMost p _ K 1 d) :
    homogenizeToDegree p K n k hn τ N F ∈ weightAtMost p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) := by
  refine homogenizeWitt_mem_restrict N F fun a ha => ?_
  have h1 : indexWeight p 1 a ≤ d := (mem_restrictSupport_iff K).mp hF (Finset.mem_coe.mpr ha)
  have h2 : ((N - weightedDegree p n k τ a : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
  simp only [Set.mem_ofPred_eq, indexWeight_add_single, Pi.one_apply, mul_one_div]
  gcongr

-- Project 11 · P.M05615 · lines 144–151
theorem homogenizeWitt_aux_weight {N : ℕ} {F : WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n)}
    {d : ℝ}
    (hF : F ∈ weightAtMost p _ K (factorCoordinateWeight (ι := ι) (φ := φ) (s := s)) d) :
    homogenizeToDegree p K n k hn τ N F ∈ weightAtMost p _ K factorCoordinateWeight d := by
  refine homogenizeWitt_mem_restrict N F fun a ha => ?_
  rw [Set.mem_ofPred_eq, indexWeight_add_single]
  simpa [factorCoordinateWeight, homogenizingVariable] using
    (mem_restrictSupport_iff K).mp hF (Finset.mem_coe.mpr ha)

-- Project 11 · P.M05615 · lines 153–156
omit [Fact p.Prime] in
private theorem realWeight_eq_natWeight (l : ExtendedVariables ι φ s) :
    coordinateWeights n k τ l = coordinateDegrees n k τ l := by
  rcases l with l | _ | _ <;> simp [coordinateWeights, coordinateDegrees]

-- Project 11 · P.M05615 · lines 158–169
private theorem indexWeight_eq_div (a : WittMultiIndex (fun _ : ExtendedVariables ι φ s => n)) :
    indexWeight p (coordinateWeights n k τ) a = (weightedDegree p n k τ a : ℝ) / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [indexWeight, weightedDegree, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.zero_lt_of_lt hj)]
  simp only [coordWeight, realWeight_eq_natWeight, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, hpn, pow_succ]
  field_simp
  push_cast
  ring

-- Project 11 · P.M05615 · lines 171–181
theorem mem_weightAtMost_iff_weightedDegree (E : ℕ) (F : WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n)) :
    F ∈ weightAtMost p _ K (coordinateWeights n k τ) E ↔ F ∈ weightedDegreeAtMost p K n k τ (p ^ (n - 1) * E) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  have hWeightSetEq : {a : WittMultiIndex (fun _ : ExtendedVariables ι φ s => n) | indexWeight p (coordinateWeights n k τ) a ≤ E} =
      {a | weightedDegree p n k τ a ≤ p ^ (n - 1) * E} := by
    ext a
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, indexWeight_eq_div, div_le_iff₀ hp, mul_comm]
    exact_mod_cast Iff.rfl
  rw [weightAtMost, weightedDegreeAtMost, hWeightSetEq]

-- Project 11 · P.M05615 · lines 183–194
omit [Fact p.Prime] in
private theorem dehomogenize_monomial (e : WittMultiIndex (fun _ : ExtendedVariables ι φ s => n))
    (he : e (homogenizingCoordinate n hn) = 0) (m : ℕ) (c : K) :
    dehomogenize K n hn (monomial (e + Finsupp.single (homogenizingCoordinate n hn) m) c) = monomial e c := by
  have h1 : dehomogenize K n hn (X (homogenizingCoordinate (ι := ι) (φ := φ) (s := s) n hn)) = 1 := by
    simp [dehomogenize]
  rw [monomial_add_single, map_mul, map_pow, h1, one_pow, mul_one, dehomogenize, aeval_monomial,
    monomial_eq, algebraMap_eq]
  congr 1
  refine Finsupp.prod_congr fun v hvMemSupport => ?_
  have : v ≠ homogenizingCoordinate n hn := by rintro rfl; exact Finsupp.mem_support_iff.mp hvMemSupport he
  simp [this]

-- Project 11 · P.M05615 · lines 196–211
omit [Fact p.Prime] in
theorem homogenize_dehomogenize {N : ℕ} {G : WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n)}
    (hG : G ∈ weightedDegreeExact p K n k τ N) :
    homogenizeToDegree p K n k hn τ N (dehomogenize K n hn G) = G := by
  classical
  conv_rhs => rw [G.as_sum]
  conv_lhs => rw [G.as_sum, map_sum, homogenizeToWeight_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hw : weightedDegree p n k τ b = N :=
    (mem_restrictSupport_iff K).mp hG (Finset.mem_coe.mpr hb)
  have hsplit := Finsupp.erase_add_single (homogenizingCoordinate n hn) b
  rw [← hsplit, totalWeight_add, totalWeight_single_homog] at hw
  conv_lhs => rw [← hsplit]
  rw [dehomogenize_monomial _ Finsupp.erase_same, homogenizeToWeight_monomial,
    show N - weightedDegree p n k τ (b.erase (homogenizingCoordinate n hn)) = b (homogenizingCoordinate n hn) by omega,
    hsplit]

end

end RationalAbcReading.UniformTransfer
