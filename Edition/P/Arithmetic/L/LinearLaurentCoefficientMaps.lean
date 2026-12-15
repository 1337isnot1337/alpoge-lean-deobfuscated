/- Reading edition
Defines twisted Laurent coefficients as linear maps and proves the differential of a
uniformizer is nonzero, coefficients vanish below the order, and only finitely many
negative coefficients are nonzero across places.
-/

import P.Arithmetic.F.FunctionFieldTraceProgramStatements

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open Module
open scoped Classical

namespace LocalCoefficients

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

def coeffLinearMap (hC : LaurentExpansionAxioms) (X : Frame k F) (m : ℤ) {P : Place5 k F} {z : F} (hz : P.order3 z = 1) (i : ℤ) :
    F →ₗ[k] k where
  toFun := differentialCoeff X m z P i
  map_add' f g := by
    obtain ⟨h1, -⟩ := hC k F X P z hz
    simp only [differentialCoeff, add_div]
    exact h1 i _ _
  map_smul' c f := by
    obtain ⟨-, h2, -⟩ := hC k F X P z hz
    simp only [differentialCoeff, smul_div_assoc, RingHom.id_apply, smul_eq_mul]
    exact h2 i c _

theorem coeffLinearMap_apply (hC : LaurentExpansionAxioms) (X : Frame k F) (m : ℤ) {P : Place5 k F} {z : F} (hz : P.order3 z = 1)
    (i : ℤ) (q : F) : coeffLinearMap hC X m hz i q = differentialCoeff X m z P i q := rfl

theorem differential_ne_zero_of_uniformizer (hC : LaurentExpansionAxioms) (X : Frame k F) {P : Place5 k F} {z : F} (hz : P.order3 z = 1) : X.D z ≠ 0 := by
  intro h
  obtain ⟨h1, -, hFieldEq2, hcst, -, hd, -⟩ := hC k F X P z hz
  have e0 : P.laurentCoeff z 0 (0 : F) = 0 := by
    have := h1 0 0 0
    rw [add_zero] at this
    linear_combination -this
  have e2 : P.laurentCoeff z 1 z = 1 := by
    have h3 := hFieldEq2 1 1 1
    have h4 := hcst 0 1
    simp only [zpow_one, mul_one, sub_self, map_one] at h3 h4
    rw [h3, h4]
    simp
  have e1 := hd 0 z
  rw [h, div_zero, e0] at e1
  norm_num [e2] at e1

theorem differential_coeff_monomial (hC : LaurentExpansionAxioms) (X : Frame k F) (m : ℤ) {P : Place5 k F} {z : F} (hz : P.order3 z = 1)
    (i j : ℤ) : differentialCoeff X m z P i (z ^ j * X.D z ^ m) = if i = j then 1 else 0 := by
  obtain ⟨-, -, hFieldEq2, hcst, -⟩ := hC k F X P z hz
  rw [differentialCoeff, mul_div_assoc, div_self (zpow_ne_zero m (differential_ne_zero_of_uniformizer hC X hz)), ← map_one (algebraMap k F), hFieldEq2, hcst]
  simp only [sub_eq_zero]

theorem coeff_eq_zero_below_order2 (hC : LaurentExpansionAxioms) (X : Frame k F) {P : Place5 k F} {z : F} (hz : P.order3 z = 1) (g : F)
    {l : ℤ} (hl : l < P.order3 g) : P.laurentCoeff z l g = 0 :=
  ((hC k F X P z hz).2.2.2.2.1 _ g).1 (Or.inr le_rfl) l hl

theorem coeffs_vanish_iff_orderGe (hC : LaurentExpansionAxioms) (X : Frame k F) (m : ℤ) {P : Place5 k F} {z : F} (hz : P.order3 z = 1) (i : ℤ)
    (q : F) : (∀ l < i, differentialCoeff X m z P l q = 0) ↔ P.OrderAtLeast3 (i - m * X.K P) q := by
  obtain ⟨-, -, -, -, hCData, -, -, -, hK, -⟩ := hC k F X P z hz
  rw [hK m i q]
  exact (hCData i _).symm

theorem finite_poles_of_normalized_differential (hL : FunctionFieldInputs) (hC : LaurentExpansionAxioms) (X : Frame k F) (z : Place5 k F → F)
    (hz : ∀ P : Place5 k F, P.order3 (z P) = 1) (m : ℤ) (q : F) :
    {P : Place5 k F | ¬ P.OrderAtLeast3 0 (q / X.D (z P) ^ m)}.Finite := by
  by_cases hq : q = 0
  · convert Set.finite_empty
    ext P
    simp [hq, Place5.OrderAtLeast3]
  refine ((hL.finiteSupport2 k F q hq).union X.K.support.finite_toSet).subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq] at hP
  rw [← (hC k F X P (z P) (hz P)).2.2.2.2.2.2.2.2.1 m 0 q] at hP
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, Finsupp.mem_support_iff, not_or,
    not_not] at hc
  exact hP (Or.inr (by rw [hc.1, hc.2]; simp))

theorem coeff_support_finite (hL : FunctionFieldInputs) (hC : LaurentExpansionAxioms) (X : Frame k F) (z : Place5 k F → F)
    (hz : ∀ P : Place5 k F, P.order3 (z P) = 1) (m : ℤ) (q : F) :
    (Function.support fun x : Place5 k F × ℕ => differentialCoeff X m (z x.1) x.1 (negativeSucc x.2) q).Finite := by
  have hB := finite_poles_of_normalized_differential hL hC X z hz m q
  refine (hB.prod (Set.finite_Iio
    (∑ P ∈ hB.toFinset, (-(P.order3 (q / X.D (z P) ^ m))).toNat))).subset fun x hx => ?_
  obtain ⟨P, j⟩ := x
  simp only [Function.mem_support, differentialCoeff] at hx
  have hNotTail : ¬ P.OrderAtLeast3 0 (q / X.D (z P) ^ m) := fun h =>
    hx ((((hC k F X P (z P) (hz P)).2.2.2.2.1 0 _).1 h) _ (by simp only [negativeSucc]; omega))
  refine Set.mem_prod.2 ⟨hNotTail, ?_⟩
  have h1 : (-(P.order3 (q / X.D (z P) ^ m))).toNat ≤
      ∑ P ∈ hB.toFinset, (-(P.order3 (q / X.D (z P) ^ m))).toNat :=
    Finset.single_le_sum (f := fun P => (-(P.order3 (q / X.D (z P) ^ m))).toNat) (fun _ _ => Nat.zero_le _)
      (hB.mem_toFinset.2 hNotTail)
  have h2 := Int.self_le_toNat (-(P.order3 (q / X.D (z P) ^ m)))
  rw [Set.mem_Iio]
  by_contra hj
  exact hx (coeff_eq_zero_below_order2 hC X (hz P) _ (by simp only [negativeSucc]; omega))

theorem differential_coeff_principal_part_sum (hC : LaurentExpansionAxioms) (X : Frame k F) (m : ℤ) {P : Place5 k F} {z : F} (hz : P.order3 z = 1)
    (J : Finset ℕ) (w : ℕ → k) (j : ℕ) (hw : j ∉ J → w j = 0) :
    differentialCoeff X m z P (negativeSucc j) (∑ j' ∈ J, w j' • (z ^ negativeSucc j' * X.D z ^ m)) = w j := by
  rw [← coeffLinearMap_apply hC X m hz, map_sum]
  simp only [map_smul, coeffLinearMap_apply, differential_coeff_monomial hC X m hz, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hinj : ∀ j' : ℕ, negativeSucc j = negativeSucc j' ↔ j' = j := by
    intro j'
    simp only [negativeSucc]
    constructor <;> intro h <;> omega
  simp only [hinj, Finset.sum_ite_eq']
  split_ifs with hj
  · rfl
  · exact (hw hj).symm

theorem approx (hL : FunctionFieldInputs) (hC : LaurentExpansionAxioms) (X : Frame k F) (n : ℤ) (z : Place5 k F → F)
    (hz : ∀ P : Place5 k F, P.order3 (z P) = 1) (Q : Place5 k F) (v : Place5 k F × ℕ →₀ k) :
    ∃ q, ∀ y : Place5 k F × ℕ, y.1 ≠ Q → differentialCoeff X n (z y.1) y.1 (negativeSucc y.2) q = v y := by
  obtain ⟨q, hqMem, hqSpec⟩ := hL.weightEnergy k F ((v.support.image Prod.fst ∪ X.K.support).erase Q) Q
    (fun P => ∑ j ∈ v.support.image Prod.snd, v (P, j) • (z P ^ negativeSucc j * X.D (z P) ^ n))
    (fun P => -(n * X.K P)) (Finset.notMem_erase Q _)
  refine ⟨q, fun y hPQ => ?_⟩
  obtain ⟨P, j⟩ := y
  have hw : ∀ j', j' ∉ v.support.image Prod.snd → v (P, j') = 0 := fun j' hj => by
    by_contra hWitness
    exact hj (Finset.mem_image.2 ⟨(P, j'), Finsupp.mem_support_iff.2 hWitness, rfl⟩)
  by_cases hS : P ∈ (v.support.image Prod.fst ∪ X.K.support).erase Q
  · have h1 := (coeffs_vanish_iff_orderGe hC X n (hz P) 0
      (q - ∑ j ∈ v.support.image Prod.snd, v (P, j) • (z P ^ negativeSucc j * X.D (z P) ^ n))).2
      (by simpa using hqMem P hS) (negativeSucc j) (by simp only [negativeSucc]; omega)
    rw [← coeffLinearMap_apply hC X n (hz P), map_sub] at h1
    simp only [coeffLinearMap_apply] at h1
    rw [differential_coeff_principal_part_sum hC X n (hz P) _ _ j (hw j), sub_eq_zero] at h1
    exact h1
  · have hS' := by simpa only [Finset.mem_erase, Finset.mem_union, not_and, not_or] using hS
    obtain ⟨hA, hKs⟩ := hS' hPQ
    have hK : X.K P = 0 := by simpa using hKs
    have hWitness : v (P, j) = 0 := by
      by_contra hWitness
      exact hA (Finset.mem_image.2 ⟨(P, j), Finsupp.mem_support_iff.2 hWitness, rfl⟩)
    have h2 := (coeffs_vanish_iff_orderGe hC X n (hz P) 0 q).2 (by rw [hK]; simpa using hqSpec P hS hPQ) (negativeSucc j)
      (by simp only [negativeSucc]; omega)
    rw [h2, hWitness]
