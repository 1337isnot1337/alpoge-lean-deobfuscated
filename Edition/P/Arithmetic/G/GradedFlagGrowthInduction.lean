/- Reading edition
Bounds section dimension growth under adding a point, then shows growth functions persist
under adding points by induction over effective divisors, deriving the graded flag
statement.
-/

import P.Arithmetic.H.HeightInequalityFramework
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Height

open Module Conjugation
open scoped Classical

namespace GradedFlagProof

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem degree_single_one3 (x : Place5 k F) : Divisor2.indexWeight (Finsupp.single x (1 : ℤ) : Divisor2 k F) = 1 := by
  unfold Divisor2.indexWeight
  rw [Finsupp.sum_single_index rfl]

theorem degree_nonneg_of_effective2 {E : Divisor2 k F} (hE : 0 ≤ E) : 0 ≤ E.indexWeight :=
  Finsupp.sum_nonneg fun x _ => hE x

variable [IsCurveFunctionField k F]

theorem finrank_sections_le_sub_single_add_one (hC : FunctionFieldInputs) (Φ : Frame k F) (D : Divisor2 k F) (x : Place5 k F) :
    finrank k (riemannRochSpace2 k D) ≤ finrank k (riemannRochSpace2 k (D - Finsupp.single x 1)) + 1 := by
  have h1 := hC.degreeMul k F Φ D
  have h2 := hC.degreeMul k F Φ (D - Finsupp.single x 1)
  have hd : Divisor2.indexWeight (D - Finsupp.single x 1) = D.indexWeight - 1 := by rw [Divisor2.degree_sub, degree_single_one3]
  have hle : riemannRochSpace2 k (Φ.K - D) ≤ riemannRochSpace2 k (Φ.K - (D - Finsupp.single x 1)) := by
    apply riemann_roch_space_mono (k := k) (F := F) hC.spaceMono
    intro P
    simp only [Finsupp.coe_sub, Pi.sub_apply]
    have : 0 ≤ (Finsupp.single x (1 : ℤ)) P := Finsupp.single_nonneg.mpr zero_le_one P
    omega
  have := hC.finiteDim k F (Φ.K - (D - Finsupp.single x 1))
  have hm := Submodule.finrank_mono hle
  omega

end

section Family
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] {t : Ω}

def Good (C : WeightedCopyFamily L F t) (η : ℝ) (E : Divisor2 Ω F) : Prop :=
  ∃ (c : ℝ) (n₀ : ℤ), 0 ≤ c ∧ 2 ≤ n₀ ∧ ∀ n ≥ n₀, n * E.indexWeight * η - c ≤ vanishingSpaceDegree C n 0 - vanishingSpaceDegree C n E ∧
    (0 ≤ η → ∀ a ≥ c, IsSlopeBounded (C.ν n) (C.X.R n (-E)) a → IsSlopeBounded (C.ν n) (C.X.R n 0) a)

omit [IsCurveFunctionField Ω F] in
theorem height_bound_zero_divisor (C : WeightedCopyFamily L F t) (η : ℝ) : Good C η 0 :=
  ⟨0, 2, le_rfl, le_rfl, fun n _ => ⟨by simp [Divisor2.indexWeight], fun _ _ _ h => by simpa using h⟩⟩

theorem isGrowthFunction_add_single (hC : FunctionFieldInputs) (hA : NormMeanDegreeAxioms) (hSlopeAxioms : SlopeBoundAxioms) (hB : FunctionFieldBase L t)
    (C : WeightedCopyFamily L F t) (hNuCond : ∀ n ≥ (2 : ℤ), HasGaloisOrthonormalBasis (C.ν n) (C.X.R n 0)) {η h : ℝ} (hh : η ≤ h)
    {E : Divisor2 Ω F} (hE : 0 ≤ E) (x : Place5 Ω F)
    (hDegreeGap : ∃ (c : ℝ) (n₀ : ℤ), ∀ n ≥ n₀, n * h - c ≤ vanishingSpaceDegree C n E - vanishingSpaceDegree C n (E + Finsupp.single x 1))
    (hg : Good C η E) : Good C η (E + Finsupp.single x 1) := by
  obtain ⟨c, n₀, hc, hn₀, hEventual⟩ := hg
  obtain ⟨c', n₁, hs⟩ := hDegreeGap
  refine ⟨c + max c' 0, max n₀ n₁, by positivity, le_max_of_le_left hn₀, fun n hn => ?_⟩
  have hNGe : n ≥ n₀ := le_trans (le_max_left _ _) hn
  have hn1 : n ≥ n₁ := le_trans (le_max_right _ _) hn
  have hn2 : (2 : ℤ) ≤ n := le_trans hn₀ hNGe
  obtain ⟨hBoundA, hBoundB⟩ := hEventual n hNGe
  have s1 := hs n hn1
  have hnr : (0 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) ≤ n by omega)
  have hNEtaLe : (n : ℝ) * η ≤ n * h := mul_le_mul_of_nonneg_left hh hnr
  have hDegAddSingle : Divisor2.indexWeight (E + Finsupp.single x 1) = E.indexWeight + 1 := by
    rw [Divisor2.degree_add3, degree_single_one3]
  have hm := le_max_left c' 0
  refine ⟨?_, fun hη a ha hN => hBoundB hη a (by linarith [le_max_right c' 0]) ?_⟩
  · rw [hDegAddSingle]
    push_cast
    nlinarith
  ·
    set D : Divisor2 Ω F := n • C.X.K + -E with hD
    have hW : C.X.R n (-E) = riemannRochSpace2 Ω D := rfl
    have hW' : C.X.R n (-(E + Finsupp.single x 1)) = riemannRochSpace2 Ω (D - Finsupp.single x 1) := by
      simp only [Frame.R, hD]
      congr 1
      abel
    rw [hW'] at hN
    rw [hW]
    have hle : riemannRochSpace2 Ω (D - Finsupp.single x 1) ≤ riemannRochSpace2 Ω D := by
      apply riemann_roch_space_mono (k := Ω) (F := F) hC.spaceMono
      intro P
      simp only [Finsupp.coe_sub, Pi.sub_apply]
      have : 0 ≤ (Finsupp.single x (1 : ℤ)) P := Finsupp.single_nonneg.mpr zero_le_one P
      omega
    have hLeR : riemannRochSpace2 Ω D ≤ C.X.R n 0 := by
      apply riemann_roch_space_mono (k := Ω) (F := F) hC.spaceMono
      intro P
      simp only [hD, Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply, Pi.neg_apply, add_zero]
      have := hE P
      simp only [Finsupp.coe_zero, Pi.zero_apply] at this
      omega
    have hr := finrank_sections_le_sub_single_add_one hC C.X D x
    have hfin : FiniteDimensional Ω (riemannRochSpace2 Ω D) := hC.finiteDim Ω F D
    have hm' := Submodule.finrank_mono hle
    by_cases heq : finrank Ω (riemannRochSpace2 Ω (D - Finsupp.single x 1)) = finrank Ω (riemannRochSpace2 Ω D)
    · rwa [Submodule.eq_of_le_of_finrank_eq hle heq] at hN
    · have hDegSub := (hA.degree L Ω t hB F F F).sub (C.ν n) _ _ (hNuCond n hn2) hLeR
      refine (hSlopeAxioms L Ω t hB F (C.ν n) _ a hDegSub).2.2.1 _ hle (by omega) hN ?_
      have s2 : -c' ≤ vanishingSpaceDegree C n E - vanishingSpaceDegree C n (E + Finsupp.single x 1) := by nlinarith
      have e1 : vanishingSpaceDegree C n E = avgLogCovolume (C.ν n) (riemannRochSpace2 Ω D) := rfl
      have e2 : vanishingSpaceDegree C n (E + Finsupp.single x 1) = avgLogCovolume (C.ν n) (riemannRochSpace2 Ω (D - Finsupp.single x 1)) := by
        rw [← hW']
        rfl
      rw [e1, e2] at s2
      linarith

end Family

theorem le_degree2 {k F : Type} [Field k] [Field F] [Algebra k F] {E : Divisor2 k F} (hE : 0 ≤ E)
    (x : Place5 k F) : E x ≤ E.indexWeight := by
  by_cases hx : x ∈ E.support
  · exact Finset.single_le_sum (f := fun y => E y) (fun y _ => hE y) hx
  · rw [Finsupp.notMem_support_iff.mp hx]
    exact degree_nonneg_of_effective2 hE

theorem height_bound_of_point_increments {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]
    {t : Ω} (hC : FunctionFieldInputs) (hA : NormMeanDegreeAxioms) (hSlopeAxioms : SlopeBoundAxioms) (hB : FunctionFieldBase L t) (C : WeightedCopyFamily L F t)
    (hNuCond : ∀ n ≥ (2 : ℤ), HasGaloisOrthonormalBasis (C.ν n) (C.X.R n 0)) {η : ℝ} (hη : ∀ x h, HasPointHeight C x h → η ≤ h)
    (hExistsSlope : ∀ x, ∃ h, HasPointHeight C x h)
    (hDegreeGrowth : ∀ x h, HasPointHeight C x h → ∀ E ≥ (0 : Divisor2 Ω F), ∃ (c : ℝ) (n₀ : ℤ), ∀ n ≥ n₀,
      n * h - c ≤ vanishingSpaceDegree C n E - vanishingSpaceDegree C n (E + Finsupp.single x 1)) :
    ∀ E ≥ (0 : Divisor2 Ω F), Good C η E := by
  suffices H : ∀ m : ℕ, ∀ E : Divisor2 Ω F, 0 ≤ E → E.indexWeight = m → Good C η E by
    intro E hE
    exact H E.indexWeight.toNat E hE (by have := degree_nonneg_of_effective2 hE; omega)
  intro m
  induction m with
  | zero =>
    intro E hE hd
    have h0 : E = 0 := by
      ext x
      have := le_degree2 hE x
      have := hE x
      simp only [Finsupp.coe_zero, Pi.zero_apply] at this ⊢
      push_cast at hd
      omega
    rw [h0]
    exact height_bound_zero_divisor C η
  | succ m ih =>
    intro E hE hd
    have hENe : E ≠ 0 := by
      rintro rfl
      simp [Divisor2.indexWeight] at hd
      omega
    obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hENe
    have hpos : 0 < E x := lt_of_le_of_ne (hE x) (Ne.symm (Finsupp.mem_support_iff.mp hx))
    have hSubNonneg : 0 ≤ E - Finsupp.single x 1 := by
      intro y
      by_cases hy : y = x
      · subst hy
        simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same]
        omega
      · simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply,
          Finsupp.single_eq_of_ne hy, sub_zero]
        exact hE y
    have hd₀ : Divisor2.indexWeight (E - Finsupp.single x 1) = m := by
      rw [Divisor2.degree_sub, degree_single_one3, hd]
      push_cast
      ring
    obtain ⟨h, hh⟩ := hExistsSlope x
    have := isGrowthFunction_add_single hC hA hSlopeAxioms hB C hNuCond (hη x h hh) hSubNonneg x (hDegreeGrowth x h hh _ hSubNonneg) (ih _ hSubNonneg hd₀)
    rwa [sub_add_cancel] at this

end GradedFlagProof

theorem height_bound_of_sum_estimates : GradedFlagStatement := by
  intro hC hA hNuCond hSlopeAxioms hExistsSlope hDegreeGrowth L Ω F _ _ _ _ _ _ t hB hg C η hη E hE
  obtain ⟨c, n₀, -, -, h⟩ := GradedFlagProof.height_bound_of_point_increments hC hA hSlopeAxioms hB C (fun n hn => (hNuCond L Ω F t hB hg C n hn).1) hη
    (hExistsSlope L Ω F t hB hg C) (hDegreeGrowth L Ω F t hB hg C) E hE
  exact ⟨c, n₀, h⟩

end ArithmeticCore.ValuedFunctionFields.Height
