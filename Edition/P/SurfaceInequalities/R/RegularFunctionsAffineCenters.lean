/- Reading edition
Develops multiplicativity of sup sizes for products and powers of finite sets containing
1, linearity of the mean, and finite steps of log sizes to derive the regular functions
statement.
-/

import P.SurfaceInequalities.H.HeightTheoryStatementsBundle

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph.RegularFunctionsProof

open ValuedFunctionFields IntermediateField
open scoped NNReal Pointwise Classical

variable {K : Type} [Field K]

theorem sup_mul2 (w : K → ℝ≥0) (hmul : ∀ x y, w (x * y) = w x * w y) (A B : Finset K) :
    (A * B).sup w = A.sup w * B.sup w := by
  apply le_antisymm
  · refine Finset.sup_le fun x hx => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hx
    rw [hmul]
    exact mul_le_mul' (Finset.le_sup ha) (Finset.le_sup hb)
  · rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    rcases B.eq_empty_or_nonempty with rfl | hB
    · simp
    obtain ⟨a, ha, haSup⟩ := Finset.exists_mem_eq_sup A hA w
    obtain ⟨b, hb, hbSup⟩ := Finset.exists_mem_eq_sup B hB w
    rw [haSup, hbSup, ← hmul]
    exact Finset.le_sup (Finset.mul_mem_mul ha hb)

theorem sup_pow (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y) (A : Finset K) :
    ∀ n : ℕ, (A ^ n).sup w = A.sup w ^ n
  | 0 => by simp [h1]
  | n + 1 => by rw [pow_succ, sup_mul2 w hmul, sup_pow w h1 hmul A n, pow_succ]

omit [Field K] in
theorem size_eq_sup_of_one_le (w : K → ℝ≥0) (A : Finset K) (h : 1 ≤ A.sup w) : CurveModuli.size w A = A.sup w :=
  sup_eq_right.mpr h

theorem one_le_sup_of_one_mem (w : K → ℝ≥0) (h1 : w 1 = 1) {A : Finset K} (h : (1 : K) ∈ A) : 1 ≤ A.sup w :=
  h1 ▸ Finset.le_sup h

theorem one_mem_inv_mul {S : Finset K} {s : K} (hs : s ∈ S) (h0 : s ≠ 0) : (1 : K) ∈ {s⁻¹} * S := by
  simpa [inv_mul_cancel₀ h0] using Finset.mul_mem_mul (Finset.mem_singleton_self s⁻¹) hs

theorem sup_eq_finset_sup {Ω : Type} [Field Ω] (i : K →+* Ω) (b : Valuation Ω ℝ≥0) (A : Finset K)
    (hA : A.Nonempty) : ValuedPoint.max3 ⟨Ω, i, valuationToAbsoluteValue b⟩ A = ((A.sup fun a => b (i a) : ℝ≥0) : ℝ) := by
  obtain ⟨y, hy, hySup⟩ := Finset.exists_mem_eq_sup A hA fun a => b (i a)
  have : Nonempty A := ⟨⟨y, hy⟩⟩
  apply le_antisymm
  · refine ciSup_le fun a => ?_
    show ((b (i a) : ℝ≥0) : ℝ) ≤ _
    exact_mod_cast Finset.le_sup (f := fun a => b (i a)) a.2
  · rw [hySup]
    exact le_ciSup (f := fun a : A => (valuationToAbsoluteValue b) (i a)) (Set.finite_range _).bddAbove ⟨y, hy⟩

theorem valuation_rat_eq_one [CharZero K] {β : Valuation K ℝ≥0} (hβ : IsTrivialOnPositiveNaturals β) (c : ℚ) (hc : c ≠ 0) :
    β (algebraMap ℚ K c) = 1 := by
  have hint : ∀ z : ℤ, z ≠ 0 → β (z : K) = 1 := by
    intro z hz
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg z
    · rw [Int.cast_natCast]
      exact hβ k (by exact_mod_cast hz)
    · rw [Int.cast_neg, Valuation.map_neg, Int.cast_natCast]
      exact hβ k (by rintro rfl; simp at hz)
  rw [eq_ratCast, Rat.cast_def, map_div₀, hint _ (Rat.num_ne_zero.mpr hc), hβ _ c.den_nz, div_one]

theorem size_pow_of_one_mem (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y) {A : Finset K}
    (hA : (1 : K) ∈ A) (m : ℕ) : CurveModuli.size w (A ^ m) = CurveModuli.size w A ^ m := by
  have a1 := one_le_sup_of_one_mem w h1 hA
  have hP : 1 ≤ (A ^ m).sup w := by
    rw [sup_pow w h1 hmul]
    exact one_le_pow₀ a1
  rw [size_eq_sup_of_one_le w _ hP, size_eq_sup_of_one_le w A a1, sup_pow w h1 hmul]

theorem size_pow_mul (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y)
    {A B : Finset K} (hA : (1 : K) ∈ A) (hB : (1 : K) ∈ B) (m : ℕ) :
    CurveModuli.size w (A ^ m * B) = CurveModuli.size w A ^ m * CurveModuli.size w B := by
  have a1 := one_le_sup_of_one_mem w h1 hA
  have hOneLe := one_le_sup_of_one_mem w h1 hB
  have hP : 1 ≤ (A ^ m * B).sup w := by
    rw [sup_mul2 w hmul, sup_pow w h1 hmul]
    exact one_le_mul (one_le_pow₀ a1) hOneLe
  rw [size_eq_sup_of_one_le w _ hP, size_eq_sup_of_one_le w A a1, size_eq_sup_of_one_le w B hOneLe, sup_mul2 w hmul, sup_pow w h1 hmul]

omit [Field K] in
theorem size_pos3 (w : K → ℝ≥0) (A : Finset K) : 0 < (CurveModuli.size w A : ℝ) := by
  have : (1 : ℝ≥0) ≤ CurveModuli.size w A := le_sup_left
  exact_mod_cast zero_lt_one.trans_le this

theorem log_size_pow (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y)
    {A : Finset K} (hA : (1 : K) ∈ A) (m : ℕ) :
    Real.log (CurveModuli.size w (A ^ m)) = m * Real.log (CurveModuli.size w A) := by
  rw [size_pow_of_one_mem w h1 hmul hA m, NNReal.coe_pow, Real.log_pow]

theorem log_size_pow_mul (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y)
    {A B : Finset K} (hA : (1 : K) ∈ A) (hB : (1 : K) ∈ B) (m : ℕ) :
    Real.log (CurveModuli.size w (A ^ m * B)) =
      m * Real.log (CurveModuli.size w A) + Real.log (CurveModuli.size w B) := by
  rw [size_pow_mul w h1 hmul hA hB m, NNReal.coe_mul, NNReal.coe_pow,
    Real.log_mul (pow_ne_zero _ (size_pos3 w A).ne') (size_pos3 w B).ne', Real.log_pow]

section Base

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {τ : Ω}

theorem log_size_hasFiniteSteps (hM : FiniteStepsAndLogSupMoment) (hB : FunctionFieldBase L τ) (i : K →+* Ω) {A : Finset K} (hA : (1 : K) ∈ A) :
    IsAdmissiblePlaceFunction fun b : NormalizedPlace L τ => Real.log (CurveModuli.size (fun a => b.1 (i a)) A) := by
  have hs := ((hM K L Ω τ hB i).2 A 1 hA one_ne_zero).1
  have e : (fun b : NormalizedPlace L τ => Real.log (CurveModuli.size (fun a => b.1 (i a)) A)) =
      fun b : NormalizedPlace L τ => Real.log (ValuedPoint.max3 ⟨Ω, i, valuationToAbsoluteValue b.1⟩ A) := by
    funext b
    rw [sup_eq_finset_sup i b.1 A ⟨1, hA⟩, size_eq_sup_of_one_le _ A (one_le_sup_of_one_mem _ (by simp) hA)]
  rw [e]
  exact hs

theorem mean_linear (hA : NormMeanDegreeAxioms) (hB : FunctionFieldBase L τ) (c : ℝ) {φ ψ : NormalizedPlace L τ → ℝ} (hφ : IsAdmissiblePlaceFunction φ)
    (hψ : IsAdmissiblePlaceFunction ψ) : mean2 (fun b => c * φ b + ψ b) = c * mean2 φ + mean2 ψ := by
  have hMean := hA.mean L Ω τ hB
  have hs : IsAdmissiblePlaceFunction (c • φ) := hMean.map₂ (fun x _ => c * x) φ φ (by simp) hφ hφ
  have e : (fun b => c * φ b + ψ b) = c • φ + ψ := rfl
  rw [e, hMean.linear2.add _ _ hs hψ, hMean.linear2.smul c φ hφ]

theorem first_moment_const_mul2 (hA : NormMeanDegreeAxioms) (hB : FunctionFieldBase L τ) (c : ℝ) {φ : NormalizedPlace L τ → ℝ} (hφ : IsAdmissiblePlaceFunction φ) :
    mean2 (fun b => c * φ b) = c * mean2 φ :=
  (hA.mean L Ω τ hB).linear2.smul c φ hφ

end Base

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph.RegularFunctionsProof

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph

open ValuedFunctionFields IntermediateField RegularFunctionsProof
open scoped NNReal Pointwise Classical

theorem valuation_domination_of_duality : PowerDominationReduction := by
  rintro hA hD - hM K _ _ _ S T H m hOneH ⟨s, hs, hs0⟩ ⟨t, ht, htNe⟩ halg hBound
  refine (fun hex => ?_) (hD ℚ K ((({s⁻¹} : Finset K) * S) ^ m * H) ((({t⁻¹} : Finset K) * T) ^ m) H
    ({t⁻¹} * T) 1 one_pos halg ?_)
  · obtain ⟨n, f, hf, hdom⟩ := hex
    refine ⟨f * s ^ (m * n) / t ^ (m * n + 1), n,
      div_ne_zero (mul_ne_zero hf (pow_ne_zero _ hs0)) (pow_ne_zero _ htNe), ?_⟩
    intro β hβ x hx
    have key := hdom β (valuation_rat_eq_one hβ)
    have hOne13 : β 1 = 1 := map_one β
    have hMul18 : ∀ x y, β (x * y) = β x * β y := map_mul β
    have ha : β s ≠ 0 := (Valuation.ne_zero_iff β).mpr hs0
    have hSupEq7 : (({s⁻¹} : Finset K) * S).sup β = (β s)⁻¹ * S.sup β := by
      rw [sup_mul2 _ hMul18, Finset.sup_singleton, map_inv₀]
    have eT : (({t⁻¹} : Finset K) * T).sup β = (β t)⁻¹ * T.sup β := by
      rw [sup_mul2 _ hMul18, Finset.sup_singleton, map_inv₀]
    have hS1 : 1 ≤ (({s⁻¹} : Finset K) * S).sup β := one_le_sup_of_one_mem _ hOne13 (one_mem_inv_mul hs hs0)
    have hHSupGe : 1 ≤ H.sup β := one_le_sup_of_one_mem _ hOne13 hOneH
    have hMainBound : β f * (((β t)⁻¹ * T.sup β) ^ m) ^ n * ((β t)⁻¹ * T.sup β) ≤
        (((β s)⁻¹ * S.sup β) ^ m * H.sup β) ^ n := by
      have hSizeEq7 : CurveModuli.size β ((({s⁻¹} : Finset K) * S) ^ m * H) =
          ((β s)⁻¹ * S.sup β) ^ m * H.sup β := by
        rw [size_eq_sup_of_one_le _ _ (by rw [sup_mul2 _ hMul18, sup_pow _ hOne13 hMul18]; exact one_le_mul (one_le_pow₀ hS1) hHSupGe),
          sup_mul2 _ hMul18, sup_pow _ hOne13 hMul18, hSupEq7]
      have hPowSize : ((β t)⁻¹ * T.sup β) ^ m ≤ CurveModuli.size β ((({t⁻¹} : Finset K) * T) ^ m) := by
        rw [← eT, ← sup_pow _ hOne13 hMul18]
        exact le_sup_right
      have hScaledSize : (β t)⁻¹ * T.sup β ≤ CurveModuli.size β (({t⁻¹} : Finset K) * T) := by
        rw [← eT]
        exact le_sup_right
      rw [← hSizeEq7]
      refine le_trans ?_ key
      gcongr
    obtain ⟨u, hu, y, hy, rfl⟩ := Finset.mem_mul.mp hx
    rw [Finset.mem_singleton.mp hu]
    have hProdNonempty : (S ^ (m * n) * H ^ n).Nonempty :=
      (Finset.Nonempty.pow ⟨s, hs⟩).mul (Finset.Nonempty.pow ⟨1, hOneH⟩)
    obtain ⟨z, hz, hzSup⟩ := Finset.exists_mem_eq_sup _ hProdNonempty β
    refine ⟨z, hz, ?_⟩
    rw [← hzSup, sup_mul2 _ hMul18, sup_pow _ hOne13 hMul18, sup_pow _ hOne13 hMul18]
    have hy' : β y ≤ T.sup β ^ (m * n + 1) := by
      rw [← sup_pow _ hOne13 hMul18]
      exact Finset.le_sup hy
    rw [map_mul, map_div₀, map_mul, map_pow, map_pow]
    calc β f * β s ^ (m * n) / β t ^ (m * n + 1) * β y
        ≤ β f * β s ^ (m * n) / β t ^ (m * n + 1) * T.sup β ^ (m * n + 1) := by gcongr
      _ = β s ^ (m * n) * (β f * (((β t)⁻¹ * T.sup β) ^ m) ^ n * ((β t)⁻¹ * T.sup β)) := by
          rw [← pow_mul, div_eq_mul_inv, ← inv_pow]
          ring
      _ ≤ β s ^ (m * n) * (((β s)⁻¹ * S.sup β) ^ m * H.sup β) ^ n := by gcongr
      _ = S.sup β ^ (m * n) * H.sup β ^ n := by
          rw [mul_pow, ← pow_mul, mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ha,
            one_pow, one_mul]
  · intro L Ω _ _ _ τ hB i _
    have hOne13 : ∀ b : NormalizedPlace L τ, b.1 (i 1) = 1 := fun b => by simp
    have hMul18 : ∀ (b : NormalizedPlace L τ) x y, b.1 (i (x * y)) = b.1 (i x) * b.1 (i y) := fun b x y => by simp
    have hS' := one_mem_inv_mul hs hs0
    have hT' := one_mem_inv_mul ht htNe
    have hSupEq7 := ((hM K L Ω τ hB i).2 S s hs hs0).2
    have eT := ((hM K L Ω τ hB i).2 T t ht htNe).2
    have hcmp := hBound L Ω τ hB i
    rw [hSupEq7, eT] at hcmp
    have hSizeEq7 : CurveModuli.ht L τ i ((({s⁻¹} : Finset K) * S) ^ m * H) =
        m * CurveModuli.ht L τ i ({s⁻¹} * S) + CurveModuli.ht L τ i H := by
      unfold CurveModuli.ht
      rw [← mean_linear hA hB _ (log_size_hasFiniteSteps hM hB i hS') (log_size_hasFiniteSteps hM hB i hOneH)]
      congr 1
      funext b
      exact log_size_pow_mul _ (hOne13 b) (hMul18 b) hS' hOneH m
    have hHtPow : CurveModuli.ht L τ i ((({t⁻¹} : Finset K) * T) ^ m) = m * CurveModuli.ht L τ i ({t⁻¹} * T) := by
      unfold CurveModuli.ht
      rw [← first_moment_const_mul2 hA hB _ (log_size_hasFiniteSteps hM hB i hT')]
      congr 1
      funext b
      exact log_size_pow _ (hOne13 b) (hMul18 b) hT' m
    rw [hSizeEq7, hHtPow]
    nlinarith [mul_le_mul_of_nonneg_left hcmp (Nat.cast_nonneg (α := ℝ) m)]

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph
