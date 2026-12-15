/- Reading edition
Constructs a level p invariant function with integral shifted cusp expansions, prescribed
local decay and a unit value condition under congruences of Fricke values.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
public import P.Consequences.M.ModularCorollaryAssemblyChain
public import P.Consequences.F.FrickeValuationsAndUnitDifferences
import all P.Consequences.F.FrickeFunctionIntegralExpansions

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open ArithmeticResults


open UpperHalfPlane
open scoped MatrixGroups NNReal

theorem exists_level_function_of_fricke_data {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) (K : Subfield ℂ)
    (v' : Valuation K ℝ≥0) (hcyc : ∀ x ∈ cyclotomicIntegers p, x ∈ K) (hUnitSixP : v' ((6 * p : ℕ) : K) = 1)
    (τ₀ : ℍ) (hj : modularJ τ₀ ∈ K) (hValJ3 : v' ⟨_, hj⟩ = 1) (hUnitSpec5 : v' (⟨_, hj⟩ - 1728) = 1)
    (hξ : ∀ k a, frickeFunction k p a τ₀ ∈ K) (μ₀ : ℕ) :
    ∃ T : ℍ → ℂ,
      (∀ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T (γ • z) = T z) ∧
      (∀ γ : SL(2, ℤ), ∃ (B : ℕ) (φ : ℕ → ℂ), HasShiftedQExpansion2 p B (fun z => T (γ • z)) φ ∧
        ∀ k, ∃ h : φ k ∈ K, v' ⟨φ k, h⟩ ≤ 1) ∧
      (∀ γ : SL(2, ℤ), (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 → δ • τ₀ ≠ γ • τ₀) →
        ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (r : ℝ), r < r₀ → dist z (γ • τ₀) ≤ r →
          ‖T z‖ ≤ C * r ^ μ₀) ∧
      ∀ τ : ℍ, (∀ a : Fin 2 → ZMod p, a ≠ 0 → ∃ (h₁ : frickeFunction 0 p a τ ∈ K)
        (h₂ : frickeFunction 0 p a τ₀ ∈ K), v' (⟨_, h₁⟩ - ⟨_, h₂⟩) < 1) →
        ∃ h : T τ ∈ K, v' ⟨T τ, h⟩ = 1 := by
  classical
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  have hInitialCondition := fricke_invariance
  have hFrickeExpansion := fricke_integral_expansion
  set A : Subring ℂ := (v'.integer).map K.subtype with hA
  have hMemFamily : ∀ {x : ℂ} (hx : x ∈ K), v' ⟨x, hx⟩ ≤ 1 → x ∈ A := fun hx h =>
    Subring.mem_map.2 ⟨⟨_, hx⟩, h, rfl⟩
  have ofA : ∀ {x : ℂ}, x ∈ A → ∃ h : x ∈ K, v' ⟨x, h⟩ ≤ 1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Subring.mem_map.1 hx
    exact ⟨y.2, hy⟩
  have hVSpec3 : v' (2 : K) = 1 := by
    have e : ((6 * p : ℕ) : K) = 2 * ((3 * p : ℕ) : K) := by
      push_cast
      ring
    have h := hUnitSixP
    rw [e, map_mul] at h
    refine le_antisymm (by simpa using valuation_natCast_le_one11 v' 2) ?_
    calc (1 : ℝ≥0) = v' 2 * v' ((3 * p : ℕ) : K) := h.symm
      _ ≤ v' 2 := mul_le_of_le_one_right (by positivity) (valuation_natCast_le_one11 v' _)
  have hInvScaleMem : ((frickeScale 0 p : ℂ))⁻¹ ∈ A := by
    have hScaleValuationOne : v' ((frickeScale 0 p : ℕ) : K) = 1 := by
      have e : ((frickeScale 0 p : ℕ) : K) = 2 * ((6 * p : ℕ) : K) := by
        simp only [frickeScale, Fin.val_zero, zero_add, pow_one]
        push_cast
        ring
      rw [e, map_mul, hVSpec3, hUnitSixP, mul_one]
    refine Subring.mem_map.2 ⟨((frickeScale 0 p : ℕ) : K)⁻¹, ?_, ?_⟩
    · rw [Valuation.mem_integer_iff, map_inv₀, hScaleValuationOne, inv_one]
    · simp
  have hCyclotomicSubset : (cyclotomicIntegers p : Set ℂ) ⊆ A := by
    have hCharPow : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    have hAddCharOneMem : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ K :=
      hcyc _ (by unfold cyclotomicIntegers; exact Subring.subset_closure (Set.mem_singleton _))
    have hAnalyticAux : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ A := by
      refine hMemFamily hAddCharOneMem (not_lt.1 fun hlt => ?_)
      have h1 := one_lt_pow₀ hlt hp0
      have e : (⟨_, hAddCharOneMem⟩ : K) ^ p = 1 := by
        ext
        simpa using hCharPow
      rw [← map_pow, e, map_one] at h1
      exact lt_irrefl _ h1
    have hle : cyclotomicIntegers p ≤ A := by
      unfold cyclotomicIntegers
      exact Subring.closure_le.2 (Set.singleton_subset_iff.2 hAnalyticAux)
    exact hle
  have hValuesMem : ∀ b : Fin 2 → ZMod p, frickeFunction 0 p b τ₀ ∈ A := fun b =>
    hMemFamily (hξ 0 b) (fricke_valuation_le_one K v' hcyc hUnitSixP τ₀ hj hValJ3.le 0 b (hξ 0 b))
  obtain ⟨e, he⟩ : ∃ e : Fin 2 → Fin 2 → ZMod p, ∀ i, e i = Pi.single i 1 := ⟨_, fun _ => rfl⟩
  have he0 : ∀ i, e i ≠ 0 := fun i h => (one_ne_zero (α := ZMod p)) (by simpa [he] using congrFun h i)
  obtain ⟨P, hP⟩ : ∃ P : Finset (Fin 2 × (Fin 2 → ZMod p)), ∀ ib, ib ∈ P ↔
      ib.2 ≠ 0 ∧ ib.2 ≠ e ib.1 ∧ ib.2 ≠ -e ib.1 :=
    ⟨Finset.univ.filter fun ib => ib.2 ≠ 0 ∧ ib.2 ≠ e ib.1 ∧ ib.2 ≠ -e ib.1,
      fun ib => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]⟩
  obtain ⟨T, hT⟩ : ∃ T : ℍ → ℂ, ∀ z, T z = ∏ ib ∈ P,
      (frickeFunction 0 p (e ib.1) z - frickeFunction 0 p ib.2 τ₀) ^ μ₀ := ⟨_, fun _ => rfl⟩
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro δ hδ z
    rw [hT, hT]
    refine Finset.prod_congr rfl fun ib _ => ?_
    have h := hInitialCondition 0 p δ (e ib.1) z
    rw [hδ, Matrix.one_mulVec] at h
    rw [h]
  · intro γ
    have hTransformProd : (fun z => T (γ • z)) = fun z => ∏ ib ∈ P,
        (frickeFunction 0 p ((γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec (e ib.1)) z -
          frickeFunction 0 p ib.2 τ₀) ^ μ₀ := by
      funext z
      rw [hT]
      exact Finset.prod_congr rfl fun ib _ => by rw [frickeFunction_smul hInitialCondition _ γ]
    obtain ⟨B, φ, hφ, hProdRepresentation⟩ := hasCoeffsInQExpansion_prod P _ fun ib _ =>
      (hasCoeffsInQExpansion_fricke_sub hFrickeExpansion 0 A hCyclotomicSubset hInvScaleMem (mulVec_reduction_ne_zero γ⁻¹ (he0 ib.1))
        (hValuesMem ib.2)).pow μ₀
    exact ⟨B, φ, hTransformProd ▸ hProdRepresentation, fun n => ofA (hφ n)⟩
  · intro γ hγ
    obtain ⟨i, hmem⟩ : ∃ i : Fin 2,
        (i, (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec (e i)) ∈ P := by
      by_contra hno
      push Not at hno
      have hcol : ∀ i, ∃ s : ZMod p, s * s = 1 ∧
          (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec (e i) = s • e i := by
        intro i
        have h := hno i
        rw [hP] at h
        simp only [not_and, not_not] at h
        by_cases h1 : (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec (e i) = e i
        · exact ⟨1, mul_one 1, by rw [h1, one_smul]⟩
        · exact ⟨-1, by ring, by rw [h (mulVec_reduction_ne_zero _ (he0 i)) h1, neg_one_smul]⟩
      choose s hs hcol using hcol
      have hInvEntryEq : ∀ i j, ((γ⁻¹.1 j i : ℤ) : ZMod p) =
          s i * (Pi.single i 1 : Fin 2 → ZMod p) j := by
        intro i j
        have h := congrFun (hcol i) j
        simpa [he, Matrix.mulVec_single_one] using h
      have hInvTopLeft := hInvEntryEq 0 0
      have hInvTopRight := hInvEntryEq 1 0
      have hInvBottomLeft := hInvEntryEq 0 1
      have hInvBottomRight := hInvEntryEq 1 1
      simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] at hInvTopLeft hInvTopRight hInvBottomLeft hInvBottomRight
      have hDetCast := congrArg (Int.cast : ℤ → ZMod p) (γ.2.symm.trans (Matrix.det_fin_two γ.1))
      push_cast at hDetCast
      rw [hInvTopLeft, hInvTopRight, hInvBottomLeft, hInvBottomRight] at hDetCast
      have hSOneEqZeroIndex : s 1 = s 0 := by linear_combination (-s 1) * hs 0 - s 0 * hDetCast
      have hN : γ.1.map ((↑) : ℤ → ZMod p) = s 0 • 1 := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [hInvTopLeft, hInvTopRight, hInvBottomLeft, hInvBottomRight, hSOneEqZeroIndex]
      rcases mul_self_eq_one_iff.1 (hs 0) with h1 | h1
      · exact hγ γ (by rw [hN, h1, one_smul]) rfl
      · refine hγ (-γ) ?_ (ModularGroup.SL_neg_smul γ τ₀)
        have hneg : (-γ).1.map ((↑) : ℤ → ZMod p) = -(γ.1.map ((↑) : ℤ → ZMod p)) := by
          ext a b
          simp [Matrix.SpecialLinearGroup.coe_neg]
        rw [hneg, hN, h1, neg_one_smul, neg_neg]
    obtain ⟨R, hR⟩ : ∃ R : ℍ → ℂ, ∀ z, R z = ∏ ib ∈ P.erase
        (i, (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec (e i)),
        (frickeFunction 0 p (e ib.1) z - frickeFunction 0 p ib.2 τ₀) ^ μ₀ := ⟨_, fun _ => rfl⟩
    have hTR : ∀ z, T z = (frickeFunction 0 p (e i) z - frickeFunction 0 p (e i) (γ • τ₀)) ^ μ₀ * R z := by
      intro z
      rw [hT, hR, ← Finset.mul_prod_erase P _ hmem, frickeFunction_smul hInitialCondition _ γ (e i)]
    have hContinuousR : Continuous R := by
      have hREraseProd : R = fun z => ∏ ib ∈ P.erase (i, (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec (e i)),
          (frickeFunction 0 p (e ib.1) z - frickeFunction 0 p ib.2 τ₀) ^ μ₀ := funext hR
      rw [hREraseProd]
      exact continuous_finsetProd _ fun ib _ =>
        ((frickeFunction_mdifferentiable hFrickeExpansion _ (he0 ib.1)).continuous.sub continuous_const).pow μ₀
    set z₀ := γ • τ₀ with hz₀
    obtain ⟨C₁, ε₁, hC₁, hε₁, hlip⟩ :=
      locally_lipschitz_of_mdifferentiable (frickeFunction_mdifferentiable hFrickeExpansion _ (he0 i)) z₀
    obtain ⟨ε₂, hε₂, hApprox2⟩ := Metric.continuous_iff.1 hContinuousR z₀ 1 one_pos
    refine ⟨C₁ ^ μ₀ * (‖R z₀‖ + 1), min ε₁ ε₂, lt_min hε₁ hε₂, fun z r hr hzr => ?_⟩
    have hBasicBound : dist z z₀ < ε₁ := hzr.trans_lt (hr.trans_le (min_le_left _ _))
    have hDistLe5 : dist z z₀ < ε₂ := hzr.trans_lt (hr.trans_le (min_le_right _ _))
    have hFiltration : ‖R z‖ ≤ ‖R z₀‖ + 1 := by
      have h1 := hApprox2 z hDistLe5
      rw [dist_eq_norm] at h1
      have h2 := norm_sub_norm_le (R z) (R z₀)
      linarith
    have hfz : ‖frickeFunction 0 p (e i) z - frickeFunction 0 p (e i) z₀‖ ≤ C₁ * r :=
      (hlip z hBasicBound).trans (mul_le_mul_of_nonneg_left hzr hC₁)
    rw [hTR, norm_mul, norm_pow]
    calc ‖frickeFunction 0 p (e i) z - frickeFunction 0 p (e i) z₀‖ ^ μ₀ * ‖R z‖
        ≤ (C₁ * r) ^ μ₀ * (‖R z₀‖ + 1) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hfz _) hFiltration (norm_nonneg _)
            (pow_nonneg (mul_nonneg hC₁ (dist_nonneg.trans hzr)) _)
      _ = C₁ ^ μ₀ * (‖R z₀‖ + 1) * r ^ μ₀ := by ring
  · intro τ hτ
    have hfac : ∀ ib ∈ P, ∃ h : frickeFunction 0 p (e ib.1) τ - frickeFunction 0 p ib.2 τ₀ ∈ K,
        v' ⟨_, h⟩ = 1 := by
      intro ib hib
      obtain ⟨hBCondition, hb1, hb2⟩ := (hP ib).1 hib
      obtain ⟨h₁, h₂, hlt⟩ := hτ (e ib.1) (he0 ib.1)
      have h₂' := hξ 0 ib.2
      refine ⟨K.sub_mem h₁ h₂', ?_⟩
      have e' : (⟨_, K.sub_mem h₁ h₂'⟩ : K) = (⟨_, h₁⟩ - ⟨_, h₂⟩) + (⟨_, h₂⟩ - ⟨_, h₂'⟩) := by
        ext
        simp
      have hu := fricke_diff_valuation_eq_one K v' hcyc hUnitSixP τ₀ hj hValJ3 hUnitSpec5 (e ib.1) ib.2
        (he0 _) hBCondition (Ne.symm hb1) (fun h => hb2 (by rw [h, neg_neg])) h₂ h₂'
      have hlt' : v' (⟨_, h₁⟩ - ⟨_, h₂⟩) < v' (⟨_, h₂⟩ - ⟨_, h₂'⟩) := by
        rw [hu]
        exact hlt
      rw [e', v'.map_add_eq_of_lt_right hlt', hu]
    have hTK : T τ ∈ K := by
      rw [hT]
      exact K.prod_mem fun ib hib => K.pow_mem (hfac ib hib).1 _
    refine ⟨hTK, ?_⟩
    have e' : (⟨T τ, hTK⟩ : K) = ∏ ib ∈ P.attach, (⟨_, (hfac ib.1 ib.2).1⟩ : K) ^ μ₀ := by
      apply Subtype.ext
      change T τ = K.subtype _
      rw [map_prod, hT]
      simp only [map_pow]
      exact (Finset.prod_attach P (fun ib => (frickeFunction 0 p (e ib.1) τ -
        frickeFunction 0 p ib.2 τ₀) ^ μ₀)).symm
    rw [e', map_prod]
    exact Finset.prod_eq_one fun ib _ => by rw [map_pow, (hfac ib.1 ib.2).2, one_pow]

end ArithmeticResults.DegreeTheory
