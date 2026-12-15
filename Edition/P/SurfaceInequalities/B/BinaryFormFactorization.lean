/- Reading edition
Studies linear forms in two variables, proving homogeneity, factorization of homogeneous
binary forms into linear factors over an algebraically closed field, and a two-by-two
Cramer solution. Derives a valuation bound.
-/

import P.SurfaceInequalities.U.UnitNormsAndMonomialOrderFacts
import P.SurfaceInequalities.I.InputStatementsForUniformityProof

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section PowerBounds3

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W]

theorem linearForm_fin_two (e : Basis (Fin 2) K W) (w : W) :
    toMvPolynomial3 e w = C (e.repr w 0) * X 0 + C (e.repr w 1) * X 1 := by
  simp [toMvPolynomial3, Basis.constr_apply_fintype, Fin.sum_univ_two, smul_eq_C_mul]

theorem eval_linearForm_fin_two (e : Basis (Fin 2) K W) (p : Fin 2 → K) (w : W) :
    eval p (toMvPolynomial3 e w) = e.repr w 0 * p 0 + e.repr w 1 * p 1 := by
  simp [linearForm_fin_two]

theorem linearForm_isHomogeneous (e : Basis (Fin 2) K W) (w : W) : (toMvPolynomial3 e w).IsHomogeneous 1 := by
  rw [linearForm_fin_two]
  exact ((isHomogeneous_X K 0).C_mul _).add ((isHomogeneous_X K 1).C_mul _)

theorem pow_image_isHomogeneous (e : Basis (Fin 2) K W) (S : Set W) :
    ∀ n, ∀ g ∈ (toMvPolynomial3 e '' S) ^ n, g.IsHomogeneous n := by
  intro n
  induction n with
  | zero =>
    intro g hg
    rw [pow_zero, Set.mem_one] at hg
    subst hg
    exact isHomogeneous_one _ _
  | succ n ih =>
    intro g hg
    rw [pow_succ] at hg
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hg
    obtain ⟨w, -, rfl⟩ := hb
    exact (ih a ha).mul (linearForm_isHomogeneous e w)

theorem valuation_eval_pow_le_one (e : Basis (Fin 2) K W) (S : Set W) (V : ValuationSubring K) (p : Fin 2 → K)
    (h : ∀ g ∈ S, V.valuation (eval p (toMvPolynomial3 e g)) ≤ 1) :
    ∀ n, ∀ g ∈ (toMvPolynomial3 e '' S) ^ n, V.valuation (eval p g) ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro g hg
    rw [pow_zero, Set.mem_one] at hg
    subst hg
    simp
  | succ n ih =>
    intro g hg
    rw [pow_succ] at hg
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hg
    obtain ⟨w, hw, rfl⟩ := hb
    rw [map_mul, map_mul]
    exact mul_le_one' (ih a ha) (h w hw)

theorem natDegree_dehomogenize_le5 {φ : MvPolynomial (Fin 2) K} {n : ℕ} (h : φ.IsHomogeneous n) :
    (aeval ![(Polynomial.X : Polynomial K), 1] φ).natDegree ≤ n := by
  rw [φ.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  have hw : d 0 + d 1 = n := by
    have := h (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one, Polynomial.algebraMap_eq]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem homogenize_eq_prod_linear [IsAlgClosed K] (e : Basis (Fin 2) K W) :
    ∀ (n : ℕ) (p : Polynomial K), p ≠ 0 →
    p.natDegree ≤ n → ∃ (a : K) (w : Fin n → W), a ≠ 0 ∧ (∀ i, w i ≠ 0) ∧
      p.homogenize n = C a * ∏ i, toMvPolynomial3 e (w i) := by
  intro n
  induction n with
  | zero =>
    intro p hp hd
    refine ⟨p.coeff 0, Fin.elim0, fun h => hp ?_, fun i => i.elim0, ?_⟩
    · rw [Polynomial.eq_C_of_natDegree_le_zero hd, h, map_zero]
    · conv_lhs => rw [Polynomial.eq_C_of_natDegree_le_zero hd]
      simp
  | succ n ih =>
    intro p hp hd
    by_cases hn : p.natDegree ≤ n
    · obtain ⟨a, w, ha, hw, h⟩ := ih p hp hn
      refine ⟨a, Fin.snoc (α := fun _ => W) w (e 1), ha, fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa using e.ne_zero 1
        · simpa using hw j
      · have := Polynomial.homogenize_mul p 1 hn (n := 1) (by simp)
        rw [mul_one] at this
        rw [this, h, Fin.prod_univ_castSucc]
        simp [toMvPolynomial3, mul_assoc]
    · have hDegNeZero : p.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hp]
        exact_mod_cast (show p.natDegree ≠ 0 by omega)
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hDegNeZero
      have hpq : (Polynomial.X - Polynomial.C r) * (p /ₘ (Polynomial.X - Polynomial.C r)) = p :=
        Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hr
      set q := p /ₘ (Polynomial.X - Polynomial.C r)
      have hq : q ≠ 0 := by
        rintro h
        rw [h, mul_zero] at hpq
        exact hp hpq.symm
      have hNatDegEq : q.natDegree = n := by
        have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq
        rw [hpq, Polynomial.natDegree_X_sub_C] at this
        omega
      obtain ⟨a, w, ha, hw, h⟩ := ih q hq hNatDegEq.le
      refine ⟨a, Fin.snoc (α := fun _ => W) w (e 0 - r • e 1), ha, fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last]
          intro h0
          have := congrArg (fun v => e.repr v 0) h0
          simp at this
        · simpa using hw j
      · have := Polynomial.homogenize_mul q (Polynomial.X - Polynomial.C r) hNatDegEq.le (n := 1)
          (by rw [Polynomial.natDegree_X_sub_C])
        rw [mul_comm q, hpq] at this
        rw [this, h, Fin.prod_univ_castSucc]
        simp [toMvPolynomial3, mul_assoc, smul_eq_C_mul, sub_eq_add_neg]

theorem homogeneous_eq_prod_linear [IsAlgClosed K] (e : Basis (Fin 2) K W) {φ : MvPolynomial (Fin 2) K} {n : ℕ}
    (h : φ.IsHomogeneous n) (h0 : φ ≠ 0) : ∃ (a : K) (w : Fin n → W), a ≠ 0 ∧ (∀ i, w i ≠ 0) ∧
      φ = C a * ∏ i, toMvPolynomial3 e (w i) := by
  have hh := Polynomial.homogenize_eq_of_isHomogeneous h rfl
  have hp : aeval ![(Polynomial.X : Polynomial K), 1] φ ≠ 0 := by
    intro hz
    rw [hz, Polynomial.homogenize_zero] at hh
    exact h0 hh.symm
  obtain ⟨a, w, ha, hw, e'⟩ := homogenize_eq_prod_linear e n _ hp (natDegree_dehomogenize_le5 h)
  exact ⟨a, w, ha, hw, hh ▸ e'⟩

theorem triangular_det_ne_zero (o : MonomialOrd (Fin 2)) (e : Basis (Fin 2) K W) (F : Fin 2 → W)
    (hz : ∀ i j, varPrecedes o i j → e.repr (F i) j = 0) (hd : ∀ i, e.repr (F i) i ≠ 0) :
    e.repr (F 0) 0 * e.repr (F 1) 1 - e.repr (F 0) 1 * e.repr (F 1) 0 ≠ 0 := by
  rcases varPrecedes.total_layout_size_le o (show (0 : Fin 2) ≠ 1 by decide) with h | h
  · rw [hz 0 1 h, zero_mul, sub_zero]
    exact mul_ne_zero (hd 0) (hd 1)
  · rw [hz 1 0 h, mul_zero, sub_zero]
    exact mul_ne_zero (hd 0) (hd 1)

theorem cramer_two_by_two {a b c d x y : K} (h : a * d - b * c ≠ 0) :
    x = (x * d - y * c) / (a * d - b * c) * a + (y * a - x * b) / (a * d - b * c) * c ∧
      y = (x * d - y * c) / (a * d - b * c) * b + (y * a - x * b) / (a * d - b * c) * d := by
  constructor <;>
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
    ring

theorem cramer_solution_identity {a b c d : K} (h : a * d - b * c ≠ 0) (γ : K) :
    a * ((d - γ * b) / (a * d - b * c)) + b * ((γ * a - c) / (a * d - b * c)) = 1 ∧
      c * ((d - γ * b) / (a * d - b * c)) + d * ((γ * a - c) / (a * d - b * c)) = γ := by
  constructor
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq h]
    ring
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff h]
    ring

theorem eq_combination_of_det_ne_zero (e : Basis (Fin 2) K W) (F : Fin 2 → W)
    (hΔ : e.repr (F 0) 0 * e.repr (F 1) 1 - e.repr (F 0) 1 * e.repr (F 1) 0 ≠ 0) (w : W) :
    w = ((e.repr w 0 * e.repr (F 1) 1 - e.repr w 1 * e.repr (F 1) 0) /
        (e.repr (F 0) 0 * e.repr (F 1) 1 - e.repr (F 0) 1 * e.repr (F 1) 0)) • F 0 +
      ((e.repr w 1 * e.repr (F 0) 0 - e.repr w 0 * e.repr (F 0) 1) /
        (e.repr (F 0) 0 * e.repr (F 1) 1 - e.repr (F 0) 1 * e.repr (F 1) 0)) • F 1 := by
  have h := cramer_two_by_two (x := e.repr w 0) (y := e.repr w 1) hΔ
  refine e.ext_elem (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  · exact h.1
  · exact h.2

theorem exists_point_eval_one_gamma (e : Basis (Fin 2) K W) (F : Fin 2 → W)
    (hΔ : e.repr (F 0) 0 * e.repr (F 1) 1 - e.repr (F 0) 1 * e.repr (F 1) 0 ≠ 0) (γ : K) :
    ∃ p : Fin 2 → K, eval p (toMvPolynomial3 e (F 0)) = 1 ∧ eval p (toMvPolynomial3 e (F 1)) = γ := by
  have h := cramer_solution_identity hΔ γ
  refine ⟨![(e.repr (F 1) 1 - γ * e.repr (F 0) 1) /
      (e.repr (F 0) 0 * e.repr (F 1) 1 - e.repr (F 0) 1 * e.repr (F 1) 0),
    (γ * e.repr (F 0) 0 - e.repr (F 1) 0) /
      (e.repr (F 0) 0 * e.repr (F 1) 1 - e.repr (F 0) 1 * e.repr (F 1) 0)], ?_, ?_⟩ <;>
    simp only [eval_linearForm_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact h.1
  · exact h.2

end PowerBounds3

theorem valuation_constantLift_eq_one {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K]
    {V : ValuationSubring K} (hV : Over L Ω V) {l : L} (hl : l ≠ 0) :
    V.valuation (mapConstant Ω l : K) = 1 := by
  have hu : IsUnit (⟨mapConstant Ω l, hV l⟩ : V) :=
    IsUnit.of_mul_eq_one ⟨mapConstant Ω l⁻¹, hV l⁻¹⟩ (Subtype.ext (by simp [mapConstant, hl]))
  exact (V.valuation_eq_one_iff _).mp hu

theorem binary_form_valuation_bound : BoundedFactorOfInputs := by
  intro hBase hStep L Ω K _ _ _ _ _ t x ht hx W _ _ o G e M hC m D φ hφ hS
  have := hx.closed
  have : Module.Finite K W := Module.Finite.of_basis e
  by_cases hV : ∃ V : ValuationSubring K, Over L Ω V
  swap
  · push Not at hV
    exact ⟨fun _ => e 0, fun _ => 0,
      fun _ => ⟨by simpa using e.ne_zero 0, fun V hV' => absurd hV' (hV V)⟩,
      ⟨1, one_ne_zero, fun V hV' => absurd hV' (hV V)⟩⟩
  obtain ⟨V₀, hOverV0⟩ := hV
  have hframe : ∀ V, Over L Ω V → ∃ F : Fin 2 → W, (∀ i, F i ∈ boundedSpan V 1 (G : Set W)) ∧
      (∀ i j, varPrecedes o i j → e.repr (F i) j = 0) ∧ (∀ i, e.repr (F i) i ≠ 0) ∧
      ∀ g ∈ boundedSpan V 1 (G : Set W), ∃ c : Fin 2 → K, (∀ i, c i ∈ V) ∧ g = ∑ i, c i • F i := by
    intro V hV
    obtain ⟨F, hF, hc⟩ := hStep L Ω K t x ht hx W (Fin 2) o G e M hC V hV
    refine ⟨F, fun i => (hF i).1, fun i j h => (hF i).2.1 j h, fun i h0 => budget_ne_zero (M i) V ?_, hc⟩
    rw [← (hF i).2.2, h0, map_zero]
  have hSpanTop : Submodule.span K (G : Set W) = ⊤ := by
    obtain ⟨F, hF, hz, hd, -⟩ := hframe V₀ hOverV0
    have hΔ := triangular_det_ne_zero o e F hz hd
    rw [eq_top_iff]
    intro w _
    rw [eq_combination_of_det_ne_zero e F hΔ w]
    exact add_mem (Submodule.smul_mem _ _ (mem_span_of (hF 0)))
      (Submodule.smul_mem _ _ (mem_span_of (hF 1)))
  have hhom : φ.IsHomogeneous m := by
    rw [← mem_homogeneousSubmodule]
    refine closure_le_of_smul_mem (H := (homogeneousSubmodule (Fin 2) K m).toAddSubgroup) (fun c g hg _ => ?_)
      (show φ ∈ boundedSpan V₀ (divisorValue D V₀) ((toMvPolynomial3 e '' (G : Set W)) ^ m) from hS V₀ hOverV0)
    exact Submodule.smul_mem _ c ((mem_homogeneousSubmodule _ _).2 (pow_image_isHomogeneous e _ m g hg))
  obtain ⟨a, w, ha, hw, hφa⟩ := homogeneous_eq_prod_linear e hhom hφ
  have hExistsN : ∀ i, ∃ N, IsLeadingDivisor L Ω G ⊥ (w i) N := fun i =>
    (hBase L Ω K t x ht hx W G ⊥ (w i)).1 hSpanTop (by simpa using hw i)
  choose N hN using hExistsN
  refine ⟨w, N, hN, effective_iff_exists_valuation_le.mpr ⟨a, ha, fun V hV => ?_⟩⟩
  rw [divisorValue_add, divisorValue_sum]
  obtain ⟨F, hF, hz, hd, hc⟩ := hframe V hV
  choose c hc0 hcLt2 using fun i => exists_ne_zero_valuation_eq_budget (N i) V
  have hu : ∀ i, c i • w i ∈ boundedSpan V 1 (G : Set W) := fun i => by
    obtain ⟨z, hz', hm⟩ := ((hN i).2 V hV (c i)).mpr (hcLt2 i).le
    rw [Submodule.mem_bot] at hz'
    rwa [hz', add_zero] at hm
  choose co hCoeffMem27 hcoe using fun i => hc _ (hu i)
  have hprim : ∀ i, ¬(V.valuation (co i 0) < 1 ∧ V.valuation (co i 1) < 1) := by
    rintro i ⟨hα, hβ⟩
    obtain ⟨δ, hCoeffValLe, hDeltaSpec, hδ1⟩ : ∃ δ : K, V.valuation (co i 0) ≤ V.valuation δ ∧
        V.valuation (co i 1) ≤ V.valuation δ ∧ V.valuation δ < 1 := by
      rcases le_total (V.valuation (co i 0)) (V.valuation (co i 1)) with h | h
      · exact ⟨co i 1, h, le_rfl, hβ⟩
      · exact ⟨co i 0, le_rfl, h, hα⟩
    have hDeltaNeZero : δ ≠ 0 := by
      rintro rfl
      have h0 : co i 0 = 0 := by simpa using hCoeffValLe
      have h1 : co i 1 = 0 := by simpa using hDeltaSpec
      have := hcoe i
      rw [Fin.sum_univ_two, h0, h1, zero_smul, zero_smul, add_zero] at this
      exact smul_ne_zero (hc0 i) (hw i) this
    have hValDeltaPos : 0 < V.valuation δ := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hDeltaNeZero)
    have heq : (δ⁻¹ * c i) • w i = (δ⁻¹ * co i 0) • F 0 + (δ⁻¹ * co i 1) • F 1 := by
      rw [← smul_smul, hcoe i, Fin.sum_univ_two, smul_add, smul_smul, smul_smul]
    have hmem : (δ⁻¹ * c i) • w i ∈ boundedSpan V 1 (G : Set W) := by
      rw [heq]
      refine add_mem (smul_mem_boundedSpan _ ?_ (hF 0)) (smul_mem_boundedSpan _ ?_ (hF 1)) <;>
        rw [mul_one, map_mul, map_inv₀, inv_mul_le_iff₀ hValDeltaPos, mul_one] <;> assumption
    have hle := ((hN i).2 V hV (δ⁻¹ * c i)).mp ⟨0, zero_mem _, by rwa [add_zero]⟩
    rw [← hcLt2 i, map_mul, map_inv₀, inv_mul_le_iff₀ hValDeltaPos] at hle
    have hcpos : 0 < V.valuation (c i) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc0 i))
    have hlt : V.valuation δ * V.valuation (c i) < 1 * V.valuation (c i) :=
      mul_lt_mul_of_pos_right hδ1 hcpos
    rw [one_mul] at hlt
    exact lt_irrefl _ (lt_of_le_of_lt hle hlt)
  have := ht.char
  have := CharZero.infinite L
  have hSubsingleton : ∀ i, {l : L | V.valuation (co i 0 + co i 1 * mapConstant Ω l) < 1}.Subsingleton := by
    intro i l hl l' hl'
    by_contra hNonzero
    have hu1 : V.valuation (mapConstant Ω (l - l') : K) = 1 := valuation_constantLift_eq_one hV (sub_ne_zero.mpr hNonzero)
    have hβ : V.valuation (co i 1) < 1 := by
      have heq : co i 1 * mapConstant Ω (l - l') =
          (co i 0 + co i 1 * mapConstant Ω l) - (co i 0 + co i 1 * mapConstant Ω l') := by
        simp only [mapConstant, map_sub]
        ring
      have h2 := V.valuation.map_sub (co i 0 + co i 1 * mapConstant Ω l) (co i 0 + co i 1 * mapConstant Ω l')
      rw [← heq, map_mul, hu1, mul_one] at h2
      exact lt_of_le_of_lt h2 (max_lt hl hl')
    have hα : V.valuation (co i 0) < 1 := by
      have heq : co i 0 = (co i 0 + co i 1 * mapConstant Ω l) - co i 1 * mapConstant Ω l := by ring
      rw [heq]
      refine lt_of_le_of_lt (V.valuation.map_sub _ _) (max_lt hl ?_)
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).mpr (hV l))) hβ
    exact hprim i ⟨hα, hβ⟩
  obtain ⟨l, hl⟩ := ((Set.finite_iUnion fun i => (hSubsingleton i).finite).infinite_compl).nonempty
  have hValEqOne : ∀ i, V.valuation (co i 0 + co i 1 * mapConstant Ω l) = 1 := fun i => by
    refine le_antisymm ((V.valuation_le_one_iff _).mpr
      (add_mem (hCoeffMem27 i 0) (mul_mem (hCoeffMem27 i 1) (hV l)))) (not_lt.mp fun h => hl ?_)
    exact Set.mem_iUnion.mpr ⟨i, h⟩
  obtain ⟨p, hp0, hp1⟩ := exists_point_eval_one_gamma e F (triangular_det_ne_zero o e F hz hd) (mapConstant Ω l)
  have hEvalLinearCombination : ∀ d : Fin 2 → K, eval p (toMvPolynomial3 e (∑ j, d j • F j)) = d 0 + d 1 * mapConstant Ω l := by
    intro d
    simp only [Fin.sum_univ_two, map_add, map_smul, smul_eval, hp0, hp1, mul_one]
  have hEvalLe : ∀ g ∈ (G : Set W), V.valuation (eval p (toMvPolynomial3 e g)) ≤ 1 := by
    intro g hg
    obtain ⟨d, hD, rfl⟩ := hc g (mem_closure_one_of_mem hg)
    rw [hEvalLinearCombination]
    exact (V.valuation_le_one_iff _).mpr (add_mem (hD 0) (mul_mem (hD 1) (hV l)))
  have hEvalPhiLe : V.valuation (eval p φ) ≤ divisorValue D V := by
    have h1 := map_mem_of_mem (aeval p).toLinearMap
      (show φ ∈ boundedSpan V (divisorValue D V) ((toMvPolynomial3 e '' (G : Set W)) ^ m) from hS V hV)
    have h2 : V.valuation ((aeval p).toLinearMap φ) ≤ divisorValue D V * 1 := valuation_le_of_mem_closure (fun s hs => by
      obtain ⟨g, hg, rfl⟩ := hs
      simpa [coe_aeval_eq_eval] using valuation_eval_pow_le_one e _ V p hEvalLe m g hg) h1
    simpa [coe_aeval_eq_eval] using h2
  have hwi : ∀ i, c i * eval p (toMvPolynomial3 e (w i)) = co i 0 + co i 1 * mapConstant Ω l := fun i => by
    rw [← hEvalLinearCombination, ← hcoe i, map_smul, smul_eval]
  have key : V.valuation a = V.valuation (eval p φ) * ∏ i, divisorValue (N i) V := by
    have h1 : ∏ i, V.valuation (c i * eval p (toMvPolynomial3 e (w i))) = 1 := by
      simp only [hwi, hValEqOne, Finset.prod_const_one]
    simp only [map_mul, Finset.prod_mul_distrib, hcLt2] at h1
    rw [hφa, eval_mul, eval_C, map_prod, map_mul, map_prod]
    calc V.valuation a = V.valuation a *
        ((∏ i, divisorValue (N i) V) * ∏ i, V.valuation (eval p (toMvPolynomial3 e (w i)))) := by rw [h1, mul_one]
      _ = _ := by ac_rfl
  rw [key]
  calc _ ≤ divisorValue D V * ∏ i, divisorValue (N i) V := mul_le_mul' hEvalPhiLe le_rfl
    _ = _ := mul_comm _ _


end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
