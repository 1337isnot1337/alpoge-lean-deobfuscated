/- Reading edition
Turns modular relations between j-values into integer matrices of positive determinant
acting on the upper half-plane, uniformly along analytic families, and builds analytic
families matching a given algebraic configuration.
-/

import Mathlib
import P.AdditionalResults.E.EffectiveModularRelationAssembly
import P.AdditionalResults.A.AnalyticCurveThroughConfiguration
import P.AdditionalResults.J.JFunctionAnalyticCurveRelations
import P.AdditionalResults.G.GermAndAnalyticArcFoundations
import P.AdditionalResults.I.IsogenyMatrixArithmeticProofs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveModularRelations.B

open Filter Topology MvPolynomial
open ModularFiniteness.Z (EntrywiseAnalyticAt OpenUnitInterval)

noncomputable section

def twoPiIDivTwelveMul (f : EntrywiseAnalyticAt) (s : OpenUnitInterval) : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (f : OpenUnitInterval → ℂ) s / 12

def coordinateOrTime {n : ℕ} (z : Fin n → EntrywiseAnalyticAt) (o : Option (Fin n)) (s : OpenUnitInterval) : ℂ :=
  o.elim ((s : ℝ) : ℂ) fun b => twoPiIDivTwelveMul (z b) s

theorem denom_ne_zero4 {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : 0 < M.det) {w : ℂ} (hw : 0 < w.im) :
    (M 1 0 : ℂ) * w + M 1 1 ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  simp at h1
  rcases h1 with h1 | h1
  · rw [h1] at h
    simp at h
    rw [Matrix.det_fin_two, h, h1] at hM
    simp at hM
  · exact hw.ne' h1

theorem exists_isogeny_matrix_of_modular {N : ℕ} {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im)
    (h : ModularUnlikelyIntersections.IsModularRelated N (ModularFiniteness.jComplex a) (ModularFiniteness.jComplex b)) : ∃ M : Matrix (Fin 2) (Fin 2) ℤ, ModularUnlikelyIntersections.IsPosDetMobiusImage M b a := by
  have hN := ModularUnlikelyIntersections.J.IsogenyArithmetic.pos_level_of_isogeny_related h
  obtain ⟨τ, τ', hτ', h1, h2⟩ := h
  obtain ⟨α, hα⟩ := ModularUnlikelyIntersections.J.j_fiber_eq_orbit_holds τ ⟨a, ha⟩ (h1.symm.trans (dif_pos ha))
  obtain ⟨β, hβ⟩ := ModularUnlikelyIntersections.J.j_fiber_eq_orbit_holds τ' ⟨b, hb⟩ (h2.symm.trans (dif_pos hb))
  have m1 : ModularUnlikelyIntersections.IsPosDetMobiusImage ((β⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) b τ' := by
    have := ModularUnlikelyIntersections.J.IsogenyArithmetic.mobiusRelated_inv_smul β τ'
    rwa [← hβ] at this
  have hDegreeRelation : ModularUnlikelyIntersections.IsPosDetMobiusImage (ModularFiniteness.Z.JCurveRelations.adjugateMatrix (ModularUnlikelyIntersections.J.degree4 N)) τ' τ :=
    ModularFiniteness.Z.JCurveRelations.posDetMobiusImage_adjugate_symm (by rw [hτ']; exact ModularUnlikelyIntersections.J.IsogenyArithmetic.mobiusRelated_diag_mul N hN τ)
  have hAlphaRelation : ModularUnlikelyIntersections.IsPosDetMobiusImage (α : Matrix (Fin 2) (Fin 2) ℤ) τ a := by
    have := ModularUnlikelyIntersections.J.IsogenyArithmetic.mobiusRelated_SL_smul α τ
    rwa [← hα] at this
  exact ⟨_, ModularUnlikelyIntersections.J.IsogenyArithmetic.mobiusRelated_mul (ModularUnlikelyIntersections.J.IsogenyArithmetic.mobiusRelated_mul m1 hDegreeRelation) hAlphaRelation⟩

theorem exists_uniform_matrix_of_modular_family {N : ℕ} (z w : EntrywiseAnalyticAt) (hz : ∀ s, 0 < ((z : OpenUnitInterval → ℂ) s).im) (hw : ∀ s, 0 < ((w : OpenUnitInterval → ℂ) s).im)
    (h : ∀ s, ModularUnlikelyIntersections.IsModularRelated N (ModularFiniteness.jComplex ((z : OpenUnitInterval → ℂ) s)) (ModularFiniteness.jComplex ((w : OpenUnitInterval → ℂ) s))) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, ∀ s, ModularUnlikelyIntersections.IsPosDetMobiusImage M ((w : OpenUnitInterval → ℂ) s) ((z : OpenUnitInterval → ℂ) s) := by
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  obtain ⟨M, -, hM⟩ := ModularFiniteness.Z.JCurveRelations.exists_uncountable_of_cover ModularFiniteness.Z.JCurveRelations.param_space_not_countable
    (Set.countable_univ (α := Matrix (Fin 2) (Fin 2) ℤ))
    (fun M => {s | ModularUnlikelyIntersections.IsPosDetMobiusImage M ((w : OpenUnitInterval → ℂ) s) ((z : OpenUnitInterval → ℂ) s)}) (fun s _ => by
      obtain ⟨M, hM⟩ := exists_isogeny_matrix_of_modular (hz s) (hw s) (h s)
      exact Set.mem_biUnion (Set.mem_univ M) hM)
  exact ⟨M, ModularFiniteness.Z.JCurveRelations.mobius_relation_of_uncountable ModularFiniteness.Z.GermAnalyticFoundations.analytic_zeros_countable_holds w.2 z.2 M _ hM fun s hs => hs⟩

theorem exists_modular_poly_in_coords (hΦ : ExistsFrobFrameOperator) {n : ℕ} (k : IntermediateField ℚ ℂ) (i a : Fin n) (N : ℕ) (hN : 0 < N) :
    ∃ G : MvPolynomial (Fin n) k, ∀ y : Fin n → ℂ, aeval y G = 0 ↔ ModularUnlikelyIntersections.IsModularRelated N (y i) (y a) := by
  obtain ⟨Φ, -, hPhiRelation⟩ := hΦ N hN
  refine ⟨rename ![i, a] (Φ.map (algebraMap ℚ k)), fun y => ?_⟩
  have e : y ∘ ![i, a] = ![y i, y a] := by funext j; fin_cases j <;> rfl
  rw [aeval_rename, MvPolynomial.aeval_map_algebraMap, e, hPhiRelation]

theorem exists_analytic_family_of_setup (hΦ : ExistsFrobFrameOperator) {n : ℕ} (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n))
    (hP : SlotIndex k x J T1 I) :
    ∃ z : Fin n → EntrywiseAnalyticAt, (∀ i s, 0 < ((z i : OpenUnitInterval → ℂ) s).im) ∧
      (∀ i, (fun s => ModularFiniteness.jComplex ((z i : OpenUnitInterval → ℂ) s)) ∈ EntrywiseAnalyticAt) ∧
      (∀ G : MvPolynomial (Fin n) k,
        (∀ s, aeval (fun i => ModularFiniteness.jComplex ((z i : OpenUnitInterval → ℂ) s)) G = 0) ↔ aeval x G = 0) ∧
      (∀ i, (∃ c, ∀ s, (z i : OpenUnitInterval → ℂ) s = c) ↔ i ∈ J) ∧
      ∀ i, i ∉ J → ∃ (o : Option (Fin n)) (c0 c1 c2 finiteness_branch_of_auxiliary_results : ℂ), (∀ b, o = some b → b ∈ T1 \ I) ∧
        ∀ s, c2 * coordinateOrTime z o s + finiteness_branch_of_auxiliary_results ≠ 0 ∧ twoPiIDivTwelveMul (z i) s * (c2 * coordinateOrTime z o s + finiteness_branch_of_auxiliary_results) = c0 * coordinateOrTime z o s + c1 := by
  obtain ⟨z, hZProperty, hj, hrel, hZAux, hcst⟩ := exists_analytic_curve_linear_on_basis k x J T1 I hP
  refine ⟨z, hZProperty, hj, hrel, hcst, fun i hi => ?_⟩
  obtain ⟨a, hAProperty, N, hN⟩ := hP.exists_consistency_pow i hi
  obtain ⟨G, hG⟩ := exists_modular_poly_in_coords hΦ k i a N (ModularUnlikelyIntersections.J.IsogenyArithmetic.pos_level_of_isogeny_related hN)
  obtain ⟨M, hM⟩ := exists_uniform_matrix_of_modular_family (z i) (z a) (hZProperty i) (hZProperty a) fun s => (hG _).1 ((hrel G).2 ((hG x).2 hN) s)
  have hd : ∀ s, (M 1 0 : ℂ) * (z a : OpenUnitInterval → ℂ) s + M 1 1 ≠ 0 := fun s => denom_ne_zero4 (hM s).1 (hZProperty a s)
  by_cases haI : a ∈ I
  · obtain ⟨u, v, huv⟩ := hZAux a haI
    refine ⟨none, 2 * Real.pi * Complex.I / 12 * M 0 0 * v, 2 * Real.pi * Complex.I / 12 * (M 0 0 * u + M 0 1),
      M 1 0 * v, M 1 0 * u + M 1 1, fun b hb => absurd hb (by simp), fun s => ?_⟩
    have e : (M 1 0 : ℂ) * v * coordinateOrTime z none s + (M 1 0 * u + M 1 1) = M 1 0 * (z a : OpenUnitInterval → ℂ) s + M 1 1 := by
      rw [huv]; simp only [coordinateOrTime, Option.elim_none]; ring
    refine ⟨by rw [e]; exact hd s, ?_⟩
    rw [e]
    have h2 := (hM s).2
    simp only [coordinateOrTime, Option.elim_none, twoPiIDivTwelveMul]
    rw [huv] at h2 ⊢
    linear_combination (-(2 * (Real.pi : ℂ) * Complex.I / 12)) * h2
  · have hκ : (2 * (Real.pi : ℂ) * Complex.I / 12) ≠ 0 := by simp [Real.pi_ne_zero]
    refine ⟨some a, M 0 0, 2 * Real.pi * Complex.I / 12 * M 0 1, M 1 0 / (2 * Real.pi * Complex.I / 12), M 1 1,
      fun b hb => by cases hb; exact Finset.mem_sdiff.2 ⟨hAProperty, haI⟩, fun s => ?_⟩
    have e : (M 1 0 : ℂ) / (2 * Real.pi * Complex.I / 12) * coordinateOrTime z (some a) s + M 1 1 =
        M 1 0 * (z a : OpenUnitInterval → ℂ) s + M 1 1 := by
      simp only [coordinateOrTime, Option.elim_some, twoPiIDivTwelveMul]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (z a : OpenUnitInterval → ℂ) s / 12 =
        2 * Real.pi * Complex.I / 12 * (z a : OpenUnitInterval → ℂ) s by ring, ← mul_assoc, div_mul_cancel₀ _ hκ]
    refine ⟨by rw [e]; exact hd s, ?_⟩
    rw [e]
    have h2 := (hM s).2
    simp only [coordinateOrTime, Option.elim_some, twoPiIDivTwelveMul]
    linear_combination (-(2 * (Real.pi : ℂ) * Complex.I / 12)) * h2

end

end EffectiveModularRelations.B
