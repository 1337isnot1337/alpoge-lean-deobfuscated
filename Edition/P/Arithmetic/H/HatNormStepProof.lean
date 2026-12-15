/- Reading edition
Proves the hat norm step from the ground relation and coordinate grading. A helper bounds
the norm of a combination of unit vectors in a unit subobject by the largest coefficient
valuation.
-/

import P.Arithmetic.G.GluingAndOrthonormalityStatements
import P.Arithmetic.G.GaussPointAndNodeFiberLemmas
import P.Arithmetic.R.ResidueReductionCalculus

namespace ArithmeticCore.ValuedFunctionFields.Statements3

open Module Conjugation
open scoped Classical NNReal

theorem ValuedModule.norm_sum_smul_le_of_unit {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
    {W : Submodule Ω V} (h : HasOrthogonalBasis b ν W) {κ : Type} [Fintype κ] (c : κ → Ω) (q : κ → V) (s : ℝ≥0)
    (hc : ∀ i, b (c i) ≤ s) (hq : ∀ i, q i ∈ W ∧ ν (q i) ≤ 1) : ν (∑ i, c i • q i) ≤ s := by
  obtain ⟨r, e, rfl, hon⟩ := h
  choose x hx using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).1 (hq i).1
  rw [show ∑ i, c i • q i = ∑ j, (∑ i, c i * x i j) • e j by
    simp only [← hx, Finset.smul_sum, Finset.sum_smul, mul_smul]
    exact Finset.sum_comm, hon]
  refine Finset.sup_le fun j _ => b.map_sum_le fun i _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_right' (((orthonormal_unit_norm_and_coeff_le hon).2 _ j).trans (hx i ▸ (hq i).2))).trans (hc i)

theorem hat_norm_bound : HatNormStep := by
  intro hPrelim hInduct hExtend hb L Ω F _ _ _ _ _ _ t ht hg C n hn b q hq
  have hRhoSmul : ∀ γ (a : Ω) f, C.ρ γ (a • f) = γ a • C.ρ γ f := fun γ a f => by
    rw [Algebra.smul_def, map_mul, C.hFixed66, Algebra.smul_def]
  have one : ∀ n b, ∀ q ∈ C.X.R n 0, (∀ γ, C.ρ γ q = q) → C.ν n b q ≤ 1 → C.hat n b q ≤ 1 := fun n b q h1 h2 h3 =>
    csInf_le' ⟨1, fun _ => 1, fun _ => q, fun _ => ⟨h1, h2, h3⟩, by simp, by simp⟩
  obtain ⟨r, e, he, inv, hInvProp, hon, rat⟩ := hb L Ω F t ht hg C b n hn
  have em : ∀ j, e j ∈ C.X.R n 0 := fun j => he ▸ Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (he.ge hq)
  refine ⟨ValuedModule.norm_sum_smul_le_of_unit (hExtend L Ω F t ht hg C b n hn).1 _ _ _ ((orthonormal_unit_norm_and_coeff_le hon).2 x) fun j => ⟨em j, hInvProp j⟩, fun h => ?_,
    fun γ b' h => ?_, fun n' hn' q' hq' => ?_⟩
  · rw [hon]
    rcases (Finset.univ : Finset (Fin r)).eq_empty_or_nonempty with h0 | h0
    · exact ⟨0, zero_mem _, by simp [h0]⟩
    · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup _ h0 fun j => b.1 (x j)
      exact ⟨_, rat x h j, hj⟩
  · have mv : ∀ q, C.ν n b' q = C.ν n b (C.ρ γ q) :=
      (hInduct Ω F C.X ⟨C.ρ γ, γ.toRingEquiv, C.hFixed66 γ⟩ (C.fix γ)).2.2 n b.1 b'.1 h
    obtain ⟨r', e', hrProp2, inv', hPrimeEstimate2, hNormBound51, -⟩ := hb L Ω F t ht hg C b' n hn
    refine ⟨mv _, le_antisymm ?_ ?_⟩
    · simp only [map_sum, hRhoSmul, inv]
      exact ValuedModule.norm_sum_smul_le_of_unit ⟨_, _, hrProp2, hNormBound51⟩ _ _ _ (fun j => (h _).le.trans ((orthonormal_unit_norm_and_coeff_le hon).2 (fun j => γ (x j)) j))
        fun j => ⟨em j, one n b' _ (em j) (inv · j) (by rw [mv, inv]; exact hInvProp j)⟩
    · obtain ⟨x', hx'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hrProp2.ge hq)
      have em' : ∀ j, e' j ∈ C.X.R n 0 := fun j => hrProp2 ▸ Submodule.subset_span ⟨j, rfl⟩
      rw [← hx']
      simp only [map_sum, hRhoSmul, inv']
      exact ValuedModule.norm_sum_smul_le_of_unit ⟨_, _, he, hon⟩ _ _ _ (fun j => (h _).ge.trans ((orthonormal_unit_norm_and_coeff_le hNormBound51).2 x' j))
        fun j => ⟨em' j, one n b _ (em' j) (inv' · j) (by rw [← inv' γ, ← mv]; exact hPrimeEstimate2 j)⟩
  · obtain ⟨r', e', hrProp2, inv', hPrimeEstimate2, hNormBound51, -⟩ := hb L Ω F t ht hg C b n' hn'
    obtain ⟨r₂, e₂, he₂, -, -, hOnSpec, -⟩ := hb L Ω F t ht hg C b (n + n') (by omega)
    obtain ⟨x', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hrProp2.ge hq')
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    simp only [smul_mul_smul_comm]
    refine ValuedModule.norm_sum_smul_le_of_unit ⟨_, _, he₂, hOnSpec⟩ _ _ _ (fun y => ?_) fun y => ?_
    · rw [map_mul]
      exact mul_le_mul' ((orthonormal_unit_norm_and_coeff_le hon).2 x _) ((orthonormal_unit_norm_and_coeff_le hNormBound51).2 x' _)
    · obtain ⟨h1, h2⟩ := (hExtend L Ω F t ht hg C b n hn).2 n' hn' _ (em y.1) _
        (hrProp2 ▸ Submodule.subset_span ⟨y.2, rfl⟩ : e' y.2 ∈ _)
      exact ⟨h1, one _ b _ h1 (fun γ => by rw [map_mul, inv, inv']) (h2.trans (mul_le_one' (hInvProp _) (hPrimeEstimate2 _)))⟩

end ArithmeticCore.ValuedFunctionFields.Statements3
