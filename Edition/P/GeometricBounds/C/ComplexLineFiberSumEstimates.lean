/- Reading edition
Proves that a polynomial nonvanishing at a base point has finitely many zeros along any
complex line, represents the fiber sum of squared moduli locally via analytic functions,
and establishes polynomial growth along lines.
-/

import P.GeometricBounds.F.FiberSumsAndLocalSectionUniqueness

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

namespace LineRestriction2

variable {X ι : Type} [TopologicalSpace X] [Fintype ι] {n : ℕ} {U : BranchedDomain X n} {f : ι → X → ℂ}

theorem finite_line_zeros_of_eval_ne_zero {Δ : MvPolynomial (Fin n) ℂ} {ξ : ComplexVec n} (hξ : MvPolynomial.eval ξ Δ ≠ 0) (v : ComplexVec n) :
    {s : ℂ | MvPolynomial.eval (ξ + s • v) Δ = 0}.Finite := by
  let P : Polynomial ℂ := MvPolynomial.aeval (fun i => Polynomial.C (ξ i) + Polynomial.C (v i) * Polynomial.X) Δ
  have hP : ∀ s : ℂ, P.eval s = MvPolynomial.eval (ξ + s • v) Δ := fun s => by
    simp only [P]
    clear hξ P
    induction Δ using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, mul_comm s]
  have h0 : P ≠ 0 := fun h => hξ (by simpa [h] using (hP 0).symm)
  simpa only [Polynomial.IsRoot, hP] using Polynomial.finite_setOfPred_isRoot h0

theorem exists_local_analytic_fiber_sum_line (sh : BranchedDomainBasicProperties) (hU : U.IsFiniteCover) (hf : ∀ i, U.IsRegularAlong (f i)) (ξ v : ComplexVec n) {s : ℂ}
    (hs : MvPolynomial.eval (ξ + s • v) U.Δ ≠ 0) : ∃ (k : ℕ) (g : Fin k → ℂ → ℂ), (∀ i, AnalyticAt ℂ (g i) s) ∧
      ∀ᶠ z in 𝓝 s, ∑ᶠ x ∈ U.stableLead (ξ + z • v), exists_lattice_matrix_factorization f x = exists_lattice_matrix_factorization g z := by
  obtain ⟨r, hr, σ, -, h1, h2⟩ := exists_ball_sections_bij_on_fibers sh hU hs
  have hl : Differentiable ℂ fun z : ℂ => ξ + z • v := by fun_prop
  have ho : IsOpen ((fun z : ℂ => ξ + z • v) ⁻¹' ball (ξ + s • v) r) := isOpen_ball.preimage hl.continuous
  have hm := ho.mem_nhds (show s ∈ _ from mem_ball_self hr)
  let e := Fintype.equivFin (Fin U.indexWeight × ι)
  refine ⟨_, fun j z => f (e.symm j).2 (σ (e.symm j).1 (ξ + z • v)), fun j => ?_, ?_⟩
  · exact ((hf _ _ _ (h1 _)).comp hl.differentiableOn fun _ hz => hz).analyticAt hm
  · filter_upwards [hm] with z hz
    rw [finsum_mem_eq_sum_of_bijOn (h2 _ hz)]
    simp only [exists_lattice_matrix_factorization, Hyperbolic2.normSq2]
    rw [e.symm.sum_comp fun j => ‖f j.2 (σ j.1 (ξ + z • v))‖ ^ 2, Fintype.sum_prod_type]

theorem fiber_sum_line_le_mul_pow (sh : BranchedDomainBasicProperties) (hU : U.IsFiniteCover) {m : ℕ} (hf : ∀ i, f i ∈ U.boundedStepPoints ((m : ℝ) • U.α))
    (ξ v : ComplexVec n) : ∃ C : ℝ, ∀ s : ℂ, ∑ᶠ x ∈ U.stableLead (ξ + s • v), exists_lattice_matrix_factorization f x ≤ C * (1 + ‖s‖ ^ 2) ^ m := by
  choose C hC using fun i => (hf i).2.2
  have hK : ∀ s : ℂ, 1 + normSq2 (ξ + s • v) ≤ (1 + 2 * normSq2 ξ + 2 * normSq2 v) * (1 + ‖s‖ ^ 2) := fun s => by
    have h := sum_norm_sq_add_le ξ (s • v)
    rw [sum_norm_sq_smul4] at h
    nlinarith [sum_norm_sq_nonneg19 v, mul_nonneg (sum_norm_sq_nonneg19 ξ) (sq_nonneg ‖s‖), sq_nonneg ‖s‖]
  have hK₀ : 0 ≤ 1 + 2 * normSq2 ξ + 2 * normSq2 v := by linarith [sum_norm_sq_nonneg19 ξ, sum_norm_sq_nonneg19 v]
  refine ⟨U.indexWeight * ((∑ i, |C i|) * (1 + 2 * normSq2 ξ + 2 * normSq2 v) ^ m), fun s => ?_⟩
  by_cases hs : MvPolynomial.eval (ξ + s • v) U.Δ = 0
  · rw [fiber_eq_empty_of_discriminant_zero hU hs, finsum_mem_empty]
    positivity
  obtain ⟨r, hr, σ, -, h1, h2⟩ := exists_ball_sections_bij_on_fibers sh hU hs
  have hm := mem_ball_self (x := ξ + s • v) hr
  rw [finsum_mem_eq_sum_of_bijOn (h2 _ hm), mul_assoc, mul_assoc, ← mul_pow, Finset.sum_mul]
  refine (Finset.sum_le_card_nsmul _ _ (∑ i, |C i| * ((1 + 2 * normSq2 ξ + 2 * normSq2 v) * (1 + ‖s‖ ^ 2)) ^ m)
    fun j _ => Finset.sum_le_sum fun i _ => ?_).trans_eq (by simp)
  have h := hC i _ ((h1 j).2.2 _ hm).1
  rw [Pi.smul_apply, smul_eq_mul, exp_nat_mul_weight, ((h1 j).2.2 _ hm).2] at h
  have h0 := one_add_sum_norm_sq_pos (ξ + s • v)
  exact h.trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ h0.le (hK s) m) (by positivity) (abs_nonneg _))

end LineRestriction2

end ArithmeticCore.MilnorWood2.ChartCover2
