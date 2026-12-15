/- Reading edition
Bounds rational power-basis coordinates of number field elements via Lagrange
interpolation over separated conjugates, then packages the estimate with a computable
quadratic exponent bound.
-/

module
public import P.AbelianHeights.N.NumberFieldComputableBoundInputs
import P.AbelianHeights.P.PowerBasisCoefficientBounds
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Polynomial NumberField Module

private lemma mahlerMeasure_prod3 {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    (∏ i ∈ s, f i).mahlerMeasure = ∏ i ∈ s, (f i).mahlerMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mahlerMeasure_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, mahlerMeasure_mul, ih]

private lemma lagrange_basis_coeff_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℂ)
    {D : ℝ} (hD : 0 ≤ D) {d : ℕ} (hs : s.card ≤ d) (hsize : ∀ i ∈ s, ‖v i‖ ≤ Real.exp D)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Real.exp (-D) ≤ ‖v i - v j‖) {i : ι} (hi : i ∈ s) (k : ℕ) :
    ‖(Lagrange.basis s v i).coeff k‖ ≤ 2 ^ d * Real.exp (2 * D * d) := by
  have hinj : Set.InjOn v s := by
    intro a ha b hb hab
    by_contra hNonzero
    have := hsep a ha b hb hNonzero
    rw [hab, sub_self, norm_zero] at this
    exact (Real.exp_pos _).not_ge this
  have hmeas : (Lagrange.basis s v i).mahlerMeasure ≤ Real.exp (2 * D * d) := by
    rw [Lagrange.basis, mahlerMeasure_prod3]
    have hfac : ∀ j ∈ s.erase i, (Lagrange.basisDivisor (v i) (v j)).mahlerMeasure ≤
        Real.exp (2 * D) := by
      intro j hj
      have hji := Finset.ne_of_mem_erase hj
      have hjs := Finset.mem_of_mem_erase hj
      rw [Lagrange.basisDivisor, mahlerMeasure_mul, mahlerMeasure_const, mahlerMeasure_X_sub_C,
        norm_inv, show 2 * D = D + D by ring, Real.exp_add]
      have h1 : ‖v i - v j‖⁻¹ ≤ Real.exp D := by
        have hpos : 0 < ‖v i - v j‖ := lt_of_lt_of_le (Real.exp_pos _) (hsep i hi j hjs hji.symm)
        rw [inv_le_comm₀ hpos (Real.exp_pos _), ← Real.exp_neg]
        exact hsep i hi j hjs hji.symm
      have h2 : max 1 ‖v j‖ ≤ Real.exp D := max_le (Real.one_le_exp hD) (hsize j hjs)
      exact mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
    calc ∏ j ∈ s.erase i, (Lagrange.basisDivisor (v i) (v j)).mahlerMeasure
        ≤ ∏ _j ∈ s.erase i, Real.exp (2 * D) :=
          Finset.prod_le_prod₀ (fun _ _ => mahlerMeasure_nonneg _) hfac
      _ = Real.exp (2 * D) ^ (s.erase i).card := Finset.prod_const _
      _ ≤ Real.exp (2 * D) ^ d :=
          pow_le_pow_right₀ (Real.one_le_exp (by positivity))
            ((Finset.card_erase_le).trans hs)
      _ = Real.exp (2 * D * d) := by rw [← Real.exp_nat_mul]; ring_nf
  have hBasisDeg : (Lagrange.basis s v i).natDegree ≤ d := by
    rw [Lagrange.natDegree_basis hinj hi]
    omega
  calc ‖(Lagrange.basis s v i).coeff k‖
      ≤ ((Lagrange.basis s v i).natDegree.choose k : ℝ) * (Lagrange.basis s v i).mahlerMeasure :=
        norm_coeff_le_choose_mul_mahlerMeasure k _
    _ ≤ 2 ^ d * Real.exp (2 * D * d) := by
        gcongr
        · exact (mahlerMeasure_nonneg _)
        · calc ((Lagrange.basis s v i).natDegree.choose k : ℝ)
              ≤ 2 ^ (Lagrange.basis s v i).natDegree := by exact_mod_cast Nat.choose_le_two_pow _ _
            _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hBasisDeg

private lemma power_basis_coeff_bound {L : Type*} [Field L] [NumberField L] {d : ℕ}
    (hd : finrank ℚ L ≤ d) {θ : L} {D : ℝ} (hD : 0 ≤ D)
    (hsize : ∀ φ : L →+* ℂ, ‖φ θ‖ ≤ Real.exp D)
    (hsep : ∀ φ ψ : L →+* ℂ, φ ≠ ψ → Real.exp (-D) ≤ ‖φ θ - ψ θ‖) {α : L} {B : ℝ}
    (hα : ∀ φ : L →+* ℂ, ‖φ α‖ ≤ Real.exp B) (c : Fin (finrank ℚ L) → ℚ)
    (hc : α = ∑ k, (c k : L) * θ ^ (k : ℕ)) (k : Fin (finrank ℚ L)) :
    |(c k : ℝ)| ≤ (d + 1) * 2 ^ d * Real.exp (2 * D * d) * Real.exp B := by
  classical
  set s : Finset (L →+* ℂ) := Finset.univ with hs
  set v : (L →+* ℂ) → ℂ := fun φ => φ θ with hWitness
  set P : ℂ[X] := ∑ j : Fin (finrank ℚ L), C ((c j : ℚ) : ℂ) * X ^ (j : ℕ) with hP
  have hcard : s.card = finrank ℚ L := by
    rw [hs, Finset.card_univ, NumberField.Embeddings.card]
  have hinj : Set.InjOn v s := by
    intro φ _ ψ _ h
    by_contra hNonzero
    have := hsep φ ψ hNonzero
    simp only [hWitness] at h
    rw [h, sub_self, norm_zero] at this
    exact (Real.exp_pos _).not_ge this
  have heval : ∀ φ : L →+* ℂ, P.eval (v φ) = φ α := by
    intro φ
    simp [hP, hWitness, hc, eval_finsetSum, map_sum]
  have hInterp := Lagrange.eq_interpolate hinj (f := P)
    (by rw [hcard]; exact degree_sum_fin_lt _)
  have hcoeff : ((c k : ℚ) : ℂ) = ∑ φ ∈ s, φ α * (Lagrange.basis s v φ).coeff k := by
    have h1 : P.coeff k = (c k : ℂ) := by
      simp [hP, Fin.val_inj]
    rw [← h1, hInterp]
    simp [Lagrange.interpolate_apply, coeff_C_mul, heval]
  have hTermBound : ∀ φ ∈ s, ‖φ α * (Lagrange.basis s v φ).coeff k‖ ≤
      Real.exp B * (2 ^ d * Real.exp (2 * D * d)) := by
    intro φ hφ
    rw [norm_mul]
    exact mul_le_mul (hα φ)
      (lagrange_basis_coeff_bound s v hD (by rw [hcard]; exact hd) (fun ψ _ => hsize ψ)
        (fun φ _ ψ _ h => hsep φ ψ h) hφ k) (norm_nonneg _) (Real.exp_pos _).le
  rw [← Complex.norm_ratCast, hcoeff]
  calc ‖∑ φ ∈ s, φ α * (Lagrange.basis s v φ).coeff k‖
      ≤ ∑ φ ∈ s, ‖φ α * (Lagrange.basis s v φ).coeff k‖ := norm_sum_le _ _
    _ ≤ s.card • (Real.exp B * (2 ^ d * Real.exp (2 * D * d))) :=
        Finset.sum_le_card_nsmul _ _ _ hTermBound
    _ = (s.card : ℝ) * (2 ^ d * Real.exp (2 * D * d) * Real.exp B) := by
        rw [nsmul_eq_mul]; ring
    _ ≤ (d + 1) * (2 ^ d * Real.exp (2 * D * d) * Real.exp B) := by
        gcongr
        have : s.card ≤ d := by rw [hcard]; exact hd
        exact_mod_cast this.trans (Nat.le_succ d)
    _ = (d + 1) * 2 ^ d * Real.exp (2 * D * d) * Real.exp B := by ring

private lemma coeff_bound_le_exp {N d C₁ : ℕ} (hd : d ≤ N) (hC₁ : C₁ ≤ N) (B : ℝ) :
    (d + 1) * 2 ^ d * Real.exp (2 * (C₁ : ℝ) * d) * Real.exp B ≤
      Real.exp (B + ((2 * N * (N + 1) : ℕ) : ℝ)) := by
  have h1 : ((d : ℝ) + 1) ≤ Real.exp d := by
    have := Real.add_one_le_exp (d : ℝ)
    linarith
  have h2 : (2 : ℝ) ^ d ≤ Real.exp d := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    calc (2 : ℝ) ^ d ≤ Real.exp 1 ^ d := pow_le_pow_left₀ (by norm_num) he d
      _ = Real.exp d := by rw [← Real.exp_nat_mul, mul_one]
  have hdR : (d : ℝ) ≤ N := by exact_mod_cast hd
  have hC1LeN : (C₁ : ℝ) ≤ N := by exact_mod_cast hC₁
  have hC1DLe : (C₁ : ℝ) * d ≤ N * N :=
    mul_le_mul hC1LeN hdR (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc (d + 1) * 2 ^ d * Real.exp (2 * (C₁ : ℝ) * d) * Real.exp B
      ≤ Real.exp d * Real.exp d * Real.exp (2 * (C₁ : ℝ) * d) * Real.exp B := by
        gcongr
    _ = Real.exp (d + d + 2 * (C₁ : ℝ) * d + B) := by simp only [Real.exp_add]
    _ ≤ Real.exp (B + ((2 * N * (N + 1) : ℕ) : ℝ)) := by
        apply Real.exp_le_exp.mpr
        push_cast
        nlinarith

private lemma computable_two_mul_self_mul_succ : Computable fun N : ℕ => 2 * N * (N + 1) :=
  (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
    Primrec.succ).to_comp

theorem computable_power_basis_bound : ComputablePowerBasisBound := by
  refine ⟨fun N => 2 * N * (N + 1), computable_two_mul_self_mul_succ, ?_⟩
  intro N d C₁ hC1Bound hNBound L _ _ hd
  obtain ⟨C₂, hC₂⟩ := power_basis_coefficient_bounds d (C₁ : ℝ)
  obtain ⟨hMain, hAux⟩ := hC₂ L hd
  refine ⟨fun θ hθ hsize hsep α B hα => ?_, hAux⟩
  obtain ⟨c, hc, -⟩ := hMain θ hθ hsize hsep α B hα
  exact ⟨c, hc, fun k => (power_basis_coeff_bound hd (Nat.cast_nonneg C₁) hsize hsep hα c hc k).trans
    (coeff_bound_le_exp hC1Bound hNBound B)⟩

end ArithmeticCore.AbelianHeights2
