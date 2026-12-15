/- Reading edition
Proves that growth-bounded holomorphic sections form a vector space closed under products
and that polynomials in shifted coordinates times products of sections lie in suitable
weighted spaces.
-/

import P.GeometricBounds.T.TowerVolumeArgumentCore

noncomputable section

open Filter Topology

namespace ArithmeticCore.MilnorWood2.Core.FiniteBaseLocusGivesSystem.SectionAlgebra

open Hyperbolic2 (ComplexVec normSq2)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n}

omit [TopologicalSpace X] in
private lemma alpha_nonneg (x : X) : 0 ≤ U.α x := by
  unfold BranchedDomain.α
  apply Real.log_nonneg
  have : 0 ≤ normSq2 (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

theorem zero_mem_sections (φ : X → ℝ) : (fun _ => (0 : ℂ)) ∈ U.boundedStepPoints φ :=
  ⟨fun _ _ _ => differentiableOn_const 0, fun _ _ => rfl, 0, fun x _ => by simp⟩

theorem add_mem_sections {φ : X → ℝ} {f g : X → ℂ} (hf : f ∈ U.boundedStepPoints φ) (hg : g ∈ U.boundedStepPoints φ) :
    (fun z => f z + g z) ∈ U.boundedStepPoints φ := by
  obtain ⟨hfh, hfZero13, C₁, hC₁⟩ := hf
  obtain ⟨hgh, hg0, C₂, hC₂⟩ := hg
  refine ⟨fun O σ h => (hfh O σ h).add (hgh O σ h), fun x hx => by simp [hfZero13 x hx, hg0 x hx],
    2 * C₁ + 2 * C₂, fun x hx => ?_⟩
  have h1 := hC₁ x hx
  have h2 := hC₂ x hx
  have h3 : ‖f x + g x‖ ^ 2 ≤ (‖f x‖ + ‖g x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]

theorem const_mul_mem_sections {φ : X → ℝ} (a : ℂ) {f : X → ℂ} (hf : f ∈ U.boundedStepPoints φ) : (fun z => a * f z) ∈ U.boundedStepPoints φ := by
  obtain ⟨hfh, hfZero13, C, hC⟩ := hf
  refine ⟨fun O σ h => (hfh O σ h).const_mul a, fun x hx => by simp [hfZero13 x hx], ‖a‖ ^ 2 * C, fun x hx => ?_⟩
  rw [norm_mul, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC x hx) (sq_nonneg _)

private lemma exists_sq_norm_bound {φ : X → ℝ} {f : X → ℂ} (hf : f ∈ U.boundedStepPoints φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x) := by
  obtain ⟨-, -, C, hC⟩ := hf
  exact ⟨max C 0, le_max_right _ _, fun x hx =>
    (hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩

theorem bounded_step_points_smul_alpha_mono {a b : ℕ} (hab : a ≤ b) : U.boundedStepPoints ((a : ℝ) • U.α) ⊆ U.boundedStepPoints ((b : ℝ) • U.α) := by
  intro f hf
  obtain ⟨C, hCNonneg, hC⟩ := exists_sq_norm_bound hf
  refine ⟨hf.1, hf.2.1, C, fun x hx => (hC x hx).trans (mul_le_mul_of_nonneg_left ?_ hCNonneg)⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (alpha_nonneg x))

theorem mul_mem_bounded_step_points_add {a b : ℕ} {f g : X → ℂ} (hf : f ∈ U.boundedStepPoints ((a : ℝ) • U.α)) (hg : g ∈ U.boundedStepPoints ((b : ℝ) • U.α)) :
    (fun z => f z * g z) ∈ U.boundedStepPoints (((a + b : ℕ) : ℝ) • U.α) := by
  obtain ⟨C₁, hC1Nonneg, hC₁⟩ := exists_sq_norm_bound hf
  obtain ⟨C₂, hC2Nonneg, hC₂⟩ := exists_sq_norm_bound hg
  refine ⟨fun O σ h => (hf.1 O σ h).mul (hg.1 O σ h), fun x hx => by simp [hf.2.1 x hx], C₁ * C₂,
    fun x hx => ?_⟩
  rw [norm_mul, mul_pow]
  have := mul_le_mul (hC₁ x hx) (hC₂ x hx) (sq_nonneg _) (mul_nonneg hC1Nonneg (Real.exp_pos _).le)
  refine this.trans (le_of_eq ?_)
  simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_add, add_mul, Real.exp_add]
  ring

private lemma differentiable_eval_shift {n : ℕ} (basePoint28 : ComplexVec n) (s : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ξ : ComplexVec n => MvPolynomial.eval (ξ - basePoint28) s := by
  induction s using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact differentiable_const a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X, Pi.sub_apply]
    exact hp.mul ((differentiable_apply i).sub_const _)

private lemma eval_shift_poly_growth {n T : ℕ} (basePoint28 : ComplexVec n) (s : MvPolynomial (Fin n) ℂ) (hs : s.totalDegree ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : ComplexVec n, ‖MvPolynomial.eval (ξ - basePoint28) s‖ ≤ M * (1 + normSq2 ξ) ^ T := by
  set K : ℝ := 1 + ∑ i, ‖basePoint28 i‖
  have hK : 1 ≤ K := by
    have : 0 ≤ ∑ i, ‖basePoint28 i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    linarith
  refine ⟨(∑ d ∈ s.support, ‖s.coeff d‖) * K ^ T,
    mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (pow_nonneg (by linarith) _), fun ξ => ?_⟩
  set ρ : ℝ := 1 + normSq2 ξ
  have hNormSqNonneg : 0 ≤ normSq2 ξ := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hρ : 1 ≤ ρ := by linarith
  have hCoordBound : ∀ i, ‖(ξ - basePoint28) i‖ ≤ K * ρ := by
    intro i
    have h1 : ‖ξ i‖ ^ 2 ≤ normSq2 ξ :=
      Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have h2 : ‖ξ i‖ ≤ ρ := by nlinarith [sq_nonneg (‖ξ i‖ - 1)]
    have h3 : ‖basePoint28 i‖ ≤ K - 1 := by
      have := Finset.single_le_sum (f := fun j => ‖basePoint28 j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
      simp only [K]; linarith
    calc ‖(ξ - basePoint28) i‖ ≤ ‖ξ i‖ + ‖basePoint28 i‖ := by rw [Pi.sub_apply]; exact norm_sub_le _ _
      _ ≤ ρ + (K - 1) * ρ := by nlinarith
      _ = K * ρ := by ring
  have hOneLeKRho : 1 ≤ K * ρ := one_le_mul_of_one_le_of_one_le hK hρ
  rw [MvPolynomial.eval_eq', mul_assoc, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i, ‖(ξ - basePoint28) i ^ d i‖ ≤ ∏ i, (K * ρ) ^ d i := by
        refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hCoordBound i) _
    _ = (K * ρ) ^ (∑ i, d i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (K * ρ) ^ T := by
        refine pow_le_pow_right₀ hOneLeKRho ((le_of_eq ?_).trans ((MvPolynomial.le_totalDegree hd).trans hs))
        rw [Finsupp.sum_fintype]
        intro; rfl
    _ = K ^ T * ρ ^ T := mul_pow _ _ _

private lemma indicator_poly_mem_sections {T : ℕ} (s : MvPolynomial (Fin n) ℂ) (basePoint28 : ComplexVec n) (hs : s.totalDegree ≤ T) :
    (fun z => U.Ω.indicator (fun z => MvPolynomial.eval (U.p z - basePoint28) s) z) ∈ U.boundedStepPoints (((2 * T : ℕ) : ℝ) • U.α) := by
  obtain ⟨M, hMNonneg, hM⟩ := eval_shift_poly_growth basePoint28 s hs
  refine ⟨fun O σ h => ?_, fun x hx => Set.indicator_of_notMem hx _, M ^ 2, fun x hx => ?_⟩
  · refine ((differentiable_eval_shift basePoint28 s).differentiableOn).congr fun ξ hξ => ?_
    obtain ⟨hMapsTo, hSigmaMem⟩ := h.2.2 ξ hξ
    simp [Set.indicator_of_mem hMapsTo, hSigmaMem]
  · dsimp only
    rw [Set.indicator_of_mem hx]
    have hρ : 0 < 1 + normSq2 (U.p x) := by
      have : 0 ≤ normSq2 (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
      linarith
    have hExpSqEq : Real.exp ((((2 * T : ℕ) : ℝ) • U.α) x) = ((1 + normSq2 (U.p x)) ^ T) ^ 2 := by
      simp only [Pi.smul_apply, smul_eq_mul, BranchedDomain.α]
      rw [Real.exp_nat_mul, Real.exp_log hρ, ← pow_mul, mul_comm T 2]
    rw [hExpSqEq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM _) 2

private lemma mul_pow_mem_sections {c k : ℕ} {g h : X → ℂ} (hg : g ∈ U.boundedStepPoints ((c : ℝ) • U.α))
    (hh : h ∈ U.boundedStepPoints ((k : ℝ) • U.α)) (m : ℕ) : (fun z => h z * g z ^ m) ∈ U.boundedStepPoints (((k + m * c : ℕ) : ℝ) • U.α) := by
  induction m with
  | zero => simpa using hh
  | succ m ih =>
    have := mul_mem_bounded_step_points_add ih hg
    rw [show k + m * c + c = k + (m + 1) * c by ring] at this
    convert this using 2 with z
    ring

theorem poly_mul_prod_mem_sections {c r T : ℕ} {g : Fin r → X → ℂ} (hg : ∀ i, g i ∈ U.boundedStepPoints ((c : ℝ) • U.α))
    (β : Fin r → ℕ) (s : MvPolynomial (Fin n) ℂ) (basePoint28 : ComplexVec n) (hs : s.totalDegree ≤ T) :
    (fun z => U.Ω.indicator (fun z => MvPolynomial.eval (U.p z - basePoint28) s) z * ∏ i, g i z ^ β i) ∈
      U.boundedStepPoints ((((∑ i, β i) * c + 2 * T : ℕ) : ℝ) • U.α) := by
  have key : ∀ t : Finset (Fin r),
      (fun z => U.Ω.indicator (fun z => MvPolynomial.eval (U.p z - basePoint28) s) z * ∏ i ∈ t, g i z ^ β i) ∈
        U.boundedStepPoints (((2 * T + (∑ i ∈ t, β i) * c : ℕ) : ℝ) • U.α) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using indicator_poly_mem_sections s basePoint28 hs
    | insert j t hj ih =>
      have := mul_pow_mem_sections (hg j) ih (β j)
      rw [show 2 * T + (∑ i ∈ t, β i) * c + β j * c = 2 * T + (∑ i ∈ insert j t, β i) * c by
        rw [Finset.sum_insert hj]; ring] at this
      convert this using 2 with z
      rw [Finset.prod_insert hj]
      ring
  have := key Finset.univ
  rwa [add_comm] at this

end ArithmeticCore.MilnorWood2.Core.FiniteBaseLocusGivesSystem.SectionAlgebra
