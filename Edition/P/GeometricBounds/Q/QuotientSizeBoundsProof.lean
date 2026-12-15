/- Reading edition
Derives quotient size bounds using polynomial growth and Lipschitz estimates,
first-coordinate shifts, and a logarithmic discriminant weight shown to be admissible on
the cover.
-/

import P.GeometricBounds.S.SectionCountingStatements

noncomputable section

namespace ArithmeticCore.MilnorWood2.Count2

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic2 (ComplexVec normSq2)

namespace quotient_bounds_holds

lemma sum_norm_sq_nonneg8 {m : ℕ} (ξ : ComplexVec m) : 0 ≤ normSq2 ξ :=
  Finset.sum_nonneg fun j _ => by positivity

lemma norm_coord_le_one_add_sum_norm_sq {m : ℕ} (ξ : ComplexVec m) (i : Fin m) : ‖ξ i‖ ≤ 1 + normSq2 ξ := by
  have h1 : ‖ξ i‖ ^ 2 ≤ normSq2 ξ :=
    Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  nlinarith [norm_nonneg (ξ i), sq_nonneg (‖ξ i‖ - 1)]

lemma poly_eval_lipschitz_bound {m : ℕ} (Q : MvPolynomial (Fin m) ℂ) : ∃ (K : ℝ) (N : ℕ), 1 ≤ K ∧
    ∀ (ξ ζ : ComplexVec m) (d : ℝ), 0 ≤ d → d ≤ 1 → (∀ i, ‖ζ i - ξ i‖ ≤ d) →
      ‖MvPolynomial.eval ζ Q‖ ≤ K * (1 + normSq2 ξ) ^ N ∧
      ‖MvPolynomial.eval ζ Q - MvPolynomial.eval ξ Q‖ ≤ K * (1 + normSq2 ξ) ^ N * d := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨‖a‖ + 1, 0, by linarith [norm_nonneg a], fun ξ ζ d hd _ _ => ?_⟩
    simp only [MvPolynomial.eval_C, sub_self, norm_zero, pow_zero, mul_one]
    exact ⟨by linarith, by positivity⟩
  | add p q hp hq =>
    obtain ⟨K1, hNPos4, hK1, h1⟩ := hp
    obtain ⟨K2, N2, hK2, h2⟩ := hq
    refine ⟨K1 + K2, hNPos4 + N2, by linarith, fun ξ ζ d hd hdSmall hζ => ?_⟩
    obtain ⟨a1, haSpec17⟩ := h1 ξ ζ d hd hdSmall hζ
    obtain ⟨a2, hA2⟩ := h2 ξ ζ d hd hdSmall hζ
    have ht : 1 ≤ 1 + normSq2 ξ := by linarith [sum_norm_sq_nonneg8 ξ]
    have e1 : (1 + normSq2 ξ) ^ hNPos4 ≤ (1 + normSq2 ξ) ^ (hNPos4 + N2) := pow_le_pow_right₀ ht (by omega)
    have e2 : (1 + normSq2 ξ) ^ N2 ≤ (1 + normSq2 ξ) ^ (hNPos4 + N2) := pow_le_pow_right₀ ht (by omega)
    have n1 : 0 ≤ (1 + normSq2 ξ) ^ hNPos4 := by positivity
    have hPowNonneg : 0 ≤ (1 + normSq2 ξ) ^ N2 := by positivity
    simp only [map_add]
    constructor
    · calc _ ≤ ‖MvPolynomial.eval ζ p‖ + ‖MvPolynomial.eval ζ q‖ := norm_add_le _ _
        _ ≤ K1 * (1 + normSq2 ξ) ^ (hNPos4 + N2) + K2 * (1 + normSq2 ξ) ^ (hNPos4 + N2) := by
          gcongr
          · exact a1.trans (by gcongr)
          · exact a2.trans (by gcongr)
        _ = _ := by ring
    · calc _ = ‖(MvPolynomial.eval ζ p - MvPolynomial.eval ξ p) +
            (MvPolynomial.eval ζ q - MvPolynomial.eval ξ q)‖ := by ring_nf
        _ ≤ ‖MvPolynomial.eval ζ p - MvPolynomial.eval ξ p‖ +
            ‖MvPolynomial.eval ζ q - MvPolynomial.eval ξ q‖ := norm_add_le _ _
        _ ≤ K1 * (1 + normSq2 ξ) ^ (hNPos4 + N2) * d + K2 * (1 + normSq2 ξ) ^ (hNPos4 + N2) * d := by
          gcongr
          · exact haSpec17.trans (by gcongr)
          · exact hA2.trans (by gcongr)
        _ = _ := by ring
  | mul_X p i hp =>
    obtain ⟨K1, hNPos4, hK1, h1⟩ := hp
    refine ⟨3 * K1, hNPos4 + 1, by linarith, fun ξ ζ d hd hdSmall hζ => ?_⟩
    obtain ⟨a1, haSpec17⟩ := h1 ξ ζ d hd hdSmall hζ
    obtain ⟨a0, -⟩ := h1 ξ ξ 0 le_rfl zero_le_one (fun j => by simp)
    have ht : 1 ≤ 1 + normSq2 ξ := by linarith [sum_norm_sq_nonneg8 ξ]
    have hi : ‖ζ i‖ ≤ 2 * (1 + normSq2 ξ) := by
      have := norm_sub_norm_le (ζ i) (ξ i)
      linarith [norm_coord_le_one_add_sum_norm_sq ξ i, hζ i]
    have hu : 0 ≤ (1 + normSq2 ξ) ^ hNPos4 := by positivity
    simp only [map_mul, MvPolynomial.eval_X, pow_succ]
    constructor
    · rw [norm_mul]
      calc _ ≤ (K1 * (1 + normSq2 ξ) ^ hNPos4) * (2 * (1 + normSq2 ξ)) := by gcongr
        _ ≤ _ := by
          have : 0 ≤ K1 * (1 + normSq2 ξ) ^ hNPos4 * (1 + normSq2 ξ) := by positivity
          nlinarith
    · calc _ = ‖(MvPolynomial.eval ζ p - MvPolynomial.eval ξ p) * ζ i +
            MvPolynomial.eval ξ p * (ζ i - ξ i)‖ := by ring_nf
        _ ≤ ‖MvPolynomial.eval ζ p - MvPolynomial.eval ξ p‖ * ‖ζ i‖ +
            ‖MvPolynomial.eval ξ p‖ * ‖ζ i - ξ i‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
        _ ≤ (K1 * (1 + normSq2 ξ) ^ hNPos4 * d) * (2 * (1 + normSq2 ξ)) +
            (K1 * (1 + normSq2 ξ) ^ hNPos4) * d := by
          gcongr
          exact hζ i
        _ ≤ _ := by
          have : 0 ≤ K1 * (1 + normSq2 ξ) ^ hNPos4 * d := by positivity
          nlinarith

def shift {n : ℕ} (ξ : ComplexVec (n + 1)) (w : ℂ) : ComplexVec (n + 1) := ξ + w • Pi.single 0 1

lemma shift_apply_zero {n : ℕ} (ξ : ComplexVec (n + 1)) (w : ℂ) : shift ξ w 0 = ξ 0 + w := by
  simp [shift]

lemma shift_apply_succ {n : ℕ} (ξ : ComplexVec (n + 1)) (w : ℂ) (j : Fin n) : shift ξ w j.succ = ξ j.succ := by
  simp [shift, Fin.succ_ne_zero]

lemma shift_zero7 {n : ℕ} (ξ : ComplexVec (n + 1)) : shift ξ 0 = ξ := by
  simp [shift]

lemma norm_shift_sub {n : ℕ} (ξ : ComplexVec (n + 1)) (w : ℂ) : ‖shift ξ w - ξ‖ = ‖w‖ := by
  simp [shift, norm_smul, Pi.norm_single]

lemma differentiable_shift {n : ℕ} (ξ : ComplexVec (n + 1)) : Differentiable ℂ (shift ξ) :=
  (differentiable_id.smul_const _).const_add ξ

lemma sqNorm_shift_le {n : ℕ} (ξ : ComplexVec (n + 1)) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    1 + normSq2 (shift ξ w) ≤ 3 * (1 + normSq2 ξ) := by
  unfold normSq2
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [shift_apply_zero, shift_apply_succ]
  have hs : 0 ≤ ∑ j : Fin n, ‖ξ j.succ‖ ^ 2 := Finset.sum_nonneg fun j _ => by positivity
  have h1 := norm_add_le (ξ 0) w
  have h2 : ‖ξ 0 + w‖ ^ 2 ≤ 2 * ‖ξ 0‖ ^ 2 + 2 := by
    nlinarith [norm_nonneg (ξ 0 + w), norm_nonneg (ξ 0), norm_nonneg w, sq_nonneg (‖ξ 0‖ - ‖w‖)]
  nlinarith

def logDiscWeight {X : Type} {n : ℕ} (U : BranchedDomain X n) (x : X) : ℝ :=
  Real.log (ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization (fun (_ : Fin 1) (y : X) => MvPolynomial.eval (U.p y) U.Δ) x)

lemma logDiscWeight_eq {X : Type} {n : ℕ} (U : BranchedDomain X n) (x : X) :
    logDiscWeight U x = 2 * Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖ := by
  simp only [logDiscWeight, ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization, normSq2, Finset.univ_unique, Finset.sum_singleton,
    Real.log_pow]
  push_cast
  ring

lemma logDiscWeight_admissible {X : Type} [TopologicalSpace X] {n : ℕ} (U : BranchedDomain X n) (hU : U.IsFiniteCover)
    (hQ : U.IsRegularFunction fun x => MvPolynomial.eval (U.p x) U.Δ) : U.IsLogSumOfSquares (logDiscWeight U) := by
  refine ⟨1, fun _ y => MvPolynomial.eval (U.p y) U.Δ, fun _ => hQ, fun x hx => ⟨?_, rfl⟩⟩
  simp only [ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization, normSq2, Finset.univ_unique, Finset.sum_singleton]
  exact pow_pos (norm_pos_iff.2 (hU.2.1 x hx)) 2

end quotient_bounds_holds

theorem quotient_bounds_holds : QuotientBoundImplication := by
  intro L n X _ U φ hU hφ
  obtain ⟨E, c, hE⟩ := L.pointwise (n + 1) X U Unit (fun _ => φ) hU (fun _ => hφ)
  have hPhiSpan : φ ∈ Submodule.span ℝ (range fun _ : Unit => φ) := Submodule.subset_span ⟨(), rfl⟩
  obtain ⟨hQ, -, -, -, -, -, hα, -, hT⟩ := L.hData27 (n + 1) X U hU
  obtain ⟨-, A, hAProp, hA⟩ := hT φ hφ
  obtain ⟨-, -, hLevelProp, -⟩ := L.hAddition3 (n + 1) X U hU
  obtain ⟨K, N, hK, hKBound⟩ := quotient_bounds_holds.poly_eval_lipschitz_bound U.Δ
  have hKPos : 0 < K := by linarith
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = (U.Δ.totalDegree : ℝ) + 1 := ⟨_, rfl⟩
  have hK0Nonneg : 0 ≤ K0 := by rw [hK0]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * N + A * K0 + c := ⟨_, rfl⟩
  obtain ⟨Lr, hLr⟩ : ∃ Lr : ℝ, Lr = A + 2 * E + 2 := ⟨_, rfl⟩
  refine ⟨M • U.α + (-Lr / 2) • quotient_bounds_holds.logDiscWeight U, ?_, ?_⟩
  · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hα))
      (Submodule.smul_mem _ _ (Submodule.subset_span (quotient_bounds_holds.logDiscWeight_admissible U hU (hQ U.Δ))))
  intro a g hg hg0 hfg
  obtain ⟨-, -, C1, hC1Bound⟩ := hE φ hPhiSpan (U.linearForm9 a * g) hfg
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = (A * K0 + c) * Real.log 3 + (A + 2 * E) * Real.log 2 + hAProp +
      2 * Real.log 16 + 2 * Real.log K := ⟨_, rfl⟩
  refine ⟨hg, hg0, max C1 1 * Real.exp K1, fun x hx => ?_⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = U.p x := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 1 + normSq2 ξ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ‖MvPolynomial.eval ξ U.Δ‖ := ⟨_, rfl⟩
  have hDeltaPos : 0 < δ := by rw [hδ, hξ]; exact norm_pos_iff.2 (hU.2.1 x hx)
  have hOneLeT : 1 ≤ t := by rw [ht]; linarith [quotient_bounds_holds.sum_norm_sq_nonneg8 ξ]
  have hTPos : 0 < t := by linarith
  have hOneLeTPow : 1 ≤ t ^ N := one_le_pow₀ hOneLeT
  have hDeltaLe : δ ≤ K * t ^ N := by
    rw [hδ, ht]; exact (hKBound ξ ξ 0 le_rfl zero_le_one (fun j => by simp)).1
  obtain ⟨R, hR⟩ : ∃ R, R = δ / (2 * K * t ^ N) := ⟨_, rfl⟩
  have hRPos : 0 < R := by rw [hR]; positivity
  have hRLeHalf : R ≤ 1 / 2 := by
    rw [hR, div_le_iff₀ (by positivity)]; nlinarith
  have hEvalLower : ∀ ζ ∈ ball ξ R, δ / 2 ≤ ‖MvPolynomial.eval ζ U.Δ‖ := by
    intro ζ hζ
    have hd : ∀ i, ‖ζ i - ξ i‖ ≤ R := fun i => by
      have := norm_le_pi_norm (ζ - ξ) i
      rw [mem_ball, dist_eq_norm] at hζ
      simp only [Pi.sub_apply] at this
      linarith
    have h1 := (hKBound ξ ζ R hRPos.le (by linarith) hd).2
    have hKREq : K * (1 + normSq2 ξ) ^ N * R = δ / 2 := by
      rw [hR, ← ht]; field_simp
    have h2 := norm_sub_norm_le (MvPolynomial.eval ξ U.Δ) (MvPolynomial.eval ζ U.Δ)
    have h3 := norm_sub_rev (MvPolynomial.eval ξ U.Δ) (MvPolynomial.eval ζ U.Δ)
    rw [← hδ] at h2
    linarith
  obtain ⟨σ, hσ, hbij⟩ := hLevelProp (ball ξ R) isOpen_ball (convex_ball ξ R)
    (fun ζ hζ => norm_pos_iff.1 (by linarith [hEvalLower ζ hζ]))
  have hxf : x ∈ U.stableLead ξ := ⟨hx, hξ.symm⟩
  obtain ⟨i, -, hi⟩ := (hbij ξ (mem_ball_self hRPos)).surjOn hxf
  have hs := hσ i
  have hgd : DifferentiableOn ℂ (g ∘ σ i) (ball ξ R) := hg _ _ hs
  have hmaps : ∀ w : ℂ, ‖w‖ < R → quotient_bounds_holds.shift ξ w ∈ ball ξ R := fun w hw => by
    rw [mem_ball, dist_eq_norm, quotient_bounds_holds.norm_shift_sub]; exact hw
  have hdiff : DifferentiableOn ℂ (fun w => g (σ i (quotient_bounds_holds.shift ξ w))) (ball 0 R) := by
    refine hgd.comp (quotient_bounds_holds.differentiable_shift ξ).differentiableOn ?_
    intro w hw; exact hmaps w (by simpa using hw)
  obtain ⟨cc, hcc⟩ : ∃ cc : ℂ, cc = a 0 + ∑ j : Fin n, a j.succ * ξ j.succ - ξ 0 := ⟨_, rfl⟩
  obtain ⟨ρ, hRhoPos3, hRhoLtR, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧ ∀ w : ℂ, ‖w‖ = ρ → R / 8 ≤ ‖w - cc‖ := by
    by_cases hc : ‖cc‖ ≤ 3 * R / 8
    · refine ⟨R / 2, by positivity, by linarith, fun w hw => ?_⟩
      have := norm_sub_norm_le w cc; linarith
    · refine ⟨R / 4, by positivity, by linarith, fun w hw => ?_⟩
      have := norm_sub_norm_le cc w; rw [norm_sub_rev] at this; linarith
  obtain ⟨chiVal, hChiDef⟩ : ∃ chiVal : ℝ, chiVal = M * Real.log t - Lr * Real.log δ := ⟨_, rfl⟩
  have hBoundPos : 0 < max C1 1 * Real.exp (K1 + chiVal) :=
    mul_pos (lt_max_of_lt_right one_pos) (Real.exp_pos _)
  have hNormSqLe : ∀ w : ℂ, ‖w‖ = ρ →
      ‖g (σ i (quotient_bounds_holds.shift ξ w))‖ ^ 2 ≤ max C1 1 * Real.exp (K1 + chiVal) := by
    intro w hw
    have hShiftMem : quotient_bounds_holds.shift ξ w ∈ ball ξ R := hmaps w (by linarith)
    obtain ⟨hsMem, hpy⟩ := hs.2.2 _ hShiftMem
    have hTripleEq : U.linearForm9 a (σ i (quotient_bounds_holds.shift ξ w)) = w - cc := by
      simp only [BranchedDomain.linearForm9, hpy, quotient_bounds_holds.shift_apply_zero, quotient_bounds_holds.shift_apply_succ, hcc]
      ring
    have hDz := hEvalLower _ hShiftMem
    have hTripleLower : R / 8 ≤ ‖U.linearForm9 a (σ i (quotient_bounds_holds.shift ξ w))‖ := by rw [hTripleEq]; exact hρ w hw
    have hAlphaLe : U.α (σ i (quotient_bounds_holds.shift ξ w)) ≤ Real.log 3 + Real.log t := by
      have h3 := quotient_bounds_holds.sqNorm_shift_le ξ w (by linarith)
      rw [← Real.log_mul (by norm_num) (by linarith)]
      show Real.log (1 + normSq2 (U.p (σ i (quotient_bounds_holds.shift ξ w)))) ≤ _
      rw [hpy, ht]
      exact Real.log_le_log
        (by linarith [quotient_bounds_holds.sum_norm_sq_nonneg8 (quotient_bounds_holds.shift ξ w)]) h3
    have hAApp := hA _ hsMem
    simp only at hAApp
    rw [hpy, ← hK0] at hAApp
    have hBoundApp := hC1Bound _ hsMem
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, norm_mul, norm_pow,
      hpy] at hBoundApp
    set evalNorm := ‖MvPolynomial.eval (quotient_bounds_holds.shift ξ w) U.Δ‖ with hDeltaNormDef
    set F := ‖U.linearForm9 a (σ i (quotient_bounds_holds.shift ξ w))‖ with hFDef
    set G := ‖g (σ i (quotient_bounds_holds.shift ξ w))‖ with hGEq2
    set alphaVal := U.α (σ i (quotient_bounds_holds.shift ξ w)) with hAlphaValDef
    set phiVal := φ (σ i (quotient_bounds_holds.shift ξ w)) with hPhiLiftDef
    have hLogLe : Real.log (δ / 2) ≤ Real.log evalNorm := Real.log_le_log (by positivity) hDz
    have hLogHalf : Real.log (δ / 2) = Real.log δ - Real.log 2 := Real.log_div hDeltaPos.ne' two_ne_zero
    have hLogR8 : Real.log (R / 8) = Real.log δ - Real.log 16 - Real.log K - N * Real.log t := by
      have : R / 8 = δ / (16 * K * t ^ N) := by rw [hR]; field_simp; ring
      rw [this, Real.log_div hDeltaPos.ne' (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) hKPos.ne', Real.log_pow]
      ring
    have hp1 : (A : ℝ) * (K0 * alphaVal) ≤ A * (K0 * (Real.log 3 + Real.log t)) := by gcongr
    have hp2 : (c : ℝ) * alphaVal ≤ c * (Real.log 3 + Real.log t) := by gcongr
    have hp3 : (A : ℝ) * Real.log (δ / 2) ≤ A * Real.log evalNorm := by gcongr
    have key : phiVal + c * alphaVal ≤ K1 + chiVal + (2 * E * Real.log (δ / 2) + 2 * Real.log (R / 8)) := by
      rw [hK1, hChiDef, hM, hLr, hLogR8]
      rw [hLogHalf] at hp3 ⊢
      nlinarith
    have e1 : Real.exp (2 * E * Real.log (δ / 2) + 2 * Real.log (R / 8)) =
        (δ / 2) ^ (2 * E) * (R / 8) ^ 2 := by
      rw [Real.exp_add,
        show (2 : ℝ) * E * Real.log (δ / 2) = ((2 * E : ℕ) : ℝ) * Real.log (δ / 2) by
        push_cast; ring, Real.exp_nat_mul, Real.exp_log (by positivity),
        show (2 : ℝ) * Real.log (R / 8) = ((2 : ℕ) : ℝ) * Real.log (R / 8) by norm_num,
        Real.exp_nat_mul, Real.exp_log (by positivity)]
    have e2 : (δ / 2) ^ (2 * E) * (R / 8) ^ 2 ≤ evalNorm ^ (2 * E) * F ^ 2 := by gcongr
    have hExpLe : C1 * Real.exp (phiVal + c * alphaVal) ≤
        max C1 1 * Real.exp (K1 + chiVal + (2 * E * Real.log (δ / 2) + 2 * Real.log (R / 8))) :=
      mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 key) (Real.exp_pos _).le
        (lt_max_of_lt_right one_pos).le
    rw [Real.exp_add (K1 + chiVal), e1] at hExpLe
    have hP : 0 < evalNorm ^ (2 * E) * F ^ 2 := by
      have : 0 < F := by linarith
      have : 0 < evalNorm := by linarith
      positivity
    refine le_of_mul_le_mul_right ?_ hP
    calc G ^ 2 * (evalNorm ^ (2 * E) * F ^ 2) = (evalNorm ^ E * (F * G)) ^ 2 := by ring
      _ ≤ C1 * Real.exp (phiVal + c * alphaVal) := hBoundApp
      _ ≤ _ := hExpLe
      _ ≤ max C1 1 * Real.exp (K1 + chiVal) * (evalNorm ^ (2 * E) * F ^ 2) := by
        rw [mul_assoc]; gcongr
  have hRhoNeZero : ρ ≠ 0 := hRhoPos3.ne'
  have hm := Complex.norm_le_of_forall_mem_frontier_norm_le
    (f := fun w => g (σ i (quotient_bounds_holds.shift ξ w)))
    (U := ball (0 : ℂ) ρ) isBounded_ball
    (DifferentiableOn.diffContOnCl (hdiff.mono (by
      rw [closure_ball _ hRhoNeZero]; exact closedBall_subset_ball hRhoLtR)))
    (C := Real.sqrt (max C1 1 * Real.exp (K1 + chiVal))) (fun z hz => by
      rw [frontier_ball _ hRhoNeZero, mem_sphere_zero_iff_norm] at hz
      exact (Real.le_sqrt (norm_nonneg _) hBoundPos.le).2 (hNormSqLe z hz))
    (subset_closure (mem_ball_self hRhoPos3))
  simp only [quotient_bounds_holds.shift_zero7, hi] at hm
  have hfin := pow_le_pow_left₀ (norm_nonneg _) hm 2
  rw [Real.sq_sqrt hBoundPos.le] at hfin
  have hχ : (M • U.α + (-Lr / 2) • quotient_bounds_holds.logDiscWeight U) x = chiVal := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, quotient_bounds_holds.logDiscWeight_eq, hChiDef, ht, hδ,
      hξ]
    unfold BranchedDomain.α
    ring
  rw [hχ, mul_assoc, ← Real.exp_add]
  exact hfin

end ArithmeticCore.MilnorWood2.Count2
