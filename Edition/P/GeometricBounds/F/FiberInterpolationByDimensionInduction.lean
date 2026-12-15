/- Reading edition
Combines the zero dimensional interpolation construction with a conditional slice
extension step to obtain uniform weighted fiber interpolation bounds in every dimension.
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)

namespace fiber_interpolation_of_extension

open MeasureTheory Set
open scoped ENNReal NNReal
open Hyperbolic2 (ComplexVec normSq2)

def WeightedPointExtensionBound (n : ℕ) : Prop := ∃ C : ℝ≥0, ∀ (X : Type) [TopologicalSpace X] (U : BranchedDomain X n)
  (ι : Type) [Fintype ι] (g : ι → X → ℂ) (c : ℝ), U.IsFiniteCover → (∀ i, U.IsRegularAlong (g i)) → 0 ≤ c →
    ∀ x₀ ∈ U.Ω, 0 < exists_lattice_matrix_factorization g x₀ →
    ∃ F ∈ U.weightedBergmanSpace (U.singularPolynomialWeight g c (n + 1)), F x₀ = 1 ∧ (∀ x ∈ U.stableLead (U.p x₀), x ≠ x₀ → F x = 0) ∧
      U.mass2 (fun x => ‖F x‖ₑ ^ 2 * U.singularPolynomialWeight g c (n + 1) x) ≤
        ENNReal.ofReal ((C : ℝ) * (1 + normSq2 (U.p x₀)) ^ n * exists_lattice_matrix_factorization g x₀ ^ (-c))

theorem sum_norm_sq_nonneg12 {m : ℕ} (v : ComplexVec m) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem sq_norm_eq_head_add_tail {m : ℕ} (v : ComplexVec (m + 1)) : normSq2 v = ‖v 0‖ ^ 2 + normSq2 (Fin.tail v : ComplexVec m) := by
  unfold normSq2
  rw [Fin.sum_univ_succ]
  rfl

theorem lintegral_zero_dim (G : ComplexVec 0 → ℝ≥0∞) : ∫⁻ ξ, G ξ = G 0 := by
  have h : G = fun _ => G 0 := funext fun ξ => congrArg G (Subsingleton.elim ξ 0)
  rw [h, lintegral_const, volume_pi, Measure.pi_univ]
  simp

theorem weighted_point_extension_bound_zero : WeightedPointExtensionBound 0 := by
  classical
  refine ⟨1, ?_⟩
  intro X _ U ι _ g c _ _ _ x₀ hx₀ hs
  let F : X → ℂ := fun x => if x = x₀ then 1 else 0
  have hsum : U.mass2 (fun x => ‖F x‖ₑ ^ 2 * U.singularPolynomialWeight g c (0 + 1) x) =
      ENNReal.ofReal (exists_lattice_matrix_factorization g x₀ ^ (-c)) := by
    unfold BranchedDomain.mass2
    rw [lintegral_zero_dim]
    have hmem : x₀ ∈ U.stableLead 0 := ⟨hx₀, Subsingleton.elim _ _⟩
    rw [tsum_eq_single (⟨x₀, hmem⟩ : U.stableLead 0)]
    · simp only [F, BranchedDomain.singularPolynomialWeight, ite_true]
      have h0 : normSq2 (U.p x₀) = 0 := by simp [normSq2]
      rw [h0, ENNReal.ofReal_rpow_of_pos hs]
      simp
    · intro y hy
      have : (y : X) ≠ x₀ := fun h => hy (Subtype.ext h)
      simp [F, this]
  refine ⟨F, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro O σ _
    have h : F ∘ σ = fun _ => (F ∘ σ) 0 := funext fun ξ => congrArg (F ∘ σ) (Subsingleton.elim ξ 0)
    rw [h]
    exact differentiableOn_const _
  · intro x hx
    have : x ≠ x₀ := fun h => hx (h ▸ hx₀)
    simp [F, this]
  · rw [hsum]; exact ENNReal.ofReal_lt_top
  · simp [F]
  · intro x _ hNonzero
    simp [F, hNonzero]
  · rw [hsum]
    simp

theorem slice_delta_ne_zero_of_eval_ne_zero {X : Type} {n : ℕ} (U : BranchedDomain X (n + 1)) (x₀ : X)
    (h : MvPolynomial.eval (U.p x₀) U.Δ ≠ 0) :
    (U.slice (Fin.cons (U.p x₀ 0) 0)).Δ ≠ 0 := by
  intro h0
  apply h
  have h1 := congrArg (MvPolynomial.eval (Fin.tail (U.p x₀))) h0
  simp only [BranchedDomain.slice, map_zero] at h1
  rw [MvPolynomial.aeval_eq_bind₁, MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁] at h1
  rw [MvPolynomial.eval]
  convert h1 using 2
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [Fin.tail]

theorem weighted_point_extension_bound_succ (hRigidity3 : GenericSliceProperties) (hIndependent15 : L2ExtensionFromSlice) (n : ℕ) (ih : WeightedPointExtensionBound n) : WeightedPointExtensionBound (n + 1) := by
  obtain ⟨C₁, hC₁⟩ := ih
  obtain ⟨C₂, hC₂⟩ := hIndependent15 n
  refine ⟨C₂ * C₁, ?_⟩
  intro X _ U ι _ g c hU hg hc x₀ hx₀ hs
  set a : ComplexVec (n + 1) := Fin.cons (U.p x₀ 0) 0 with ha
  have hΔ : (U.slice a).Δ ≠ 0 := slice_delta_ne_zero_of_eval_ne_zero U x₀ (hU.2.1 x₀ hx₀)
  obtain ⟨hS, -, hSlice, -⟩ := (hRigidity3 n X U hU).2 a hΔ
  have hSliceMem : ∀ x ∈ U.Ω, U.p x 0 = U.p x₀ 0 → x ∈ (U.slice a).Ω := by
    intro x hx hx0
    refine ⟨hx, ?_⟩
    simp [a, hx0]
  have hxZeroSlice : x₀ ∈ (U.slice a).Ω := hSliceMem x₀ hx₀ rfl
  obtain ⟨f, hf, hf1, hfAtBase, hfm⟩ :=
    hC₁ X (U.slice a) ι g c hS (fun i => hSlice _ (hg i)) hc x₀ hxZeroSlice hs
  obtain ⟨F, hF, hFf, hFExt⟩ := hC₂ X U a ι g c (n + 1) hU hΔ hg hc (by omega) f hf
  refine ⟨F, hF, ?_, ?_, ?_⟩
  · rw [hFf hxZeroSlice]; exact hf1
  · intro x hx hNonzero
    have hxp : U.p x = U.p x₀ := hx.2
    have hxS : x ∈ (U.slice a).Ω := hSliceMem x hx.1 (by rw [hxp])
    rw [hFf hxS]
    refine hfAtBase x ⟨hxS, ?_⟩ hNonzero
    show Fin.tail (U.p x) = Fin.tail (U.p x₀)
    rw [hxp]
  · have hna : normSq2 a = ‖U.p x₀ 0‖ ^ 2 := by
      rw [sq_norm_eq_head_add_tail]
      have : normSq2 (Fin.tail a : ComplexVec n) = 0 := by simp [normSq2, a, Fin.tail]
      rw [this]; simp [a]
    have hnp := sq_norm_eq_head_add_tail (U.p x₀)
    have hT := sum_norm_sq_nonneg12 (Fin.tail (U.p x₀) : ComplexVec n)
    have hA : 0 ≤ ‖U.p x₀ 0‖ ^ 2 := by positivity
    have hRpowNonneg : 0 ≤ exists_lattice_matrix_factorization g x₀ ^ (-c) := Real.rpow_nonneg hs.le _
    have key : (1 + normSq2 a) * (1 + normSq2 (Fin.tail (U.p x₀) : ComplexVec n)) ^ n ≤
        (1 + normSq2 (U.p x₀)) ^ (n + 1) := by
      rw [pow_succ', hna, hnp]
      exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) (by linarith) n)
        (pow_nonneg (by linarith) n) (by linarith)
    calc _ ≤ _ := hFExt
      _ ≤ (C₂ : ℝ≥0∞) * ENNReal.ofReal (1 + normSq2 a) * ENNReal.ofReal
            ((C₁ : ℝ) * (1 + normSq2 ((U.slice a).p x₀)) ^ n * exists_lattice_matrix_factorization g x₀ ^ (-c)) := by gcongr
      _ = ENNReal.ofReal ((C₂ : ℝ) * (1 + normSq2 a) *
            ((C₁ : ℝ) * (1 + normSq2 (Fin.tail (U.p x₀) : ComplexVec n)) ^ n * exists_lattice_matrix_factorization g x₀ ^ (-c))) := by
          rw [← ENNReal.ofReal_coe_nnreal (p := C₂), ← ENNReal.ofReal_mul C₂.coe_nonneg,
            ← ENNReal.ofReal_mul (p := (C₂ : ℝ) * (1 + normSq2 a))
              (mul_nonneg C₂.coe_nonneg (by linarith [sum_norm_sq_nonneg12 a]))]
          rfl
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          push_cast
          have e1 : (C₂ : ℝ) * (1 + normSq2 a) *
              ((C₁ : ℝ) * (1 + normSq2 (Fin.tail (U.p x₀) : ComplexVec n)) ^ n * exists_lattice_matrix_factorization g x₀ ^ (-c)) =
              ((C₂ : ℝ) * C₁ * exists_lattice_matrix_factorization g x₀ ^ (-c)) *
                ((1 + normSq2 a) * (1 + normSq2 (Fin.tail (U.p x₀) : ComplexVec n)) ^ n) := by ring
          have e2 : (C₂ : ℝ) * C₁ * (1 + normSq2 (U.p x₀)) ^ (n + 1) * exists_lattice_matrix_factorization g x₀ ^ (-c) =
              ((C₂ : ℝ) * C₁ * exists_lattice_matrix_factorization g x₀ ^ (-c)) * (1 + normSq2 (U.p x₀)) ^ (n + 1) := by ring
          rw [e1, e2]
          exact mul_le_mul_of_nonneg_left key
            (mul_nonneg (mul_nonneg C₂.coe_nonneg C₁.coe_nonneg) hRpowNonneg)

theorem all (hRigidity3 : GenericSliceProperties) (hIndependent15 : L2ExtensionFromSlice) : ∀ n, WeightedPointExtensionBound n
  | 0 => weighted_point_extension_bound_zero
  | n + 1 => weighted_point_extension_bound_succ hRigidity3 hIndependent15 n (all hRigidity3 hIndependent15 n)

end fiber_interpolation_of_extension

theorem fiber_interpolation_of_extension : DeriveFiberInterpolation := by
  intro _ hRigidity3 hIndependent15 n
  obtain ⟨C, hC⟩ := fiber_interpolation_of_extension.all hRigidity3 hIndependent15 n
  exact ⟨C, hC⟩

end ArithmeticCore.MilnorWood2.TensorValuationExtension
