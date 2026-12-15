/- Reading edition
Defines affine graph parametrizations, proves differentiability and norm comparisons, and
identifies the domains, fibers and local sections of the resulting slices.
-/

import P.GeometricBounds.C.ComplexCoordinateAndPolynomialGrowthBounds

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

variable {n : ℕ}

def affineGraph2 (a : ComplexVec (n + 1)) (z : ComplexVec n) : ComplexVec (n + 1) := Fin.cons (a 0 + ∑ i : Fin n, a i.succ * z i) z

theorem tail_affine_graph (a : ComplexVec (n + 1)) (z : ComplexVec n) : Fin.tail (affineGraph2 a z) = z := by
  simp [affineGraph2]

theorem differentiable_affine_graph (a : ComplexVec (n + 1)) : Differentiable ℂ (affineGraph2 a) := by
  refine differentiable_pi.2 (Fin.cases ?_ fun i => ?_)
  · simp only [affineGraph2, Fin.cons_zero]; fun_prop
  · simp only [affineGraph2, Fin.cons_succ]; fun_prop

theorem differentiable_affine_graph_parameter (z : ComplexVec n) : Differentiable ℂ fun a : ComplexVec (n + 1) => affineGraph2 a z := by
  refine differentiable_pi.2 (Fin.cases ?_ fun i => ?_)
  · simp only [affineGraph2, Fin.cons_zero]; fun_prop
  · simp only [affineGraph2, Fin.cons_succ]; fun_prop

theorem affine_graph_single_tail (ξ : ComplexVec (n + 1)) : affineGraph2 (Pi.single 0 (ξ 0)) (Fin.tail ξ) = ξ := by
  simp [affineGraph2]

theorem affine_graph_add_smul (a : ComplexVec (n + 1)) (u v : ComplexVec n) (s : ℂ) : affineGraph2 a (u + s • v) =
    affineGraph2 a u + s • (Fin.cons (∑ i : Fin n, a i.succ * v i) v : ComplexVec (n + 1)) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [affineGraph2, mul_add, Finset.sum_add_distrib, Finset.mul_sum, add_assoc, mul_left_comm]
  · simp [affineGraph2]

theorem sum_norm_sq_le_affine_graph (a : ComplexVec (n + 1)) (z : ComplexVec n) : normSq2 z ≤ normSq2 (affineGraph2 a z) := by
  simp [affineGraph2, normSq2, Fin.sum_univ_succ]

theorem exists_affine_graph_growth_bound (a : ComplexVec (n + 1)) : ∃ K ≥ (1 : ℝ), ∀ z, 1 + normSq2 (affineGraph2 a z) ≤ K * (1 + normSq2 z) := by
  refine ⟨1 + normSq2 a, by linarith [sum_norm_sq_nonneg19 a], fun z => ?_⟩
  have h1 : ‖a 0 + ∑ i : Fin n, a i.succ * z i‖ ≤
      ∑ j : Fin (n + 1), ‖a j‖ * (Fin.cons 1 fun i => ‖z i‖ : Fin (n + 1) → ℝ) j := by
    rw [Fin.sum_univ_succ]
    refine (norm_add_le _ _).trans ?_
    simpa using (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_mul_le (a (Fin.succ i)) (z i))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖a j‖)
    (Fin.cons 1 fun i => ‖z i‖ : Fin (n + 1) → ℝ)
  have h3 : ∑ j, (Fin.cons 1 fun i => ‖z i‖ : Fin (n + 1) → ℝ) j ^ 2 = 1 + normSq2 z := by
    simp [normSq2, Fin.sum_univ_succ]
  have h4 : normSq2 (affineGraph2 a z) = ‖a 0 + ∑ i : Fin n, a i.succ * z i‖ ^ 2 + normSq2 z := by
    simp [affineGraph2, normSq2, Fin.sum_univ_succ]
  have h5 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  rw [h3] at h5
  rw [h4]
  change _ ≤ normSq2 a * _ at h5
  linarith

variable {X : Type} (U : BranchedDomain X (n + 1)) (a : ComplexVec (n + 1))

theorem eval_slice_delta (z : ComplexVec n) : MvPolynomial.eval z (U.slice a).Δ = MvPolynomial.eval (affineGraph2 a z) U.Δ := by
  have : ∀ j, MvPolynomial.eval z ((Fin.cons (MvPolynomial.C (a 0) + ∑ i : Fin n,
      MvPolynomial.C (a i.succ) * MvPolynomial.X i) MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin n) ℂ) j) =
      affineGraph2 a z j := Fin.cases (by simp [affineGraph2]) (by simp [affineGraph2])
  change MvPolynomial.eval z (MvPolynomial.aeval _ U.Δ) = _
  induction U.Δ using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X, this]

theorem mem_slice_domain_iff (x : X) : x ∈ (U.slice a).Ω ↔ x ∈ U.Ω ∧ affineGraph2 a ((U.slice a).p x) = U.p x := by
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => (congrFun h 0).symm⟩
  have : affineGraph2 a ((U.slice a).p x) = Fin.cons (U.p x 0) (Fin.tail (U.p x)) := by
    rw [h]; rfl
  rw [this, Fin.cons_self_tail]

theorem slice_fiber_eq (z : ComplexVec n) : (U.slice a).stableLead z = U.stableLead (affineGraph2 a z) := by
  ext x
  simp only [BranchedDomain.stableLead, mem_inter_iff, mem_slice_domain_iff, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨⟨h, h'⟩, rfl⟩
    exact ⟨h, h'.symm⟩
  · rintro ⟨h, h'⟩
    have : (U.slice a).p x = z := by
      change Fin.tail (U.p x) = z
      rw [h', tail_affine_graph]
    exact ⟨⟨h, by rw [this, h']⟩, this⟩

theorem local_section_comp_affine_graph [TopologicalSpace X] {O : Set (ComplexVec (n + 1))} {σ : ComplexVec (n + 1) → X} (h : U.IsLocalSection O σ) :
    (U.slice a).IsLocalSection (affineGraph2 a ⁻¹' O) (σ ∘ affineGraph2 a) := by
  have hc := (differentiable_affine_graph a).continuous
  refine ⟨h.1.preimage hc, h.2.1.comp hc.continuousOn fun _ hz => hz, fun z hz => ?_⟩
  have : σ (affineGraph2 a z) ∈ (U.slice a).stableLead z := by
    rw [slice_fiber_eq]
    exact h.2.2 _ hz
  exact this

end ArithmeticCore.MilnorWood2.ChartCover2
