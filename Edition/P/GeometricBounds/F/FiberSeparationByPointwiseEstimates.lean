/- Reading edition
Evaluates the directional loss of the constant unit function and combines pointwise
estimates with the supplied bounds to separate points in finite fibers.
-/

import P.GeometricBounds.S.SectionCountingStatements

noncomputable section

namespace ArithmeticCore.MilnorWood2.Count2

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic2 (ComplexVec normSq2)

namespace fiber_separation_of_pointwise_bounds

theorem directionalLoss_one_eq_exp {X : Type} {n : ℕ} (U : BranchedDomain X n) (m : ℕ) (x : X) :
    U.singularPolynomialWeight (fun (_ : Unit) (_ : X) => (1 : ℂ)) 0 m x =
      ENNReal.ofReal (Real.exp (-(((m : ℕ) : ℝ) • U.α) x)) := by
  have hpos : 0 < 1 + normSq2 (U.p x) := by
    have : 0 ≤ normSq2 (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  simp only [BranchedDomain.singularPolynomialWeight, neg_zero, ENNReal.rpow_zero, one_mul, Pi.smul_apply, smul_eq_mul,
    BranchedDomain.α]
  congr 1
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hpos]

end fiber_separation_of_pointwise_bounds

theorem fiber_separation_of_pointwise_bounds : SeparationImplication := by
  intro l hP n X _ U hU
  obtain ⟨C, hC⟩ := hP n
  obtain ⟨E, c', hE⟩ := l.pointwise n X U Unit (fun _ => U.α) hU
    (fun _ => Submodule.subset_span (l.hData27 n X U hU).2.2.2.2.2.2.1)
  refine ⟨n + 1 + c', fun x₀ hx₀ => ?_⟩
  have hg : 0 < exists_lattice_matrix_factorization (fun (_ : Unit) (_ : X) => (1 : ℂ)) x₀ := by
    simp [exists_lattice_matrix_factorization, normSq2]
  obtain ⟨F, hF, hF0, hFMass, -⟩ := hC X U Unit (fun _ _ => 1) 0 hU
    (fun _ O _ _ => (differentiableOn_const (1 : ℂ) : DifferentiableOn ℂ (fun _ => (1 : ℂ)) O))
    le_rfl x₀ hx₀ hg
  set φ : X → ℝ := ((n + 1 : ℕ) : ℝ) • U.α with hφ
  have hFMem : F ∈ U.bergmanSpaceWithPotential φ := by
    have hd : U.singularPolynomialWeight (fun (_ : Unit) (_ : X) => (1 : ℂ)) 0 (n + 1) =
        fun x => ENNReal.ofReal (Real.exp (-φ x)) :=
      funext (fiber_separation_of_pointwise_bounds.directionalLoss_one_eq_exp U (n + 1))
    show F ∈ U.weightedBergmanSpace _
    rw [← hd]
    exact hF
  have hPhiSpan : φ ∈ Submodule.span ℝ (range fun (_ : Unit) => U.α) :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩)
  have hh := hE φ hPhiSpan F hFMem
  set h : X → ℂ := fun x => MvPolynomial.eval (U.p x) U.Δ ^ E * F x with hDef2
  set k : ℂ := (MvPolynomial.eval (U.p x₀) U.Δ ^ E)⁻¹ with hk
  have hDiscPowNe : MvPolynomial.eval (U.p x₀) U.Δ ^ E ≠ 0 := pow_ne_zero _ (hU.2.1 x₀ hx₀)
  have hMassBound := (l.mass n X U hU).2.2.1 (φ + (c' : ℝ) • U.α)
  have hf : k • h ∈ U.boundedStepPoints (φ + (c' : ℝ) • U.α) := by
    rw [← hMassBound]
    exact Submodule.smul_mem _ k (Submodule.subset_span hh)
  have hψ : (((n + 1 + c' : ℕ) : ℝ) • U.α) = φ + (c' : ℝ) • U.α := by
    funext x
    simp only [hφ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  refine ⟨k • h, hψ ▸ hf, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, hDef2, hF0, mul_one, hk]
    exact inv_mul_cancel₀ hDiscPowNe
  · intro x hx hxZero
    simp only [Pi.smul_apply, smul_eq_mul, hDef2, hFMass x hx hxZero, mul_zero]

end ArithmeticCore.MilnorWood2.Count2
