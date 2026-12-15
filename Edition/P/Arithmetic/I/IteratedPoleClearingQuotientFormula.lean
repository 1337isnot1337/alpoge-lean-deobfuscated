/- Reading edition
Expresses the result of applying N times m differential steps to A divided by Δ as a
transformed numerator divided by Δ raised to N times m plus one.
-/

import P.Arithmetic.D.DifferentialNumeratorStepIdentity

noncomputable section
namespace ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω]

private theorem foldl_derivation_eval_eq (M : ImportedModel K δ Λ) (ι : K →+* AlgNumbers) (ApproximableFamily : SaturatedFiltration Ω) (y : Ω) (hM : M.ForGenericSequence ι ApproximableFamily y)
    (l : List (ℕ × ℕ)) (A : (𝓞 K)[X][X]) (k : ℕ) :
    l.foldl (fun u (p : ℕ × ℕ) => (p.1 : Ω) * value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y (.C M.R) * ApproximableFamily.d u +
        (p.2 : Ω) * ApproximableFamily.d (value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y (.C M.R)) * u)
        (value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y A / value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y (.C M.Δ) ^ (k + 1)) =
      value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y (iterateModelDifferential M l A k) /
        value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y (.C M.Δ) ^ (k + l.length + 1) := by
  induction l generalizing A k with
  | nil => simp [iterateModelDifferential]
  | cons p l ih =>
    rw [List.foldl_cons, weighted_derivative_quotient_eq M ι ApproximableFamily y hM, ih]
    simp only [iterateModelDifferential, List.foldl_cons, List.length_cons]
    congr 2
    omega
theorem iterated_derivation_eval_eq (M : ImportedModel K δ Λ) (ι : K →+* AlgNumbers) (ApproximableFamily : SaturatedFiltration Ω) (y : Ω) (hM : M.ForGenericSequence ι ApproximableFamily y)
    (N m : ℕ) (A : (𝓞 K)[X][X]) :
    ApproximableFamily.map_filter_compl (value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y (.C M.R)) N m
        (value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y A / value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y (.C M.Δ)) =
      value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y (modelDifferentialBlock M N m A) /
        value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y (.C M.Δ) ^ (N * m + 1) := by
  have hlen : ((List.range N).flatMap fun e => (List.range m).map fun i => (e + 1, m - i)).length = N * m := by
    simp [List.length_flatMap, List.sum_replicate]
  have h := foldl_derivation_eval_eq M ι ApproximableFamily y hM ((List.range N).flatMap fun e => (List.range m).map fun i => (e + 1, m - i)) A 0
  rw [hlen, zero_add, pow_one, zero_add] at h
  exact h

end ArithmeticCore.PlaneModel2
