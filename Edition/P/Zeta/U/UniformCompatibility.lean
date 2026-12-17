/- Reading edition
Primewise approximation can be made uniform in the input. Assuming every `yp P` is
equivariant and `HasPrimewiseApproximation sc τ' y yp e`, one exceptional prime bound `e`
works for all inputs `X` and `E` satisfying `Uniform2`, provided each coordinate error
probability is at most `τ'`. The conclusion bounds the distance between the restricted value
at `X` and the shifted increment at `E` by `e`.

Warning: `exists_nondegenerate_indep` supplies an input satisfying `Uniform2`. The uniformity
hypothesis is what the proof uses.
-/

module
public import P.Zeta.C.CellIndicatorProfiles
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
public import P.PrimeCoordinates.R.RenamingSupportsAndConjugationPart2
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
public import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2.CompatSwap
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZetaTheory.Full2

variable {w : ZeroEstimates.Setup2} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem compat_uniform_in_inputs {sc : InfiniteDepthScaling} {τ' e : ℝ} {y : StructuralData w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (SampleDomain → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} (hE : ∀ P, Eqv (yp P))
    (h : HasPrimewiseApproximation sc τ' y yp e) :
    sc.ω.ForMostGoodPrimes e fun P => ∀ X : SampleDomain → ∀ α, ZMod (q α), Uniform2 X → ∀ E : SampleDomain → σ → ZMod ((P : ℕ) ^ sc.n), Uniform2 E →
      (∀ α, prob (fun o => E o α ≠ project2 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ τ') →
      dist (w.A.restrictValue P (y.Y X)) ((w.core P).shiftIncrement (yp P E)) ≤ e := by
  classical
  obtain ⟨xFamily, hXUniform, -⟩ := exists_nondegenerate_indep (∀ α, ZMod (q α)) (Z := fun _ : SampleDomain => ()) ⟨∅, fun _ _ _ => rfl⟩
  refine PrimeWeights2.ForMostGoodPrimes.mono _ (h xFamily hXUniform) le_rfl fun P _ hP => ?_
  intro X hX E hEUniform hτ
  obtain ⟨g, rfl⟩ := Uniform2.conj hXUniform hX
  have hRenameEUniform : Uniform2 (rename2 g⁻¹ E) := hEUniform.rename2 g⁻¹
  have hRenameErrorLeTau : ∀ α, prob (fun o => rename2 g⁻¹ E o α ≠ project2 _ (fun o' => ((xFamily o' α).val : ℤ)) o) ≤ τ' := by
    intro α
    have hA : Loc fun o => E o α ≠ project2 ((P : ℕ) ^ sc.n) (fun o' => ((rename2 g xFamily o' α).val : ℤ)) o := by
      refine Loc.of_determined (Loc.pair2 hEUniform.1 hX.1) fun o o' ho => ?_
      simp only [Prod.mk.injEq] at ho
      simp only [project2, ho.1, ho.2]
    have e : (fun o => rename2 g⁻¹ E o α ≠ project2 ((P : ℕ) ^ sc.n) (fun o' => ((xFamily o' α).val : ℤ)) o) =
        rename2 g⁻¹ (fun o => E o α ≠ project2 ((P : ℕ) ^ sc.n) (fun o' => ((rename2 g xFamily o' α).val : ℤ)) o) := by
      conv_lhs => rw [← RenamingInvariance.rename_inv_rename g xFamily]
      rfl
    rw [e, prob_rename _ hA]
    exact hτ α
  have key := hP (rename2 g⁻¹ E) hRenameEUniform hRenameErrorLeTau
  have hy : y.Y (rename2 g xFamily) = g • y.Y xFamily := (y.eqv g xFamily hXUniform).symm
  have hyp : yp P E = g • yp P (rename2 g⁻¹ E) := by
    rw [hE P g _ hRenameEUniform, ← RenamingInvariance.rename_mul, mul_inv_cancel, RenamingInvariance.rename_one]
  rw [hy, hyp, Core.pushforward_action, reduce_smul_action, _root_.dist_smul]
  exact key

end ZetaTheory.Full2.CompatSwap
