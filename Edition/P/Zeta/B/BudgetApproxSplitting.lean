/- Reading edition
Shows nondegeneracy is preserved by dropping a Unit index and transfers an approximation
of the box sum of scaled partitions with tiered cone evaluation to a budget evaluation.
-/

module
public import P.Zeta.T.TieredWeightDecreasingProfiles
import P.Auxiliary.U.UniformCoordinateCouplings
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2.ConeApproximationAssembly
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.Full2

theorem nondegenerate_unit_drop {m N : ℕ} [NeZero N] {E : SampleDomain → Unit × Fin (m + 1) → ZMod N} (hE : Uniform2 E) :
    Uniform2 fun o (i : Fin (m + 1)) => E o ((), i) := by
  have h := AuxiliaryTheory.EffectiveMixedShimuraModelForm.UniformCoordinates.nondegenerate_comp_equiv hE
    ((Equiv.uniqueProd (Fin (m + 1)) Unit).arrowCongr (Equiv.refl (ZMod N)))
  convert h using 1
  funext o i
  simp [Equiv.arrowCongr_apply, Equiv.uniqueProd]

theorem approxLe_budget_split {w : ZeroEstimates.Setup2} (r m k n : ℕ) (g : ExtendedGridPoint) (i₀ kl logTwoSteps : ℕ) (P : Nat.Primes)
    (hP : 7 ≤ (P : ℕ)) (hmn : m ≤ n) {δ : ℝ}
    {x : (SampleDomain → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) → (w.core P).W'.M.F}
    (h : ApproxLe δ x fun E => coneSum Finset.univ (fun α : Unit × Fin (m + 1) =>
        ((5 * r - k : ℕ) : ℝ≥0) • partitionValue (w.core P).W' fun o => E o α) ⊞₂
      ZeroEstimates.Cone.coneSum2 (w.sys P hP) n
        (fun i => (5 * m : ℝ≥0) • BlockIndex3.tieredWeight g (κ := 1) i₀ kl logTwoSteps ((0 : Fin 1), i)) fun o i => E o ((), i)) :
    ApproxLe δ x (budgetConePrimeEval (w := w) r m k n g i₀ kl logTwoSteps P) := by
  intro E E' hE
  have hEPrimeNondeg : Uniform2 E' := Locality.nondegenerate_snd_of_pair hE
  rw [budgetEval_decompose r m k n g i₀ kl logTwoSteps P hP hmn E' (nondegenerate_unit_drop hEPrimeNondeg)]
  exact h E E' hE

end ZetaTheory.Full2.ConeApproximationAssembly
