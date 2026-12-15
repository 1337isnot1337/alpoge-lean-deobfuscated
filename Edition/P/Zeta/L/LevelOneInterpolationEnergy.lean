/- Reading edition
Defines linear row tables and an integral energy bound, and shows the squared norm of the
fibre interpolation of level one shells plus independent points is bounded by that energy.
-/

module
public import P.Zeta.B.BinomialShellPointDefinitions
public import P.Zeta.R.RenamingInvarianceOfRampPoints
public import P.Zeta.L.LevelOneEnergyApproximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}
  {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}

def linearRowTable (r : ℕ) (ω c : ℕ → ℝ → ℝ≥0) : ProfileFamily r := fun i j => (r - (i : ℕ)) • ω j + c j

def nodeEnergyBound (p r : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (j : ℕ) : ℝ :=
  ∫ μ in admissibleWindow p, ∑ i : Fin (r + 1), ((ZeroEstimates.Cone.scaledNormalizedWeight N ω j μ : ℝ) * rho2 r i +
    ∑ v ∈ N, ((c v j μ : ℝ) + r * (ω v j μ : ℝ) / 2)) ^ 2 ∂logMeasure p

theorem norm_sq_fibreInterp_le_level_one (hW : ZeroEstimates.StandardWindowConventions) {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ 1)} (hDataZ : Uniform2 Z)
    {Δ : Type} {Z' : SampleDomain → Δ} (hZZPrime : Indep Z Z') (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, isAdmissibleWeight p (ω v)) (hc : ∀ v, isAdmissibleWeight p (c v))
    (ℓ : OnePoint (ZMod p) → IntegralProjectivePoint) (hℓ : ∀ v, (ℓ v).weightLevelSet p = v) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, Invariant2 Z' (y v)) (s : OnePoint (ZMod p)) :
    norm2 (fibreInterp p N (fun v => nodeShellPoint S 1 (linearRowTable r (ZeroEstimates.Cone.prefixProfile 1 (ω v)) (ZeroEstimates.Cone.prefixProfile 1 (c v))) Z (ℓ v)
            ⊞₂ y v) s) ^ 2 ≤
      nodeEnergyBound p r N (fun v => ZeroEstimates.Cone.prefixProfile 1 (ω v)) (fun v => ZeroEstimates.Cone.prefixProfile 1 (c v)) 0 +
        norm2 (fibreInterp p N y s) ^ 2 := by
  obtain ⟨ι, g, hg, hoff⟩ := LevelOneEnergyBound.exists_rename_to_standard_digits hDataZ hZZPrime
  have key := LevelOneEnergyBound.norm_sq_fibreInterp_admissible_le S hW N ω c hω hc ι ℓ hℓ hoff
    (y := fun v => g • y v) (fun v hv => (hy v hv).smul g) s
  have hn : ∀ x : W.M.F, norm2 (g • x) ^ 2 = norm2 x ^ 2 := fun x => by
    rw [← inner_self, ← inner_self, inner_smul_smul2]
  have e1 : g • fibreInterp p N (fun v => nodeShellPoint S 1 (linearRowTable r (ZeroEstimates.Cone.prefixProfile 1 (ω v)) (ZeroEstimates.Cone.prefixProfile 1 (c v))) Z (ℓ v) ⊞₂
      y v) s = fibreInterp p N (fun v => nodeShellPoint S 1 (LevelOneEnergyBound.hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 (ω v))
        (ZeroEstimates.Cone.prefixProfile 1 (c v))) (levelOneValues ι r) (ℓ v) ⊞₂ g • y v) s := by
    rw [smul_projective_op]
    congr 1
    funext v
    rw [smul_box2, ← hg]
    exact congrArg (· ⊞₂ g • y v) (LevelOneEnergyBound.ramp_point_smul_rename S hDataZ (hω v) (hc v) g (ℓ v))
  rw [← hn, e1, ← hn (fibreInterp p N y s), smul_projective_op]
  exact key

end ZetaTheory.ProjectiveLineShells
