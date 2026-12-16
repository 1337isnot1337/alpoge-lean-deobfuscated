/- Reading edition
Defines the cone of representable points, its height and truncation, and conditions
relating equivariant CAT(0) models to prime-weighted distances and filtration estimates.
-/

module

public import P.Auxiliary.U.UltralimitHeightAndConeOperations

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels

open MetricCone
namespace AdmissibleModelData
variable {R : GrowthScale} (S : AdmissibleModelData R)
def X : Type := S.admissibleLimitSet
instance : GramCone S.X := GramCone.ofClosedUnderOperations S.admissibleLimitSet S.zero_mem_cone S.smul_mem_cone S.box_mem_cone
instance : MulAction FiniteRenamingSequence S.X where
  smul g x := ⟨S.renameCone g x.1, S.rename_mem_cone g x.1 x.2⟩
  one_smul x := Subtype.ext (S.renameCone_one x.1)
  mul_smul g h x := Subtype.ext (S.renameCone_mul g h x.1)
def D (x : S.X) : ℝ := S.infimalHeight x.1
def boundedStepPoints (a : ℝ≥0) : Set S.X := {x | x.1 ∈ S.boundedStepSet a}
def truncate2 (a : ℝ≥0) (x : S.X) : S.X := ⟨S.truncateCone a x.1, boundedStepSet.mem_admissibleLimitSet (S.truncate_mem_boundedStepSet a x.1 x.2)⟩
def rep (x : S.X) : ℕ → S.A.M.F := x.2.1.choose
theorem rep_spec2 (x : S.X) : S.IsAdmissibleRep (S.rep x) x.1 := x.2.1.choose_spec
def RepresentsResidues (x : S.X) (w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F) : Prop := RepresentsResidueFiltrations S.d R S.lam x.1 w
open Classical in
def K {σ : Type} [Fintype σ] (Z : σ → IntegerProcess) (a : σ × Fin R.n → ℝ≥0) : S.X :=
  if h : (∀ α i, Loc (Z α i)) ∧ ∃ x : S.X, ∃ E, R.PrimePowerApproximation Z E ∧ S.RepresentsResidues x fun p => S.ζ p (E p) a then h.2.choose else 0
def tripleGenericFiber (x y z : S.A.M.F) : S.A.M.F := genericFiberOrZero S.A.mass (zeroOneInfinity ℚ) ![x, y, z] (0, 1)
def tripleNormLimit (x y z : S.X) : ℝ := ultrafilterLimit R.U fun i => MetricCone.norm2 (S.tripleGenericFiber (S.rep x i) (S.rep y i) (S.rep z i)) / S.lam i
def normalizedPairLimit (v : ℕ → ℕ) (y z : S.X) : ℝ :=
  ultrafilterLimit R.U fun i => S.A.globalValuationPairing (v i) (S.rep y i) (S.rep z i) / ((S.lam i : ℝ) ^ 2 * R.J i)

structure CATZeroModel : Type 1 where
  B : Type
  [instMetricSpace : MetricSpace B]
  [modelInst : CompleteCATZeroSpace B]
  [instMulAction2 : MulAction FiniteRenamingSequence B]
  [instIsometric : IsIsometricSMul FiniteRenamingSequence B]
  ν : S.X → B
  busemannSlope : S.X → B → ℝ
attribute [instance] CATZeroModel.instMetricSpace CATZeroModel.modelInst CATZeroModel.instMulAction2 CATZeroModel.instIsometric
variable {S}
structure CATZeroModel.ConeAxioms (v : S.CATZeroModel) : Prop where
  lift_equivariant : ∀ (g : FiniteRenamingSequence) x, v.ν (g • x) = g • v.ν x
  dist_lift_le : ∀ x y, dist (v.ν x) (v.ν y) ≤ dist x y
  dist_lift_base : ∀ x, dist (v.ν x) (v.ν 0) = norm2 x
  geodesicConcave_busemann : ∀ x, CompleteCATZeroSpace.isGeodesicConcave (v.busemannSlope x)
  busemann_base : ∀ x, v.busemannSlope x (v.ν 0) = 0
  busemann_smul : ∀ (t : ℝ≥0) x p, v.busemannSlope (t • x) p = t * v.busemannSlope x p
  busemann_invariant : ∀ (g : FiniteRenamingSequence) x p, v.busemannSlope (g • x) (g • p) = v.busemannSlope x p
  busemann_four_point_le : ∀ x y p q, (v.busemannSlope x p - v.busemannSlope y p) - (v.busemannSlope x q - v.busemannSlope y q) ≤ dist x y * dist p q
  gramLe : ∀ x z, pairing2 x z ≤ v.busemannSlope x (v.ν z)
  dist_sq_le : ∀ x p, dist p (v.ν x) ^ 2 ≤ dist p (v.ν 0) ^ 2 + norm2 x ^ 2 - 2 * v.busemannSlope x p
variable (S)
def primeFactorFinset (m : ℕ) : Finset Nat.Primes := (m.primeFactors.subtype Nat.Prime :)
abbrev LocalSequence := ℕ → ∀ ℓ, S.A.X ℓ
def weightedDistSq (u : ℕ → ℕ) (n n' : S.LocalSequence) (i : ℕ) : ℝ :=
  (∑ ℓ ∈ primeFactorFinset (u i), Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2) /
    (Real.log (u i) * (S.lam i : ℝ) ^ 2)
def IsBoundedVolumeZeroFamily (u : ℕ → ℕ) (n : S.LocalSequence) : Prop :=
  (∀ i ℓ, (S.A.pl ℓ).relativeVolume (n i ℓ) = 0) ∧ ∃ C, ∀ᶠ i in (R.U : Filter ℕ), S.weightedDistSq u n (fun _ _ => IntegrableChain.o) i ≤ C
variable {S}
structure PrimeWeightedRealization (u : ℕ → ℕ) (v : S.CATZeroModel) (pt : S.LocalSequence → v.B) : Prop where
  surj : ∀ p, ∃ n, S.IsBoundedVolumeZeroFamily u n ∧ pt n = p
  tendsto_dist_sq : ∀ n n', S.IsBoundedVolumeZeroFamily u n → S.IsBoundedVolumeZeroFamily u n' →
    Tendsto (S.weightedDistSq u n n') (R.U : Filter ℕ) (𝓝 (dist (pt n) (pt n') ^ 2))
  smulCompatible : ∀ (g : FiniteRenamingSequence) n, S.IsBoundedVolumeZeroFamily u n → S.IsBoundedVolumeZeroFamily u (fun i ℓ => g i • n i ℓ) ∧ g • pt n = pt fun i ℓ => g i • n i ℓ
  nu_family_spec : ∀ (x : S.X) y, S.IsAdmissibleRep y x.1 →
    S.IsBoundedVolumeZeroFamily u (fun i ℓ => (S.A.pl ℓ).centeredLift (((u i).factorization ℓ : ℝ≥0) • y i)) ∧
    v.ν x = pt fun i ℓ => (S.A.pl ℓ).centeredLift (((u i).factorization ℓ : ℝ≥0) • y i)
  weighted_sum_tendsto : ∀ (x : S.X) y n, S.IsAdmissibleRep y x.1 → S.IsBoundedVolumeZeroFamily u n → Tendsto (fun i =>
    (∑ ℓ ∈ primeFactorFinset (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / (Real.log (u i) * (S.lam i : ℝ) ^ 2))
    (R.U : Filter ℕ) (𝓝 (v.busemannSlope x (pt n)))
structure LaurentAndBoxEstimates (u : ℕ → ℕ) (v : S.CATZeroModel) : Prop where
  laurentVolumeCorrection : ∀ (x z : S.X) y y' (ρ ρ' : ℕ → ℕ) (c : ℝ) (t : ℕ → ℚ) (ξ : ℝ≥0), S.IsAdmissibleRep y x.1 → S.IsAdmissibleRep y' z.1 →
    (∀ᶠ i in (R.U : Filter ℕ), LocalModels.IsIntegerStep (y i) (ρ i) ∧ LocalModels.IsIntegerStep (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ c * S.lam i ∧
      (ρ' i : ℝ) ≤ c * S.lam i ∧ 1 ≤ |t i|) →
    Tendsto (fun i => Real.log |(t i : ℝ)| / Real.log (u i)) (R.U : Filter ℕ) (𝓝 ξ) →
    Tendsto (fun i => S.d.laurentVolumeCorrection (y i) (y' i) (ρ i) (ρ' i) (t i) / ((S.lam i : ℝ) ^ 2 * Real.log (u i)))
      (R.U : Filter ℕ) (𝓝 (v.busemannSlope x (v.ν (ξ • z))))
  col : ∀ (x z : S.X) y y' (c : ℕ) (e : ℝ), S.IsAdmissibleRep y x.1 → S.IsAdmissibleRep y' z.1 →
    (∀ᶠ i in (R.U : Filter ℕ), LocalModels.IsIntegerStep (y i) (c * S.lam i) ∧ LocalModels.IsIntegerStep (y' i) (c * S.lam i) ∧
      S.d.boxDegreeDefect (y i) (y' i) ≤ e * ((S.lam i : ℝ) ^ 2 * Real.log (u i))) →
    ∀ n, v.busemannSlope x n + v.busemannSlope z n - e ≤ v.busemannSlope (x ⊞ z) n
end AdmissibleModelData

end AuxiliaryTheory.GrowthScaleModels
