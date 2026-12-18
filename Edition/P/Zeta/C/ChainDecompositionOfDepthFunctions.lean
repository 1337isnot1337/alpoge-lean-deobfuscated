/- Reading edition
Defines the chain of sites obtained by repeatedly shifting a site down by the step
length, the depth and scale data along that chain, the resulting chain profile and
its dropped-tangent steps, pointwise sums of depth families, a separation hypothesis
bundle for families of depth functions, and a remaining shift count. Nothing is
proved here. Warnings: `chainLength3` and `index7` carry meaningless suffixes, and
the separation bundle fields are structure fields, so their names stay.
-/

module

public import P.Zeta.M.ModulusAdmissibilityAndProfiles
public import P.Zeta.F.FrobeniusShiftedPairingSum
public import P.Zeta.P.PiecewiseLinearConvexProfileAndTangents

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : ZeroDensityData2 L)

def chainLength3 (V : (L ≃ₐ[ℚ] L) × ℕ) : ℕ := V.2 / E.m₁ + 1

def shiftSite (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : (L ≃ₐ[ℚ] L) × ℕ := (E.Frame2 ^ k * V.1, V.2 - k * E.m₁)

def chainDepth (f : DepthProfile L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : ℕ :=
  if k < E.chainLength3 V then f (E.shiftSite V k).1 (E.shiftSite V k).2 else 0

open Classical in
def chainScale (f : DepthProfile L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : ℝ :=
  if ∀ k' < k, E.chainDepth f V k' = 0 then E.bandScale (E.shiftSite V k).2 / E.P else E.bandScale (E.shiftSite V k).2

def chainProfile (f : DepthProfile L) (V : (L ≃ₐ[ℚ] L) × ℕ) : ℕ → ℝ :=
  Local2.LocalFiltration2.sigma2 (E.chainLength3 V) (E.chainDepth f V) (E.chainScale f V)

def chainProfileStep (f : DepthProfile L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : ℕ → ℝ :=
  Local2.LocalFiltration2.droppedTangent (E.chainLength3 V) (E.chainDepth f V) (E.chainScale f V) (E.g.β / E.sc.T) k

def sumDepths {ι : Type} [Fintype ι] (f : ι → DepthProfile L) : DepthProfile L := fun τ j => ∑ a, f a τ j

structure IsSeparatedFamily {ι : Type} [Fintype ι] (f : ι → DepthProfile L) (n m F : ℕ) (Λ : ℝ) : Prop where
  one_le_n : 1 ≤ n
  n_le_m : n ≤ m
  hFLeM : F ≤ m
  m_le_Z : (m : ℝ) ≤ E.Z
  mLeN : m ≤ E.sc.n
  depth_le : ∀ a τ j, f a τ j ≤ n
  hSupportIndexBound : ∀ a τ j, f a τ j ≠ 0 → j + E.m₁ < E.index7
  disjoint : ∀ a b, a ≠ b → ∀ τ j, f a τ j = 0 ∨ f b τ j = 0
  hInjOnSupport : ∀ a, ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, f a x.1 x.2 ≠ 0 → f a y.1 y.2 ≠ 0 → E.frobeniusNormalize x = E.frobeniusNormalize y → x = y
  aggregate_sum_flat_le : ∀ V, E.classMass (sumDepths f) V ≤ F
  support_le : ∀ a τ j, f a τ j ≠ 0 → E.bandScale (j + 1) ≤ Λ
  hFLambdaDivPLeA : (F : ℝ) * Λ / E.P ≤ E.A
  lambda_nonneg : 0 ≤ Λ

def shiftCount (i : ℕ) : ℕ := (E.index7 - 1 - i) / E.m₁

end ZetaTheory.ZeroDensityData2

end
