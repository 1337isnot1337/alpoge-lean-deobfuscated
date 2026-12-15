/- Reading edition
Packages one descent step as a structure holding depths, antitone weight sequences, a
chosen automorphism and site, scale conditions and factorization data, together with the
derived certificate and tower vectors.
-/

module

public import P.Zeta.M.ModulusAdmissibilityAndProfiles
public import P.Zeta.M.ModularCascadeMainProperties
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical

variable (E : ZeroDensityData2 L)

def levelWeight5 (τ : L ≃ₐ[ℚ] L) (i : ℕ) (s : ℕ → ℝ) : GaloisWeightFamily L :=
  fun τ' k μ => if τ' = τ then (s k).toNNReal * (E.bandSet i).indicator 1 μ else 0

structure DescentStepData where
  m : ℕ
  m' : ℕ
  r : ℕ
  σ : ℕ → ℝ
  α : ℕ → ℝ
  τ : L ≃ₐ[ℚ] L
  i : ℕ
  v : WeightProfile L
  S : Local2.ModularCascade.ScaleConditions
  X : Local2.ModularCascade.Construction3 S E.w.D
  hOneLeM6 : 1 ≤ m
  mLeN : m ≤ m'
  r_le : r ≤ m'
  hMPrimeLeZ : (m' : ℝ) ≤ E.Z
  hMPrimeLeN : m' ≤ E.sc.n
  hIndexLt4 : i < E.index7
  hAnti2 : Antitone σ
  sigma_le : ∀ j, σ j ≤ E.g.β * E.Z
  shift_zero6 : ∀ j, r ≤ j → σ j = 0
  hAlphaZeroFrom : ∀ j, r ≤ j → α j = 0
  hAlphaLeSigma2 : ∀ j, α j ≤ σ j
  hAlphaStep : ∀ j, α j - α (j + 1) = 0 ∨ (E.g.β / E.sc.T ≤ α j - α (j + 1) ∧ α j - α (j + 1) ≤ E.bandScale i)
  hPEq8 : S.P = E.P
  hUpsilonEq : S.υ = E.υ
  r_eq : S.r = r
  initialSizeParams : E.SizeParams m (E.weight3 v) (S.N 0)
  sizeParams : E.SizeParams m (E.weight3 v) S.Ω
  adm : ∀ j ≤ r, IsAdmissibleExtension E.w E.sc m' (S.N j)
  hUpperAdmissible : IsAdmissibleExtension E.w E.sc m' S.sizeBound3
  side : ∀ j ≤ r, E.AdmissibleModulus m r (S.N j)
  hOmegaSide : E.AdmissibleModulus m r S.Ω
  hUpsilonMulLeN : E.Υ * S.sizeBound3 ≤ S.N r
  hFrameDetLower : E.sc.Y ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 ≤ S.sizeBound3
  hUpsilonOmegaLe : E.Υ * S.Ω ≤ S.sizeBound3
  top_le : S.N 0 * E.Υ ≤ E.top
  omegaUpsilonLe : (S.Ω : ℝ) * E.Υ ≤ 2 * Real.exp (E.Z ^ 2)

namespace DescentStepData

variable {E} (F : E.DescentStepData)

def B : E.w.W.M.F := E.ℛ.evalOrZero (E.weight3 F.v) (F.S.N 0) (F.X.X 0)

def gatheredWeight : E.w.W.M.F := E.ℛ.evalOrZero (E.weight3 F.v) F.S.Ω F.X.baseCoord7

def e (j : ℕ) : GaloisWeightFamily L := E.levelWeight5 F.τ F.i fun k => F.α (k + j) / (E.A : ℝ)

def γ : ℝ := E.bandWidth * ∑ j ∈ Finset.range F.r, F.α j * (F.v F.τ F.i j : ℝ)

def u : E.w.W.M.F := E.A • E.combinedOutput (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j) (fun j => F.X.X' j)

def profileTower : E.w.W.M.F := coneSum Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • partitionValue E.w.W (F.X.X' j)

def digitPartitionSum : E.w.W.M.F := E.piSuffixProd F.σ F.r F.X.baseCoord7 ⊞₂ (F.σ 0).toNNReal • partitionValue E.w.W F.X.V

end DescentStepData

end ZetaTheory.ZeroDensityData2

end
