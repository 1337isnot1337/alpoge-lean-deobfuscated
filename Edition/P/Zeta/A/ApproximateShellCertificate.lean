/- Reading edition
Defines a certificate packaging a filtration approximating the node shell points within δ
together with sign and pairing bounds, and shows it restricts along reindexing maps with
larger tolerance.
-/

module
public import P.Zeta.B.BinomialShellPointDefinitions
public import P.Zeta.S.ShellPointTriangularInvariance

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} {r n : ℕ}

structure ApproxShellCertificate (S : Scheme2 D) (n : ℕ) (σ : ProfileFamily r) (Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)) {J : Type}
    (y : J → ProfileFamily r) (δ : ℝ) where
  η : FrobeniusProjectiveFiltration p W.M
  hasFiniteDegree : η.HasFiniteDegree2
  hFixed46 : ∀ s : OnePoint (PrimeFieldClosure p), Invariant2 Z (η.eval2 s)
  hGenericFiberApprox : ∀ v : IntegralProjectivePoint, dist (η.eval2 (embed2 (K := PrimeFieldClosure p) p (v.weightLevelSet p))) (nodeShellPoint S n σ Z v) ≤ δ
  pos : ∀ u : W.M.F, FixedByFiniteCoordStabilizer u → 0 ≤ pairing2 (ProjectiveFiltration.constantLift _ u) η
  neg : ∀ B : SignedDigitExpansion, -hCellDim p n σ - δ ≤ pairing2 (ProjectiveFiltration.constantLift _ (B.neg2 W)) η
  degree_le2 : η.degree4 ≤ rhoWeightedEnergy p n σ + δ
  gen : ∀ j, isModuliDominated p (y j) → ∀ v : IntegralProjectivePoint, tableGramRev p n (y j) σ - δ ≤ pairing2 (ProjectiveFiltration.constantLift _ (nodeShellPoint S n (y j) Z v)) η
  con : ∀ j, (∀ (i : Fin r) (l : ℕ), ∀ μ ∈ admissibleWindow p, (∃ i' l', σ i' l' μ ≠ 0) →
      y j i.castSucc l μ ≤ y j i.succ l μ + μ.toNNReal) →
    ∀ v : IntegralProjectivePoint, (v = none → isModuliDominated p (y j)) →
      tableGram p n (y j) σ - δ ≤ ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p (v.weightLevelSet p)) (nodeShellPoint S n (y j) Z v) η

variable (S : Scheme2 D) {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} {σ : ProfileFamily r}

def ApproxShellCertificate.restrict2 {J J' : Type} {y : J → ProfileFamily r} {y' : J' → ProfileFamily r} (f : J → J') (hf : ∀ j, y' (f j) = y j)
    {δ δ' : ℝ} (hDeltaLe14 : δ' ≤ δ) (c : ApproxShellCertificate S n σ Z y' δ') : ApproxShellCertificate S n σ Z y δ where
  η := c.η
  hasFiniteDegree := c.hasFiniteDegree
  hFixed46 := c.hFixed46
  hGenericFiberApprox v := (c.hGenericFiberApprox v).trans hDeltaLe14
  pos := c.pos
  neg B := le_trans (by linarith) (c.neg B)
  degree_le2 := c.degree_le2.trans (by linarith)
  gen j hj v := by
    have h := c.gen (f j) (by rw [hf]; exact hj) v
    rw [hf] at h
    linarith
  con j hj v hWitness := by
    have h := c.con (f j) (by rw [hf]; exact hj) v (by rw [hf]; exact hWitness)
    rw [hf] at h
    linarith

end ZetaTheory.ProjectiveLineShells
