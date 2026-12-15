/- Reading edition
Identifies fibre interpolation of box sums of scaled linear profiles with the box sum of
transformed profiles scaled by three times the original factor.
-/

module

public import P.Zeta.B.BinomialShellPointDefinitions
public import P.Zeta.L.LinearAndTiltedStageWeights
public import P.Zeta.F.FibreInterpolationSquaredNormBound
public import P.Zeta.F.FibreInterpolationTermComparison
public import P.Zeta.T.TransformedBoxSumSquaredNormBound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GridApproximation

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells


variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W}

open Classical in
theorem fibre_interp_box_sum_eq_transformed (S : Scheme2 D) (hW : ZeroEstimates.StandardWindowConventions) {n r : ℕ} (hn : 1 ≤ n) (hp : 3 < p) (hrp : r < p) {𝔅 : Type}
    [Fintype 𝔅] [DecidableEq 𝔅] {Z : SampleDomain → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) {a : ℝ≥0} (ha : 0 < a)
    (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, ZeroEstimates.IsDecreasingProfile n (b β)) (hc : ∀ β, ZeroEstimates.IsDecreasingProfile n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ admissibleWindow p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (s : ℤ) :
    fibreInterp p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
        (fun v => coneSum Finset.univ fun β => finiteShellPoint S n (a • linearStageWeights r (b β) (c β)) (fun ω => Z ω β) (onePointToInt v))
        (OnePoint.some (s : ZMod p)) =
      coneSum Finset.univ fun β => finiteShellPoint S n ((3 * a) • tiltedStageWeights r a (b β) (c β)) (fun ω => Z ω β) s := by
  haveI : Fact (1 < p) := ⟨by omega⟩
  have h1 : onePointToInt (OnePoint.some (1 : ZMod p)) = 1 := by
    show (((1 : ZMod p).val : ℕ) : ℤ) = 1
    rw [ZMod.val_one]
    rfl
  have h2 : onePointToInt (OnePoint.some (2 : ZMod p)) = 2 := by
    have : (2 : ZMod p).val = 2 := by
      rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    show (((2 : ZMod p).val : ℕ) : ℤ) = 2
    rw [this]
    rfl
  have h3 : onePointToInt (OnePoint.some (3 : ZMod p)) = 3 := by
    have : (3 : ZMod p).val = 3 := by
      rw [show (3 : ZMod p) = ((3 : ℕ) : ZMod p) by norm_num, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    show (((3 : ZMod p).val : ℕ) : ℤ) = 3
    rw [this]
    rfl
  have hK : ∀ β i j μ, linearStageWeights r (b β) (c β) i j μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * b β j μ + c β j μ :=
    fun _ _ _ _ => rfl
  have hTermEq : ∀ β i j μ, tiltedStageWeights r a (b β) (c β) i j μ =
      c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * rho2 r i).toNNReal * b β j μ := fun _ _ _ _ => rfl
  have hN : norm2 (fibreInterp p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => coneSum Finset.univ fun β => finiteShellPoint S n (a • linearStageWeights r (b β) (c β)) (fun ω => Z ω β) (onePointToInt v))
      (OnePoint.some (s : ZMod p))) ^ 2 ≤ ∑ β, norm2 (finiteShellPoint S n ((3 * a) • tiltedStageWeights r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 :=
    FibreInterpolationEstimates.fibre_interp_norm_sq_le_sum S hW hn hp hrp hDataZ ha b c hb hc hb01 hbs hcb (fun β => linearStageWeights r (b β) (c β))
      (fun β => tiltedStageWeights r a (b β) (c β)) hK hTermEq onePointToInt h1 h2 h3 s
  have hP : ∀ β, norm2 (finiteShellPoint S n ((3 * a) • tiltedStageWeights r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 ≤ pairing2 (fibreInterp p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => coneSum Finset.univ fun β => finiteShellPoint S n (a • linearStageWeights r (b β) (c β)) (fun ω => Z ω β) (onePointToInt v))
      (OnePoint.some (s : ZMod p))) (finiteShellPoint S n ((3 * a) • tiltedStageWeights r a (b β) (c β)) (fun ω => Z ω β) s) := fun β =>
    FibreInterpolationEstimates.fibre_interp_term_comparison S hW hn hp hrp hDataZ ha b c hb hc hb01 hbs hcb (fun β => linearStageWeights r (b β) (c β))
      (fun β => tiltedStageWeights r a (b β) (c β)) hK hTermEq onePointToInt h1 h2 h3 s β
  have hB : norm2 (coneSum Finset.univ fun β => finiteShellPoint S n ((3 * a) • tiltedStageWeights r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 ≤ ∑ β, norm2 (finiteShellPoint S n ((3 * a) • tiltedStageWeights r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 :=
    FibreInterpolationEstimates.transformed_box_norm_sq_le_sum S hW hn hp hrp hDataZ ha b c hb hc hb01 hbs hcb (fun β => linearStageWeights r (b β) (c β))
      (fun β => tiltedStageWeights r a (b β) (c β)) hK hTermEq s
  have hI : ∑ β, pairing2 (fibreInterp p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => coneSum Finset.univ fun β => finiteShellPoint S n (a • linearStageWeights r (b β) (c β)) (fun ω => Z ω β) (onePointToInt v))
      (OnePoint.some (s : ZMod p))) (finiteShellPoint S n ((3 * a) • tiltedStageWeights r a (b β) (c β)) (fun ω => Z ω β) s) ≤ pairing2 (fibreInterp p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => coneSum Finset.univ fun β => finiteShellPoint S n (a • linearStageWeights r (b β) (c β)) (fun ω => Z ω β) (onePointToInt v))
      (OnePoint.some (s : ZMod p))) (coneSum Finset.univ fun β => finiteShellPoint S n ((3 * a) • tiltedStageWeights r a (b β) (c β)) (fun ω => Z ω β) s) :=
    AuxiliaryTheory.PrimeCoordinates.sum_inner_le_inner_finset_box_sum _ Finset.univ _
  have hS : ∑ β, norm2 (finiteShellPoint S n ((3 * a) • tiltedStageWeights r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 ≤ pairing2 (fibreInterp p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => coneSum Finset.univ fun β => finiteShellPoint S n (a • linearStageWeights r (b β) (c β)) (fun ω => Z ω β) (onePointToInt v))
      (OnePoint.some (s : ZMod p))) (coneSum Finset.univ fun β => finiteShellPoint S n ((3 * a) • tiltedStageWeights r a (b β) (c β)) (fun ω => Z ω β) s) :=
    (Finset.sum_le_sum fun β _ => hP β).trans hI
  have hd : dist (fibreInterp p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => coneSum Finset.univ fun β => finiteShellPoint S n (a • linearStageWeights r (b β) (c β)) (fun ω => Z ω β) (onePointToInt v))
      (OnePoint.some (s : ZMod p))) (coneSum Finset.univ fun β => finiteShellPoint S n ((3 * a) • tiltedStageWeights r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 ≤ 0 := by
    rw [MetricCone.dist_sq_eq_norm_sq_sub_inner]
    linarith
  have h0 : dist (fibreInterp p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => coneSum Finset.univ fun β => finiteShellPoint S n (a • linearStageWeights r (b β) (c β)) (fun ω => Z ω β) (onePointToInt v))
      (OnePoint.some (s : ZMod p))) (coneSum Finset.univ fun β => finiteShellPoint S n ((3 * a) • tiltedStageWeights r a (b β) (c β)) (fun ω => Z ω β) s) = 0 :=
    le_antisymm (by nlinarith [dist_nonneg (x := fibreInterp p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} (fun v => coneSum Finset.univ fun β => finiteShellPoint S n (a • linearStageWeights r (b β) (c β)) (fun ω => Z ω β) (onePointToInt v)) (OnePoint.some (s : ZMod p))) (y := coneSum Finset.univ fun β => finiteShellPoint S n ((3 * a) • tiltedStageWeights r a (b β) (c β)) (fun ω => Z ω β) s)]) dist_nonneg
  exact dist_eq_zero.mp h0

end ZetaTheory.GridApproximation
