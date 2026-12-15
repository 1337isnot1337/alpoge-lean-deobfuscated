/- Reading edition
Shows the fibre interpolation at infinity of node values of a sheared field element lies
within 2BT of the scaled cone point after swapping two indices.
-/

module
public import P.AuxiliaryBounds.S.ShearEstimatesWithWindowedGaps
import P.AuxiliaryBounds.C.ConeTransferProfileUpdate
import P.AuxiliaryBounds.T.TwoCoordinateConeInterpolation
import P.PrimeCoordinates.T.TransportedProjectiveLinePairs
import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
import P.AuxiliaryBounds.I.ImportedChainScaleConstants

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : AuxiliaryTheory.CoordinateModels.Scheme2 D)
  {n : ℕ} {T scale12 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

theorem dist_nodeValues_infty_le (hW : StandardWindowConventions) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, IsDecreasingProfile n (b α)) (hLowerBound17 : ∀ α m μ, (b α m μ : ℝ) ≤ scale12)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (hInftyNotMem : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (hEval13 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ scale12)
    (E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod (p ^ n)) (hE : Uniform2 fun ω α => E α ω) :
    dist (fibreInterp p N (extendByZeroAtInfinity2 (shearedFieldElement S n b E none (some (.inr j)))) OnePoint.infty)
      ((N.card : ℝ≥0) • Cone.coneSum2 S n b fun ω α => E (Equiv.swap none (some (.inr j)) α) ω) ≤ 2 * scale12 * T := by
  have hNoneNeSome : (none : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := by simp
  have hxs : ∀ s : ℤ, shearedFieldElement S n b E none (some (.inr j)) s = Cone.coneSum2 S n b (fun ω =>
      Function.update (fun α => E α ω) none (E none ω + (s : ZMod (p ^ n)) * E (some (.inr j)) ω)) := by
    intro s
    unfold shearedFieldElement rowShear2
    congr 1
    funext ω α
    by_cases h : α = none
    · subst h; simp
    · simp [Function.update_of_ne h]
  have hac : ∀ i, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval p, b (some (.inr j)) i μ ≤ b none i μ ∧
      b none (i + 1) μ ≤ b (some (.inr j)) i μ := fun i μ _ => hint i μ
  have hd : ∀ m, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval p, b none m μ = b (some (.inr j)) m μ ∨
      (2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ) := by
    intro m μ _
    by_cases h0 : (b none m μ : ℝ) - b (some (.inr j)) m μ = 0
    · exact Or.inl (NNReal.coe_injective (sub_eq_zero.1 h0))
    · exact Or.inr (hEval13 m μ h0).2
  have hNeInfty : ∀ v ∈ N, v ≠ OnePoint.infty := fun v hWitness h => hInftyNotMem (h ▸ hWitness)
  have hIndep : Indep (fun ω α => E α ω) (fun _ : SampleDomain => ()) := AuxiliaryTheory.PrimeCoordinates.FiniteProbability.indep_const_unit hE.1
  have hy : ∀ v ∈ N, Invariant2 (fun _ : SampleDomain => ()) ((fun _ : OnePoint (ZMod p) => (0 : W.M.F)) v) :=
    fun _ _ => AuxiliaryTheory.PrimeCoordinates.ImportedChain.fixed_by_stabilizer_zero _
  have hL : ∀ r, fibreInterp p N (extendByZeroAtInfinity2 (shearedFieldElement S n b E none (some (.inr j)))) r =
      fibreInterp p N (fun v => Cone.coneSum2 S n b (fun ω => Function.update
        (fun α => E α ω) none (projectiveForm (fun ω' => E none ω') (fun ω' => E (some (.inr j)) ω') v ω)) ⊞₂
          (fun _ : OnePoint (ZMod p) => (0 : W.M.F)) v) r := by
    intro r
    refine AuxiliaryTheory.PrimeCoordinates.ImportedGap.projective_op_congr N r fun v hWitness => ?_
    induction v using OnePoint.rec with
    | infty => exact absurd hWitness hInftyNotMem
    | coe w =>
      rw [AuxiliaryTheory.MetricCone.box_zero]
      show shearedFieldElement S n b E none (some (.inr j)) (w.val : ℤ) = _
      rw [hxs]
      simp only [Int.cast_natCast]
      rfl
  set t := Cone.transferAmount N.card (b none) (b (some (.inr j))) with ht
  set A' := Function.update (Function.update b none (b none - t)) (some (.inr j)) (b (some (.inr j)) + t)
    with hA'
  have hEvalAtInfinity : fibreInterp p N (extendByZeroAtInfinity2 (shearedFieldElement S n b E none (some (.inr j)))) OnePoint.infty =
      (N.card : ℝ≥0) • Cone.coneSum2 S n A' (fun ω α => E (Equiv.swap none (some (.inr j)) α) ω) := by
    rw [hL]
    refine (Cone.TwoCoordinateInterpolation.fibre_interp_infty_transfer_swap S hW hb hNoneNeSome hac hk hd hNeInfty hE hIndep hy).trans ?_
    rw [AuxiliaryTheory.PrimeCoordinates.ImportedGap.forty_sigma_le_two_hundred_sq, AuxiliaryTheory.MetricCone.box_zero]
  have hA : ∀ β, IsDecreasingProfile n (A' β) := transfer_preserves_decreasing hW hb hNoneNeSome hk hsupp hac hd
  have hU : Uniform2 fun ω α => E (Equiv.swap none (some (.inr j)) α) ω :=
    Cone.TwoCoordinateInterpolation.nondegenerate_coordinate_swap hE _ _
  have key := Cone.dist_sq_cone_sum_eq_block_sum S hA hb hU
  have hAuxBound := transfer_energy_bound hW hT hn hb hNoneNeSome hk hhi hac hEval13 hlo hlh
  rw [hEvalAtInfinity, AuxiliaryTheory.MetricCone.dist_smul_smul, NNReal.coe_natCast]
  have hX := dist_nonneg (x := Cone.coneSum2 S n A' (fun ω α => E (Equiv.swap none (some (.inr j)) α) ω))
    (y := Cone.coneSum2 S n b (fun ω α => E (Equiv.swap none (some (.inr j)) α) ω))
  rw [← key, Real.sqrt_sq hX] at hAuxBound
  exact hAuxBound

end ZeroEstimates.Field
