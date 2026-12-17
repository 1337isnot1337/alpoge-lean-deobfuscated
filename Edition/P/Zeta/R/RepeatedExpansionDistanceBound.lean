/- Reading edition
Proves two square-root-of-constant-sum identities for `0 ≤ a` over finite
index types. Under an admissible scaling and a local product expansion at
constant modulus `2 ^ e`, with `0 ≤ ε` and
`Real.log (2 ^ e) ≤ sc.T ^ (1 / 1000)`, it bounds the distance between the
reindexed repeated expansion evaluated at a uniform sample `X` and the stacked
vanishing-weight output. The bound is
`(ε + 2 / sc.T) * Real.sqrt (Fintype.card τ * N)`. The hypotheses include
large moduli with vanishing weights and vanishing weights `J` at `2 ^ e`.
-/

module

public import P.Zeta.L.LayerIndexOrderReindexing
public import P.Zeta.A.ApproximantWeightTwoSidedCompare
public import P.Zeta.S.StackedWeightEvaluation
public import P.Zeta.P.PairedResidueBoxTransformations
public import P.Zeta.C.ControlledApproximationStability

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.GridAssembly.RepeatedExpansion2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

theorem sqrt_sum_const_mul_sqrt_sq (N M : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (∑ _i : Fin N, (a * Real.sqrt M) ^ 2) = a * Real.sqrt ((M * N : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [show (N : ℝ) * (a ^ 2 * M) = a ^ 2 * ((M * N : ℕ) : ℝ) by push_cast; ring]
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

theorem sqrt_sum_const_sq6 (τ : Type) [Fintype τ] {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (∑ _α : τ, a ^ 2) = a * Real.sqrt (Fintype.card τ) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul' _ (sq_nonneg a), Real.sqrt_sq ha, mul_comm]

theorem repeated_expansion_dist_le {w : Setup2} {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) {h η : ℝ} {τ : Type} [Fintype τ] [DecidableEq τ]
    {P : τ → WeightSystem} {e : ℕ} {D R o ε : ℝ} (N : ℕ) (s : HasLocalProductExpansion w sc h η P (fun _ => 2 ^ e) D R o ε) (hε0 : 0 ≤ ε)
    (hq : Real.log ((2 ^ e : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, ∃ (Q : ℕ) (_ : NeZero Q), ((2 ^ e : ℕ) : ℝ) * sc.T ^ 10 ≤ Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧ Nonempty (w.VanishingWeights sc Q ((P α).toBoundedStep h η)))
    (J : ∀ α, w.VanishingWeights sc (2 ^ e) ((P α).toBoundedStep h η)) (X : SampleDomain → ∀ _k : τ × Fin N, ZMod (2 ^ e)) (hX : Uniform2 X) :
    dist ((ProductReindex.reindexedStack N s.y).Y X) (w.stackedOutput N J fun k ω => X ω k) ≤
      (ε + 2 / sc.T) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) := by
  have hTwoDivTNonneg : 0 ≤ 2 / sc.T := div_nonneg (by norm_num) (by linarith [sc.hundred_le_T])
  have hControlledApproxStack : ControlledApprox (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData) (StructuralData.stack fun α => (s.ζ α).toStructuralData)
      (2 / sc.T * Real.sqrt (Fintype.card τ)) := by
    have := ControlledApprox.stack fun α => (StageAssembly.approx_two_sided_of_weights hT hq (hQ α) (s.ζ α) (J α)).2
    rwa [sqrt_sum_const_sq6 τ hTwoDivTNonneg] at this
  let V : SampleDomain → Fin N → ∀ α : τ, ZMod (2 ^ e) := fun o i α => X o (α, i)
  have hV : Uniform2 V :=
    nondegenerate_comp_balanced (embed_copy_balanced N (q := fun _ : τ => 2 ^ e)) _
      (nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv (ProductReindex.swapBoxEquiv N τ (2 ^ e))) X hX)
  have h1 : dist ((StructuralData.stack fun _ : Fin N => s.y).Y V)
      ((StructuralData.stack fun _ : Fin N => StructuralData.stack fun α => (s.ζ α).toStructuralData).Y V) ≤
        Real.sqrt (∑ _i : Fin N, (ε * Real.sqrt (Fintype.card τ)) ^ 2) :=
    ControlledApprox.stack (fun _ : Fin N => s.controlled_approx_of_same_point) V hV
  have h2 : dist ((StructuralData.stack fun _ : Fin N => StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y V)
      ((StructuralData.stack fun _ : Fin N => StructuralData.stack fun α => (s.ζ α).toStructuralData).Y V) ≤
        Real.sqrt (∑ _i : Fin N, (2 / sc.T * Real.sqrt (Fintype.card τ)) ^ 2) :=
    ControlledApprox.stack (fun _ : Fin N => hControlledApproxStack) V hV
  have h3 := SieveParams.Sieve.StackedWeights.stack_stack_eval_eq_pairing (q := fun _ : τ => 2 ^ e) N J X hX
  rw [sqrt_sum_const_mul_sqrt_sq N _ hε0] at h1
  rw [sqrt_sum_const_mul_sqrt_sq N _ hTwoDivTNonneg] at h2
  change dist ((StructuralData.stack fun _ : Fin N => s.y).Y V) _ ≤ _
  rw [← h3]
  have ht := dist_triangle ((StructuralData.stack fun _ : Fin N => s.y).Y V)
    ((StructuralData.stack fun _ : Fin N => StructuralData.stack fun α => (s.ζ α).toStructuralData).Y V)
    ((StructuralData.stack fun _ : Fin N => StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y V)
  rw [dist_comm ((StructuralData.stack fun _ : Fin N => StructuralData.stack fun α => (s.ζ α).toStructuralData).Y V)] at ht
  have e' : (ε + 2 / sc.T) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) =
      ε * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) + 2 / sc.T * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) := by ring
  rw [e']
  exact ht.trans (add_le_add h1 h2)

end ZetaTheory.DefectVanishesOn.GridAssembly.RepeatedExpansion2
