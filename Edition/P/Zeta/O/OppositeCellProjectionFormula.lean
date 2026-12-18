/- Reading edition
Expresses the opposite cell output, under uniformity of the input pair, as a stabilizer
projection of a box sum plus a partition value term. Each summand applies a graded
component to a sheared lifted input. It also derives a path approximation with both
parameters G⁵ and error T^(-c1), for all large enough c under band approximation, scale,
level induction, and uniformity hypotheses.
-/

module

public import P.Zeta.S.ShearedBoxFamilies
public import P.Zeta.C.CellStableGradedFamily
public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.L.LevelInductionHypotheses
public import P.Zeta.S.StabilizerProjectionPathApproximation
public import P.ZeroEstimates.M.ModularCouplingsAndConeDistanceFormula
public import P.ZeroEstimates.C.CenteredPartitionsAndIndependentGramPairs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.ShearedCellApprox

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

theorem opposite_cell_Y_eq_proj_sum {w : ZeroEstimates.Setup2} {Pl Rest σ : Type} [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
    {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] (J : ∀ α, StructuralData w (ZMod (Q α))) (u : ℤ)
    (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N) (h : Uniform2 (pair2 B' Z)) :
    (gradedComponent e J u N).Y Z = stabilizerProj Z (coneSum Finset.univ (fun α => (J α).Y fun o => e.shearMatrix u (liftAdd (B' o) (Z o)) α) ⊞₂
      (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel B') := by
  unfold gradedComponent
  rw [StructuralData.proj_Y_eq _ B' Z h]
  rfl

theorem opposite_cell_path_approx (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ Z : SampleDomain → Box N, Uniform2 Z →
        w.PathApproximation ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z) (sc.G ^ 5) (sc.G ^ 5) (sc.T ^ c₁)⁻¹ := by
  refine ⟨3 * c₁ + 30, ?_⟩
  intro c hc w sc g hR hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hLevelInductionData J u _ Z hZUniform
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have hOneLeT : 1 ≤ sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := hR.2.2.2.1
  have hOneLeBeta : 1 ≤ g.β := (one_le_pow₀ hOneLeT).trans hβ
  have hTPowLeG : sc.T ^ c ≤ sc.G :=
    (pow_le_pow_left₀ (by linarith) (by nlinarith) c).trans hG
  have hPG : (sc.T ^ c₁) ^ 3 * sc.T ^ 30 ≤ sc.G := by
    refine le_trans (le_of_eq ?_) ((pow_le_pow_right₀ hOneLeT hc).trans hTPowLeG)
    rw [← pow_mul, ← pow_add]
    ring_nf
  have he : sc.e ≤ (sc.T ^ c₁ * sc.T ^ 2)⁻¹ := by
    refine hR.1.1.trans (inv_anti₀ (by positivity) ?_)
    rw [← pow_add]
    exact pow_le_pow_right₀ hOneLeT (by omega)
  have hK : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hLevelInductionData.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  obtain ⟨B', hB', hi⟩ := AuxiliaryTheory.PrimeCoordinates.exists_nondegenerate_indep (Box Q) hZUniform.1
  have hPairNondeg : Uniform2 (pair2 B' Z) := nondegenerate_pair_iff.2 ⟨hB', hZUniform, hi⟩
  have hV : Uniform2 fun o => liftAdd (B' o) (Z o) :=
    TransferCertificate.nondegenerate_comp_balanced (shiftAdd_isBalanced (Q := Q) (N := N)) _ hPairNondeg
  have hW : Uniform2 fun o => e.shearMatrix u (liftAdd (B' o) (Z o)) :=
    TransferCertificate.nondegenerate_comp_balanced (e.shear_matrix_balanced u) _ hV
  have hX : ∀ α, Uniform2 fun o => e.shearMatrix u (liftAdd (B' o) (Z o)) α := fun α =>
    nondegenerate_component3 (X := fun α o => e.shearMatrix u (liftAdd (B' o) (Z o)) α) hW α
  have hH : AuxiliaryTheory.PrimeCoordinates.H B' ≤ sc.T ^ 2 := by
    rw [entropy_eq_log_card_of_uniform hB', Fintype.card_pi]
    simp only [ZMod.card]
    rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hLevelInductionData.hLogQLe6 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ sc.T ^ 2 := by nlinarith
  rw [opposite_cell_Y_eq_proj_sum e _ u B' Z hPairNondeg]
  exact StabilizerProjectionApproximation.stabilizer_proj_box_sum_path_approx w _ B' Z hB'.1 hZUniform.1 hT (one_le_pow₀ hOneLeT) hPG hK hH he
    (fun α => (J α).toRationalApproximantFamily.mean _ (hX α)) (fun α => (J α).toRationalApproximantFamily.approx _ (hX α))

end ZetaTheory.IsAdmissibleZeta.ShearedCellApprox
