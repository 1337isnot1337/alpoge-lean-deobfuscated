/- Reading edition
Rewrites a stack over a product as nested stacks and transfers valuation domination to N
copies of the original weight family with controlled error.
-/

module

public import P.Zeta.B.BalancedBoxMapsAndWeightOperations
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.R.RepeatedSumConcentration
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.A.ActionComparisonCalculus
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate AuxiliaryTheory.PrimeCoordinates.Locality

private theorem stack_prod_eval_eq_nested_stack {w : ZeroEstimates.Setup2} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {Γ : ι × κ → Type} [∀ p, Fintype (Γ p)] (F : ∀ p, StructuralData w (Γ p))
    (X : SampleDomain → ∀ p, Γ p) (hX : Uniform2 X) :
    (StructuralData.stack F).Y X = (StructuralData.stack fun i => StructuralData.stack fun a => F (i, a)).Y (fun o i a => X o (i, a)) := by
  obtain ⟨hU, hI⟩ := (nondegenerate_family_iff (E := fun p ω => X ω p)).mp hX
  have hx : ∀ p, InFixedPolar ((F p).Y fun ω => X ω p) ∧ Invariant2 (fun ω => X ω p) ((F p).Y fun ω => X ω p) :=
    fun p => ⟨polar_of_mean_zero_of_dimensionProduct w.A.prod ((F p).mean _ (hU p)), (F p).fix _ (hU p)⟩
  obtain ⟨K, hK, hmem, -⟩ := exists_flatSubcone_of_indep hI hx
  exact hK.finsetBoxSum_prod hmem

private theorem box_add_right_bijective {ι : Type} {Q q : ι → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q α)) => liftAdd a d := by
  constructor
  · intro a b hab
    funext α
    have := congrFun hab α
    simpa [liftAdd] using this
  · intro b
    refine ⟨fun α => b α - ((d α).val : ZMod (Q α)), ?_⟩
    funext α
    simp [liftAdd]

private theorem sqrt_sum_const_sq_le_add_mul_sqrt {N M : ℕ} {a b : ℝ} (ha : 0 ≤ a * Real.sqrt M) (hb : 0 ≤ b) :
    Real.sqrt (∑ _i : Fin N, (a * Real.sqrt M) ^ 2) ≤ (a + b) * Real.sqrt ((N * M : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq ha, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  have h1 := Real.sqrt_nonneg (N : ℝ)
  have h2 := Real.sqrt_nonneg (M : ℝ)
  nlinarith [mul_nonneg (mul_nonneg hb h1) h2]

theorem exists_repeated_stack_transfer : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → WeightSystem} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ deltaR : ℝ}
    (N : ℕ) {ν : ℝ},
    PrimePowerApproximation.isAdmissible2 sc → sc.e ≤ (sc.T ^ c)⁻¹ → HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).withinBounds m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → TransferCertificate.ApproxRegime S S₁ deltaR → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ N → (N : ℝ) ≤ S₁ → N * D ≤ S / 10 ^ 10 → R ^ 2 ≤ N → 1 ≤ ν + o → 1 ≤ Fintype.card σ →
    ∀ s : HasLocalProductExpansion w sc h η P q D R o ε,
      familyNorm s.y ≤ ν →
      ∃ s' : HasLocalProductExpansion w sc h η (fun p : Fin N × σ => P p.2) (fun p : Fin N × σ => q p.2)
          (N * D + S₁ ^ 5 * Real.log S) (10 * Real.sqrt N * (ν + o + 1) * Real.log S₁)
          (Real.sqrt N * o + 1 / S₁) (ε + o₁ sc),
        s'.y = replicateFamily N s.y ∧ ∀ δ : ℝ, PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η P) s.y lo U δ →
          PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η fun p : Fin N × σ => P p.2) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ deltaR N ν hT hce hSup hP hQ hz hCoordinateHeightBound hMz hr hRS
    apply_bounds hDataEq hLogQAddLeU hlo hzLower2 hUT hN1 hNCondition hNDLeHalfHT hRatioCondition hRatioAux3 hCardSigma3 s hν
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.hBase3
  have hS : (100 : ℝ) ≤ S := hr.hHundredLe7
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have ho₁ : 0 ≤ o₁ sc := Real.rpow_nonneg (by linarith) _
  have hRatEstimate := approx_inputs_of_repeated_sum hr (by linarith) hNCondition (by linarith) s.rat hν hRatioCondition hRatioAux3
  refine ⟨⟨fun p => s.ζ p.2, fun p => s.good p.2, replicateFamily N s.y, pathApprox_comap (embed_copy_balanced N) hRatEstimate, ?_⟩,
    rfl, ?_⟩
  · intro X hX
    have hAction5 := (ControlledApprox.stack fun _ : Fin N => s.controlled_approx_of_same_point).comap2 (embed_copy_balanced N (q := q)) X hX
    have hε : 0 ≤ ε * Real.sqrt (Fintype.card σ) := by
      obtain ⟨E, -, -, hE, -⟩ := exists_disjoint_uniform_copy (Box q) ∅
      exact le_trans dist_nonneg (s.controlled_approx_of_same_point E hE)
    rw [stack_prod_eval_eq_nested_stack (fun p : Fin N × σ => (s.ζ p.2).toStructuralData) X hX]
    refine le_trans hAction5 ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    exact sqrt_sum_const_sq_le_add_mul_sqrt hε ho₁
  · intro δ hA Q _ hQq hQb J
    have hGradedLeY : ∀ i : Fin N, Le liftAdd (StructuralData.stack fun α => (J (i, α)).toRationalApproximantFamily.toStructuralData) s.y
        (δ * Real.sqrt (Fintype.card σ)) := fun i =>
      hA (fun α => Q (i, α)) (fun α => hQq (i, α))
        (fun α => ⟨(hQb (i, α)).1, (hQb (i, α)).2.trans (by linarith)⟩) (fun α => J (i, α))
    have hδ : 0 ≤ δ * Real.sqrt (Fintype.card σ) := by
      obtain ⟨E, -, -, hE, -⟩ := exists_disjoint_uniform_copy ((∀ α, ZMod (Q ((⟨0, by omega⟩ : Fin N), α))) × Box q) ∅
      exact le_trans dist_nonneg ((hGradedLeY ⟨0, by omega⟩).2 (fun o => (E o).1) (fun o => (E o).2) hE)
    have hAction5 := le_stack (act := fun i => @liftAdd σ (fun α => Q (i, α)) q)
      (F := fun i => StructuralData.stack fun α => (J (i, α)).toRationalApproximantFamily.toStructuralData) (G := fun _ => s.y)
      (δ := fun _ => δ * Real.sqrt (Fintype.card σ)) hGradedLeY
    refine ⟨fun d => box_add_right_bijective d, fun A X hPairNondegenerate => ?_⟩
    have hA' : Uniform2 A := nondegenerate_fst_of_pair (E := A) (E' := X) hPairNondegenerate
    let sh : (∀ p : Fin N × σ, ZMod (Q p)) × (∀ p : Fin N × σ, ZMod (q p.2)) ≃
        (∀ p : Fin N × σ, ZMod (Q p)) × (∀ p : Fin N × σ, ZMod (q p.2)) :=
      { toFun := fun c => (liftAdd c.1 c.2, c.2)
        invFun := fun c => (fun p => c.1 p - ((c.2 p).val : ZMod (Q p)), c.2)
        left_inv := fun c => by ext p <;> simp [liftAdd]
        right_inv := fun c => by ext p <;> simp [liftAdd] }
    have hB : Uniform2 fun o => liftAdd (A o) (X o) :=
      nondegenerate_fst_of_pair (E := fun o => liftAdd (A o) (X o)) (E' := X) (nondegenerate_comp_equiv hPairNondegenerate sh)
    let prodEquiv : (∀ p : Fin N × σ, ZMod (Q p)) × (∀ p : Fin N × σ, ZMod (q p.2)) ≃
        (∀ i : Fin N, ∀ α, ZMod (Q (i, α))) × (Fin N → Box q) :=
      { toFun := fun c => (fun i α => c.1 (i, α), unstackBox N c.2)
        invFun := fun c => (fun p => c.1 p.1 p.2, fun p => c.2 p.1 p.2)
        left_inv := fun c => rfl
        right_inv := fun c => rfl }
    have hCompNondegenerate := nondegenerate_comp_equiv hPairNondegenerate prodEquiv
    have hn := hAction5.2 (fun o i α => A o (i, α)) (fun o => unstackBox N (X o)) hCompNondegenerate
    rw [stack_prod_eval_eq_nested_stack (fun p : Fin N × σ => (J p).toRationalApproximantFamily.toStructuralData) A hA',
      stack_prod_eval_eq_nested_stack (fun p : Fin N × σ => (J p).toRationalApproximantFamily.toStructuralData) _ hB]
    refine le_trans hn ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    exact sqrt_sum_const_sq_le_add_mul_sqrt hδ ho₁

end ZetaTheory.WeightedStepFiberCompatibility
