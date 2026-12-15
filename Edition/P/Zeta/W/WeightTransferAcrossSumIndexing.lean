/- Reading edition
Using bijectivity of the shift action, transfers a valuation-domination hypothesis for a
doubled index family into a comparison between the stacked weight approximants and the
given object, scaled by the square root of the index count.
-/

module
public import P.Zeta.D.DominatedValuationPredicate
public import P.Zeta.M.MixedModulusCoordinateMerge
public import P.Zeta.F.FlatBoxSumsAndCoordinateProjection
public import P.Zeta.A.ActionComparisonCalculus

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.StageAssembly

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

open Classical

variable {w : ZeroEstimates.Setup2}

private theorem bijective_fixed_digit_transform {τ : Type} {Q q : τ → ℕ} (d : ∀ i, ZMod (q i)) :
    Function.Bijective fun a : (∀ i, ZMod (Q i)) => liftAdd a d := by
  refine ⟨fun a b hab => funext fun i => ?_, fun b => ⟨fun i => b i - ((d i).val : ZMod (Q i)), ?_⟩⟩
  · have := congrFun hab i
    simpa [liftAdd] using this
  · funext i
    simp [liftAdd]

theorem le_stack_of_dominates_valuation {sc : InfiniteDepthScaling} {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] {N : ℕ}
    {q : σ₁ ⊕ σ₀ → ℕ} [∀ α, NeZero (q α)] {p : σ₁ ⊕ σ₀ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}
    (y : StructuralData w (∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1)))
    (h : PrimePowerApproximation.UniformStackApproximation sc (fun k : (σ₁ ⊕ σ₀) × Fin N => p k.1) y lo U δ)
    {Q₀ : σ₀ → ℕ} [∀ j, NeZero (Q₀ j)] (hqMulTPowLe : ∀ j, (q (Sum.inr j) : ℝ) * sc.T ^ 10 ≤ Q₀ j)
    (hLogQZeroRange : ∀ j, lo ≤ Real.log (Q₀ j) ∧ Real.log (Q₀ j) ≤ U) (J₀ : ∀ j, w.VanishingWeights sc (Q₀ j) (p (Sum.inr j)))
    {Q : σ₁ × Fin N → ℕ} [∀ k, NeZero (Q k)] (hQ : ∀ k, (q (Sum.inl k.1) : ℝ) * sc.T ^ 10 ≤ Q k)
    (hQl : ∀ k, lo ≤ Real.log (Q k) ∧ Real.log (Q k) ≤ U) (J : ∀ k, w.VanishingWeights sc (Q k) (p (Sum.inl k.1))) :
    Le SieveParams.DigitMap.addLeftCoordinates (StructuralData.stack fun k => (J k).toRationalApproximantFamily.toStructuralData) y
      (δ * Real.sqrt (Fintype.card ((σ₁ ⊕ σ₀) × Fin N))) := by
  let combinedQ : (σ₁ ⊕ σ₀) × Fin N → ℕ := fun k => Sum.elim (fun s => Q (s, k.2)) Q₀ k.1
  have hQf : ∀ k, NeZero (combinedQ k) := fun k => by
    rcases k with ⟨s | j, i⟩
    · exact (inferInstance : NeZero (Q (s, i)))
    · exact (inferInstance : NeZero (Q₀ j))
  let pointwiseWitness : ∀ k, w.VanishingWeights sc (combinedQ k) (p k.1) := fun k =>
    Prod.rec (motive := fun k => w.VanishingWeights sc (combinedQ k) (p k.1))
      (fun s i => Sum.rec (motive := fun s => w.VanishingWeights sc (combinedQ (s, i)) (p s)) (fun s => J (s, i)) (fun j => J₀ j) s) k
  have hQLeW : ∀ k, (q k.1 : ℝ) * sc.T ^ 10 ≤ combinedQ k := by
    rintro ⟨s | j, i⟩
    · exact hQ (s, i)
    · exact hqMulTPowLe j
  have hLogRange : ∀ k, lo ≤ Real.log (combinedQ k) ∧ Real.log (combinedQ k) ≤ U := by
    rintro ⟨s | j, i⟩
    · exact hQl (s, i)
    · exact hLogQZeroRange j
  have hCombined := h combinedQ hQLeW hLogRange pointwiseWitness
  let d : (σ₁ × Fin N) ⊕ (σ₀ × Fin N) ≃ (σ₁ ⊕ σ₀) × Fin N := (Equiv.sumProdDistrib σ₁ σ₀ (Fin N)).symm
  let e := (PrimePowerApproximation.splitResidueEquiv d.symm combinedQ).symm
  have h3 := le_comap_equiv_left hCombined e
  have hfst : ∀ (pr : (∀ a, ZMod (combinedQ (d (Sum.inl a)))) × (∀ b, ZMod (combinedQ (d (Sum.inr b)))))
      (residues2 : ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1)),
      (e.symm (liftAdd (e pr) residues2)).1 = SieveParams.DigitMap.addLeftCoordinates (Q := Q) pr.1 residues2 := by
    intro pr residues2
    funext a
    have h1 : e pr (d (Sum.inl a)) = pr.1 a :=
      congrArg (fun z => z.1 a) ((PrimePowerApproximation.splitResidueEquiv d.symm combinedQ).apply_symm_apply pr)
    show e pr (d (Sum.inl a)) + ((residues2 (d (Sum.inl a))).val : ZMod (combinedQ (d (Sum.inl a)))) = _
    rw [h1]
    rfl
  have h4 := le_push_left (actPair := fun (B : ∀ a, ZMod (Q a)) (residues2 : ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1)) =>
      SieveParams.DigitMap.addLeftCoordinates (Q := Q) B residues2)
    (fun residues2 => bijective_fixed_digit_transform (fun a : σ₁ × Fin N => residues2 (Sum.inl a.1, a.2))) hfst h3
  have hn : TransferCertificate.ControlledApprox (push (comap2 e (TransferCertificate.uniform_fibers_equiv e) (StructuralData.stack fun k => (pointwiseWitness k).toRationalApproximantFamily.toStructuralData)))
      (StructuralData.stack fun k => (J k).toRationalApproximantFamily.toStructuralData) 0 := by
    intro X hX
    have hPushEq : push (comap2 e (TransferCertificate.uniform_fibers_equiv e) (StructuralData.stack fun k => (pointwiseWitness k).toRationalApproximantFamily.toStructuralData)) =
        WeightedStepFiberCompatibility.projectLeftFamily d (StructuralData.stack fun k => (pointwiseWitness k).toRationalApproximantFamily.toStructuralData) := by
      unfold WeightedStepFiberCompatibility.projectLeftFamily
      congr 1
      exact WeightedStepFiberCompatibility.comap_congr (WeightedStepFiberCompatibility.merge_boxes_eq_inverse_split d).symm _ _ _
    rw [hPushEq, WeightedStepFiberCompatibility.restrict_stack_y_eq_stack_restrict d (fun k => (pointwiseWitness k).toRationalApproximantFamily.toStructuralData) X hX]
    exact le_of_eq (dist_self _)
  have hBoundAux := le_of_close_left h4 hn
  exact le_mono_error2 hBoundAux (le_of_eq (by ring))

end ZetaTheory.DefectVanishesOn.StageAssembly
