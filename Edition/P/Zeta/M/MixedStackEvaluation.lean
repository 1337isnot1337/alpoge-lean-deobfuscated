/- Reading edition
Splits finite box sums along a disjoint union and evaluates a product of two stacks as a
single sum selected by coordinate membership.
-/

module
public import P.Zeta.C.ChannelCoordinateSplitting
public import P.Zeta.C.CellStableGradedFamily
public import P.Zeta.D.DominatedValuationPredicate
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
public import P.ZeroEstimates.F.FlatSubconeFiniteBoxSums
public import P.ZeroEstimates.S.SupportedDegreeZeroSplitting

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.MixedCoordinateComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory ZetaTheory.TransferCertificate

variable {w : Setup2} {sc : InfiniteDepthScaling} {N : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {ch : Finset σ}
  {q q' degreeVec : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (degreeVec α)]

theorem fixed_by_stabilizer_of_comp {Γ Δ : Type} {A : SampleDomain → Γ} (f : Γ → Δ) {y : w.A.M.F} (h : Invariant2 (fun o => f (A o)) y) :
    Invariant2 A y := by
  intro g hg
  refine h g (funext fun o => ?_)
  have h2 : A (g.1.symm o) = A o := congrFun hg o
  show f (A (g.1.symm o)) = f (A o)
  rw [h2]

theorem box_sum_split_of_fixed_zero_moment {τ τ₁ τ₀ : Type} [Fintype τ] [DecidableEq τ] [Fintype τ₁]
    [DecidableEq τ₁] [Fintype τ₀] [DecidableEq τ₀] (e : τ ≃ τ₁ ⊕ τ₀) {Γ : τ → Type} [∀ α, Fintype (Γ α)]
    (A : SampleDomain → ∀ α, Γ α) (hA : Uniform2 A) (u : τ → w.A.M.F)
    (hu : ∀ α, Invariant2 (fun o => A o α) (u α) ∧ (u α).mean2 = 0) :
    coneSum Finset.univ u =
      coneSum Finset.univ (fun i => u (e.symm (Sum.inl i))) ⊞₂ coneSum Finset.univ (fun j => u (e.symm (Sum.inr j))) := by
  obtain ⟨𝒦, hFlatSubcone, hmem, -⟩ := exists_flatSubcone_of_indep (W := w.A.toEquivariantModel)
    ((nondegenerate_family_iff (E := fun α o => A o α)).1 hA).2 (x := u) (fun α => ⟨polar_of_firstMoment_eq_zero (hu α).2, (hu α).1⟩)
  rw [hFlatSubcone.finsetBoxSum_embedding e.symm.toEmbedding hmem (fun a ha => absurd ⟨e a, by simp⟩ ha)]
  exact boxSum_univ_sum_split hFlatSubcone (u := u ∘ e.symm) (fun s => hmem _)

theorem mixed_stack_box_eval_eq_sum {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc (q α) (a α))
    (ζ' : ∀ α, α ∈ ch → CellStableFamily w sc (q' α) (a α)) (Z : SampleDomain → ResidueAssembly.IsFiberStable N ch q q')
    (X₁ : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1)) (E : ∀ k : σ × Fin N, SampleDomain → ZMod (degreeVec k.1))
    (X' : ∀ k : σ × Fin N, SampleDomain → ZMod (q' k.1)) (hU : Uniform2 (fun ω k => (X₁ k ω, E k ω, X' k ω)))
    (hch : ∀ k (hk : k.1 ∈ ch) ω, X' k ω = (Z ω).1 ⟨k, hk⟩)
    (hoff : ∀ k (hk : k.1 ∉ ch) ω, X₁ k ω = (Z ω).2 ⟨k, hk⟩) :
    (StructuralData.box (StructuralData.stack fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toStructuralData)
        (StructuralData.stack fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toStructuralData)).Y Z =
      coneSum Finset.univ fun k : σ × Fin N =>
      if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k) := by
  have hc := ((nondegenerate_family_iff (E := fun k ω => (X₁ k ω, E k ω, X' k ω))).1 hU).1
  have hX' : ∀ k, Uniform2 (X' k) := fun k => Uniform2.comp (Uniform2.comp (hc k) snd_isBalanced) snd_isBalanced
  have hX₁ : ∀ k, Uniform2 (X₁ k) := fun k => Uniform2.comp (hc k) fst_isBalanced
  let e : σ × Fin N ≃ {k : σ × Fin N // k.1 ∈ ch} ⊕ {k : σ × Fin N // k.1 ∉ ch} :=
    (Equiv.sumCompl fun k : σ × Fin N => k.1 ∈ ch).symm
  have hsplit := box_sum_split_of_fixed_zero_moment e (fun o k => (X₁ k o, E k o, X' k o)) hU
    (fun k => if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) (fun k => by
      by_cases h : k.1 ∈ ch
      · simp only [dif_pos h]
        exact ⟨fixed_by_stabilizer_of_comp (fun t : ZMod (q k.1) × ZMod (degreeVec k.1) × ZMod (q' k.1) => t.2.2)
          ((ζ' k.1 h).toStructuralData.fix _ (hX' k)), (ζ' k.1 h).toStructuralData.mean _ (hX' k)⟩
      · simp only [dif_neg h]
        exact ⟨fixed_by_stabilizer_of_comp (fun t : ZMod (q k.1) × ZMod (degreeVec k.1) × ZMod (q' k.1) => t.1)
          ((J k.1).fix _ (hX₁ k)), (J k.1).mean _ (hX₁ k)⟩)
  rw [hsplit]
  show coneSum Finset.univ (fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toStructuralData.Y (fun o => (Z o).1 k)) ⊞₂
      coneSum Finset.univ (fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toStructuralData.Y (fun o => (Z o).2 k)) = _
  congr 1
  · refine congrArg _ (funext fun i => ?_)
    show _ = (if h : i.1.1 ∈ ch then (ζ' i.1.1 h).Y (X' i.1) else (J i.1.1).Y (X₁ i.1))
    rw [dif_pos i.2]
    have hx : (fun o => (Z o).1 i) = X' i.1 := funext fun o => (hch i.1 i.2 o).symm
    rw [hx]
  · refine congrArg _ (funext fun i => ?_)
    show _ = (if h : i.1.1 ∈ ch then (ζ' i.1.1 h).Y (X' i.1) else (J i.1.1).Y (X₁ i.1))
    rw [dif_neg i.2]
    have hx : (fun o => (Z o).2 i) = X₁ i.1 := funext fun o => (hoff i.1 i.2 o).symm
    rw [hx]
    rfl

end ZetaTheory.MixedCoordinateComparison
