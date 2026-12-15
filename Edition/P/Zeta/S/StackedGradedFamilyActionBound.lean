/- Reading edition
Combines coordinatewise action inequalities for graded families into a stacked inequality
whose error is the square root of the sum of squared coordinate errors.
-/

module
public import P.Zeta.G.GradedFamilyChartAveraging
import P.Zeta.I.IndependentSumGram
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.R.RationalFiniteDegreeElements
import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.ZeroEstimates.S.SupportedDegreeZeroSplitting

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.TransferCertificate.StackedActionBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
  [∀ α, Fintype (Δ α)]

theorem le_stack {act : ∀ α, Γ α → Δ α → Γ α} {F : ∀ α, StructuralData w (Γ α)} {G : ∀ α, StructuralData w (Δ α)} {δ : σ → ℝ}
    (h : ∀ α, Le (act α) (F α) (G α) (δ α)) :
    Le (fun a d α => act α (a α) (d α)) (StructuralData.stack F) (StructuralData.stack G) (Real.sqrt (∑ α, δ α ^ 2)) := by
  refine ⟨fun d => ?_, fun A X hAX => ?_⟩
  · have hb : ∀ α, Function.Bijective fun a => act α a (d α) := fun α => (h α).1 (d α)
    refine ⟨fun a a' he => funext fun α => (hb α).1 (congrFun he α), fun c => ?_⟩
    choose a ha using fun α => (hb α).2 (c α)
    exact ⟨a, funext ha⟩
  ·
    set Z : ∀ α, SampleDomain → Γ α × Δ α := fun α o => (A o α, X o α) with blockMatrix
    let e : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ ∀ α, Γ α × Δ α :=
      { toFun := fun p α => (p.1 α, p.2 α)
        invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hZNondeg : Uniform2 fun o α => Z α o :=
      TransferCertificate.nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv e) _ hAX
    obtain ⟨hZPointwiseNondeg, hZIndep⟩ := nondegenerate_family_iff.1 hZNondeg
    have hA : ∀ α, Uniform2 fun o => A o α := fun α =>
      TransferCertificate.nondegenerate_comp_balanced (TransferCertificate.fst_isBalanced (Γ := Γ α) (Φ := Δ α)) _ (hZPointwiseNondeg α)
    have hX : ∀ α, Uniform2 fun o => X o α := fun α =>
      TransferCertificate.nondegenerate_comp_balanced (TransferCertificate.snd_isBalanced (Φ := Γ α) (Γ := Δ α)) _ (hZPointwiseNondeg α)
    have hM : ∀ α, Uniform2 fun o => act α (A o α) (X o α) := by
      intro α
      have hg : Function.Bijective fun p : Γ α × Δ α => (act α p.1 p.2, p.2) := by
        constructor
        · rintro ⟨a, b⟩ ⟨a', b'⟩ he
          simp only [Prod.mk.injEq] at he
          obtain ⟨h1, rfl⟩ := he
          simp only [Prod.mk.injEq, and_true]
          exact ((h α).1 b).1 h1
        · rintro ⟨c, b⟩
          obtain ⟨a, ha⟩ := ((h α).1 b).2 c
          exact ⟨(a, b), by simp only at ha ⊢; rw [ha]⟩
      have hp : Uniform2 fun o => (act α (A o α) (X o α), X o α) :=
        TransferCertificate.nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv (Equiv.ofBijective _ hg)) _ (hZPointwiseNondeg α)
      exact TransferCertificate.nondegenerate_comp_balanced (TransferCertificate.fst_isBalanced (Γ := Γ α) (Φ := Δ α)) _ hp
    have hADetermined : ∀ α, determinedBy (fun o => A o α) (Z α) := fun α ω ω' he => congrArg Prod.fst he
    have hXDeterminedByZ : ∀ α, determinedBy (fun o => X o α) (Z α) := fun α ω ω' he => congrArg Prod.snd he
    have hActDetermined : ∀ α, determinedBy (fun o => act α (A o α) (X o α)) (Z α) := fun α ω ω' he => by
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      simp only [blockMatrix] at h1 h2
      simp only [h1, h2]
    have hu : ∀ α, (F α).Y (fun o => A o α) ∈ stabilizerSlice w.A (Z α) := fun α =>
      ⟨PrimePowerApproximation.IndependentSums.fixed_by_stabilizer_of_determined_by (hADetermined α) ((F α).fix _ (hA α)), (F α).mean _ (hA α)⟩
    have hGYMem : ∀ α, (G α).Y (fun o => X o α) ∈ stabilizerSlice w.A (Z α) := fun α =>
      ⟨PrimePowerApproximation.IndependentSums.fixed_by_stabilizer_of_determined_by (hXDeterminedByZ α) ((G α).fix _ (hX α)), (G α).mean _ (hX α)⟩
    have hu' : ∀ α, (F α).Y (fun o => act α (A o α) (X o α)) ∈ stabilizerSlice w.A (Z α) := fun α =>
      ⟨PrimePowerApproximation.IndependentSums.fixed_by_stabilizer_of_determined_by (hActDetermined α) ((F α).fix _ (hM α)), (F α).mean _ (hM α)⟩
    have hN : ∀ α, ∀ y ∈ stabilizerSlice w.A (Z α), InFixedPolar y ∧ Invariant2 (Z α) y := fun α y hy =>
      ⟨polar_of_firstMoment_eq_zero hy.2, hy.1⟩
    have hI : Indep (fun ω α => Z α ω) (fun _ : SampleDomain => ()) := FiniteProbability.indep_const_unit (Loc.stack hZIndep.1)
    have hC : ∀ α, IsBoxCone (stabilizerSlice w.A (Z α)) := fun α => tangent_realization_stabilizer_slice w.A (Z α)
    have hr1 := (indep_sum_with_extra_factor (W := w.A.toEquivariantModel) hZIndep hI hC hN hu hGYMem (PrimePowerApproximation.IndependentSums.fixedByStabilizer_zero (w := w) _)
      (PrimePowerApproximation.IndependentSums.fixedByStabilizer_zero (w := w) _)).2.2.2
    have hIndepEstimate := (indep_sum_with_extra_factor (W := w.A.toEquivariantModel) hZIndep hI hC hN hu' hGYMem (PrimePowerApproximation.IndependentSums.fixedByStabilizer_zero (w := w) _)
      (PrimePowerApproximation.IndependentSums.fixedByStabilizer_zero (w := w) _)).2.2.2
    have hd := (indep_sum_with_extra_factor (W := w.A.toEquivariantModel) hZIndep hI hC hN
      (x := fun α => (F α).Y (fun o => A o α) ⊞₂ (G α).Y (fun o => X o α))
      (x' := fun α => (F α).Y (fun o => act α (A o α) (X o α)) ⊞₂ (G α).Y (fun o => X o α))
      (fun α => (hC α).box _ (hu α) _ (hGYMem α)) (fun α => (hC α).box _ (hu' α) _ (hGYMem α))
      (PrimePowerApproximation.IndependentSums.fixedByStabilizer_zero (w := w) _) (PrimePowerApproximation.IndependentSums.fixedByStabilizer_zero (w := w) _)).2.1
    simp only [box_zero, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] at hd
    show dist ((coneSum Finset.univ fun α => (F α).Y fun o => A o α) ⊞₂
        (coneSum Finset.univ fun α => (G α).Y fun o => X o α))
      ((coneSum Finset.univ fun α => (F α).Y fun o => act α (A o α) (X o α)) ⊞₂
        (coneSum Finset.univ fun α => (G α).Y fun o => X o α)) ≤ Real.sqrt (∑ α, δ α ^ 2)
    rw [hr1, hIndepEstimate]
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    rw [hd]
    refine Finset.sum_le_sum fun (α : σ) _ => ?_
    have h1 := (h α).2 (fun o => A o α) (fun o => X o α) (hZPointwiseNondeg α)
    exact pow_le_pow_left₀ dist_nonneg h1 2

end ZetaTheory.TransferCertificate.StackedActionBounds
