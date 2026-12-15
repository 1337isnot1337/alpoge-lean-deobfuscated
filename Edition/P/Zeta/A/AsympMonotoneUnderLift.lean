/- Reading edition
Shows that the asymptotic monotonicity property of a graded family survives a modulus
lifting construction, with the Λ parameter increasing by 2ρ when the log cardinality is at
most S.
-/

module

public import P.Zeta.M.MixedModulusResidueLift
public import P.Zeta.A.AsymptoticModulusStability

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.CoordinateMerge

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

theorem asympMonotone_lift_add_two_rho {w : Setup2} (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ)
    (q q' degreeVec : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (degreeVec α)]
    (y : StructuralData w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) {S Λ e : ℝ} (h : AsympMonotone y S Λ e)
    (hS : Real.log (Fintype.card (ChosenDigits N ch q degreeVec)) ≤ S) :
    AsympMonotone (mixedLift N ch q q' degreeVec y ρ) S (Λ + 2 * ρ) e := by
  classical
  have hcomap : ∀ {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] (ξ : StructuralData w Γ) (f : Γ' → Γ)
      (hf : ∀ X : SampleDomain → Γ', Uniform2 X → Uniform2 fun o => f (X o)) {Λ' e' : ℝ},
      AsympMonotone ξ S Λ' e' → AsympMonotone (ξ.comap2 f hf) S Λ' e' := by
    intro Γ Γ' _ _ ξ f hf Λ' e' hξ X X' hX hX' τ h0 h1 hτ
    refine hξ _ _ (hf X hX) (hf X' hX') τ h0 h1 (le_trans ?_ hτ)
    unfold prob
    refine MeasureTheory.measureReal_mono ?_
    intro o ho heq
    exact ho (congrArg f heq)
  let F : (∀ k : σ × Fin N, ZMod (chosenModulus N ch q q' k)) × ChosenDigits N ch q degreeVec → ∀ k : σ × Fin N, ZMod (q k.1) :=
    fun p => assembleResidues N ch q q' degreeVec (p.2, splitResidues N ch q q' p.1)
  have hF : ∀ V : SampleDomain → (∀ k : σ × Fin N, ZMod (chosenModulus N ch q q' k)) × ChosenDigits N ch q degreeVec, Uniform2 V →
      Uniform2 fun o => F (V o) := by
    intro V hV
    have hV' : Uniform2 (pair2 (fun o => (V o).1) (fun o => (V o).2)) := hV
    obtain ⟨h1, h2, h3⟩ := nondegenerate_pair_iff.mp hV'
    have hK := nondegenerate_splitResidues N ch q q' _ h1
    have hI : Indep (fun o => (V o).2) (fun o => splitResidues N ch q q' (V o).1) :=
      Indep.symm (Indep.mono (Y := fun o => splitResidues N ch q q' (V o).1) (Y' := fun o => (V o).2) h3
        (fun _ _ e => congrArg (splitResidues N ch q q') e) (fun _ _ e => e))
    have hP : Uniform2 (pair2 (fun o => (V o).2) (fun o => splitResidues N ch q q' (V o).1)) :=
      nondegenerate_pair_iff.mpr ⟨h2, hK, hI⟩
    exact nondegenerate_assembleResidues N ch q q' degreeVec _ hP
  have hG : AsympMonotone (TransferCertificate.push (TransferCertificate.reweight ρ Prod.snd (y.comap2 F hF))) S (Λ + 2 * ρ) e :=
    TransferCertificate.asympMonotone_push (TransferCertificate.asympMonotone_reweight ρ Prod.snd hS (hcomap y F hF h))
  have key : ∀ Z : SampleDomain → ∀ k : σ × Fin N, ZMod (chosenModulus N ch q q' k), Uniform2 Z →
      (mixedLift N ch q q' degreeVec y ρ).Y Z = (TransferCertificate.push (TransferCertificate.reweight ρ Prod.snd (y.comap2 F hF))).Y Z := by
    intro Z hZSpec
    obtain ⟨U, hU, hUIndepZ⟩ := exists_nondegenerate_indep (ChosenDigits N ch q degreeVec) hZSpec.1
    have hZU : Uniform2 (pair2 Z U) := nondegenerate_pair_iff.mpr ⟨hZSpec, hU, hUIndepZ.symm⟩
    have hNondegUZ : Uniform2 (pair2 U Z) := nondegenerate_pair_iff.mpr ⟨hU, hZSpec, hUIndepZ⟩
    rw [mixedLift_apply N ch q q' degreeVec y ρ U Z hNondegUZ, TransferCertificate.push_apply_of_nondegenerate_pair _ Z U hZU]
    rfl
  intro X X' hX hX' τ h0 h1 hτ
  rw [key X hX, key X' hX']
  exact hG X X' hX hX' τ h0 h1 hτ

end ZetaTheory.SieveParams.CoordinateMerge
