/- Reading edition
Constructs a finite transcendence basis for a finitely generated field over ℚ and uses it
to obtain a basis of rational derivations.
-/

module
public import P.Arithmetic.G.GenericPointAndDerivationReductions
public import P.Vojta.D.DualDerivationsForTranscendenceBases
public import P.Vojta.D.DerivationsDeterminedByTranscendenceBases

@[expose] public section

noncomputable section

namespace ArithmeticCore.AmpleCotangent2.ForGenericSequence

open Module

variable {K : Type} [Field K] [CharZero K]

theorem exists_finite_transcendence_basis2 (hK : (⊤ : IntermediateField ℚ K).FG) :
    ∃ (n : ℕ) (T : Fin n → K), IsTranscendenceBasis ℚ T := by
  obtain ⟨s, hs⟩ := hK
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (s : Set K)) K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hs, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, htSpec, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (s : Set K)
  have : Finite t := (s.finite_toSet.subset htSpec).to_subtype
  exact ⟨Nat.card t, _, ht.comp_equiv (Finite.equivFin t).symm⟩

theorem derivation_eq_zero_of_mem_bot4 (d : Derivation ℚ K K) {x : K} (hx : x ∈ (⊥ : IntermediateField ℚ K)) :
    d x = 0 := by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact d.map_algebraMap q

theorem sum_smul_derivation_apply7 {n : ℕ} (g : Fin n → K) (D : Fin n → Derivation ℚ K K) (x : K) :
    (∑ i, g i • D i) x = ∑ i, g i * D i x := by
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
      Derivation.smul_apply, smul_eq_mul]

theorem nonempty_derivation_basis_of_trans_basis {n : ℕ} {T : Fin n → K} (hT : IsTranscendenceBasis ℚ T) :
    Nonempty (Basis (Fin n) K (Derivation ℚ K K)) := by
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 hT
  obtain ⟨D, -, hD⟩ := ArithmeticCore.V.LogJacobianBounds.dual_derivations_exist K ⊥ (Fin n) T hbot
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun d : Derivation ℚ K K => d (T i)) hg
    simpa [sum_smul_derivation_apply7, hD, Finset.sum_ite_eq'] using h
  have homogeneous_eq_span_variable_pow : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro d _
    have hZeroTerm : d - ∑ i, d (T i) • D i = 0 := by
      refine ArithmeticCore.V.LogJacobianBounds.derivation_eq_zero_of_basis K ⊥ K (Fin n) T hbot _ (fun x hx => ?_) (fun j => ?_)
      · rw [Derivation.sub_apply, sum_smul_derivation_apply7, derivation_eq_zero_of_mem_bot4 d hx]
        simp [derivation_eq_zero_of_mem_bot4 _ hx]
      · rw [Derivation.sub_apply, sum_smul_derivation_apply7]
        simp [hD, Finset.sum_ite_eq']
    rw [sub_eq_zero.1 hZeroTerm]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨Basis.mk hli homogeneous_eq_span_variable_pow⟩

theorem exists_derivation_basis_of_fg : FiniteDerivationBasisCriterion := by
  intro K _ _ hK
  obtain ⟨n, T, hT⟩ := exists_finite_transcendence_basis2 hK
  obtain ⟨b⟩ := nonempty_derivation_basis_of_trans_basis hT
  refine ⟨n, b, fun hn => ?_⟩
  subst hn
  exact hT.isEmpty_iff_isAlgebraic.1 inferInstance

end ArithmeticCore.AmpleCotangent2.ForGenericSequence
