/- Reading edition
Combines three auxiliary hypotheses, including nondegeneracy, to establish the
intermediate result for polynomial data satisfying the key inequality.
-/

module
public import P.Consequences.L.LinearEquationsForExtendedSpans
public import P.Consequences.D.DerivationRigidityForSpanningForms
public import P.Consequences.T.TransferOfFiniteFieldSpecializations

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open ExactFormsToStableDerivations DeriveBaseSpanFromDescent

theorem polynomial_reduction_of_nondegeneracy : DeriveBaseSpanFromDescent := by
  intro hCK hTop2 hND k _ _ r ι ρ hρ ω G hSp hKeyIneq hΛ E K _ _ _ _ _ _ _ o ξ h hξ F hF hd
  haveI : IsAlgClosed E := IsAlgClosure.isAlgClosed k
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨⟨m, e, he⟩, C, hN, hCSpec9⟩ := hCK k r ι ρ hρ ω hSp hKeyIneq E K o ξ h hξ
  have hN' : ∀ D : Derivation E K K, PreservesFormImage (logFormLinearMap (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0 := hN
  have heBound2 : ∀ t, (∃ D, PreservesFormImage (logFormLinearMap (E := E) ω o ξ) D ∧ logFormLinearMap ω o ξ D = t) ↔
      t ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) := he
  obtain ⟨p, lam, hLamBound⟩ := exists_linear_equations_for_base_change_span (K := K) e
  have hLamBound4 : ∀ t : Fin ω.g → K, (∀ i, ∑ a, lam i a • t a = 0) →
      ∃ D, PreservesFormImage (logFormLinearMap (E := E) ω o ξ) D ∧ logFormLinearMap ω o ξ D = t :=
    fun t ht => (heBound2 t).2 ((hLamBound t).1 ht)
  by_cases imported_bound_spec : ∀ D' : Derivation E C C, D' = 0
  · have hVanish2 : ∀ D : Derivation E K K, PreservesFormImage (logFormLinearMap (E := E) ω o ξ) D := fun D => (hN' D).2 fun f hf => by
      obtain ⟨c, hc⟩ := exists_algebra_map_eq_of_is_algebraic (C := C)
        (FieldDerivations.isAlgebraic_of_derivations_zero (K := C) (x := ⟨f, hf⟩) fun D' => by rw [imported_bound_spec D']; rfl)
      have hfc : f = algebraMap E K c := by
        rw [IsScalarTower.algebraMap_apply E C K, hc]
        rfl
      rw [hfc, D.map_algebraMap]
    refine ⟨m, e, fun t => ?_⟩
    rw [← heBound2 t]
    exact ⟨fun ⟨D, _, hD⟩ => ⟨D, hVanish2 D, hD⟩, fun ⟨D, _, hD⟩ => ⟨D, trivial, hD⟩⟩
  · push_neg at imported_bound_spec
    obtain ⟨D', hD'⟩ := imported_bound_spec
    have hmax : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range := by
      intro f hf
      refine ⟨⟨f, hCSpec9 f fun D hD => ?_⟩, rfl⟩
      obtain ⟨v, hWitness⟩ := FieldDerivations.exists_derivation_over_of_vanishes (C := C) D fun c => (hN' D).1 hD _ c.2
      rw [← hWitness]
      exact hf v
    have hSumZero2 : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.value2 a o ξ v = 0 := by
      intro v i
      have hV5 : PreservesFormImage (logFormLinearMap (E := E) ω o ξ) (v.restrictScalars E) :=
        (hN' _).2 fun f hf => v.map_algebraMap ⟨f, hf⟩
      exact (hLamBound _).2 ((heBound2 _).1 ⟨_, hV5, rfl⟩) i
    obtain ⟨n, o', y, hn, hy, hrel⟩ := hTop2 k r ι ρ hρ ω G hKeyIneq E C K o ξ h hξ hmax p lam hSumZero2
    obtain ⟨F', hF', hd'⟩ := exists_finite_specialization_field ξ hξ y F hF hd
    refine (hND k r ι ρ hρ ω hΛ E C o' y hy p lam ⟨D', hD'⟩
      (fun _ hw => derivation_eq_zero_of_eval_zero (w' := fun D i => ∑ a, lam i a • ω.value2 a o' y D) hN' hLamBound4 hn hrel hSp h hξ hw)
      (fun _ hs => derivation_eq_zero_of_stability (w' := fun D i => ∑ a, lam i a • ω.value2 a o' y D) hN' hLamBound4 hn hrel hSp
        hKeyIneq h hξ hs) F' hF' hd').elim

end ArithmeticResults.LogCotangent2
