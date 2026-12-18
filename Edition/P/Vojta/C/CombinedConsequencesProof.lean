/- Reading edition
Proves `combinedConsequences_holds`, of type `ParameterWitnessOfInputs`, by assembling the
imported inputs. It encodes `HasAuxiliarySolution` through `encoding`, obtains a separating
polynomial from `exists_nontrivial_polynomial_vanishing` in both cases, applies the uniform bound
to get `N`, and returns a growth function `G` bounding `encode p` in terms of `encode E` for a
polynomial `p` with `separatesValues (E, p) x`.
-/

import P.Vojta.T.TranscendentalNonvanishingTransfer

noncomputable section

namespace ArithmeticCore.Vojta

open V.SchemeSetting2 SearchHeights2 Encodable ParameterWitnessOfInputs

theorem combinedConsequences_holds : ParameterWitnessOfInputs := by
  intro T hTSpec SL hK hC hS
  have hDioph : IsDiophantineRel fun (E : List SignedPolynomialCode) u => HasAuxiliarySolution E u := ⟨fun E => E, Computable.id, fun _ _ => Iff.rfl⟩
  obtain ⟨encoding, -, hEncSpec⟩ := hC (List SignedPolynomialCode) _ hDioph
  have hex : ∀ E x, ∃ p : SignedPolynomialCode, separatesValues (E, p) x := by
    intro E x
    obtain ⟨t₁, -, ht₁⟩ := hTSpec.avoid ℕ x ∅ Set.countable_empty
    by_cases h : HasAuxiliarySolution E (prepend t₁ x)
    · obtain ⟨p, hp, hWitness⟩ := exists_nontrivial_polynomial_vanishing T hTSpec hK (encoding E) x t₁ ht₁ fun h' => (hEncSpec E _).2 h' h
      exact ⟨p, hp, Or.inr fun t ht => hWitness t ((hEncSpec E _).1 ht)⟩
    · obtain ⟨p, hp, hWitness⟩ := exists_nontrivial_polynomial_vanishing T hTSpec hK E x t₁ ht₁ h
      exact ⟨p, hp, Or.inl hWitness⟩
  have hSepDioph : IsDiophantineRel fun (q : List SignedPolynomialCode × ℕ) x => separatesValues (q.1, (decode₂ SignedPolynomialCode q.2).getD []) x :=
    T.exElim.comp (diophantine_separatesValues T hC) (f := fun q : List SignedPolynomialCode × ℕ => (q.1, (decode₂ SignedPolynomialCode q.2).getD []))
      (Computable.fst.pair (Computable.option_getD (Primrec.decode₂.to_comp.comp Computable.snd)
        (Computable.const []))) (v := fun p : (List SignedPolynomialCode × ℕ) × ℕ => p.2) Computable.snd
  obtain ⟨N, hN, hNSpec⟩ := hS (List SignedPolynomialCode) _ hSepDioph fun E x => by
    obtain ⟨p, hp⟩ := hex E x
    refine ⟨encode p, ?_⟩
    show separatesValues (E, (decode₂ SignedPolynomialCode (encode p)).getD []) x
    rw [decode₂_encode]
    exact hp
  obtain ⟨G, hGSpec, hG⟩ := SL.prog (List SignedPolynomialCode) ℕ N hN
  refine ⟨G, hGSpec, fun E x => ?_⟩
  obtain ⟨c, hc, hcSpec⟩ := hNSpec E x
  have hg : separatesValues (E, (decode₂ SignedPolynomialCode c).getD []) x := hcSpec
  cases hd : decode₂ SignedPolynomialCode c with
  | none =>
    rw [hd] at hg
    obtain ⟨⟨t, ht⟩, -⟩ := hg
    exact (ht (by simp [SignedPolynomialCode.val])).elim
  | some p =>
    rw [hd] at hg
    have hg' : separatesValues (E, p) x := hg
    refine ⟨p, ?_, hg'.1, hg'.2⟩
    have hpc : encode p = c := decode₂_eq_some.1 hd
    have hb : encode (N E) ≤ G (encode E) := hG E _ le_rfl
    rw [encode_nat] at hb
    omega

end ArithmeticCore.Vojta
