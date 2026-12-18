/- Reading edition
Transport the zeta function along a ring equivalence by matching ideals of each norm. A
common normal closure lets us handle the join and meet inside a Galois extension.
-/

import Statements.DedekindConjecture
import P.Zeta.D.DedekindConjectureResults

set_option autoImplicit false

namespace DedekindCompositumProof

section
open NumberField IntermediateField

theorem zeta_eq_of_ringEquiv {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] (e : A ≃+* B) (s : ℂ) :
    dedekindZeta A s = dedekindZeta B s := by
  let f : 𝓞 A ≃+* 𝓞 B := RingOfIntegers.mapRingEquiv e
  have hn : ∀ I : Ideal (𝓞 A), Ideal.absNorm (I.map (f : 𝓞 A →+* 𝓞 B)) = Ideal.absNorm I := fun I => by
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
    exact (Nat.card_congr (Ideal.quotientEquiv I _ f rfl).toEquiv).symm
  let E : Ideal (𝓞 A) ≃ Ideal (𝓞 B) :=
    { toFun := fun I => I.map (f : 𝓞 A →+* 𝓞 B)
      invFun := fun J => J.comap (f : 𝓞 A →+* 𝓞 B)
      left_inv := fun I => Ideal.comap_map_of_bijective (f : 𝓞 A →+* 𝓞 B) f.bijective
      right_inv := fun J => Ideal.map_comap_of_surjective (f : 𝓞 A →+* 𝓞 B) f.surjective J }
  have hc : ∀ n : ℕ, Nat.card {I : Ideal (𝓞 A) // Ideal.absNorm I = n} =
      Nat.card {J : Ideal (𝓞 B) // Ideal.absNorm J = n} := fun n =>
    Nat.card_congr (Equiv.subtypeEquiv E fun I => by
      change _ ↔ Ideal.absNorm (I.map (f : 𝓞 A →+* 𝓞 B)) = n
      rw [hn])
  unfold dedekindZeta
  simp only [hc]

theorem of_galois_intermediate_fields
    (H : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (K M : IntermediateField ℚ L),
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → g s * (dedekindZeta K s * dedekindZeta M s) = dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s) :
    DedekindConjecture.Compositum := by
  intro K M _ _ _ _
  let N : IntermediateField ℚ (AlgebraicClosure ℚ) := normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)
  haveI : FiniteDimensional ℚ ↥(K ⊔ M) := NumberField.to_finiteDimensional
  haveI : FiniteDimensional ℚ N := normalClosure.is_finiteDimensional ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)
  haveI : NumberField N := ⟨⟩
  haveI : Normal ℚ N := normalClosure.normal ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)
  haveI : IsGalois ℚ N := ⟨⟩
  have hN : K ⊔ M ≤ N := le_normalClosure _
  have hK : K ≤ N := le_sup_left.trans hN
  have hM : M ≤ N := le_sup_right.trans hN
  obtain ⟨g, hg, h⟩ := H N (restrict hK) (restrict hM)
  refine ⟨g, hg, fun s hs => ?_⟩
  have hs1 : lift (restrict hK ⊔ restrict hM) = K ⊔ M := by rw [lift_sup, lift_restrict, lift_restrict]
  have hLiftInfRestrict : lift (restrict hK ⊓ restrict hM) = K ⊓ M := by rw [lift_inf, lift_restrict, lift_restrict]
  rw [zeta_eq_of_ringEquiv (restrict_algEquiv hK).toRingEquiv s, zeta_eq_of_ringEquiv (restrict_algEquiv hM).toRingEquiv s,
    ← zeta_eq_of_ringEquiv ((liftAlgEquiv _).trans (equivOfEq hs1)).toRingEquiv s,
    ← zeta_eq_of_ringEquiv ((liftAlgEquiv _).trans (equivOfEq hLiftInfRestrict)).toRingEquiv s]
  exact h s hs

theorem of_galois_subfields
    (H : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (K M : Subfield L),
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → g s * (dedekindZeta K s * dedekindZeta M s) = dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s) :
    DedekindConjecture.Compositum := by
  refine of_galois_intermediate_fields fun L _ _ _ K M => ?_
  obtain ⟨g, hg, h⟩ := H L K.toSubfield M.toSubfield
  refine ⟨g, hg, fun s hs => ?_⟩
  have e := h s hs
  rw [← zeta_eq_of_ringEquiv (RingEquiv.subfieldCongr (sup_toSubfield K M)) s,
    ← zeta_eq_of_ringEquiv (RingEquiv.subfieldCongr (inf_toSubfield K M)) s] at e
  exact e

theorem of_complex_intermediate_fields
    (H : ∀ (K M : IntermediateField ℚ ℂ) [NumberField K] [NumberField M] [NumberField ↥(K ⊔ M)]
      [NumberField ↥(K ⊓ M)],
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → g s * (dedekindZeta K s * dedekindZeta M s) = dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s) :
    DedekindConjecture.Compositum := by
  intro K M _ _ _ _
  let φ : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let eK := (K.equivMap φ).toRingEquiv
  let mapEquivM := (M.equivMap φ).toRingEquiv
  let mapEquivSup := (((K ⊔ M).equivMap φ).trans (equivOfEq (IntermediateField.map_sup K M φ))).toRingEquiv
  let mapEquivInf := (((K ⊓ M).equivMap φ).trans (equivOfEq (IntermediateField.map_inf K M φ))).toRingEquiv
  haveI := NumberField.of_ringEquiv _ _ eK
  haveI := NumberField.of_ringEquiv _ _ mapEquivM
  haveI := NumberField.of_ringEquiv _ _ mapEquivSup
  haveI := NumberField.of_ringEquiv _ _ mapEquivInf
  obtain ⟨g, hg, h⟩ := H (K.map φ) (M.map φ)
  refine ⟨g, hg, fun s hs => ?_⟩
  rw [zeta_eq_of_ringEquiv eK s, zeta_eq_of_ringEquiv mapEquivM s, zeta_eq_of_ringEquiv mapEquivSup s, zeta_eq_of_ringEquiv mapEquivInf s]
  exact h s hs

end

theorem published_result : DedekindConjecture.Compositum := by
  first
  | (refine of_galois_intermediate_fields fun L _ _ _ K M => ?_
     obtain ⟨g, hg, h⟩ := ZetaTheory.DedekindResults.compositum_intersection_quotient_entire L K M
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | (refine of_galois_intermediate_fields fun L _ _ _ K M => ?_
     obtain ⟨g, hg, h⟩ := ZetaTheory.DedekindResults.compositum_intersection_quotient_entire ℚ L K M
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | (refine of_galois_intermediate_fields fun L _ _ _ K M => ?_
     obtain ⟨g, hg, h⟩ := ZetaTheory.DedekindResults.compositum_intersection_quotient_entire L ℚ K M
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | (refine of_galois_intermediate_fields fun L _ _ _ K M => ?_
     obtain ⟨g, hg, h⟩ := ZetaTheory.DedekindResults.compositum_intersection_quotient_entire K M
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | (refine of_galois_subfields fun L _ _ _ K M => ?_
     obtain ⟨g, hg, h⟩ := ZetaTheory.DedekindResults.compositum_intersection_quotient_entire L K M
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | (refine of_galois_subfields fun L _ _ _ K M => ?_
     obtain ⟨g, hg, h⟩ := ZetaTheory.DedekindResults.compositum_intersection_quotient_entire K M
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | (refine of_complex_intermediate_fields fun K M _ _ _ _ => ?_
     obtain ⟨g, hg, h⟩ := ZetaTheory.DedekindResults.compositum_intersection_quotient_entire K M
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | exact ZetaTheory.DedekindResults.compositum_intersection_quotient_entire

end DedekindCompositumProof
