/- Reading edition
Encodes derivations as algebra maps into dual numbers and uses the resulting coordinate
identities to establish vanishing of Kähler differentials under the stated hypotheses.
-/

import P.AbelianHeights.F.FunctionFieldGaloisCharacters

noncomputable section

namespace ArithmeticCore.AbelianHeights2.ArtinSchreier

open Function

namespace DualNumberFieldCriterion

def derivationToDualNumbers {E K : Type} [Field E] [Field K] [Algebra E K] (d : Derivation E K K) :
    K →ₐ[E] DualNumber K where
  toFun x := TrivSqZeroExt.inl x + TrivSqZeroExt.inr (d x)
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext
    · simp
    · simp [Derivation.leibniz]
      ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  commutes' c := by
    ext
    · simp [TrivSqZeroExt.algebraMap_eq_inl']
    · simp [TrivSqZeroExt.algebraMap_eq_inl']

theorem derivation_to_dual_numbers_snd {E K : Type} [Field E] [Field K] [Algebra E K] (d : Derivation E K K) (x : K) :
    (derivationToDualNumbers d x).snd = d x := by
  simp [derivationToDualNumbers]

theorem derivation_to_dual_numbers_fst {E K : Type} [Field E] [Field K] [Algebra E K] (d : Derivation E K K) (x : K) :
    (derivationToDualNumbers d x).fst = x := by
  simp [derivationToDualNumbers]

end DualNumberFieldCriterion

theorem field_criterion_of_dual_number_maps : DualNumberFieldCriterion := by
  intro E K _ _ _ hft h
  have hsub : Subsingleton Ω[K⁄E] := by
    have hz : ∀ ω : Ω[K⁄E], ω = 0 := by
      intro ω
      rw [← Module.forall_dual_apply_eq_zero_iff K ω]
      intro φ
      have hφ : φ = 0 := by
        apply Derivation.liftKaehlerDifferential_unique
        ext x
        have := h (DualNumberFieldCriterion.derivationToDualNumbers (φ.compDer (KaehlerDifferential.D E K)))
          (DualNumberFieldCriterion.derivation_to_dual_numbers_fst _) x
        rw [DualNumberFieldCriterion.derivation_to_dual_numbers_snd] at this
        simpa using this
      simp [hφ]
    exact ⟨fun a b => by rw [hz a, hz b]⟩
  have : Algebra.FormallyUnramified E K := ⟨hsub⟩
  have : Algebra.IsSeparable E K := Algebra.FormallyUnramified.isSeparable (K := E) (L := K)
  infer_instance

end ArithmeticCore.AbelianHeights2.ArtinSchreier
