/- Reading edition
Pulls back specializations along field embeddings, preserving values and totality, and
deduces the existence of a total specialization sending parameters and a primitive element
to prescribed simple values.
-/

import P.Arithmetic.F.FinitenessOverFinitelyGeneratedFields
import P.Arithmetic.H.HenselTowerOfSpecializations
import P.Arithmetic.E.EmbeddingsFromPrimitiveRoots

noncomputable section

open Polynomial ArithmeticCore.V

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.HenselSpecialization

def comapPoint2 {F K E : Type} [Field F] [Field K] [Field E] (ι : F →+* K) (z : RationalPoint2 K E) : RationalPoint2 F E where
  A := z.A.comap ι
  φ := z.φ.comp (ι.restrict (z.A.comap ι) z.A fun _ h => h)

theorem pullback_val {F K E : Type} [Field F] [Field K] [Field E] (ι : F →+* K) (z : RationalPoint2 K E) (x : F) :
    (comapPoint2 ι z).val x = z.val (ι x) := by
  by_cases h : ι x ∈ z.A
  · rw [val_eq_map_of_mem z h, val_eq_map_of_mem (comapPoint2 ι z) (show x ∈ z.A.comap ι from h)]
    rfl
  · have h' : x ∉ (comapPoint2 ι z).A := h
    simp only [RationalPoint2.val, h, h', dite_false]

theorem pullback_isTotal {F K E : Type} [Field F] [Field K] [Field E] (ι : F →+* K) (z : RationalPoint2 K E)
    (hz : IsFieldPlace z) : IsFieldPlace (comapPoint2 ι z) := by
  intro a
  rcases hz (ι a) with h | ⟨h, h'⟩
  · exact Or.inl h
  · refine Or.inr ⟨show ι a⁻¹ ∈ z.A by rwa [map_inv₀], ?_⟩
    rw [pullback_val, map_inv₀, h']

end ArithmeticCore.ImportedLogarithmicSpecialAck.HenselSpecialization

namespace ArithmeticCore.ImportedLogarithmicSpecialAck

theorem exists_total_specialization : SimpleRootSpecializationLift := by
  intro F E _ _ _ _ r t θ P t₀ thetaZero ht hgen hP hirr hθ hRoot5 hSimple
  obtain ⟨K, _, _, z, ψ, hz, hPsiInv, hψ, norm_conj_eq⟩ := HenselSpecialization.expTower E r t₀
  obtain ⟨ρ, hLiftMap2, hρ, hValInv⟩ := norm_conj_eq P thetaZero hP hRoot5 hSimple
  obtain ⟨ι, hIota8, hIota6⟩ := HenselSpecialization.exists_embedding_of_root r t θ P ψ hPsiInv ρ ht hgen hP hirr hθ
    (by rwa [IsRoot, eval_map] at hρ)
  refine ⟨HenselSpecialization.comapPoint2 ι z, HenselSpecialization.pullback_isTotal ι z hz,
    show ι θ ∈ z.A from hIota8 ▸ hLiftMap2, ?_, fun i => ⟨show ι (t i) ∈ z.A from (hIota6 i).symm ▸ (hψ _).1, ?_⟩⟩
  · rw [HenselSpecialization.pullback_val, hIota8, hValInv]
  · rw [HenselSpecialization.pullback_val, hIota6, (hψ _).2, MvPolynomial.eval_X]

end ArithmeticCore.ImportedLogarithmicSpecialAck
