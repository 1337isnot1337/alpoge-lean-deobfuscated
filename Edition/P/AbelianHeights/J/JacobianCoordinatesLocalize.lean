/- Reading edition
Shows Jacobian coordinate data persist under localization, since localization is formally
étale.
-/

module
public import P.AbelianHeights.L.LocalizationStabilityStatements
public import Mathlib.RingTheory.Etale.Kaehler

public section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open KaehlerDifferential

theorem jacobianCoordsLocalize_holds : jacobianCoordsLocalize := by
  intro A B σ _ _ _ _ _ M _ f W F
  have : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization M
  have hB := isBaseChange_of_formallyEtale ℤ A B
  let form : σ → Ω[B⁄ℤ] →ₗ[B] B := fun i =>
    hB.lift ((Algebra.linearMap A B).comp (F.part i).liftKaehlerDifferential)
  have hFormD (i : σ) (a : A) :
      form i (D ℤ B (algebraMap A B a)) = algebraMap A B (F.part i a) := by
    rw [← map_D ℤ ℤ A B]
    exact (hB.lift_eq _ _).trans (by simp)
  have formCompDer (i : σ) (b : B) : (form i).compDer (D ℤ B) b = form i (D ℤ B b) := rfl
  refine ⟨⟨fun i => (form i).compDer (D ℤ B), fun i j => ?_, fun b => ?_⟩⟩
  · rw [formCompDer, hFormD, F.formCompDer]
    split_ifs <;> simp
  · have key : (algebraMap A B W • LinearMap.id : Ω[B⁄ℤ] →ₗ[B] Ω[B⁄ℤ]) =
        ∑ i, (LinearMap.toSpanSingleton B _ (D ℤ B (algebraMap A B (f i)))).comp (form i) := by
      refine LinearMap.ext_on_range (span_range_map_derivation_of_isLocalization ℤ A B M)
        fun a => ?_
      simp only [Function.comp_apply, map_D, LinearMap.smul_apply, LinearMap.id_apply,
        LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, hFormD]
      simpa [algebraMap_smul] using congr_arg (map ℤ ℤ A B) (F.expand a)
    simpa [formCompDer] using LinearMap.congr_fun key (D ℤ B b)

end ArithmeticCore.AbelianHeights2.LogChartPatching
