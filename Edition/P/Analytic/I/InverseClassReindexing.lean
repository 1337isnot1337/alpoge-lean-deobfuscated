/- Reading edition
Reindexes a sum over ideals in the inverse class of J, multiplied by J, as a sum over
principal ideals divisible by J.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.H.HeckeThetaAndTraceDualDefinitions

namespace Deduction2

namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem tsum_inverse_class_eq_tsum_principal_multiples (J : (Ideal (𝓞 K))⁰) (g : Ideal (𝓞 K) → ℂ) :
    ∑' I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹},
        g ((I : Ideal (𝓞 K)) * J) =
      ∑' P : {P : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ P ∧ (P : Ideal (𝓞 K)).IsPrincipal}, g P := by
  classical
  let e : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹} ≃
      {P : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ P ∧ (P : Ideal (𝓞 K)).IsPrincipal} :=
    (((Equiv.dvd J).subtypeEquiv
      (p := fun I : (Ideal (𝓞 K))⁰ ↦ ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹)
      (q := fun P : {P : (Ideal (𝓞 K))⁰ // J ∣ P} ↦ ((P.1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)).IsPrincipal)
      (fun I ↦ by
        show _ ↔ (((J * I : (Ideal (𝓞 K))⁰)) : Ideal (𝓞 K)).IsPrincipal
        rw [← ClassGroup.mk0_eq_one_iff (SetLike.coe_mem _), Subtype.coe_eta, _root_.map_mul]
        constructor
        · intro h
          rw [h, mul_inv_cancel]
        · intro h
          exact eq_inv_of_mul_eq_one_right h)).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun P : (Ideal (𝓞 K))⁰ ↦ J ∣ P)
        (fun P ↦ (P : Ideal (𝓞 K)).IsPrincipal))).trans
      (Equiv.subtypeEquivRight (fun P ↦ by rw [nonZeroDivisors_dvd_iff_dvd_coe]))
  rw [← e.tsum_eq (fun P ↦ g P)]
  congr 1
  funext I
  show g ((I : Ideal (𝓞 K)) * J) = g (((J * I.1 : (Ideal (𝓞 K))⁰)) : Ideal (𝓞 K))
  rw [Submonoid.coe_mul, mul_comm]

end HeckeAnalysis

end Deduction2
