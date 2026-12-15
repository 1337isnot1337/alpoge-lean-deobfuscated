/- Reading edition
Shows that every proper ideal of a finite type algebra over an algebraically closed field
lies in the kernel of a field-valued point.
-/

import Mathlib

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.ComplexBranchEstimates.SmoothPointCriterion.ProperIdealPoints

variable {L A : Type} [Field L] [CommRing A] [Algebra L A]

theorem exists_point_ker_over_proper_ideal [IsAlgClosed L] [Algebra.FiniteType L A] (J : Ideal A) (hIndexJ : J ≠ ⊤) :
    ∃ χ : A →ₐ[L] L, J ≤ RingHom.ker χ := by
  obtain ⟨M, hM, hMAjorant⟩ := Ideal.exists_le_maximal J hIndexJ
  let _ : Field (A ⧸ M) := Ideal.Quotient.field M
  have _ : Algebra.FiniteType L (A ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ L M) (Ideal.Quotient.mkₐ_surjective L M)
  have _ : Module.Finite L (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing L (A ⧸ M)
  refine ⟨(IsAlgClosed.lift : A ⧸ M →ₐ[L] L).comp (Ideal.Quotient.mkₐ L M), fun x hx => ?_⟩
  have : Ideal.Quotient.mk M x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hMAjorant hx)
  simp [RingHom.mem_ker, this]

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.ComplexBranchEstimates.SmoothPointCriterion.ProperIdealPoints
