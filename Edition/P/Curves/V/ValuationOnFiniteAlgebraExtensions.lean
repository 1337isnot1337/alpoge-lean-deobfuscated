/- Reading edition
Let E be a finite algebra over the fraction field of a DVR O. If a proper O-subalgebra
C spans E after inverting nonzero scalars, construct a field quotient with a valuation
ring containing the image of C and positive order on the maximal ideal of O.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

theorem generate_of_uniformizer : Generate2 := by
  intro O F _ _ _ _ _ _ E _ _ _ _ _ C hC hCProp
  classical
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hInj : Function.Injective (algebraMap O F) := IsFractionRing.injective O F
  have hUnitE : ∀ a : O, a ≠ 0 → IsUnit (algebraMap O E a) := by
    intro a ha
    rw [IsScalarTower.algebraMap_apply O F E]
    exact (IsUnit.mk0 _ ((map_ne_zero_iff _ hInj).mpr ha)).map _
  have hMapNeTop : Ideal.map (algebraMap O C) (IsLocalRing.maximalIdeal O) ≠ ⊤ := by
    intro htop
    rw [hϖ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton,
      Ideal.span_singleton_eq_top] at htop
    apply hCProp
    rw [eq_top_iff]
    intro e _
    obtain ⟨a, ha, hae⟩ := hC e
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha hϖ
    have hua : IsUnit (algebraMap O C a) := by
      have : IsUnit (algebraMap O C (a * ↑u)) := by rw [hu, map_pow]; exact htop.pow n
      rw [map_mul] at this
      exact isUnit_of_mul_isUnit_left this
    obtain ⟨v, hvInv⟩ := hua.exists_left_inv
    have h1 : (v : E) * algebraMap O E a = 1 := by
      simpa using congrArg Subtype.val hvInv
    have h2 : e = ((v * ⟨a • e, hae⟩ : C) : E) := by
      calc e = ((v : E) * algebraMap O E a) * e := by rw [h1, one_mul]
        _ = ((v * ⟨a • e, hae⟩ : C) : E) := by simp [Algebra.smul_def, mul_assoc]
    rw [h2]
    exact (v * ⟨a • e, hae⟩).2
  obtain ⟨M, hM, hLeM⟩ := Ideal.exists_le_maximal _ hMapNeTop
  have := hM.isPrime
  obtain ⟨P, hPMin, hPLeM⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal C)) (J := M) bot_le
  have hPprime : P.IsPrime := hPMin.isPrime
  let S : Submonoid C := (nonZeroDivisors O).map (algebraMap O C)
  have hloc : IsLocalization S E := by
    refine (isLocalization_iff S E).mpr ⟨?_, ?_, ?_⟩
    · rintro ⟨_, a, ha, rfl⟩
      simpa using hUnitE a (nonZeroDivisors.ne_zero ha)
    · intro e
      obtain ⟨a, ha, hae⟩ := hC e
      refine ⟨(⟨a • e, hae⟩, ⟨algebraMap O C a, a, mem_nonZeroDivisors_of_ne_zero ha, rfl⟩), ?_⟩
      simp [Algebra.smul_def, mul_comm]
    · intro x y h
      exact ⟨1, by simpa using Subtype.ext h⟩
  have hSNonZeroDiv : (S : Set C) ⊆ nonZeroDivisors C := by
    rintro _ ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, mem_nonZeroDivisors_iff_right]
    intro c hc
    have h0 : (c : E) * algebraMap O E a = 0 := by simpa using congrArg Subtype.val hc
    have hu := hUnitE a (nonZeroDivisors.ne_zero ha)
    exact Subtype.ext (by simpa using hu.mul_left_eq_zero.mp h0)
  have hdisj : Disjoint (S : Set C) (P : Set C) :=
    ((Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hPMin).mono_right hSNonZeroDiv).symm
  set Q : Ideal E := Ideal.map (algebraMap C E) P with hQDef
  have hQ : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint S E P hPprime hdisj
  have hQP : Q.comap (algebraMap C E) = P :=
    IsLocalization.under_map_of_isPrime_disjoint S E hPprime hdisj
  have : IsArtinianRing E := IsArtinianRing.of_finite F E
  let _ : Field (E ⧸ Q) := Ideal.Quotient.field Q
  let ψ : C →+* E ⧸ Q := (Ideal.Quotient.mk Q).comp (algebraMap C E)
  have hKerEq : RingHom.ker ψ.rangeRestrict = P := by
    rw [RingHom.ker_rangeRestrict, ← RingHom.comap_ker, Ideal.mk_ker, hQP]
  have hI : (Ideal.map ψ.rangeRestrict M).IsPrime :=
    Ideal.map_isPrime_of_surjective ψ.rangeRestrict_surjective (hKerEq ▸ hPLeM)
  obtain ⟨B, hAB, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI.ne_top
  refine ⟨E ⧸ Q, inferInstance, Ideal.Quotient.mk Q, B, Ideal.Quotient.mk_surjective, ?_, ?_⟩
  · intro e he
    exact hAB ⟨⟨e, he⟩, rfl⟩
  · intro a ha
    rw [← ValuationSubring.mem_nonunits_iff]
    have hm : algebraMap O C a ∈ M := hLeM (Ideal.mem_map_of_mem _ ha)
    exact hIB ⟨_, Ideal.mem_map_of_mem _ hm, rfl⟩

end ArithmeticCore.SmoothCurveData
