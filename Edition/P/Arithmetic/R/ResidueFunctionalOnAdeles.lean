/- Reading edition
Defines adeles with finitely many nonzero local residues and the global residue sum, shows
all adeles qualify, and extends the sum to a functional on the full adele space.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

namespace ResidueFunctional

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private noncomputable def residueSummable (hL : residueLinear) (Φ : Frame k F) : Submodule k (Place5 k F → F) where
  carrier := {α | (Function.support fun P => Φ.residue4 P (α P)).Finite}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, Pi.zero_apply]
    refine Set.finite_empty.subset fun P hP => hP ?_
    have h := (hL k F Φ P 0 0 0).1
    rw [add_zero] at h
    simpa using h
  add_mem' {α β} hα hβ := by
    simp only [Set.mem_ofPred_eq] at hα hβ ⊢
    refine (hα.union hβ).subset fun P hP => ?_
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hP (by simp only [Pi.add_apply, (hL k F Φ P _ _ 0).1, h.1, h.2, add_zero])
  smul_mem' c α hα := by
    simp only [Set.mem_ofPred_eq] at hα ⊢
    refine hα.subset fun P hP h0 => hP ?_
    simp only [Pi.smul_apply, Algebra.smul_def, (hL k F Φ P _ 0 c).2, h0, mul_zero]

private noncomputable def residueSum2 (hL : residueLinear) (Φ : Frame k F) : residueSummable hL Φ →ₗ[k] k where
  toFun α := ∑ᶠ P, Φ.residue4 P ((α : Place5 k F → F) P)
  map_add' α β := by
    simp only [Submodule.coe_add, Pi.add_apply, (hL k F Φ _ _ _ 0).1]
    exact finsum_add_distrib α.2 β.2
  map_smul' c α := by
    simp only [Submodule.coe_smul, Pi.smul_apply, Algebra.smul_def, (hL k F Φ _ _ 0 c).2,
      RingHom.id_apply]
    exact (mul_finsum _ c).symm

private theorem adeles_le_residueSummable (hL : residueLinear) (hR : residueZeroOfRegular) (Φ : Frame k F) :
    repartitionSpace k F ≤ residueSummable hL Φ := by
  refine Submodule.span_le.mpr fun α hα => ?_
  change (Function.support fun P => Φ.residue4 P (α P)).Finite
  refine ((Set.Finite.union hα (Φ.K.support.finite_toSet))).subset fun P hP => ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Finset.mem_coe,
    Finsupp.mem_support_iff] at h
  refine hP (hR k F Φ P _ ?_)
  rw [h.2, neg_zero]
  exact h.1

end ResidueFunctional

open ResidueFunctional in
theorem residue_functional_extension : ResidueFunctionalStep := by
  intro hT hL hR _ _ _ _ _ _ k F _ _ _ _ Φ
  obtain ⟨lam, hLamExtends⟩ := LinearMap.exists_extend (residueSum2 hL Φ)
  have key : ∀ α (h : α ∈ residueSummable hL Φ), lam α = ∑ᶠ P, Φ.residue4 P (α P) := fun α h =>
    LinearMap.congr_fun hLamExtends ⟨α, h⟩
  refine ⟨lam, fun α hα S hS => ?_, fun α hα => ?_⟩
  · rw [key α (adeles_le_residueSummable hL hR Φ hα)]
    refine finsum_eq_sum_of_support_subset _ fun P hP => ?_
    by_contra hPIn
    exact hP (hR k F Φ P _ (hS P hPIn))
  · obtain ⟨f, rfl⟩ := hα
    obtain ⟨S, hS0, hSCover⟩ := hT k F Φ f
    have hsub : (Function.support fun P => Φ.residue4 P
        ((LinearMap.pi fun _ : Place5 k F => (LinearMap.id : F →ₗ[k] F)) f P)) ⊆ S := by
      intro P hP
      by_contra hPIn
      exact hP (by simpa using hS0 P hPIn)
    rw [key _ ((S.finite_toSet).subset hsub), finsum_eq_sum_of_support_subset _ hsub]
    simpa using hSCover

end ArithmeticCore.ValuedFunctionFields
