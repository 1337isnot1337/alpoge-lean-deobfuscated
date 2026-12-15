/- Reading edition
Identifies a genus zero algebra with ℂ[X] and transfers polynomial conductor containment
to obtain a monic simple pole whose powers of exponent at least 2g lie in the subalgebra.
-/

import P.GeometricBounds.L.LaurentPoleOrderToolkit

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

theorem aeval_injective_of_monic_simple_pole {T : ℂ⸨X⸩} (hT : IsMonicPole 1 T) :
    Function.Injective (aeval T : ℂ[X] →ₐ[ℂ] ℂ⸨X⸩) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  rw [aeval_eq_sum_range2 T (Nat.lt_succ_self _)] at hq
  have h := eq_zero_of_sum_smul_eq_zero (w := id) (injOn_id _) (fun i _ => by simpa using hT.pow i) hq
  ext n
  by_cases hn : n < q.natDegree + 1
  · exact h n (Finset.mem_range.2 hn)
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem finite_quotient_of_contains_multiples (A : Submodule ℂ ℂ[X]) {p : ℂ[X]} (hp : p ≠ 0) (h : ∀ z, p * z ∈ A) :
    Module.Finite ℂ (ℂ[X] ⧸ A) := by
  refine Module.Finite.of_surjective (A.mkQ ∘ₗ (degreeLT ℂ p.natDegree).subtype) fun y => ?_
  obtain ⟨z, rfl⟩ := A.mkQ_surjective y
  refine ⟨⟨z % p, mem_degreeLT.2 ?_⟩, (Submodule.Quotient.eq A).2 ?_⟩
  · rw [← degree_eq_natDegree hp]
    exact degree_mod_lt z hp
  · have : z % p - z = p * -(z / p) := by
      rw [EuclideanDomain.mod_eq_sub_mul_div]
      ring
    exact this ▸ h _

theorem exists_poly_equiv_of_genus_zero (hGap9 : GenusGapProperties) {B : Subalgebra ℂ ℂ⸨X⸩} (hB : HasGapCount B 0) :
    ∃ Ψ : ℂ[X] ≃ₐ[ℂ] B, IsMonicPole 1 (Ψ X).1 := by
  obtain ⟨T, hT, rfl⟩ := (hGap9.2 B 0 hB).2.1 rfl
  let T' : Algebra.adjoin ℂ {T} := ⟨T, Algebra.self_mem_adjoin_singleton ℂ T⟩
  have hb : Function.Bijective (aeval T' : ℂ[X] →ₐ[ℂ] Algebra.adjoin ℂ {T}) := by
    refine ⟨fun q q' h => aeval_injective_of_monic_simple_pole hT ?_, fun y => ?_⟩
    · exact (coe_aeval2 T' q).symm.trans ((congrArg Subtype.val h).trans (coe_aeval2 T' q'))
    · obtain ⟨q, hq⟩ : y.1 ∈ (aeval T : ℂ[X] →ₐ[ℂ] ℂ⸨X⸩).range := Algebra.adjoin_singleton_eq_range_aeval ℂ T ▸ y.2
      exact ⟨q, Subtype.ext ((coe_aeval2 T' q).trans hq)⟩
  exact ⟨AlgEquiv.ofBijective _ hb, by rwa [AlgEquiv.ofBijective_apply, aeval_X]⟩

theorem exists_uniformizer_pow_mem (hGap9 : GenusGapProperties) (hFiniteCover5 : ConductorPowerContainment) {g : ℕ} {A B : Subalgebra ℂ ℂ⸨X⸩} (hA : HasGapCount A g)
    (hB : HasGapCount B 0) (i : A ≤ B) {y₀ : A} (hy₀ : y₀ ≠ 0) (h₀ : ∀ y ∈ B, y₀.1 * y ∈ A)
    (hs : {x : B →ₐ[ℂ] ℂ | x.comp (Subalgebra.inclusion i) ∈ conductorSupport A B}.Subsingleton) :
    ∃ T : ℂ⸨X⸩, IsMonicPole 1 T ∧ ∀ j ≥ 2 * g, T ^ j ∈ A := by
  obtain ⟨Ψ, hT⟩ := exists_poly_equiv_of_genus_zero hGap9 hB
  let A₁ : Subalgebra ℂ ℂ[X] := (A.comap B.val).comap (Ψ : ℂ[X] →ₐ[ℂ] B)
  have hA₁ : ∀ q, q ∈ A₁ ↔ (Ψ q).1 ∈ A := fun _ => Iff.rfl
  have hmul : ∀ y : A, (∀ z ∈ B, y.1 * z ∈ A) → ∀ z, Ψ.symm (Subalgebra.inclusion i y) * z ∈ A₁ := fun y hy z => by
    rw [hA₁, map_mul, AlgEquiv.apply_symm_apply]
    exact hy _ (Ψ z).2
  have hfin := finite_quotient_of_contains_multiples (Subalgebra.toSubmodule A₁)
    (fun h => hy₀ (Subalgebra.inclusion_injective i (Ψ.symm.injective (by rw [h, map_zero, map_zero])))) (hmul y₀ h₀)
  have hrank : Module.rank ℂ (ℂ[X] ⧸ Subalgebra.toSubmodule A₁) =
      Module.rank ℂ (B ⧸ Subalgebra.toSubmodule (A.comap B.val)) :=
    (Submodule.Quotient.equiv _ _ Ψ.toLinearEquiv
      (Submodule.map_comap_eq_of_surjective Ψ.surjective (Subalgebra.toSubmodule (A.comap B.val)))).rank_eq
  have hg : Module.rank ℂ (ℂ[X] ⧸ Subalgebra.toSubmodule A₁) = g := by
    have h := ((hGap9.2 B 0 hB).2.2.1 A i _ (hrank.symm.trans (Module.finrank_eq_rank ℂ _).symm)).1
    rw [zero_add] at h
    rw [hA.unique2 h, Module.finrank_eq_rank]
  have hx : ∀ t : ℂ, (∀ y : ℂ[X], (∀ z, y * z ∈ A₁) → y.eval t = 0) →
      ((aeval t).comp (Ψ.symm : B →ₐ[ℂ] ℂ[X])).comp (Subalgebra.inclusion i) ∈ conductorSupport A B := fun t ht y hy => by
    simpa using ht _ (hmul y hy)
  obtain ⟨t, ht⟩ := hFiniteCover5 g A₁ hg fun t ht t' ht' => by
    simpa using DFunLike.congr_fun (hs (hx t ht) (hx t' ht')) (Ψ X)
  refine ⟨(Ψ (X - C t)).1, ?_, fun j hj => by simpa [hA₁] using ht j hj⟩
  have h : (Ψ (X - C t)).1 = (Ψ X).1 + algebraMap ℂ ℂ⸨X⸩ (-t) := by
    rw [← algebraMap_eq, map_sub, AlgEquiv.commutes, map_neg, sub_eq_add_neg]
    rfl
  rw [h]
  refine hT.add_lower_order fun n hn => ?_
  rw [algebraMap_eq_C5, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)]

end ArithmeticCore.MilnorWood2.LaurentBasics
