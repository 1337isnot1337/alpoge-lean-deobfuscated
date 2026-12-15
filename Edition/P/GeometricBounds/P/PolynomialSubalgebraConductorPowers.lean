/- Reading edition
Finds a nonzero conductor polynomial for a finite codimension subalgebra of ℂ[X] and
obtains a power of a linear factor when its support has at most one point.
-/

import P.GeometricBounds.L.LaurentPlaneModelInterface

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

private theorem exists_nonzero_conductor_polynomial (A : Subalgebra ℂ ℂ[X])
    [Module.Finite ℂ (ℂ[X] ⧸ Subalgebra.toSubmodule A)] : ∃ y : ℂ[X], y ≠ 0 ∧ ∀ z, y * z ∈ A := by
  obtain ⟨σ, hσ⟩ := (Subalgebra.toSubmodule A).mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ _)
  let L := (Subalgebra.toSubmodule A).mkQ.prod
    (((LinearMap.mul ℂ ℂ[X]).compl₂ σ).compr₂ (Subalgebra.toSubmodule A).mkQ)
  have hL : LinearMap.ker L ≠ ⊥ := fun h =>
    Polynomial.not_finite (Module.Finite.of_injective L (LinearMap.ker_eq_bot.1 h))
  obtain ⟨y, hy, hNonzero⟩ := (Submodule.ne_bot_iff _).1 hL
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (LinearMap.mem_ker.1 hy)
  refine ⟨y, hNonzero, fun z => ?_⟩
  have hy₁ : y ∈ A := (Submodule.Quotient.mk_eq_zero (Subalgebra.toSubmodule A)).1 h₁
  have hy₂ : y * σ (Submodule.Quotient.mk z) ∈ A :=
    (Submodule.Quotient.mk_eq_zero (Subalgebra.toSubmodule A)).1 (LinearMap.congr_fun h₂ _)
  have hz : z - σ (Submodule.Quotient.mk z) ∈ A :=
    (Submodule.Quotient.eq (Subalgebra.toSubmodule A)).1 (LinearMap.congr_fun hσ _).symm
  simpa only [mul_sub, sub_add_cancel] using A.add_mem (A.mul_mem hy₁ hz) hy₂

theorem exists_power_conductor (g : ℕ) (A : Subalgebra ℂ ℂ[X])
    (hg : Module.rank ℂ (ℂ[X] ⧸ Subalgebra.toSubmodule A) = g)
    (hs : {t : ℂ | ∀ y : ℂ[X], (∀ z, y * z ∈ A) → y.eval t = 0}.Subsingleton) :
    ∃ (t : ℂ) (N : ℕ), ∀ z, (X - C t) ^ N * z ∈ A := by
  have := Module.finite_of_rank_eq_nat hg
  let J : Ideal ℂ[X] :=
    { carrier := {y | ∀ z, y * z ∈ A}
      add_mem' := fun hy hy' z => add_mul _ _ z ▸ A.add_mem (hy z) (hy' z)
      zero_mem' := fun z => (zero_mul z).symm ▸ A.zero_mem
      smul_mem' := fun c y hy z => by simpa only [smul_eq_mul, mul_assoc, mul_left_comm] using hy (c * z) }
  obtain ⟨y, hNonzero, hy⟩ := exists_nonzero_conductor_polynomial A
  have hdvd : ∀ y ∈ J, Submodule.IsPrincipal.generator J ∣ y := fun y =>
    (Submodule.IsPrincipal.mem_iff_generator_dvd J).1
  have hmem := Submodule.IsPrincipal.generator_mem J
  generalize Submodule.IsPrincipal.generator J = p at hdvd hmem
  have hp : p ≠ 0 := ne_zero_of_dvd_ne_zero hNonzero (hdvd y hy)
  have hRootsEval : ∀ t ∈ p.roots, ∀ y : ℂ[X], (∀ z, y * z ∈ A) → y.eval t = 0 := fun t ht y hy =>
    (isRoot_of_mem_roots ht).dvd (hdvd y hy)
  obtain ⟨t, ht⟩ : ∃ t : ℂ, ∀ s ∈ p.roots, s = t := by
    rcases p.roots.empty_or_exists_mem with h | ⟨t, ht⟩
    · exact ⟨0, by simp [h]⟩
    · exact ⟨t, fun s hs' => hs (hRootsEval s hs') (hRootsEval t ht)⟩
  refine ⟨t, p.roots.card, fun z => ?_⟩
  have hsplit := (IsAlgClosed.splits p).eq_prod_roots
  rw [Multiset.eq_replicate_card.2 ht, Multiset.map_replicate, Multiset.prod_replicate] at hsplit
  have h := hmem (C p.leadingCoeff⁻¹ * z)
  rwa [congrArg (· * (C p.leadingCoeff⁻¹ * z)) hsplit, mul_mul_mul_comm, ← C_mul,
    mul_inv_cancel₀ (leadingCoeff_ne_zero.2 hp), C_1, one_mul] at h

end ArithmeticCore.MilnorWood2.LaurentBasics
