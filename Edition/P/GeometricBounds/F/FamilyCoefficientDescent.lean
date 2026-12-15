/- Reading edition
Proves that a family of standard filtrations with coefficients in a function subalgebra
descends to a single standard filtration over that subalgebra, recovering each member by
evaluation.
-/

import P.GeometricBounds.L.LaurentPoleOrderToolkit

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

theorem weighted_family_descends : WeightedFamilyStep := by
  intro cl g P hP S G C hC hc
  obtain ⟨p₀⟩ := hP
  let ev : P → S →+* ℂ := fun p => (Pi.evalRingHom (fun _ => ℂ) p).comp S.val.toRingHom
  have hmem : ∀ (j : ℕ) (n : ℤ), (fun p => ((C p).f j).coeff n) ∈ S := fun j n => by
    simpa [SaturatedFiltration.c] using hc j (n + j)
  have hCoeffBound : ∀ p (j : ℕ), PoleOrderLe (j + 2 * g : ℕ) ((C p).f j) := fun p j n hn =>
    (cl g ℂ (C p) (hC p).1).2.2.1 j n (by omega) (by omega)
  let f₀ : ℕ → S⸨X⸩ := fun j => HahnSeries.ofSuppBddBelow (fun n => ⟨_, hmem j n⟩) ⟨-(j + 2 * g : ℕ), fun n hn =>
    not_lt.1 fun h => hn (Subtype.ext (funext fun p => hCoeffBound p j n h))⟩
  have hMapEq : ∀ p j, laurentMap4 (ev p) (f₀ j) = (C p).f j := fun p j => HahnSeries.ext rfl
  have hInjective : ∀ y z : S⸨X⸩, (∀ p, laurentMap4 (ev p) y = laurentMap4 (ev p) z) → y = z := fun y z h =>
    HahnSeries.ext (funext fun n => Subtype.ext (funext fun p => congrArg (·.coeff n) (h p)))
  refine ⟨⟨G, f₀⟩, ⟨(hC p₀).2 ▸ (hC p₀).1.card, (hC p₀).2 ▸ (hC p₀).1.range, hInjective _ _ fun p => ?_,
    fun j hj => hInjective _ _ fun p => ?_, fun j hj i hi => Subtype.ext (funext fun p => ?_), fun i j => ?_⟩, fun p => ?_⟩
  · rw [hMapEq, map_one, (hC p).1.one]
  · rw [hMapEq, map_zero, (hC p).1.zero j ((hC p).2 ▸ hj)]
  · refine ((hC p).1.coeffSingle j ((hC p).2 ▸ hj) i ((hC p).2 ▸ hi)).trans ?_
    split_ifs <;> rfl
  · have h : f₀ i * f₀ j = ∑ l ∈ Finset.range ((i + 2 * g) + (j + 2 * g) + 1),
        (f₀ i * f₀ j).coeff (-(l : ℤ)) • f₀ l := hInjective _ _ fun p => by
      have hy : laurentMap4 (ev p) (f₀ i * f₀ j) = (C p).f i * (C p).f j := by rw [map_mul, hMapEq, hMapEq]
      rw [hy, (cl g ℂ (C p) (hC p).1).2.1 _
        (mul_mem (Algebra.subset_adjoin ⟨i, rfl⟩) (Algebra.subset_adjoin ⟨j, rfl⟩)) ((i + 2 * g) + (j + 2 * g))
        (by rw [Nat.cast_add]; exact (hCoeffBound p i).mul (hCoeffBound p j)), map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [mapLattice_smul, hMapEq, ← hy]; rfl
    rw [h]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · exact congrArg₂ SaturatedFiltration.mk (hC p).2.symm (funext (hMapEq p))

end ArithmeticCore.MilnorWood2.LaurentBasics
