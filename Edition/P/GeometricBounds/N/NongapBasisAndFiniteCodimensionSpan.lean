/- Reading edition
Constructs a basis indexed by nongaps and shows that sufficiently many initial basis
vectors together with a finite codimension subalgebra span the entire ring.
-/

import P.GeometricBounds.F.FiniteCodimensionFiltrationDecomposition

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

variable {g k : ℕ} {C : SaturatedFiltration ℂ g}

private def filtrationRingElement (C : SaturatedFiltration ℂ g) (j : ℕ) : C.ring := ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩

private theorem filtrationRingElement_eq_zero_of_gap (hC : C.IsStandard) {j : ℕ} (hj : j ∈ C.order_nonpos_and_gap_encard_eq) : filtrationRingElement C j = 0 :=
  Subtype.ext (hC.zero j hj)

theorem exists_pair_det_eq_vanishingProduct (cl : StandardFiltrationSpan) (hC : C.IsStandard) :
    ∃ e : Module.Basis {j : ℕ // j ∉ C.order_nonpos_and_gap_encard_eq} ℂ C.ring, ∀ j, (e j).1 = C.f j := by
  have hli : LinearIndependent ℂ fun j : {j : ℕ // j ∉ C.order_nonpos_and_gap_encard_eq} => filtrationRingElement C j := by
    refine linearIndependent_iff'.2 fun s c h i hi => ?_
    have h' := congrArg (fun y : C.ring => y.1.coeff (-(i.1 : ℤ))) h
    simp only [AddSubmonoidClass.coe_finsetSum, coe_smul4, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
      filtrationRingElement, ZeroMemClass.coe_zero, HahnSeries.coeff_zero] at h'
    rw [Finset.sum_eq_single_of_mem i hi] at h'
    · simpa [hC.coeffSingle _ i.2 _ i.2] using h'
    · intro j _ hj
      rw [hC.coeffSingle _ j.2 _ i.2, ite_eq_right fun e => hj (Subtype.ext e).symm, smul_zero]
  refine ⟨Module.Basis.mk hli fun y _ => ?_, fun j => by rw [Module.Basis.mk_apply]; rfl⟩
  obtain ⟨m, hm⟩ := exists_nat2 y.1
  have hy : y = ∑ j ∈ Finset.range (m + 1), y.1.coeff (-(j : ℤ)) • filtrationRingElement C j := Subtype.ext (by
    simpa only [AddSubmonoidClass.coe_finsetSum, coe_smul4, filtrationRingElement] using (cl g ℂ C hC).2.1 y.1 y.2 m hm)
  rw [hy]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  by_cases hj : j ∈ C.order_nonpos_and_gap_encard_eq
  · rw [filtrationRingElement_eq_zero_of_gap hC hj]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩

theorem sup_span_initial_nongaps_eq_top (cl : StandardFiltrationSpan) (hGap9 : GenusGapProperties) (hC : C.IsStandard)
    (e : Module.Basis {j : ℕ // j ∉ C.order_nonpos_and_gap_encard_eq} ℂ C.ring) (he : ∀ j, (e j).1 = C.f j) (A' : Subalgebra ℂ C.ring) {δ : ℕ}
    (hδ : Module.rank ℂ (C.ring ⧸ Subalgebra.toSubmodule A') = δ) (hk : 0 < k) (hkLarge : 2 * (g + δ) ≤ k) :
    Subalgebra.toSubmodule A' ⊔ Submodule.span ℂ (e '' ((Finset.range k).subtype (· ∉ C.order_nonpos_and_gap_encard_eq))) = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨y', hy', a, h⟩ := exists_mem_add_sum_basis cl hGap9 hC A' hδ hk hkLarge y
  have hy : y = y' + ∑ j, a j • filtrationRingElement C j := Subtype.ext (by
    simpa only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, coe_smul4, filtrationRingElement] using h)
  rw [hy]
  refine Submodule.add_mem_sup hy' (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
  by_cases hj : j.1 ∈ C.order_nonpos_and_gap_encard_eq
  · rw [filtrationRingElement_eq_zero_of_gap hC hj]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨⟨j, hj⟩, by simp, Subtype.ext (he _)⟩

theorem isMonicPole_basis_add_lower (cl : StandardFiltrationSpan) (hC : C.IsStandard) (e : Module.Basis {j : ℕ // j ∉ C.order_nonpos_and_gap_encard_eq} ℂ C.ring)
    (he : ∀ j, (e j).1 = C.f j) (hk : 2 * g ≤ k) (hk' : k ∉ C.order_nonpos_and_gap_encard_eq)
    (a : ((Finset.range k).subtype (· ∉ C.order_nonpos_and_gap_encard_eq)) → ℂ) :
    IsMonicPole k (e ⟨k, hk'⟩ + ∑ i : ((Finset.range k).subtype (· ∉ C.order_nonpos_and_gap_encard_eq)), a i • e i : C.ring).1 := by
  have hf : IsMonicPole k (C.f k) := (((cl g ℂ C hC).2.2.2.1 k hk _).2 ⟨0, by simp [shift]⟩).2
  simp only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, coe_smul4, he]
  refine hf.add_lower_order (PoleOrderLe.finset_sum15 fun i _ => PoleOrderLe.smul _ fun n hn => ?_)
  have hi : i.1.1 < k := Finset.mem_range.1 (Finset.mem_subtype.1 i.2)
  exact (cl g ℂ C hC).2.2.1 _ n (by omega) (by omega)

end ArithmeticCore.MilnorWood2.LaurentBasics
