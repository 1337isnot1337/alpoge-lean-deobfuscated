/- Reading edition
Uses cancellation of leading coefficients to prove finite dimensionality of ideal
quotients and compute the dimension of ideal elements with bounded poles.
-/

import P.GeometricBounds.D.DimensionBoundsForLaurentPoleFiltrations

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Field.PoleBoundedDimension
open Genus2 Genus2.LaurentFiltrations
open Approximation3 (IsGenusGapAlgebra)

variable {k : Type} [Field k] {g : ℕ} {A : Subalgebra k k⸨X⸩}

theorem exists_smul_eq_or_order_sub_gt {a b : A} (hb : b ≠ 0) (h : a.1.order = b.1.order) :
    ∃ c : k, a = c • b ∨ a.1.order < (a - c • b).1.order := by
  have hb' : b.1.coeff b.1.order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.2 (by simpa using hb)
  refine ⟨a.1.coeff b.1.order / b.1.coeff b.1.order, or_iff_not_imp_left.2 fun n => ?_⟩
  refine (HahnSeries.le_order_iff_forall (i := a.1.order + 1) fun z => n (sub_eq_zero.1 (Subtype.ext z))).2
    fun i hi => ?_
  rw [Algebra.smul_def, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, ← smul_eq_algebraMap_mul,
    HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
  obtain e | rfl : i < a.1.order ∨ i = b.1.order := by omega
  · rw [HahnSeries.coeff_eq_zero_of_lt_order e, HahnSeries.coeff_eq_zero_of_lt_order (e.trans_eq h), mul_zero, sub_zero]
  · rw [div_mul_cancel₀ _ hb', sub_self]

theorem ideal_sup_pole_space_eq_top (c : CellDecomposition) (h : IsGenusGapAlgebra g A) {I : Ideal A} {f : A} (hf : f ∈ I) (h0 : f ≠ 0) {d : ℕ}
    (hd : 2 * g - f.1.order ≤ d) : I.restrictScalars k ⊔ poleBoundedSubmodule3 A d = ⊤ := by
  refine eq_top_iff.2 fun a ha => ?_
  clear ha
  induction hn : (-a.1.order).toNat using Nat.strong_induction_on generalizing a with | _ n ih => ?_
  by_cases ha : -(d : ℤ) ≤ a.1.order
  · exact Submodule.mem_sup_right ha
  obtain ⟨u, hu, e⟩ := exists_ne_zero_order_eq_neg c h (e := (f.1.order - a.1.order).toNat) (by omega)
  have o : (u * f).1.order = u.1.order + f.1.order := HahnSeries.order_mul (by simpa using hu) (by simpa using h0)
  obtain ⟨t, ht⟩ := exists_smul_eq_or_order_sub_gt (a := a) (mul_ne_zero hu h0) (by omega)
  have m : t • (u * f) ∈ I.restrictScalars k ⊔ poleBoundedSubmodule3 A d :=
    Submodule.mem_sup_left (Submodule.smul_mem _ t (I.mul_mem_left u hf))
  obtain ht | ht := ht
  · exact ht ▸ m
  · simpa using add_mem (ih _ (by omega) (a - t • (u * f)) rfl) m

private def poleBoundedQuotientMap (I : Ideal A) (d : ℕ) : poleBoundedSubmodule3 A d →ₗ[k] A ⧸ I :=
  (Ideal.Quotient.mkₐ k I).toLinearMap.domRestrict (poleBoundedSubmodule3 A d)

private theorem restricted_quotient_range_eq_top {I : Ideal A} {d : ℕ} (h : I.restrictScalars k ⊔ poleBoundedSubmodule3 A d = ⊤) :
    LinearMap.range (poleBoundedQuotientMap I d) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (h.ge (Submodule.mem_top (x := a)))
  exact ⟨⟨z, hz⟩, by simp [poleBoundedQuotientMap, Ideal.Quotient.eq_zero_iff_mem.2 hy]⟩

theorem finiteDimensional_quotient_nonzero (c : CellDecomposition) (h : IsGenusGapAlgebra g A) {I : Ideal A} (hI : I ≠ ⊥) :
    FiniteDimensional k (A ⧸ I) := by
  obtain ⟨f, hf, h0⟩ := (Submodule.ne_bot_iff I).1 hI
  have := (poleFiltration_finrank_bounds c h (2 * g - f.1.order).toNat).1
  exact Module.Finite.of_surjective _ (LinearMap.range_eq_top.1
    (restricted_quotient_range_eq_top (ideal_sup_pole_space_eq_top c h hf h0 (Int.self_le_toNat _))))

theorem ideal_dimension_from_cells : IdealDimensionFromCells := by
  intro c k _ g d A I W h hI hW hd
  have := finiteDimensional_quotient_nonzero c h hI
  have := fun d => (poleFiltration_finrank_bounds c h d).1
  obtain ⟨f, hf, h0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt
    (f := poleBoundedQuotientMap I (finrank k (A ⧸ I) + g)) (by have := (poleFiltration_finrank_bounds c h (finrank k (A ⧸ I) + g)).2.2.1; omega))
  have key := (poleBoundedQuotientMap I d).finrank_range_add_finrank_ker
  have e : W = (LinearMap.ker (poleBoundedQuotientMap I d)).map (poleBoundedSubmodule3 A d).subtype := by
    ext x
    rw [hW]
    exact ⟨fun hx => ⟨⟨x, hx.2⟩, Ideal.Quotient.eq_zero_iff_mem.2 hx.1, rfl⟩,
      fun ⟨y, hy, e⟩ => e ▸ ⟨Ideal.Quotient.eq_zero_iff_mem.1 hy, y.2⟩⟩
  rw [restricted_quotient_range_eq_top (ideal_sup_pole_space_eq_top c h (f := f.1) (Ideal.Quotient.eq_zero_iff_mem.1 hf) (by simpa using h0)
    (by have := mem_poleFiltration_iff.1 f.2; omega)), finrank_top, ← Submodule.finrank_map_subtype_eq, ← e] at key
  have := (poleFiltration_finrank_bounds c h d).2.2.2 (by omega)
  omega

end ArithmeticCore.MilnorWood2.Field.PoleBoundedDimension
