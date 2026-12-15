/- Reading edition
Combines a classification input with the valuation power relation to derive a further
structural statement about frames, by extracting the relevant component of the power
relation and rewriting with the classification.
-/

import P.SurfaceInequalities.R.ResidueValueAtPlace

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

theorem consequence_of_power_relation : LocalAlgebraOfValuationPowerRelation := by
  intro cl or k K _ _ _ _ X s b hb w φ hφ
  obtain ⟨-, -, -, -, ho⟩ := or k K X s b hb
  rw [mem_section_space_iff_forall_places cl] at hφ
  refine ⟨fun w' ψ hψ => ?_, fun ψ hψ => ?_, fun y hy => ?_, fun y hy hc => ?_⟩
  · rw [mem_section_space_iff_forall_places cl] at hψ ⊢
    intro y
    convert y.bounded_mul67 cl.existence3 (hφ y) (hψ y) using 1
    push_cast
    ring
  · rw [mem_section_space_iff_forall_places cl] at hψ ⊢
    intro y
    obtain ⟨h1, h2⟩ := X.canonical_order_eq_neg_order_deriv cl.valZero cl.valMul2 cl.valInv cl.valSub2 y (y.order_uniformizer cl.valNeZero)
    generalize X.D y.uniformizer5 = θ at h1 h2
    have h3 : y.OrderAtLeast3 (X.K y) θ⁻¹ := .inr (by rw [y.valuation_order_inv cl.existence3 h1, h2])
    have h4 : y.OrderAtLeast3 (-X.K y) θ := .inr (by rw [h2, neg_neg])
    have h5 (a) (h : y.OrderAtLeast3 (-(w * X.K y)) a) : ∃ f, y.OrderAtLeast3 0 f ∧ a = f * θ ^ w :=
      ⟨a * θ⁻¹ ^ w, by simpa using y.bounded_mul67 cl.existence3 h (order_pow20 cl h3 w), by simp [h1]⟩
    obtain ⟨f, hf, rfl⟩ := h5 φ (hφ y)
    obtain ⟨f', hf', rfl⟩ := h5 ψ (hψ y)
    have e : f * θ ^ w * X.D (f' * θ ^ w) - f' * θ ^ w * X.D (f * θ ^ w) = θ ^ (2 * w) * (f * X.D f' - f' * X.D f) := by
      simp only [X.D.leibniz, smul_eq_mul]
      ring
    rw [e]
    convert y.bounded_mul67 cl.existence3 (order_pow20 cl h4 (2 * w)) (y.bounded_sub8 cl.existence3 cl.dualSpan
      (y.bounded_mul67 cl.existence3 hf (derivation_order_bound cl X hf')) (y.bounded_mul67 cl.existence3 hf' (derivation_order_bound cl X hf))) using 1
    push_cast
    ring
  · obtain ⟨-, -, h1, h2, -⟩ := (ho y).2 _ (cl.valMul k K y _ hy)
    have h3 : y.OrderAtLeast3 (X.K y) (exists_conjugating X b) := by
      by_cases hc : y.val X.x ∈ Set.range b
      · obtain ⟨i, hi⟩ := hc
        rw [exists_conjugating, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← add_zero (X.K y)]
        exact y.bounded_mul67 cl.existence3 (.inr (by rw [h1, hi]; omega))
          (HasWitness.abelianProd cl _ fun j _ => HasWitness.sub2 cl ⟨hy, rfl⟩ (.const cl (b j))).1
      · rw [h2 hc]
        exact (HasWitness.exists_conjugating cl ⟨hy, rfl⟩ b).1
    simpa using y.bounded_mul67 cl.existence3 (hφ y) (order_pow20 cl h3 w)
  · have h1 := ((ho y).2 _ (cl.valMul k K y _ hy)).2.2.2.1 hc
    have h2 : y.OrderAtLeast3 0 φ := by simpa [h1] using hφ y
    exact ⟨h2, by simpa [h1] using derivation_order_bound cl X h2⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData
