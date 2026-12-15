/- Reading edition
Shows that dividing by the product of all other coordinates equals multiplying by wᵢ over
the full product, and proves the evaluated change of coordinates from the change of basis
and place properties.
-/

import P.Arithmetic.R.ReductionStepInterfaces

noncomputable section

namespace ArithmeticCore.imports

open ArithmeticCore.PluriformRegularity

namespace evaluated_change_of_coordinates

variable {K : Type} [Field K] [Algebra ℂ K] {S : Subalgebra ℂ K} {ev : S →ₐ[ℂ] ℂ}
  {V : K → ℂ → Prop}

theorem has_value_unique2 (hEvalIff3 : ∀ r v, V r v ↔ ∃ h : r ∈ S, ev ⟨r, h⟩ = v) {r : K} {v u : ℂ}
    (hWitness : V r v) (hu : V r u) : v = u := by
  obtain ⟨_, rfl⟩ := (hEvalIff3 r v).1 hWitness
  obtain ⟨_, rfl⟩ := (hEvalIff3 r u).1 hu
  rfl

theorem has_value_mul (hEvalIff3 : ∀ r v, V r v ↔ ∃ h : r ∈ S, ev ⟨r, h⟩ = v) {r s : K} {v u : ℂ}
    (hrv : V r v) (hsu : V s u) : V (r * s) (v * u) := by
  obtain ⟨hr, rfl⟩ := (hEvalIff3 r v).1 hrv
  obtain ⟨hs, rfl⟩ := (hEvalIff3 s u).1 hsu
  refine (hEvalIff3 _ _).2 ⟨S.mul_mem hr hs, ?_⟩
  rw [show (⟨r * s, S.mul_mem hr hs⟩ : S) = ⟨r, hr⟩ * ⟨s, hs⟩ from rfl, map_mul]

theorem has_value_sum2 (hEvalIff3 : ∀ r v, V r v ↔ ∃ h : r ∈ S, ev ⟨r, h⟩ = v) {ι : Type} (s : Finset ι)
    (f : ι → K) (g : ι → ℂ) (h : ∀ i, V (f i) (g i)) : V (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  have hm : ∀ i, f i ∈ S := fun i => ((hEvalIff3 _ _).1 (h i)).1
  have he : ∀ i, ev ⟨f i, hm i⟩ = g i := fun i => ((hEvalIff3 _ _).1 (h i)).2
  refine (hEvalIff3 _ _).2 ⟨S.sum_mem fun i _ => hm i, ?_⟩
  rw [show (⟨∑ i ∈ s, f i, S.sum_mem fun i _ => hm i⟩ : S) = ∑ i ∈ s, ⟨f i, hm i⟩ from
    Subtype.ext (by simp), map_sum]
  exact Finset.sum_congr rfl fun i _ => he i

theorem has_value_prod (hEvalIff3 : ∀ r v, V r v ↔ ∃ h : r ∈ S, ev ⟨r, h⟩ = v) {ι : Type} (s : Finset ι)
    (f : ι → K) (g : ι → ℂ) (h : ∀ i, V (f i) (g i)) : V (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  have hm : ∀ i, f i ∈ S := fun i => ((hEvalIff3 _ _).1 (h i)).1
  have he : ∀ i, ev ⟨f i, hm i⟩ = g i := fun i => ((hEvalIff3 _ _).1 (h i)).2
  refine (hEvalIff3 _ _).2 ⟨S.prod_mem fun i _ => hm i, ?_⟩
  rw [show (⟨∏ i ∈ s, f i, S.prod_mem fun i _ => hm i⟩ : S) = ∏ i ∈ s, ⟨f i, hm i⟩ from
    Subtype.ext (by simp), map_prod]
  exact Finset.prod_congr rfl fun i _ => he i

theorem div_prod_erase_eq_mul_div_prod {n : ℕ} (w : Fin n → ℂ) (hw : ∀ j, w j ≠ 0) (a : ℂ) (i : Fin n) :
    a / prodExcept i w = a * w i / ∏ j, w j := by
  have hO : prodExcept i w ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hw j
  have hW : ∏ j, w j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hw j
  rw [div_eq_div_iff hO hW, ← Finset.mul_prod_erase Finset.univ w (Finset.mem_univ i)]
  simp only [prodExcept]
  ring

end evaluated_change_of_coordinates

theorem evaluated_change_of_coordinates : coordinateChangeStep := by
  unfold coordinateChangeStep evaluatedChangeOfCoordinates
  intro hWedge hWedgeAux K _ _ X p t P D D' z z' c y w w' g g' h h' δ A hP hD hD' hWitness hs hs' hδ
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hP.1
  obtain ⟨q, ev, -, hEvalIff3⟩ := hWedgeAux ℂ K X P b hP hb
  have e1 : wedgeDerivativeEvaluation D c y = jacobianDet7 D z' * wedgeDerivativeEvaluation D' c y := ((hWedge ℂ K p t D c y 0).2 D' z' hD').2.2
  refine ⟨evaluated_change_of_coordinates.has_value_unique2 hEvalIff3 hs (by rw [e1]; exact evaluated_change_of_coordinates.has_value_mul hEvalIff3 hδ hs'),
    fun hw l => ?_⟩
  have e2 : wedgeEvaluation D c y (z' l) = ∑ i, D i (z' l) * wedgeEvaluation D c y (z i) :=
    ((hWedge ℂ K p t D c y (z' l)).2 D z hD).1
  have hWedgeEq : wedgeEvaluation D c y (z' l) = jacobianDet7 D z' * wedgeEvaluation D' c y (z' l) :=
    ((hWedge ℂ K p t D c y (z' l)).2 D' z' hD').2.1
  have h1 : ∀ i, (wedgeEvaluation D c y (z i) * ∏ j ∈ Finset.univ.erase i, z j) * z i =
      wedgeEvaluation D c y (z i) * ∏ j, z j := fun i => by
    rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hProdEq : (wedgeEvaluation D' c y (z' l) * ∏ j ∈ Finset.univ.erase l, z' j) * z' l =
      wedgeEvaluation D' c y (z' l) * ∏ j, z' j := by
    rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ l)]
  have key : (∏ j, z' j) * ∑ i, (wedgeEvaluation D c y (z i) * ∏ j ∈ Finset.univ.erase i, z j) * z i *
      D i (z' l) = jacobianDet7 D z' * (∏ j, z j) *
        ((wedgeEvaluation D' c y (z' l) * ∏ j ∈ Finset.univ.erase l, z' j) * z' l) := by
    simp_rw [h1, hProdEq]
    rw [show (∑ i, wedgeEvaluation D c y (z i) * (∏ j, z j) * D i (z' l)) =
        (∏ j, z j) * wedgeEvaluation D c y (z' l) by
      rw [e2, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, hWedgeEq]
    ring
  have hL := evaluated_change_of_coordinates.has_value_mul hEvalIff3 (evaluated_change_of_coordinates.has_value_prod hEvalIff3 Finset.univ z' w' fun j =>
      (hWitness j).2.1) (evaluated_change_of_coordinates.has_value_sum2 hEvalIff3 Finset.univ _ (fun i => g i * w i * A i l) fun i =>
      evaluated_change_of_coordinates.has_value_mul hEvalIff3 (evaluated_change_of_coordinates.has_value_mul hEvalIff3 (hWitness i).2.2.1 (hWitness i).1)
        ((hWitness l).2.2.2.2 i))
  have hR := evaluated_change_of_coordinates.has_value_mul hEvalIff3 (evaluated_change_of_coordinates.has_value_mul hEvalIff3 hδ
      (evaluated_change_of_coordinates.has_value_prod hEvalIff3 Finset.univ z w fun j => (hWitness j).1))
      (evaluated_change_of_coordinates.has_value_mul hEvalIff3 (hWitness l).2.2.2.1 (hWitness l).2.1)
  rw [key] at hL
  have E := evaluated_change_of_coordinates.has_value_unique2 hEvalIff3 hL hR
  have hW : ∏ j, w j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (hw j).1
  have hW' : ∏ j, w' j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (hw j).2
  calc ∑ i, g i / prodExcept i w * A i l = (∑ i, g i * w i * A i l) / ∏ j, w j := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by
          rw [evaluated_change_of_coordinates.div_prod_erase_eq_mul_div_prod w (fun j => (hw j).1)]; ring
    _ = δ * (g' l * w' l / ∏ j, w' j) := by
        field_simp
        linear_combination E
    _ = δ * (g' l / prodExcept l w') := by
        rw [evaluated_change_of_coordinates.div_prod_erase_eq_mul_div_prod w' (fun j => (hw j).2)]

end ArithmeticCore.imports
