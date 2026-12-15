/- Reading edition
Proves that point values are unique and respect products and sums, and uses this to derive
the chart divergence identity from the place residue properties and the chart derivative
statements.
-/

import P.Arithmetic.R.ReductionStepInterfaces

noncomputable section

namespace ArithmeticCore.imports

open ArithmeticCore.PluriformRegularity

namespace chart_divergence_identity

open ArithmeticCore.V.SchemeSetting2

variable {K : Type} [Field K] [Algebra ℂ K] {X : ImportedModel ℂ K} {P : Fin (X.M + 1) → ℂ}
  {b : Fin (X.M + 1)} {q : PrimeSpectrum (X.chart2 b)} {ev : compare_of_coordinate_dependence q →ₐ[ℂ] ℂ}

theorem has_value_unique2 (hValueIff2 : ∀ r v, HasValueAt2 X r P v ↔ ∃ h : r ∈ compare_of_coordinate_dependence q, ev ⟨r, h⟩ = v) {r : K}
    {u v : ℂ} (hu : HasValueAt2 X r P u) (hWitness : HasValueAt2 X r P v) : u = v := by
  obtain ⟨h1, rfl⟩ := (hValueIff2 _ _).1 hu
  obtain ⟨h2, rfl⟩ := (hValueIff2 _ _).1 hWitness
  rfl

theorem has_value_at_mul2 (hValueIff2 : ∀ r v, HasValueAt2 X r P v ↔ ∃ h : r ∈ compare_of_coordinate_dependence q, ev ⟨r, h⟩ = v) {r s : K}
    {u v : ℂ} (hr : HasValueAt2 X r P u) (hs : HasValueAt2 X s P v) : HasValueAt2 X (r * s) P (u * v) := by
  obtain ⟨hr', rfl⟩ := (hValueIff2 _ _).1 hr
  obtain ⟨hs', rfl⟩ := (hValueIff2 _ _).1 hs
  exact (hValueIff2 _ _).2 ⟨mul_mem hr' hs', by rw [← map_mul]; rfl⟩

theorem has_value_at_add (hValueIff2 : ∀ r v, HasValueAt2 X r P v ↔ ∃ h : r ∈ compare_of_coordinate_dependence q, ev ⟨r, h⟩ = v) {r s : K}
    {u v : ℂ} (hr : HasValueAt2 X r P u) (hs : HasValueAt2 X s P v) : HasValueAt2 X (r + s) P (u + v) := by
  obtain ⟨hr', rfl⟩ := (hValueIff2 _ _).1 hr
  obtain ⟨hs', rfl⟩ := (hValueIff2 _ _).1 hs
  exact (hValueIff2 _ _).2 ⟨add_mem hr' hs', by rw [← map_add]; rfl⟩

theorem has_value_at_prod (hValueIff2 : ∀ r v, HasValueAt2 X r P v ↔ ∃ h : r ∈ compare_of_coordinate_dependence q, ev ⟨r, h⟩ = v) {ι : Type}
    (s : Finset ι) (r : ι → K) (v : ι → ℂ) (h : ∀ i ∈ s, HasValueAt2 X (r i) P (v i)) :
    HasValueAt2 X (∏ i ∈ s, r i) P (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact (hValueIff2 _ _).2 ⟨one_mem _, by convert map_one ev⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact has_value_at_mul2 hValueIff2 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem has_value_at_sum (hValueIff2 : ∀ r v, HasValueAt2 X r P v ↔ ∃ h : r ∈ compare_of_coordinate_dependence q, ev ⟨r, h⟩ = v) {ι : Type}
    (s : Finset ι) (r : ι → K) (v : ι → ℂ) (h : ∀ i ∈ s, HasValueAt2 X (r i) P (v i)) :
    HasValueAt2 X (∑ i ∈ s, r i) P (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (hValueIff2 _ _).2 ⟨zero_mem _, by convert map_zero ev⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact has_value_at_add hValueIff2 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end chart_divergence_identity

theorem chart_divergence_identity : chartDivergenceStep := by
  intro hPi hRegular hChartCompat K _ _ X p t b D z U W ψ c y h g hC hg w hw hh hw0
  obtain ⟨hP, hb1, -⟩ := hC.point w hw
  obtain ⟨q, ev, -, hValueIff2⟩ := hRegular ℂ K X (ψ w) b hP (by rw [hb1]; exact one_ne_zero)
  have hDerivMem : ∀ l, HasValueAt2 X (D l (wedgeEvaluation D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i)) (ψ w)
      (fderiv ℂ (g l) w (Pi.single l 1)) := fun l =>
    (hChartCompat K X (p + 1) b D z U W ψ U _ (g l) hC hC.isOpen.1 subset_rfl (hg l)).2 w hw l
  have hz : ∀ i, HasValueAt2 X (z i) (ψ w) (w i) := hC.value w hw
  have hsum := chart_divergence_identity.has_value_at_sum hValueIff2 Finset.univ
    (fun l => z l * D l (wedgeEvaluation D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i))
    (fun l => w l * fderiv ℂ (g l) w (Pi.single l 1))
    fun l _ => chart_divergence_identity.has_value_at_mul2 hValueIff2 (hz l) (hDerivMem l)
  have hEvalEq := chart_divergence_identity.has_value_at_mul2 hValueIff2
    (chart_divergence_identity.has_value_at_prod hValueIff2 Finset.univ z w fun i _ => hz i) hh
  have hDerivProdZero : ∀ l, D l (∏ i ∈ Finset.univ.erase l, z i) = 0 := by
    intro l
    refine Finset.prod_induction _ (fun x => D l x = 0) ?_ ?_ ?_
    · intro a a' ha ha'
      rw [Derivation.leibniz, ha, ha', smul_zero, smul_zero, add_zero]
    · exact Derivation.map_one_eq_zero _
    · intro i hi
      rw [hC.dual.1 l i]
      simp [(Finset.ne_of_mem_erase hi).symm]
  have hSumEq : ∑ l, z l * D l (wedgeEvaluation D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i) =
      (∏ i, z i) * wedgeDerivativeEvaluation D c y := by
    rw [← hPi ℂ K p t D z c y hC.dual, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Derivation.leibniz, hDerivProdZero l, smul_zero, zero_add, smul_eq_mul,
      ← Finset.mul_prod_erase Finset.univ z (Finset.mem_univ l)]
    ring
  rw [hSumEq] at hsum
  have hDivergence := chart_divergence_identity.has_value_unique2 hValueIff2 hsum hEvalEq
  have hProdNeZero : (∏ i, w i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hw0 i
  have key : ∀ l, fderiv ℂ (g l) w (Pi.single l 1) / prodExcept l w =
      w l * fderiv ℂ (g l) w (Pi.single l 1) / ∏ i, w i := by
    intro l
    rw [← Finset.mul_prod_erase Finset.univ w (Finset.mem_univ l), prodExcept]
    have h1 := hw0 l
    have h2 : ∏ i ∈ Finset.univ.erase l, w i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hw0 i
    field_simp
  rw [Finset.sum_congr rfl fun l _ => key l, ← Finset.sum_div, hDivergence, mul_div_cancel_left₀ _ hProdNeZero]

end ArithmeticCore.imports
