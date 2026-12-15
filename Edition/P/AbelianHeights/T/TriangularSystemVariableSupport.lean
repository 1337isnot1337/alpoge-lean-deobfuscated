/- Reading edition
Proves an assumed variable-support criterion for triangular polynomial systems by tracking
which variables occur in leading parts and remainders after renaming and specialization.
-/

module

public import P.AbelianHeights.P.PrimitiveElementChartCertificates

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

namespace PrimitiveElementChart

variable {n : ℕ} (s : PrimitiveElementChart n)

private theorem substitute_last_rename_cast_succ (lam : Fin n → ℤ) (f : MvPolynomial (Fin n) ℤ) :
    substituteLastLinearForm lam (rename Fin.castSucc f) = f := by
  unfold substituteLastLinearForm
  rw [aeval_rename]
  have : (Fin.lastCases (∑ l, C (lam l) * X l) X ∘ Fin.castSucc :
      Fin n → MvPolynomial (Fin n) ℤ) = X := by
    funext x
    simp
  rw [this, aeval_X_left_apply]

private theorem vars_condition_of_leading_and_remainder (hLeadingVars2 : ∀ v ∈ s.leading.vars, s.isBaseVariable v)
    (hVarsAux : ∀ v ∈ s.remainder.vars, s.isBaseOrLastVariable v) :
    ∀ v ∈ s.mainEquation.vars, s.isBaseOrLastVariable v := by
  classical
  intro v hWitness
  have hv' := vars_add_subset _ _ hWitness
  rcases Finset.mem_union.mp hv' with h1 | h1
  · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h2 | h2
    · exact (hLeadingVars2 v h2).2
    · have h3 := vars_pow _ _ h2
      rw [vars_X] at h3
      rw [Finset.mem_singleton.mp h3]
      intro x _ hx
      exact (Fin.castSucc_lt_last x).ne' hx
  · exact hVarsAux v h1

end PrimitiveElementChart

theorem triangular_system_vars_criterion : ChartSaturationFromDivision := by
  classical
  intro hHoms hPD n P s hs f hf
  obtain ⟨⟨-, hLeadingVars2, hVarsAux, hVarsData, hLeadingData, hLeadingAux, -, -⟩, hG, hO, -, -, -, hMin⟩ := hs
  set f' : MvPolynomial (Fin (n + 1)) ℤ := rename Fin.castSucc f with hf'
  set J : Ideal (MvPolynomial (Fin (n + 1)) ℤ) := P.comap (substituteLastLinearForm s.coefficients4)
  have hSpanLe : Ideal.span s.equations ≤ J := by
    rw [Ideal.span_le]
    intro e he
    rcases he with rfl | ⟨x, hx, rfl⟩
    · exact hG
    · exact hO x hx
  have hFMemJ : f' ∈ J := by
    change substituteLastLinearForm s.coefficients4 f' ∈ P
    rw [hf', PrimitiveElementChart.substitute_last_rename_cast_succ]
    exact hf
  let X' : Finset (Fin (n + 1)) := s.others.map Fin.castSuccEmb
  let h : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℤ := Fin.lastCases 0 s.numerator8
  have hX' : ∀ v, v ∈ X' ↔ ∃ x ∈ s.others, v = x.castSucc := by
    intro v
    simp only [X', Finset.mem_map, Fin.castSuccEmb_apply]
    exact ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, e.symm⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, e.symm⟩⟩
  have hδ : ∀ v ∈ s.denominator.vars, v ∉ X' := by
    intro v hWitness hXAux5
    obtain ⟨x, hx, rfl⟩ := (hX' v).mp hXAux5
    exact (hLeadingData _ hWitness).2 x hx rfl
  have hh : ∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X' := by
    intro x hx v hWitness hXAux5
    obtain ⟨x₀, hx₀, rfl⟩ := (hX' x).mp hx
    obtain ⟨y, hy, rfl⟩ := (hX' v).mp hXAux5
    simp only [h, Fin.lastCases_castSucc] at hWitness
    exact hLeadingAux x₀ hx₀ _ hWitness y hy rfl
  set t : ℕ := s.denominator.totalDegree + ∑ x ∈ X', (h x).totalDegree
  obtain ⟨q₁, e, hQOneSpec, -, -, hq₁⟩ := hHoms (Fin (n + 1)) ℤ X' s.denominator h t hδ hh
    (Nat.le_add_right _ _)
    (fun x hx => le_add_left (Finset.single_le_sum (f := fun x => (h x).totalDegree)
      (fun _ _ => Nat.zero_le _) hx)) f'
  have hsum : ∑ x ∈ X', e x * (s.denominator * X x - h x) ∈ Ideal.span s.equations := by
    refine Ideal.sum_mem _ fun x hx => Ideal.mul_mem_left _ _ ?_
    obtain ⟨x₀, hx₀, rfl⟩ := (hX' x).mp hx
    apply Ideal.subset_span
    have : s.denominator * X x₀.castSucc - h x₀.castSucc = s.coordinateEquation x₀ := by
      simp [h, PrimitiveElementChart.coordinateEquation]
    rw [this]
    exact Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hx₀)
  set u : ℕ := s.leading.totalDegree + s.mainEquation.totalDegree
  obtain ⟨Q, r, hDivision, hRemainder2, -, -, -, hRemDegree⟩ := hPD (Fin (n + 1)) ℤ (Fin.last n) s.leading
    s.remainder s.degree u hVarsData (fun v hWitness => (hLeadingVars2 v hWitness).1) (Nat.le_add_right _ _)
    (Nat.le_add_left _ _) q₁
  have hMainEq : s.leading * X (Fin.last n) ^ s.degree + s.remainder = s.mainEquation := rfl
  rw [hMainEq] at hDivision hRemDegree
  have hMainMem : s.mainEquation ∈ Ideal.span s.equations :=
    Ideal.subset_span (Set.mem_insert _ _)
  have hQMem5 : q₁ ∈ J := by
    have : q₁ = s.denominator ^ f'.totalDegree * f' -
        ∑ x ∈ X', e x * (s.denominator * X x - h x) := by
      rw [← hq₁]; ring
    rw [this]
    exact J.sub_mem (J.mul_mem_left _ hFMemJ) (hSpanLe hsum)
  have hRMemJ : r ∈ J := by
    have : r = s.leading ^ (q₁.totalDegree + 1) * q₁ - Q * s.mainEquation := by
      rw [hDivision]; ring
    rw [this]
    exact J.sub_mem (J.mul_mem_left _ hQMem5) (J.mul_mem_left _ (hSpanLe hMainMem))
  have hr0 : r = 0 := by
    refine hMin r ?_ hRemainder2 hRMemJ
    intro v hWitness
    rcases hRemDegree v hWitness with h1 | h1
    · intro x hx hvx
      exact hQOneSpec v h1 ((hX' v).mpr ⟨x, hx, hvx⟩)
    · exact s.vars_condition_of_leading_and_remainder hLeadingVars2 hVarsAux v h1
  rw [hr0, add_zero] at hDivision
  set k₁ : ℕ := q₁.totalDegree + 1
  set m : ℕ := f'.totalDegree
  have hPowMulMem : s.leading ^ k₁ * s.denominator ^ m * f' ∈ Ideal.span s.equations := by
    have : s.leading ^ k₁ * s.denominator ^ m * f' = Q * s.mainEquation +
        s.leading ^ k₁ * ∑ x ∈ X', e x * (s.denominator * X x - h x) := by
      rw [← hDivision, ← hq₁]; ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hMainMem) (Ideal.mul_mem_left _ _ hsum)
  refine ⟨k₁ + m, ?_⟩
  have : (s.leading * s.denominator) ^ (k₁ + m) * f' =
      s.leading ^ m * s.denominator ^ k₁ * (s.leading ^ k₁ * s.denominator ^ m * f') := by
    ring
  rw [this]
  exact Ideal.mul_mem_left _ _ hPowMulMem

end ArithmeticCore.AbelianHeights2
