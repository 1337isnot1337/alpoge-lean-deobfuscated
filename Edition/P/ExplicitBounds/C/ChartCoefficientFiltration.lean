/- Reading edition
Defines a multiplicative filtration using weighted monomial degrees and row penalties,
proves monotonicity, and determines filtration bounds for constants and variables.
-/

import P.ExplicitBounds.F.FilteredWittFrameConstruction

noncomputable section

namespace ArithBounds.WeightedMonomials

open MvPolynomial WittAuxiliary

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def exchangeWeight {s : ℕ} (g : ℕ) (i₀ i : Fin s) : ℕ := if i = i₀ then 4 * g else 8 * g

def shiftedWeight {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (b : Fin s × Fin m →₀ ℕ) : ℤ :=
  x - α * Finsupp.weight (Construction6.chartLevelWeight p) b +
    ∑ i, (exchangeWeight g i₀ i : ℤ) * Finsupp.weight (Construction6.wittBlockWeight p i) b

def WeightedCoeffBound {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : Construction6.PolynomialGrowthFiltration K R s H)
    {m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (Q : Construction6.WittChartPoly R s m) : Prop :=
  ∀ b, (shiftedWeight p g α i₀ x b < 0 → Q.coeff b = 0) ∧
    Q.coeff b ∈ Φ.space (shiftedWeight p g α i₀ x b).toNat

section CoeffSection

variable {p} {s m : ℕ} (g α : ℕ) (i₀ : Fin s)

omit [Fact p.Prime]

private theorem shiftedWeight_add (x y : ℤ) (b₁ b₂ : Fin s × Fin m →₀ ℕ) :
    shiftedWeight p g α i₀ (x + y) (b₁ + b₂) = shiftedWeight p g α i₀ x b₁ + shiftedWeight p g α i₀ y b₂ := by
  simp only [shiftedWeight, map_add, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  ring

private theorem shiftedWeight_eq_add_sub (x y : ℤ) (b : Fin s × Fin m →₀ ℕ) :
    shiftedWeight p g α i₀ y b = shiftedWeight p g α i₀ x b + (y - x) := by
  simp only [shiftedWeight]
  ring

private theorem shiftedWeight_zero (x : ℤ) : shiftedWeight p g α i₀ x (0 : Fin s × Fin m →₀ ℕ) = x := by
  simp [shiftedWeight]

private theorem shiftedWeight_single (x : ℤ) (v : Fin s × Fin m) :
    shiftedWeight p g α i₀ x (Finsupp.single v 1) =
      x - α * (((v.2 : ℕ) + 1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) +
        (exchangeWeight g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [shiftedWeight, Finsupp.weight_apply, Finsupp.sum_single_index, Construction6.chartLevelWeight,
      Construction6.wittBlockWeight]

end CoeffSection

section AuxiliaryConstructions

variable {p K} {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
  (Φ : Construction6.PolynomialGrowthFiltration K R s H) {m : ℕ} (g α : ℕ) (i₀ : Fin s)

omit [Fact p.Prime] [CharP K p]

private theorem has_chart_coefficient_bound_C {D : ℕ} {r : R} (hr : r ∈ Φ.space D) :
    WeightedCoeffBound p K Φ g α i₀ D (C r : Construction6.WittChartPoly R s m) := by
  intro b
  rw [coeff_C]
  split_ifs with h
  · subst h
    rw [shiftedWeight_zero]
    exact ⟨fun h' => absurd h' (by omega), by simpa using hr⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

private theorem has_chart_coefficient_bound_mul {x y : ℤ} {P Q : Construction6.WittChartPoly R s m}
    (hP : WeightedCoeffBound p K Φ g α i₀ x P) (hQ : WeightedCoeffBound p K Φ g α i₀ y Q) :
    WeightedCoeffBound p K Φ g α i₀ (x + y) (P * Q) := by
  intro c
  have key : ∀ c₁ c₂, c₁ + c₂ = c →
      (shiftedWeight p g α i₀ (x + y) c < 0 → P.coeff c₁ * Q.coeff c₂ = 0) ∧
        P.coeff c₁ * Q.coeff c₂ ∈ Φ.space (shiftedWeight p g α i₀ (x + y) c).toNat := by
    rintro c₁ c₂ rfl
    rw [shiftedWeight_add]
    by_cases h₁ : shiftedWeight p g α i₀ x c₁ < 0
    · simp [(hP c₁).1 h₁]
    by_cases h₂ : shiftedWeight p g α i₀ y c₂ < 0
    · simp [(hQ c₂).1 h₂]
    refine ⟨fun h => absurd h (by omega), ?_⟩
    rw [Int.toNat_add (by omega) (by omega)]
    exact Φ.mul_mem (hP c₁).2 (hQ c₂).2
  rw [coeff_mul]
  exact ⟨fun h => Finset.sum_eq_zero fun q hq => (key q.1 q.2 (by simpa using hq)).1 h,
    Submodule.sum_mem _ fun q hq => (key q.1 q.2 (by simpa using hq)).2⟩

end AuxiliaryConstructions

def weightedFiltration3 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    (Φ : Construction6.PolynomialGrowthFiltration K R s H) (m g α : ℕ) (i₀ : Fin s) :
    Filtration2 (Construction6.WittChartPoly R s m) where
  F x :=
    { carrier := {Q | WeightedCoeffBound p K Φ g α i₀ x Q}
      add_mem' := fun h₁ h₂ b =>
        ⟨fun h => by simp [(h₁ b).1 h, (h₂ b).1 h], by simpa using add_mem (h₁ b).2 (h₂ b).2⟩
      zero_mem' := fun b => by simp
      neg_mem' := fun h b => ⟨fun hb => by simp [(h b).1 hb], by simpa using neg_mem (h b).2⟩ }
  one := show WeightedCoeffBound p K Φ g α i₀ 0 1 by simpa using has_chart_coefficient_bound_C Φ g α i₀ (m := m) (D := 0) Φ.one_mem
  mul := has_chart_coefficient_bound_mul Φ g α i₀

variable {p K} {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
  (Φ : Construction6.PolynomialGrowthFiltration K R s H) (m g α : ℕ) (i₀ : Fin s)

omit [Fact p.Prime] [CharP K p]

theorem mem_chart_filtration_iff (x : ℤ) (Q : Construction6.WittChartPoly R s m) :
    Q ∈ (weightedFiltration3 p K Φ m g α i₀).F x ↔ WeightedCoeffBound p K Φ g α i₀ x Q :=
  Iff.rfl

theorem chart_filtration_monotone : Monotone (weightedFiltration3 p K Φ m g α i₀).F := by
  intro x y hxy Q hQ
  rw [mem_chart_filtration_iff] at hQ ⊢
  intro b
  have e := shiftedWeight_eq_add_sub (p := p) g α i₀ x y b
  exact ⟨fun h => (hQ b).1 (by omega), Φ.mono (by omega) (hQ b).2⟩

theorem C_mem_chart_filtration (D : ℕ) (r : R) (hr : r ∈ Φ.space D) :
    (C r : Construction6.WittChartPoly R s m) ∈ (weightedFiltration3 p K Φ m g α i₀).F D :=
  has_chart_coefficient_bound_C Φ g α i₀ hr

theorem X_mem_chart_filtration (v : Fin s × Fin m) :
    (X v : Construction6.WittChartPoly R s m) ∈ (weightedFiltration3 p K Φ m g α i₀).F
      ((α * ((v.2 : ℕ) + 1) - exchangeWeight g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) := by
  rw [mem_chart_filtration_iff]
  intro b
  rw [coeff_X]
  split_ifs with h
  · subst h
    have e : shiftedWeight p g α i₀
        ((α * ((v.2 : ℕ) + 1) - exchangeWeight g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1))
        (Finsupp.single v 1) = 0 := by
      rw [shiftedWeight_single]
      ring
    rw [e]
    exact ⟨fun h' => absurd h' (lt_irrefl 0), by simpa using Φ.one_mem⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

end ArithBounds.WeightedMonomials
