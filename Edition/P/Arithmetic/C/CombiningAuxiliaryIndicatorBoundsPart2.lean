/- Reading edition
Adds the four individual indicator weight bounds and uses zero weight on the complement to
control total weight and the combined product variable weight.
-/

import P.Arithmetic.F.FactoredQuotientMembershipCriteriaPart2

noncomputable section
namespace ArithmeticCore.A
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination

theorem index_weight_add_weights2 {p : ℕ} {ι : Type} {dep : ι → ℕ} (ω₁ ω₂ : ι → ℝ) (a : WittMultiIndex dep) :
    indexWeight p (fun l => ω₁ l + ω₂ l) a = indexWeight p ω₁ a + indexWeight p ω₂ a := by
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem indicator_weight_nonneg {ι : Type} [DecidableEq ι] (T : Finset ι) (l : ι) : 0 ≤ indicatorWeight2 T l := by
  unfold indicatorWeight2; split_ifs <;> norm_num

theorem index_weight_le_of_mem_support {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {Q : CoordPolynomial K dep} {ω : ι → ℝ} {γ : ℝ}
    (h : Q ∈ weightAtMost p dep K ω γ) {a : WittMultiIndex dep} (ha : a ∈ Q.support) : indexWeight p ω a ≤ γ := h ha

theorem four_indicator_sum_le_total_bound (r s l T : ℕ) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l) :
    T * (l + s) + T * (l + s) + T * (l + 2 * s * r) + T * (l + 2 * s * r) ≤ (r + 1) * (2 * T * (l + s)) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le hl
  have key : (2 * s + 1 + l') + 2 * s * (2 + r') ≤ (2 + r') * (2 * s + 1 + l') + (2 + r') * s := by
    ring_nf; nlinarith [Nat.zero_le (r' * s), Nat.zero_le (r' * l'), Nat.zero_le r', Nat.zero_le l']
  nlinarith [Nat.zero_le T, Nat.mul_le_mul_left (2 * T) key]

theorem combined_indicator_weight_bounds : combinedIndicatorWeightBounds := by
  intro p _ r s l m hm2 hr hl h1 h2 h3 h4 h5
  constructor
  · rw [mem_weightAtMost_iff]
    intro a ha
    have e1 := index_weight_le_of_mem_support h1 ha
    have e2 := index_weight_le_of_mem_support h2 ha
    have hW3 := index_weight_le_of_mem_support h3 ha
    have hW4 := index_weight_le_of_mem_support h4 ha
    have hW5 := index_weight_le_of_mem_support h5 ha
    have hw : ∀ y : AuxVar2 r, (1 : AuxVar2 r → ℝ) y ≤
        indicatorWeight2 {AuxVar2.prodA} y + indicatorWeight2 {AuxVar2.base_specialization} y + indicatorWeight2 {AuxVar2.unitA} y + indicatorWeight2 {AuxVar2.unitB} y +
          indicatorWeight2 ({AuxVar2.prodA, AuxVar2.base_specialization, AuxVar2.unitA, AuxVar2.unitB}ᶜ) y := by
      intro y
      have n1 := indicator_weight_nonneg ({AuxVar2.prodA} : Finset (AuxVar2 r)) y
      have degreeBound4 := indicator_weight_nonneg ({AuxVar2.base_specialization} : Finset (AuxVar2 r)) y
      have hWeightA := indicator_weight_nonneg ({AuxVar2.unitA} : Finset (AuxVar2 r)) y
      have hWeightB := indicator_weight_nonneg ({AuxVar2.unitB} : Finset (AuxVar2 r)) y
      have hWeightRest := indicator_weight_nonneg ({AuxVar2.prodA, AuxVar2.base_specialization, AuxVar2.unitA, AuxVar2.unitB}ᶜ : Finset (AuxVar2 r)) y
      simp only [Pi.one_apply]
      by_cases hy : y ∈ ({AuxVar2.prodA, AuxVar2.base_specialization, AuxVar2.unitA, AuxVar2.unitB} : Finset (AuxVar2 r))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · have : indicatorWeight2 ({AuxVar2.prodA} : Finset (AuxVar2 r)) AuxVar2.prodA = 1 := by simp [indicatorWeight2]
          linarith
        · have : indicatorWeight2 ({AuxVar2.base_specialization} : Finset (AuxVar2 r)) AuxVar2.base_specialization = 1 := by simp [indicatorWeight2]
          linarith
        · have : indicatorWeight2 ({AuxVar2.unitA} : Finset (AuxVar2 r)) AuxVar2.unitA = 1 := by simp [indicatorWeight2]
          linarith
        · have : indicatorWeight2 ({AuxVar2.unitB} : Finset (AuxVar2 r)) AuxVar2.unitB = 1 := by simp [indicatorWeight2]
          linarith
      · have : indicatorWeight2 ({AuxVar2.prodA, AuxVar2.base_specialization, AuxVar2.unitA, AuxVar2.unitB}ᶜ : Finset (AuxVar2 r)) y = 1 := by
          unfold indicatorWeight2; rw [if_pos (Finset.mem_compl.2 hy)]
        linarith
    have hm := indexWeight_mono (p := p) hw a
    rw [index_weight_add_weights2, index_weight_add_weights2, index_weight_add_weights2, index_weight_add_weights2] at hm
    have hA := four_indicator_sum_le_total_bound r s l (baseMultiplicity m) hr hl
    have hA' : ((baseMultiplicity m * (l + s) : ℕ) : ℝ) + ((baseMultiplicity m * (l + s) : ℕ) : ℝ) + ((baseMultiplicity m * (l + 2 * s * r) : ℕ) : ℝ) +
        ((baseMultiplicity m * (l + 2 * s * r) : ℕ) : ℝ) ≤ (((r + 1) * (2 * baseMultiplicity m * (l + s)) : ℕ) : ℝ) := by
      exact_mod_cast hA
    linarith
  · rw [mem_weightAtMost_iff]
    intro a ha
    have e1 := index_weight_le_of_mem_support h1 ha
    have e2 := index_weight_le_of_mem_support h2 ha
    have hw : ∀ y : AuxVar2 r, indicatorWeight2 ({AuxVar2.prodA, AuxVar2.base_specialization} : Finset (AuxVar2 r)) y ≤ indicatorWeight2 {AuxVar2.prodA} y + indicatorWeight2 {AuxVar2.base_specialization} y := by
      intro y
      have n1 := indicator_weight_nonneg ({AuxVar2.prodA} : Finset (AuxVar2 r)) y
      have degreeBound4 := indicator_weight_nonneg ({AuxVar2.base_specialization} : Finset (AuxVar2 r)) y
      by_cases hy : y ∈ ({AuxVar2.prodA, AuxVar2.base_specialization} : Finset (AuxVar2 r))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · have : indicatorWeight2 ({AuxVar2.prodA} : Finset (AuxVar2 r)) AuxVar2.prodA = 1 := by simp [indicatorWeight2]
          have : indicatorWeight2 ({AuxVar2.prodA, AuxVar2.base_specialization} : Finset (AuxVar2 r)) AuxVar2.prodA = 1 := by simp [indicatorWeight2]
          linarith
        · have : indicatorWeight2 ({AuxVar2.base_specialization} : Finset (AuxVar2 r)) AuxVar2.base_specialization = 1 := by simp [indicatorWeight2]
          have : indicatorWeight2 ({AuxVar2.prodA, AuxVar2.base_specialization} : Finset (AuxVar2 r)) AuxVar2.base_specialization = 1 := by simp [indicatorWeight2]
          linarith
      · have : indicatorWeight2 ({AuxVar2.prodA, AuxVar2.base_specialization} : Finset (AuxVar2 r)) y = 0 := by
          unfold indicatorWeight2; rw [if_neg hy]
        linarith
    have hm := indexWeight_mono (p := p) hw a
    rw [index_weight_add_weights2] at hm
    have hA' : ((baseMultiplicity m * (l + s) : ℕ) : ℝ) + ((baseMultiplicity m * (l + s) : ℕ) : ℝ) = ((2 * baseMultiplicity m * (l + s) : ℕ) : ℝ) := by
      push_cast; ring
    linarith

end ArithmeticCore.A
