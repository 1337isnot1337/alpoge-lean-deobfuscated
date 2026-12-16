/- Reading edition
In the first-slot chart, the exponent at (0,0) equals the input degree in slot 0. Slot 1
keeps its degree and the level weight cannot increase. Also prove the order bound for e = 1.
-/

import P.AuxiliaryPolynomials.W.WittEvaluationWeightFiltration
import P.CoordinateModels.W.WittAdditionPullbackVariables

open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials

namespace ArithmeticCore.AuxiliaryPolynomials

variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

private theorem base_indicator_weight_eq_exponent (b : WittMultiIndex (constantDepth 2 (m + 1))) :
    Finsupp.weight (fun v : CoordIndex (constantDepth 2 (m + 1)) => if v.1 = (0, 0) then 1 else 0) b =
      b ⟨(0, 0), Nat.succ_pos m⟩ := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_single ⟨(0, 0), Nat.succ_pos m⟩]
  · simp
  · intro v _ hNe
    rw [ite_eq_right_iff.2 fun h => absurd (Subtype.ext h) hNe]
    simp
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

private theorem second_variable_coeff_mem_filtration {u : CoordIndex (constantDepth 2 (m + 1)) → ℤ} {c : ℕ → ℤ}
    (hle : ∀ j (hj : j < m + 1), u ⟨(1, j), hj⟩ ≤ c j) (j : ℕ) :
    (wittVariables p (constantDepth 2 (m + 1)) K 1).coeff j ∈ (WittAuxiliary.weightFiltration2 K u).F (c j) := by
  simp only [wittVariables, WittVector.coeff_mk]
  split_ifs with hj
  · exact WittAuxiliary.weightFiltration_monotone u (hle j hj) (WittAuxiliary.X_mem_weightFiltration u _)
  · exact zero_mem _

private theorem twisted_first_witt_degree_bound [Fact p.Prime] (e : ℕ) {u : CoordIndex (constantDepth 2 (m + 1)) → ℤ} {δ : ℤ}
    (hδ : 0 ≤ δ)
    (hle : ∀ j (hj : j < m + 1), 0 < j → u ⟨(0, j), hj⟩ ≤ δ * (p : ℤ) ^ j) :
    WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K u) (u ⟨(0, 0), Nat.succ_pos m⟩ + e * δ) m
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : CoordPolynomial K (constantDepth 2 (m + 1))) *
        WittAuxiliary.oneUnitWitt p (wittVariables p (constantDepth 2 (m + 1)) K 0).coeff ^ e) :=
  have hFirstFiltration : WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K u) δ m (WittAuxiliary.oneUnitWitt p (wittVariables p (constantDepth 2 (m + 1)) K 0).coeff) :=
    fun j _ => coeff_factor_mem_weight_filtration 0 (c := fun j => δ * (p : ℤ) ^ j) (by simpa using hδ) hle j
  (WittAuxiliary.HasWittDegreeBound.teichmuller2 (WittAuxiliary.X_mem_weightFiltration u _)).mul (hFirstFiltration.pow e)

private theorem chart_support_weight_le [Fact p.Prime] (e : ℕ) {u ω : CoordIndex (constantDepth 2 (m + 1)) → ℤ}
    (hCoeffBounds : ∀ j (hj : j < m + 1),
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : CoordPolynomial K (constantDepth 2 (m + 1))) *
        WittAuxiliary.oneUnitWitt p (wittVariables p (constantDepth 2 (m + 1)) K 0).coeff ^ e).coeff j ∈
        (WittAuxiliary.weightFiltration2 K u).F (ω ⟨(0, j), hj⟩))
    (hSecondCoeffMem : ∀ j (hj : j < m + 1),
      (wittVariables p (constantDepth 2 (m + 1)) K 1).coeff j ∈ (WittAuxiliary.weightFiltration2 K u).F (ω ⟨(1, j), hj⟩))
    (a : WittMultiIndex (constantDepth 2 (m + 1))) :
    ∀ b ∈ (firstSlotUnitPowerChart p K m e (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  rw [firstSlotUnitPowerChart, AdditionPullback.wittVariables_coeff (dep := constantDepth 2 (m + 1)) (l := 0) (Nat.succ_pos m)]
  refine eval_monomial_support_weight_le (fun v => ?_) a
  obtain ⟨⟨l, j⟩, hj⟩ := v
  fin_cases l
  · exact hCoeffBounds j hj
  · exact hSecondCoeffMem j hj

private theorem scaled_base_exponent_le_slot_degree [Fact p.Prime] (s : ℤ) (e : ℕ)
    (a : WittMultiIndex (constantDepth 2 (m + 1))) :
    ∀ b ∈ (firstSlotUnitPowerChart p K m e (monomial a 1)).support,
      s * b ⟨(0, 0), Nat.succ_pos m⟩ ≤ s * slotDegree p a 0 := by
  intro b hb
  let u : CoordIndex (constantDepth 2 (m + 1)) → ℤ := fun v => s * ((if v.1 = (0, 0) then 1 else 0 : ℕ) : ℤ)
  have hCoeffBounds := twisted_first_witt_degree_bound (p := p) (K := K) e (u := u) le_rfl fun j _ hjPos => by
    simp [u, hjPos.ne']
  have hWeightedFiltration := chart_support_weight_le (u := u)
    (ω := fun v => s * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)) e
    (fun j hj => by simpa [u] using hCoeffBounds j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using
        second_variable_coeff_mem_filtration (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rwa [weight_int_scale, weight_int_scale, base_indicator_weight_eq_exponent] at hWeightedFiltration

private theorem scaled_second_slot_degree_le [Fact p.Prime] (s : ℤ) (e : ℕ)
    (a : WittMultiIndex (constantDepth 2 (m + 1))) :
    ∀ b ∈ (firstSlotUnitPowerChart p K m e (monomial a 1)).support, s * slotDegree p b 1 ≤ s * slotDegree p a 1 := by
  intro b hb
  let u : CoordIndex (constantDepth 2 (m + 1)) → ℤ := fun v => s * ((if v.1.1 = 1 then p ^ v.1.2 else 0 : ℕ) : ℤ)
  have hCoeffBounds := twisted_first_witt_degree_bound (p := p) (K := K) e (u := u) le_rfl fun j _ _ => by simp [u]
  have hWeightedFiltration := chart_support_weight_le (u := u) (ω := u) e
    (fun j hj => by simpa [u] using hCoeffBounds j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using second_variable_coeff_mem_filtration (m := m) (u := u) (c := fun j => s * (p : ℤ) ^ j)
        (fun j hj => by simp [u]) j) a b hb
  rwa [weight_int_scale, weight_int_scale] at hWeightedFiltration

private theorem chart_one_first_slot_degree_le_twice [Fact p.Prime] (a : WittMultiIndex (constantDepth 2 (m + 1))) :
    ∀ b ∈ (firstSlotUnitPowerChart p K m 1 (monomial a 1)).support, slotDegree p b 0 ≤ 2 * slotDegree p a 0 := by
  intro b hb
  let u : CoordIndex (constantDepth 2 (m + 1)) → ℤ := fun v => ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)
  have hCoeffBounds := twisted_first_witt_degree_bound (p := p) (K := K) 1 (u := u) zero_le_one fun j _ _ => by simp [u]
  have hWeightedFiltration := chart_support_weight_le (u := u)
    (ω := fun v => 2 * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)) 1
    (fun j hj => by simpa [u] using hCoeffBounds j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using
        second_variable_coeff_mem_filtration (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rw [weight_int_scale, WittAuxiliary.weight_nat_cast] at hWeightedFiltration
  unfold slotDegree
  exact_mod_cast hWeightedFiltration

private theorem chart_level_weight_le [Fact p.Prime] [CharP K p] (e : ℕ) (a : WittMultiIndex (constantDepth 2 (m + 1))) :
    ∀ b ∈ (firstSlotUnitPowerChart p K m e (monomial a 1)).support, levelWeightedDegree p m b ≤ levelWeightedDegree p m a := by
  intro b hb
  let u : CoordIndex (constantDepth 2 (m + 1)) → ℤ := fun v => ((v.1.2 * p ^ v.1.2 : ℕ) : ℤ)
  have hm := WittAuxiliary.weightFiltration_monotone (R := K) u
  have hFirstFiltration : WittAuxiliary.WittFilteredShifted (WittAuxiliary.weightFiltration2 K u) 0 m (WittAuxiliary.oneUnitWitt p (wittVariables p (constantDepth 2 (m + 1)) K 0).coeff) :=
    fun j _ => by
      simpa using coeff_factor_mem_weight_filtration (dep := constantDepth 2 (m + 1)) 0 (c := fun j => j * (p : ℤ) ^ j)
        (by simp) (fun j hj _ => by simp [u]) j
  have hFiltration : WittAuxiliary.WittFilteredShifted (WittAuxiliary.weightFiltration2 K u) 0 m
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : CoordPolynomial K (constantDepth 2 (m + 1)))) :=
    WittAuxiliary.HasWittDegreeBound.toR hm
      (WittAuxiliary.HasWittDegreeBound.teichmuller2 (by simpa [u] using WittAuxiliary.X_mem_weightFiltration (R := K) u ⟨(0, 0), Nat.succ_pos m⟩))
  have hCoeffBounds := WittAuxiliary.WittFilteredShifted.mul hm hFiltration (WittAuxiliary.WittFilteredShifted.pow hm hFirstFiltration e)
  have hWeightedFiltration := chart_support_weight_le (u := u) (ω := u) e
    (fun j hj => by simpa [u] using hCoeffBounds j (Nat.lt_succ_iff.mp hj))
    (fun j hj => second_variable_coeff_mem_filtration (m := m) (u := u) (c := fun j => ((j * p ^ j : ℕ) : ℤ))
      (fun j hj => le_rfl) j) a b hb
  rw [WittAuxiliary.weight_nat_cast, WittAuxiliary.weight_nat_cast] at hWeightedFiltration
  exact_mod_cast hWeightedFiltration

theorem substitutionSupport : ChartSubstitutionWeightBounds := by
  intro p _ K _ _ m e a
  refine ⟨fun b hb => ⟨?_, ?_, chart_level_weight_le e a b hb⟩, fun b hb => ?_⟩
  · have hle := scaled_base_exponent_le_slot_degree 1 e a b hb
    have hNegOne2 := scaled_base_exponent_le_slot_degree (-1) e a b hb
    omega
  · have hle := scaled_second_slot_degree_le 1 e a b hb
    have hNegOne2 := scaled_second_slot_degree_le (-1) e a b hb
    omega
  ·
    have hNegOne2 := scaled_base_exponent_le_slot_degree (-1) 1 a b hb
    have hAux := chart_one_first_slot_degree_le_twice a b hb
    omega

end ArithmeticCore.AuxiliaryPolynomials
