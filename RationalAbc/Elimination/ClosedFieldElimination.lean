import RationalAbc.Elimination.OneSlotCriterion
import RationalAbc.Elimination.IdealPowerDescent
import RationalAbc.Elimination.HomogeneousLiftLevelZero
import RationalAbc.Certificates.Construction

/-!
# Recovering a homogeneous form over an algebraically closed field

Project 11, P.M04806 and P.M00775. Original mathematics by Alpöge–Anonymous–Claude.
Use δ = 1 in level-zero reduction. Clearing denominators multiplies the
normalized weight by p^m, so the integral ideal-power estimate applies.
After descending to the ideal, divide the new bound by p^m again.
Project to the weight of a monomial with nonzero coefficient, then use
the homogeneous lift theorem. The final derivative costs at most r.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates
noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M00775 · line 83
def AlgebraicallyClosedElimination : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p], EliminationOver p K

-- Project 11 · P.M00775 · line 93
def ClosedFieldReduction : Prop := LevelZeroReduction → IdealPowerDescent → HomogeneousLiftFromLevelZero → AlgebraicallyClosedElimination

-- Project 11 · P.M04806 · lines 9–15
private theorem card_witt_coords (r n : ℕ) : Fintype.card (WittCoordIdx (constantDepth r n)) = r * n := by
  let e : WittCoordIdx (constantDepth r n) ≃ Fin r × Fin n :=
    { toFun := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

-- Project 11 · P.M04806 · lines 17–24
private theorem natural_weight_eq_scaled (p : ℕ) [Fact p.Prime] {r m : ℕ} (a : WittMultiIndex (constantDepth r (m + 1))) :
    (weight (fun v : WittCoordIdx (constantDepth r (m + 1)) => p ^ v.1.2) a : ℝ) = indexWeight p 1 a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, coordWeight, Pi.one_apply, one_mul, constantDepth]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

-- Project 11 · P.M04806 · lines 26–101
theorem elimination_over_algebraically_closed : ClosedFieldReduction := by
  intro reduceLevel descendPower low p _ K _ _ _ r m N Q γ hN hp hQ hγ hγN
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hsize : (r * m).factorial * (N + 1) ^ (r * m) ≤ p := by
    refine le_of_lt (lt_of_le_of_lt ?_ hp)
    unfold certificateDegreeBound
    have h1 : 1 ≤ (r * (m + 1) + 2) * N := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc (r * m).factorial * (N + 1) ^ (r * m) = 1 * ((r * m).factorial * (N + 1) ^ (r * m)) := (one_mul _).symm
      _ ≤ (r * (m + 1) + 2) * N * ((r * m).factorial * (N + 1) ^ (r * m)) := Nat.mul_le_mul_right _ h1
      _ = _ := by ring
  have hQN : Q ∈ weightAtMost p _ K 1 (N : ℕ) := mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 hγ a ha).le.trans hγN
  obtain ⟨ρ, R, hρ, hR, hRs, hpower, hweight⟩ :=
    reduceLevel p K r m Q N 1 (N + 1) hQ hQN Nat.one_pos hN (by rw [mul_one]) hsize
  set w : WittCoordIdx (constantDepth r (m + 1)) → ℕ := fun v => p ^ v.1.2 with hw
  set c : ℕ := N * (r * m).factorial * (N + 1) ^ (r * m) * p ^ m with hc
  have hscaled : NaturalWeightBound w R (c * ρ) := by
    intro a ha
    have h1 := mem_weightAtMost_iff.1 hweight a ha
    have h2 := natural_weight_eq_scaled p a
    have h3 : (weight w a : ℝ) ≤ ((c * ρ : ℕ) : ℝ) := by
      rw [h2, hc]
      push_cast at h1 ⊢
      nlinarith
    exact_mod_cast h3
  obtain ⟨G, hneG, hGsupp, hGideal, hGbound⟩ := descendPower p (WittCoordIdx (constantDepth r (m + 1))) K w _ _ R ρ c hρ hR hRs hpower hscaled
  have hdegree : ∀ a ∈ G.support, indexWeight p 1 a ≤ certificateDegreeBound r m N := by
    intro a ha
    have h1 : (weight w a : ℝ) ≤ (((Fintype.card (WittCoordIdx (constantDepth r (m + 1))) + 2) * c : ℕ) : ℝ) :=
      Nat.cast_le.2 (hGbound a ha)
    rw [natural_weight_eq_scaled p a, card_witt_coords, hc] at h1
    unfold certificateDegreeBound
    push_cast at h1 ⊢
    have h2 : indexWeight p 1 a * (p : ℝ) ^ m ≤
        ((r * (m + 1) + 2) * N * (r * m).factorial * (N + 1) ^ (r * m)) * (p : ℝ) ^ m := by
      linarith
    exact le_of_mul_le_mul_right h2 hp0
  obtain ⟨a₀, ha₀⟩ := MvPolynomial.support_nonempty.2 hneG
  set G' := weightComponent p _ K (indexWeight p 1 a₀) G with hG'
  have hcoeff : ∀ a, G'.coeff a = if indexWeight p 1 a = indexWeight p 1 a₀ then G.coeff a else 0 := fun a => by
    rw [hG', weightComponent, coeff_weightedHomogeneousComponent]
    rfl
  have hpart : G' ≠ 0 := by
    intro h
    have h1 : G'.coeff a₀ = G.coeff a₀ := by simp [hcoeff]
    rw [h] at h1
    exact MvPolynomial.mem_support_iff.1 ha₀ (by simpa using h1.symm)
  have hpartWeight : G' ∈ exactWeight p _ K 1 (indexWeight p 1 a₀) := by
    refine mem_exactWeight_iff.2 fun a ha => ?_
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    by_contra h
    exact this (by simp [h])
  have hsupp : G'.support ⊆ G.support := fun a ha => by
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    split_ifs at this
    · exact MvPolynomial.mem_support_iff.2 this
    · exact absurd rfl this
  have hpartSupp : G' ∈ supported K {v : WittCoordIdx (constantDepth r (m + 1)) | v.1.2 = 0} := by
    rw [MvPolynomial.mem_supported] at hGsupp ⊢
    intro v hv
    obtain ⟨d, hd, hvSupport⟩ := (mem_vars_iff_mem_support v).1 hv
    exact hGsupp ((mem_vars_iff_mem_support v).2 ⟨d, hsupp hd, hvSupport⟩)
  have hpartIdeal : G' ∈ derivativeIdeal p ((2 * (r * m) + 1) * (1 : ℕ)) Q := by
    have h := component_mem_span (δ := indexWeight p 1 a₀) hγ hGideal 1
    rw [mul_one] at h
    refine (Submodule.span_le (p := (derivativeIdeal p _ Q).restrictScalars K)).2 ?_ h
    rintro _ ⟨I, hI, A, -, rfl⟩
    exact Ideal.mul_mem_right _ _ (derivative_mem hI Q)
  obtain ⟨I, h, δ, hI, hh, hhom, hδ, hlift⟩ := low p K r m G' (indexWeight p 1 a₀) hpart hpartSupp hpartWeight
  refine ⟨h, δ, hh, hhom, ?_, ?_⟩
  · exact_mod_cast hδ.trans (hdegree a₀ ha₀)
  · rw [hlift]
    refine derivativeIdeal_mono ?_ Q (derivative_mem_derivativeIdeal hpartIdeal I)
    push_cast
    linarith

end RationalAbcReading.Elimination
