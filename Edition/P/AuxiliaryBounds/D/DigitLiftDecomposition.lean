/- Reading edition
Builds an equivalence ZMod(pⁿ⁺¹) ≃ ZMod(pⁿ) × ZMod p using the top digit. Shows
truncations of decreasing profiles stay decreasing and shears preserve nondegeneracy.
Relates digit sums across consecutive precisions.
-/

module
public import P.AuxiliaryBounds.T.TopDigitShearMidpointConstruction
public import P.AuxiliaryBounds.L.LayeredDigitSumNormBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone ZeroEstimates.ProfileSteps ZeroEstimates.LogIntegration

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (system : Scheme2 D)

namespace DigitLifting2

variable {n : ℕ} {firstCoord secondCoord : SampleDomain → ZMod (p ^ n)}

theorem eq_of_reduction_and_top_digit_eq {x y : ZMod (p ^ (n + 1))}
    (h1 : ((x.val : ℕ) : ZMod (p ^ n)) = ((y.val : ℕ) : ZMod (p ^ n))) (h2 : topDigit p n x = topDigit p n y) :
    x = y := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne'⟩
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  unfold topDigit at h2
  rw [ZMod.natCast_eq_natCast_iff'] at h2
  have hlt : ∀ z : ZMod (p ^ (n + 1)), z.val / p ^ n < p := fun z => by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hp n), mul_comm, ← pow_succ]
    exact ZMod.val_lt z
  rw [Nat.mod_eq_of_lt (hlt x), Nat.mod_eq_of_lt (hlt y)] at h2
  apply ZMod.val_injective
  rw [← Nat.mod_add_div x.val (p ^ n), ← Nat.mod_add_div y.val (p ^ n), h1, h2]

def zmodSuccEquiv (p n : ℕ) [Fact p.Prime] : ZMod (p ^ (n + 1)) ≃ ZMod (p ^ n) × ZMod p :=
  Equiv.ofBijective (fun x => (((x.val : ℕ) : ZMod (p ^ n)), topDigit p n x))
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y h => eq_of_reduction_and_top_digit_eq (Prod.mk.inj h).1 (Prod.mk.inj h).2, by
        simp [ZMod.card, pow_succ]⟩)

omit [W.IsDense] in
theorem isDecreasing_truncate_sub_one {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile (n + 1) a) :
    IsDecreasingProfile n (fun i μ => if i < n then a i μ - 1 else 0) := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · by_cases hm : m < n
    · simp only [hm, ↓reduceIte]
      exact (ha.1 m).sub measurable_const
    · simp only [hm, ↓reduceIte]
      exact measurable_const
  · dsimp only
    split_ifs
    · exact le_trans tsub_le_self (hB m μ)
    · exact zero_le
  · dsimp only
    split_ifs with h1 h2
    · exact tsub_le_tsub_right (ha.2.2.1 m μ) 1
    · exact absurd (by omega) h2
    · exact zero_le
    · exact le_refl _
  · funext μ
    simp only [show ¬ m < n by omega, ↓reduceIte, Pi.zero_apply]

omit [W.IsDense] in
theorem isDecreasing_truncate {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile (n + 1) a) :
    IsDecreasingProfile n (fun i μ => if i < n then a i μ else 0) := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · by_cases hm : m < n
    · simp only [hm, ↓reduceIte]
      exact ha.1 m
    · simp only [hm, ↓reduceIte]
      exact measurable_const
  · dsimp only
    split_ifs
    · exact hB m μ
    · exact zero_le
  · dsimp only
    split_ifs with h1 h2
    · exact ha.2.2.1 m μ
    · exact absurd (by omega) h2
    · exact zero_le
    · exact le_refl _
  · funext μ
    simp only [show ¬ m < n by omega, ↓reduceIte, Pi.zero_apply]

omit [W.IsDense] in
theorem isDecreasing_prefix (j : ℕ) : IsDecreasingProfile j (prefixProfile j 1) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [prefixProfile]
    split_ifs
    · exact measurable_const
    · exact measurable_const
  · simp only [prefixProfile]
    split_ifs <;> simp
  · simp only [prefixProfile]
    split_ifs with h1 h2 <;> simp
    omega
  · simp only [prefixProfile]
    simp only [show ¬ m < j by omega, ↓reduceIte]

omit [W.IsDense] in
theorem nondegenerate_shear3 {Γ : Type} [Fintype Γ] {Z : SampleDomain → Γ} (hU : Uniform2 fun o => ((firstCoord o, secondCoord o), Z o))
    (c : ZMod (p ^ n)) : Uniform2 (pair2 (pair2 (fun o => firstCoord o + c * secondCoord o) secondCoord) Z) := by
  let e : (ZMod (p ^ n) × ZMod (p ^ n)) × Γ ≃ (ZMod (p ^ n) × ZMod (p ^ n)) × Γ :=
    { toFun := fun q => ((q.1.1 + c * q.1.2, q.1.2), q.2)
      invFun := fun q => ((q.1.1 - c * q.1.2, q.1.2), q.2)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  exact Locality.nondegenerate_comp_equiv hU e

theorem digit_sum_lift_eq (hW : StandardWindowConventions) {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile (n + 1) a) (hc : IsDecreasingProfile n c)
    (hOneLeA7 : ∀ i ≤ n, ∀ μ ∈ admissibleInterval p, 1 ≤ a i μ) (han : ∀ μ ∈ admissibleInterval p, a n μ ≤ 1)
    {ρ : Type} [Fintype ρ] [DecidableEq ρ] {F₁ F₂ : SampleDomain → ZMod (p ^ (n + 1))} {Q : SampleDomain → ρ}
    {primaryForm coarse : SampleDomain → ZMod (p ^ n)} (hF₁ : Uniform2 F₁) (hF₂ : Uniform2 F₂)
    (hr₁ : ∀ o, (((F₁ o).val : ℕ) : ZMod (p ^ n)) = primaryForm o) (hr₂ : ∀ o, (((F₂ o).val : ℕ) : ZMod (p ^ n)) = coarse o)
    (hU : Uniform2 (pair2 (pair2 primaryForm coarse) fun o => (topDigit p n (F₁ o), Q o))) :
    (layeredDigitSum system n (fun i μ => if i < n then a i μ else 0) primaryForm ⊞₂ layeredDigitSum system n c coarse) ⊞₂
        partitionValue W (fun o => (topDigit p n (F₁ o), Q o)) =
      (layeredDigitSum system (n + 1) a F₁ ⊞₂ layeredDigitSum system (n + 1) c F₂) ⊞₂ partitionValue W Q := by
  set top : SampleDomain → ZMod p := fun o => topDigit p n (F₁ o) with htop
  obtain ⟨hLE, hZNondeg, hIndependence⟩ := nondegenerate_pair_iff.1 hU
  obtain ⟨hNondegL, hNondegR, hPairIndep⟩ := nondegenerate_pair_iff.1 hLE
  obtain ⟨hTopNondeg, hQNondeg, hTopQIndep⟩ := nondegenerate_pair_iff.1 (show Uniform2 (pair2 top Q) from hZNondeg)
  have fL : determinedBy primaryForm (pair2 primaryForm coarse) := fun ω ω' h => by
    simp only [pair2, Prod.mk.injEq] at h
    exact h.1
  have hSecondDetermined : determinedBy coarse (pair2 primaryForm coarse) := fun ω ω' h => by
    simp only [pair2, Prod.mk.injEq] at h
    exact h.2
  have hTopDetermined : determinedBy top (pair2 top Q) := fun ω ω' h => by
    simp only [pair2, Prod.mk.injEq] at h
    exact h.1
  have hQDetermined : determinedBy Q (pair2 top Q) := fun ω ω' h => by
    simp only [pair2, Prod.mk.injEq] at h
    exact h.2
  have hPairsIndep : Indep (pair2 primaryForm coarse) (pair2 top Q) := hIndependence
  have hLeftTopIndep : Indep primaryForm top := hPairsIndep.mono fL hTopDetermined
  have hTopPairIndep : Indep top (pair2 primaryForm coarse) := hPairsIndep.symm.mono hTopDetermined (Locality.factors_through_self _)
  set b : ℕ → ℝ → ℝ≥0 := fun i μ => if i < n then a i μ - 1 else 0 with hbDef
  have hb : IsDecreasingProfile n b := isDecreasing_truncate_sub_one ha
  have hb1 : IsDecreasingProfile (n + 1) b := ⟨hb.1, hb.2.1, hb.2.2.1, fun m hm => hb.2.2.2 m (by omega)⟩
  have hA : layeredDigitSum system (n + 1) a F₁ = layeredDigitSum system n b primaryForm ⊞₂ partitionValue W F₁ := by
    rw [layered_digit_sum_congr_on_window system (b := b + prefixProfile (n + 1) 1) (fun i μ hμ => ?_), weighted_sum_add system hb1 (isDecreasing_prefix _) hF₁,
      layered_digit_sum_unit_step system hW le_rfl hF₁, (layered_digit_sum_truncate system hb (Nat.le_succ n) hF₁).2]
    · have e1 : reduce2 p n ∘ F₁ = primaryForm := funext fun o => hr₁ o
      have e2 : reduce2 p (n + 1) ∘ F₁ = F₁ := funext fun o => reduce_self _
      rw [e1, e2]
    · simp only [Pi.add_apply, hbDef, prefixProfile]
      rcases lt_trichotomy i n with hi | rfl | hi
      · simp only [hi, show i < n + 1 by omega, ↓reduceIte, Pi.one_apply]
        exact (tsub_add_cancel_of_le (hOneLeA7 i hi.le μ hμ)).symm
      · simp only [lt_irrefl, Nat.lt_succ_self, ↓reduceIte, Pi.one_apply, zero_add]
        exact le_antisymm (han μ hμ) (hOneLeA7 _ le_rfl μ hμ)
      · simp only [show ¬ i < n by omega, show ¬ i < n + 1 by omega, ↓reduceIte, ha.2.2.2 i (by omega)]
        simp
  have hX : layeredDigitSum system n (fun i μ => if i < n then a i μ else 0) primaryForm = layeredDigitSum system n b primaryForm ⊞₂ partitionValue W primaryForm := by
    rw [layered_digit_sum_congr_on_window system (b := b + prefixProfile n 1) (fun i μ hμ => ?_), weighted_sum_add system hb (isDecreasing_prefix _) hNondegL,
      layered_digit_sum_unit_step system hW le_rfl hNondegL]
    · have e2 : reduce2 p n ∘ primaryForm = primaryForm := funext fun o => reduce_self _
      rw [e2]
    · simp only [Pi.add_apply, hbDef, prefixProfile]
      by_cases hi : i < n
      · simp only [hi, ↓reduceIte, Pi.one_apply]
        exact (tsub_add_cancel_of_le (hOneLeA7 i hi.le μ hμ)).symm
      · simp only [hi, ↓reduceIte, Pi.zero_apply, add_zero]
  have hC : layeredDigitSum system (n + 1) c F₂ = layeredDigitSum system n c coarse := by
    rw [(layered_digit_sum_truncate system hc (Nat.le_succ n) hF₂).2]
    congr 1
    exact funext fun o => hr₂ o
  have hFE : partitionValue W F₁ = partitionValue W primaryForm ⊞₂ partitionValue W top := by
    rw [← (partitionElement_pair_of_indep hLeftTopIndep).1]
    apply partitionElement_eq_of_refines
    · intro ω ω' h
      simp only [pair2, Prod.mk.injEq] at h
      exact eq_of_reduction_and_top_digit_eq (by rw [hr₁, hr₁, h.1]) h.2
    · intro ω ω' h
      simp only [pair2, Prod.mk.injEq, htop]
      exact ⟨by rw [← hr₁ ω, ← hr₁ ω', h], by rw [h]⟩
  have hPartitionPairEq : partitionValue W (fun o => (topDigit p n (F₁ o), Q o)) = partitionValue W top ⊞₂ partitionValue W Q := (partitionElement_pair_of_indep hTopQIndep).1
  have hGeneratorB := (system.generator_cone_flat_polar_and_fixed hNondegL).2 _ (layered_digit_sum_mem_cone system hb (E := primaryForm))
  have hGeneratorA := (system.generator_cone_flat_polar_and_fixed hNondegL).2 _ (layered_digit_sum_mem_cone system (isDecreasing_truncate ha) (E := primaryForm))
  have hGeneratorC := (system.generator_cone_flat_polar_and_fixed hNondegR).2 _ (layered_digit_sum_mem_cone system hc (E := coarse))
  set X := layeredDigitSum system n (fun i μ => if i < n then a i μ else 0) primaryForm with hXDef5
  set B := layeredDigitSum system n b primaryForm with hSumEq17
  set C := layeredDigitSum system n c coarse with hCEq
  have s1 : B ⊞₂ (partitionValue W primaryForm ⊞₂ partitionValue W top) = partitionValue W top ⊞₂ X := by
    calc B ⊞₂ (partitionValue W primaryForm ⊞₂ partitionValue W top) = (partitionValue W top ⊞₂ partitionValue W primaryForm) ⊞₂ B := by
          rw [box_comm (partitionValue W primaryForm) (partitionValue W top), box_comm B]
      _ = partitionValue W top ⊞₂ (partitionValue W primaryForm ⊞₂ B) :=
          (dist_box_and_assoc_of_indep hLeftTopIndep.symm (polar_partitionElement hTopNondeg.1) (partitionElement_fixedByStabilizer hTopNondeg.1) (partitionElement_fixedByStabilizer hNondegL.1) hGeneratorB.2).2.symm
      _ = partitionValue W top ⊞₂ X := by rw [box_comm (partitionValue W primaryForm) B, hX]
  have s2 : (partitionValue W top ⊞₂ X) ⊞₂ C = partitionValue W top ⊞₂ (X ⊞₂ C) :=
    (dist_box_and_assoc_of_indep hTopPairIndep (polar_partitionElement hTopNondeg.1) (partitionElement_fixedByStabilizer hTopNondeg.1) (hGeneratorA.2.mono fL) (hGeneratorC.2.mono hSecondDetermined)).2.symm
  have hSumSpec : InFixedPolar (X ⊞₂ C) := (invariantPart_and_polar_box_of_indep hPairIndep hGeneratorA.1 hGeneratorA.2 hGeneratorC.2).2 hGeneratorC.1
  have hSumFixed : Invariant2 (pair2 primaryForm coarse) (X ⊞₂ C) := fun g hg => by
    rw [smul_box2, hGeneratorA.2.mono fL g hg, hGeneratorC.2.mono hSecondDetermined g hg]
  have hSumAssoc : (X ⊞₂ C) ⊞₂ (partitionValue W top ⊞₂ partitionValue W Q) = ((X ⊞₂ C) ⊞₂ partitionValue W top) ⊞₂ partitionValue W Q :=
    (dist_box_and_assoc_of_indep hPairsIndep hSumSpec hSumFixed ((partitionElement_fixedByStabilizer hTopNondeg.1).mono hTopDetermined) ((partitionElement_fixedByStabilizer hQNondeg.1).mono hQDetermined)).2
  rw [hC, hA, hFE, hPartitionPairEq, hSumAssoc, box_comm (X ⊞₂ C) (partitionValue W top), ← s2, ← s1]


end DigitLifting2

end ZeroEstimates
