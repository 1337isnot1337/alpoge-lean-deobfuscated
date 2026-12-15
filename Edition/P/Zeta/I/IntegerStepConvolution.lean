/- Reading edition
Shows that for filtrations with integer steps, the supremum of meets defining their box
sum at c is unchanged when c is replaced by its ceiling. Box sums of integer-step
filtrations remain integer-step.
-/

module
public import P.Zeta.C.ControlledApproximationStability
public import P.Auxiliary.B.BoxSumAndMonotoneReparametrization

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IntegerStepFamilies

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

section Filtration2

variable {L : Type*} [CompleteValuedLattice L]

theorem iSup_inf_step_ceil (x y : Filtration2 L) (hx : ∀ a, x.step a = x.step (⌈a⌉ : ℤ))
    (hy : ∀ a, y.step a = y.step (⌈a⌉ : ℤ)) (c : ℝ) :
    (⨆ a, x.step a ⊓ y.step (c - a)) = ⨆ a, x.step a ⊓ y.step ((⌈c⌉ : ℤ) - a) := by
  apply le_antisymm
  · refine iSup_le fun a => le_iSup_of_le ((⌈a⌉ : ℤ) : ℝ) ?_
    rw [hx a]
    refine inf_le_inf_left _ ?_
    have h1 : y.step (c - a) ≤ y.step (c - (⌈a⌉ : ℤ)) := y.anti (by linarith [Int.le_ceil a])
    have h2 : y.step (c - (⌈a⌉ : ℤ)) = y.step ((⌈c⌉ : ℤ) - (⌈a⌉ : ℤ)) := by
      rw [hy (c - (⌈a⌉ : ℤ)), Int.ceil_sub_intCast]
      push_cast
      rfl
    exact h1.trans h2.le
  · exact iSup_le fun a => le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [Int.le_ceil c])))

theorem box_step_eq_discrete_conv (x y : Filtration2 L) (hx : ∀ a, x.step a = x.step (⌈a⌉ : ℤ))
    (hy : ∀ a, y.step a = y.step (⌈a⌉ : ℤ)) (c : ℝ) : (x ⊞₂ y).step c = (x ⊞₂ y).step (⌈c⌉ : ℤ) := by
  apply le_antisymm
  · rw [Filtration2.box_step_eq_iSup_int x y ((⌈c⌉ : ℤ) : ℝ)]
    refine le_iInf₂ fun c'' hCeilLt2 => ?_
    rcases lt_or_ge c'' c with h | h
    · rw [Filtration2.box_step_eq_iSup_int]
      exact iInf₂_le c'' h
    · have hc1 : ((⌈c⌉ : ℤ) : ℝ) < c + 1 := Int.ceil_lt_add_one c
      have hCeilLt2 : (c'' : ℝ) < (⌈c⌉ : ℤ) := hCeilLt2
      set c' : ℝ := (c + (((⌈c⌉ : ℤ) : ℝ) - 1)) / 2 with hDefC
      have hCPrimeLtC : c' < c := by rw [hDefC]; linarith
      have e1 : ⌈c'⌉ = ⌈c⌉ := by
        rw [Int.ceil_eq_iff]
        constructor
        · rw [hDefC]; linarith
        · rw [hDefC]; linarith [Int.le_ceil c]
      have e2 : ⌈c''⌉ = ⌈c⌉ := by
        rw [Int.ceil_eq_iff]
        exact ⟨by linarith, hCeilLt2.le⟩
      have f1 := iSup_inf_step_ceil x y hx hy c''
      have f2 := iSup_inf_step_ceil x y hx hy c'
      rw [e2] at f1
      rw [e1] at f2
      rw [f1, ← f2, Filtration2.box_step_eq_iSup_int]
      exact iInf₂_le c' hCPrimeLtC
  · exact (x ⊞₂ y).anti (Int.le_ceil c)

end Filtration2

variable {K : Type} [Field K] {M : FiniteRankModel K}

theorem is_integer_step_box {x y : M.F} {R R' : ℕ} (hx : LocalModels.IsIntegerStep x R) (hy : LocalModels.IsIntegerStep y R') :
    LocalModels.IsIntegerStep (x ⊞₂ y) (R + R') := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hYFinal⟩ := hy
  refine ⟨box_step_eq_discrete_conv x y hx1 hy1, ?_, ?_⟩
  · apply le_antisymm le_top
    rw [Filtration2.box_step_eq_iSup_int]
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (-(R : ℝ)) ?_
    have hCeilLt2 : c' < -((R + R' : ℕ) : ℝ) := hc'
    push_cast at hCeilLt2
    rw [hx2]
    refine le_inf le_rfl ?_
    rw [← hy2]
    exact y.anti (by linarith)
  · apply le_antisymm _ bot_le
    rw [Filtration2.box_step_eq_iSup_int]
    have hlt : ((R + R' : ℕ) : ℝ) + 1 / 2 < ((R + R' : ℕ) : ℝ) + 1 := by linarith
    have hmem : ((R + R' : ℕ) : ℝ) + 1 / 2 ∈ Set.Iio (((R + R' : ℕ) : ℝ) + 1) := hlt
    refine (iInf₂_le _ hmem).trans ?_
    refine iSup_le fun a => ?_
    push_cast
    rcases le_or_gt a R with ha | ha
    · refine inf_le_right.trans ?_
      rw [hy1]
      have hLtCeil : (R' : ℤ) < ⌈(R : ℝ) + R' + 1 / 2 - a⌉ := by
        rw [Int.lt_ceil]
        push_cast
        linarith
      rw [← hYFinal]
      refine y.anti ?_
      have : ((R' : ℤ) + 1 : ℤ) ≤ ⌈(R : ℝ) + R' + 1 / 2 - a⌉ := hLtCeil
      exact_mod_cast this
    · refine inf_le_left.trans ?_
      rw [hx1]
      have hLtCeil : (R : ℤ) < ⌈a⌉ := by
        rw [Int.lt_ceil]
        exact_mod_cast ha
      rw [← hx3]
      refine x.anti ?_
      have : ((R : ℤ) + 1 : ℤ) ≤ ⌈a⌉ := hLtCeil
      exact_mod_cast this

end ZetaTheory.IntegerStepFamilies
