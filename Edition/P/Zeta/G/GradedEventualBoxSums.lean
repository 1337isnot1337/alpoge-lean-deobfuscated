/- Reading edition
Provides scaling and zero cancellation lemmas and shows nonnegative box sums of lattice
generators at chosen levels are eventually bounded in every graded representation.
-/

module
public import P.Zeta.B.BinomialShellPointDefinitions
public import P.CoordinateModels.C.CoordinateGradingsAndEquivariance
public import P.Zeta.I.IndicatorVectorsLevelCompatibility

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ProjectiveLineShells.GradedEventualSums

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone

variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ)

theorem cancels_on_steps_zero2 (N : GradingRep Ω) : N.CancelsOnSteps 0 := (N.of_equiv2.compatible_iff_inner_add_eq_zero 0).2 (by simp)

theorem bound_at_smul {N : GradingRep Ω} {D : ℕ} {c : ℝ} {y : Ω.F} (h : N.PrimeFiltrationFamily p D c y) (hc : 0 ≤ c) (a : ℝ≥0) :
    N.PrimeFiltrationFamily p D (a * c) (a • y) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using GradingRep.PrimeFiltrationFamily.of_cancels (N := N) (p := p) (D := D) (cancels_on_steps_zero2 N)
  · intro f hf hper b
    have h1 := h f hf hper (b / a)
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have e : (b - (a : ℝ) * c / (p : ℝ) ^ D) / a = b / a - c / (p : ℝ) ^ D := by
      field_simp
    rw [Filtration2.smul_step_of_ne_zero ha, Filtration2.smul_step_of_ne_zero ha, e]
    exact h1

theorem eventual_family_smul {N : GradingRep Ω} {ι : Type} {y : ℕ → ι → Ω.F} (h : PrimeEventualFamily N p y) (a : ℝ≥0) :
    PrimeEventualFamily N p fun D i => a • y D i := by
  obtain ⟨c, hc⟩ := h
  exact ⟨a * max c 0, hc.mono fun D hD i => bound_at_smul ((hD i).mono (le_max_left _ _)) (le_max_right _ _) a⟩

theorem primeEventual_of_box_sum (k : ℕ →₀ ℤ) {ι : Type} [Fintype ι] (w : ι → LevelVector p m) (j : ι → ℕ) (a : ι → ℝ≥0) :
    PrimeEventualFamily (X.leftComponent k) p fun _ (_ : Unit) => coneSum Finset.univ fun i => a i • X.ζ (linearCombo (w i) (j i)) := by
  have hi : ∀ i, PrimeEventualFamily (X.leftComponent k) p fun _ (_ : Unit) => a i • X.ζ (linearCombo (w i) (j i)) := fun i =>
    eventual_family_smul (LevelCompatibility.primeEventual_of_basis_element X k (w i) (j i)) (a i)
  unfold coneSum
  generalize (Finset.univ : Finset ι).toList = l
  induction l with
  | nil => exact PrimeEventualFamily.of_cancels fun _ _ => cancels_on_steps_zero2 _
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (hi i).box ih

end ZetaTheory.ProjectiveLineShells.GradedEventualSums
