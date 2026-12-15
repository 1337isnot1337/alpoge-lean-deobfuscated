import RationalAbc.LocalEstimate.EntropyAtoms
import RationalAbc.LocalEstimate.SlotTests

/-!
# Reading the entropy of the residue difference

Project 11, P.M67268:66–77, P.M14974:98–112. The error probability
is the mass outside the zero fibre of F − E. Count the fibres in
the coordinate experiment, apply the finite entropy estimate, then
bound the alphabet term by n log P ≤ n logCap.

The abstract model has an entropy function on arbitrary observables.
We only require that it read the finite Shannon sum on the residue
differences below. No independence of the two uniform maps is used.
-/

noncomputable section
open MeasureTheory
namespace RationalAbcReading.Preliminary.Selection
open ResidueSampling

/-- The Shannon entropy of the finite law uses natural logarithms. -/
def finiteEntropy (X : Experiment) {Γ : Type} [Fintype Γ] (Z : X.Ω → Γ) : ℝ :=
  ∑ i, Real.negMulLog (X.probability (fun ω => Z ω = i))

theorem finiteEntropy_difference {X : Experiment} (h : X = Coordinates.experiment)
    {Γ : Type} [Fintype Γ] [AddCommGroup Γ] (F E : X.Ω → Γ)
    (hF : X.uniform F) (hE : X.uniform E) {τ : ℝ}
    (miss : X.probability (fun ω => F ω ≠ E ω) ≤ τ) (small : τ ≤ 1 / 2) :
    finiteEntropy X (fun ω => F ω - E ω) ≤
      Real.binEntropy τ + τ * Real.log (Fintype.card Γ) := by
  subst X
  letI : MeasurableSpace Γ := ⊤
  let D := fun ω => F ω - E ω
  let fibre := fun i => {ω | D ω = i}
  have localD : Coordinates.IsLocal D := by
    obtain ⟨I, hf, he⟩ := Coordinates.common_support hF.1 hE.1
    exact ⟨I, fun _ _ eq => congrArg₂ (· - ·) (hf eq) (he eq)⟩
  have measurable (i : Γ) : MeasurableSet (fibre i) := by
    have single : MeasurableSet ({i} : Set Γ) := by trivial
    exact localD.measurable single
  have disjoint : Pairwise fun i j => Disjoint (fibre i) (fibre j) := by
    intro i j ne
    exact Set.disjoint_left.mpr fun _ hi hj => ne ((show D _ = i from hi).symm.trans hj)
  have union : (⋃ i, fibre i) = Set.univ := by ext ω; simp [fibre]
  have total : ∑ i, Coordinates.measure.real (fibre i) = 1 := by
    rw [← measureReal_iUnion_fintype disjoint measurable, union, probReal_univ]
  have atom : Coordinates.measure.real (fibre 0) +
      Coordinates.probability (fun ω => F ω ≠ E ω) = 1 := by
    have off : {ω | F ω ≠ E ω} = (fibre 0)ᶜ := by ext ω; simp [fibre, D, sub_eq_zero]
    rw [Coordinates.probability, off, measureReal_add_measureReal_compl (measurable 0), probReal_univ]
  exact entropy_from_zero (fun i => Coordinates.measure.real (fibre i))
    (fun _ => measureReal_nonneg) total atom measureReal_nonneg miss small

variable {A : ArithmeticData} {n : ℕ} {S : SizeWitness A n} {L : Levels.Geometry A}

/-- Calibration is only required on differences of uniform residues. -/
theorem differenceEntropy_of_finite (h : fromArithmetic A = Coordinates.experiment)
    (model : Levels.LocalModel L)
    (read : ∀ P ∈ S.primes, ∀ F E : A.Ω → ZMod ((P : ℕ) ^ n), A.uniform F → A.uniform E →
      (model.fibre P).entropy (fun ω => F ω - E ω) =
        finiteEntropy (fromArithmetic A) (fun ω => F ω - E ω)) :
    DifferenceEntropy S model := by
  intro P hp F E hF hE τ miss small
  rw [read P hp F E hF hE]
  have bound := finiteEntropy_difference h F E hF hE miss small
  rw [ZMod.card, Nat.cast_pow, Real.log_pow] at bound
  have nn : 0 ≤ τ := by
    have pos : ∀ B : (fromArithmetic A).Ω → Prop, 0 ≤ (fromArithmetic A).probability B := by
      rw [h]
      exact fun _ => measureReal_nonneg
    exact (pos (fun ω => F ω ≠ E ω)).trans miss
  exact bound.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (S.prime_bounds P hp).2
      (Nat.cast_nonneg n)) nn))

end RationalAbcReading.Preliminary.Selection
