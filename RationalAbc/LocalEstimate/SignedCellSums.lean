import RationalAbc.LocalEstimate.BlockTwist

/-!
# Reading weighted sums on the signed cell lattice

Archive P.M73559:232–258,274–291. For each block, `SignedCells`
identifies the upper rays of the two coordinates and their negatives
with filtration steps. Both coordinates have square-integrable
representatives. Adding and scaling them recovers the untwisted
sums for nonnegative weights before choosing a Gaussian model.
-/

noncomputable section
open MeasureTheory
open scoped NNReal RationalAbcReading.Lifts.MetricCone
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.BlockImages.SignedCells
open Sampling

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeModel p} {n : ℕ}
  {ζ : ResidueGeometry.ResidueFamily W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ}
  {E : σ × Bool → Sample → ZMod (p ^ n)} {b : BlockImages ζ κ j E}
  {C : MeasureLattice (PairSample σ) (W.M.Sub Unit)} (h : b.SignedCells C)
include h

theorem first_rep (β : σ) : ∃ f : Lp ℝ 2 C.ν,
    (f =ᵐ[C.ν] fun ω => (ω β).1) ∧ C.levelFiltration f = (b.first β 0).up ∧
    C.levelFiltration (-f) = (b.first β 0).down :=
  CellConstruction.exists_Lp_of_cell_eq_steps C (g := fun ω => (ω β).1) (by fun_prop)
    (fun a => ⟨h.first_up β a, h.first_down β a⟩)

theorem second_rep (β : σ) : ∃ f : Lp ℝ 2 C.ν,
    (f =ᵐ[C.ν] fun ω => (ω β).2) ∧ C.levelFiltration f = (b.second β).up ∧
    C.levelFiltration (-f) = (b.second β).down :=
  CellConstruction.exists_Lp_of_cell_eq_steps C (g := fun ω => (ω β).2) (by fun_prop)
    (fun a => ⟨h.second_up β a, h.second_down β a⟩)

theorem sum_rays (β : σ) (a : ℝ) :
    C.cell {ω | a ≤ pairSum ω β} = ((b.first β 0).up ⊞₂ (b.second β).up).step a ∧
    C.cell {ω | a ≤ -pairSum ω β} = ((b.first β 0).down ⊞₂ (b.second β).down).step a := by
  obtain ⟨f, ef, fu, fd⟩ := h.first_rep β
  obtain ⟨g, eg, gu, gd⟩ := h.second_rep β
  have meas : Measurable fun ω : PairSample σ => pairSum ω β := (measurable_pi_apply β).comp measurable_pairSum
  have e : ⇑(f + g) =ᵐ[C.ν] fun ω => pairSum ω β := (Lp.coeFn_add _ _).trans (ef.add eg)
  constructor
  · rw [← C.step_levelFiltration _ meas e, C.levelFiltration_add, fu, gu]
  · rw [← C.step_levelFiltration _ meas.fun_neg ((Lp.coeFn_neg _).trans e.neg),
      neg_add, C.levelFiltration_add, fd, gd]

theorem zero_eq_cell (s t : σ → ℝ≥0) (c : ℝ) :
    (twistedFiltration ζ j E 0 s t).step c = C.cell {ω | c ≤ weightedSum s t ω} := by
  let P (s t : σ → ℝ≥0) : Prop := ∃ f : Lp ℝ 2 C.ν,
    f =ᵐ[C.ν] weightedSum s t ∧ C.levelFiltration f = twistedFiltration ζ j E 0 s t
  have zero : P 0 0 := ⟨0, (Lp.coeFn_zero ..).trans (.of_forall fun ω => by simp [weightedSum]),
    C.levelFiltration_zero.trans (b.twist_zero 0).symm⟩
  have add {s t u v : σ → ℝ≥0} : P s t → P u v → P (s + u) (t + v) := by
    rintro ⟨f, ef, hf⟩ ⟨g, eg, hg⟩
    refine ⟨f + g, ((Lp.coeFn_add _ _).trans (ef.add eg)).trans (.of_forall fun ω => ?_), ?_⟩
    · simp only [weightedSum, Pi.add_apply, NNReal.coe_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun β _ => by ring
    · rw [C.levelFiltration_add, hf, hg, b.twist_add]
  have left : P s 0 := by
    induction s using Pi.single_induction with
    | zero => exact zero
    | add _ _ p q => simpa only [add_zero] using add p q
    | single β d =>
      obtain ⟨f, ef, hf, _⟩ := h.first_rep β
      refine ⟨(d : ℝ) • f, ?_, ?_⟩
      · filter_upwards [Lp.coeFn_smul (d : ℝ) f, ef] with ω e e'
        simp [e, e', weightedSum, Pi.single_apply, apply_ite NNReal.toReal]
      · have eq := b.twist_smul 0 d (Pi.single β 1) 0
        rw [← Pi.single_smul, smul_eq_mul, mul_one, smul_zero, b.twist_first, Pi.zero_apply, Int.cast_zero] at eq
        rw [C.levelFiltration_smul, hf, eq]
  have right : P 0 t := by
    induction t using Pi.single_induction with
    | zero => exact zero
    | add _ _ p q => simpa only [add_zero] using add p q
    | single β d =>
      obtain ⟨g, eg, hg, _⟩ := h.second_rep β
      refine ⟨(d : ℝ) • g, ?_, ?_⟩
      · filter_upwards [Lp.coeFn_smul (d : ℝ) g, eg] with ω e e'
        simp [e, e', weightedSum, Pi.single_apply, apply_ite NNReal.toReal]
      · have eq := b.twist_smul 0 d 0 (Pi.single β 1)
        rw [← Pi.single_smul, smul_eq_mul, mul_one, smul_zero, b.twist_second] at eq
        rw [C.levelFiltration_smul, hg, eq]
  obtain ⟨f, ef, hf⟩ : P s t := by simpa only [add_zero, zero_add] using add left right
  have meas : Measurable (weightedSum s t) := by unfold weightedSum; fun_prop
  rw [← hf, C.step_levelFiltration _ meas ef]

end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.BlockImages.SignedCells
