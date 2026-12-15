/- Reading edition
Indexes lines of the projective plane over a prime field, shows incidence maps are
injective with each line counted p+1 times, and builds invertible chart matrices
separating distinct points for an eventual dimension bound.
-/

module
public import P.PrimeCoordinates.T.TernaryJetInterpolation
public import P.PrimeCoordinates.C.ChartIntersectionCodimensionDeficits

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
namespace ConePoints
open MetricCone CompleteCATZeroSpace LocalModels SubmoduleModel.Sub FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

abbrev ProjectiveLineIndex : Type := Option (OnePoint (ZMod p) × ZMod p)
abbrev RationalPoint2 : Type := OnePoint (ZMod p) ⊕ ZMod p × ZMod p

variable {p}
def incidentLine : RationalPoint2 p → OnePoint (ZMod p) → ProjectiveLineIndex p
  | .inl j, t => t.elim none fun a => some (j, a)
  | .inr x, t => t.elim (some (OnePoint.infty, x.2)) fun s => some (s, x.1 + s * x.2)

theorem incident_line_injective (x : RationalPoint2 p) : Function.Injective (incidentLine x) := by
  intro t t' h
  rcases x with j | ⟨a, b⟩ <;> induction t using OnePoint.rec <;> induction t' using OnePoint.rec <;>
    simp_all [incidentLine]

private theorem sum_one_point {β : Type} [AddCommMonoid β] (g : OnePoint (ZMod p) → β) :
    ∑ t, g t = g OnePoint.infty + ∑ a : ZMod p, g a := Fintype.sum_option g

theorem sum_incident_lines (f : ProjectiveLineIndex p → ℝ) : ∑ x, ∑ t, f (incidentLine x t) = (p + 1) * ∑ l, f l := by
  have shift : ∀ s b : ZMod p, ∑ a : ZMod p, f (some ((s : OnePoint (ZMod p)), a + s * b)) =
      ∑ c : ZMod p, f (some ((s : OnePoint (ZMod p)), c)) := fun s b =>
    Fintype.sum_equiv (Equiv.addRight (s * b)) _ _ fun _ => rfl
  have off : ∑ a : ZMod p, ∑ b : ZMod p, ∑ s : ZMod p, f (some ((s : OnePoint (ZMod p)), a + s * b)) =
      p * ∑ s : ZMod p, ∑ c : ZMod p, f (some ((s : OnePoint (ZMod p)), c)) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun b _ => Finset.sum_comm]
    simp only [shift, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, sum_one_point, incidentLine,
    OnePoint.elim_infty, OnePoint.elim_some]
  simp only [Finset.sum_add_distrib, off, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

variable (K) in
def lineChartMatrix (l : ProjectiveLineIndex p) : Matrix (Fin 3) (Fin 3) K := l.elim 1 fun x => lineChartMatrix2 p x.1 x.2

theorem line_chart_det_ne_zero (l : ProjectiveLineIndex p) : (lineChartMatrix K l).det ≠ 0 := by
  rcases l with _ | ⟨j, a⟩
  · simp [lineChartMatrix]
  · induction j using OnePoint.rec <;> simp [lineChartMatrix, lineChartMatrix2, Matrix.det_fin_three]

variable (K) in
def eventual_base_mem : RationalPoint2 p → Matrix (Fin 3) (Fin 3) K
  | .inl j => j.elim !![0, -1, 0; 0, 0, 1; 1, 0, 0] fun s => !![0, -1, 0; 1, 0, -algebraMap _ K s; 0, 0, 1]
  | .inr x => !![0, 0, 1; 1, 0, -algebraMap _ K x.1; 0, -1, -algebraMap _ K x.2]

theorem point_chart_det_ne_zero (x : RationalPoint2 p) : (eventual_base_mem K x).det ≠ 0 := by
  rcases x with j | ⟨a, b⟩ <;> [induction j using OnePoint.rec; skip] <;> simp [eventual_base_mem, Matrix.det_fin_three]

theorem incident_line_chart_row (x : RationalPoint2 p) (t : OnePoint (ZMod p)) : ∃ c : K, Matrix.vecMul (lineChartMatrix K (incidentLine x t) 0) (eventual_base_mem K x) =
    ![c * chartMatrix (embed2 p t) 0 0, c * chartMatrix (embed2 p t) 0 1, 0] := by
  rcases x with j | ⟨a, b⟩ <;> [induction j using OnePoint.rec <;> induction t using OnePoint.rec;
      induction t using OnePoint.rec] <;>
    first
    | (refine ⟨-1, ?_⟩; ext i; fin_cases i <;> simp [incidentLine, lineChartMatrix, lineChartMatrix2, eventual_base_mem, chartMatrix, embed2, Matrix.vecMul,
        dotProduct, Fin.sum_univ_three]; done)
    | (refine ⟨1, ?_⟩; ext i; fin_cases i <;> simp [incidentLine, lineChartMatrix, lineChartMatrix2, eventual_base_mem, chartMatrix, embed2, Matrix.vecMul,
        dotProduct, Fin.sum_univ_three])

theorem exists_separator_of_minor_ne_zero {H H' : Matrix (Fin 3) (Fin 3) K} (h : ∃ i j, H i 2 * H' j 2 ≠ H j 2 * H' i 2) :
    ∃ l, Matrix.vecMul l H 2 = 1 ∧ Matrix.vecMul l H' 2 = 0 := by
  obtain ⟨i, j, hij⟩ := h
  set D := H i 2 * H' j 2 - H j 2 * H' i 2
  have hD : D ≠ 0 := sub_ne_zero.2 hij
  have ev : ∀ G : Matrix (Fin 3) (Fin 3) K,
      Matrix.vecMul (fun k => ((if k = i then H' j 2 else 0) - (if k = j then H' i 2 else 0)) / D) G 2 =
        (G i 2 * H' j 2 - G j 2 * H' i 2) / D := fun G => by
    simp only [Matrix.vecMul, dotProduct, div_mul_eq_mul_div, sub_mul, ite_mul, zero_mul, ← Finset.sum_div,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  refine ⟨_, (ev H).trans (div_self hD), (ev H').trans ?_⟩
  rw [mul_comm (H' i 2), sub_self, zero_div]

theorem exists_point_chart_separator (x y : RationalPoint2 p) (h : x ≠ y) :
    ∃ l, Matrix.vecMul l (eventual_base_mem K x) 2 = 1 ∧ Matrix.vecMul l (eventual_base_mem K y) 2 = 0 := by
  apply exists_separator_of_minor_ne_zero
  have inj := (algebraMap (ZMod p) K).injective
  rcases x with j | ⟨a, b⟩ <;> rcases y with j' | ⟨a', b'⟩
  · induction j using OnePoint.rec <;> induction j' using OnePoint.rec
    · exact absurd rfl h
    iterate 2 exact ⟨1, 2, by simp [eventual_base_mem]⟩
    rename_i s' s
    have hs : s ≠ s' := fun e => h (by rw [e])
    exact ⟨1, 2, by simp [eventual_base_mem, inj.eq_iff, hs.symm]⟩
  · induction j using OnePoint.rec
    exacts [⟨0, 1, by simp [eventual_base_mem]⟩, ⟨0, 2, by simp [eventual_base_mem]⟩]
  · induction j' using OnePoint.rec
    exacts [⟨0, 1, by simp [eventual_base_mem]⟩, ⟨0, 2, by simp [eventual_base_mem]⟩]
  · by_cases ha : a = a'
    · subst ha
      have hb : b ≠ b' := fun e => h (by rw [e])
      exact ⟨0, 2, by simp [eventual_base_mem, inj.eq_iff, hb.symm]⟩
    · exact ⟨0, 1, by simp [eventual_base_mem, inj.eq_iff, Ne.symm ha]⟩

theorem model_integral_pos [Infinite K] {z : ProjectiveLineIndex p → M.F} {R : ℕ} (hz : ∀ l, IsIntegerStep (z l) R) : ∀ᶠ n : ℕ in Filter.atTop,
    ((n + 2).choose 2 : ℕ) * M.mass2 - (n + 1) * ∑ l, linearMomentDeficit (z l) R - p * ∑ l, quadraticMomentDeficit (z l) R +
      ∑ x, quadraticMomentDeficit (truncatedSupportFiber (primeFieldProjectivePoints p K) (extendProjectiveFamily p fun t => z (incidentLine x t)) R OnePoint.infty) ((p + 1) * R) ≤
    size2 (⨅ l, transformedStepSubmodule (lineChartMatrix K l) (z l) R n : M.Sub (WittMultiIndex n)) := by
  classical
  set q := 2 * ((p + 1) * R)
  filter_upwards [Filter.eventually_ge_atTop ((Fintype.card (RationalPoint2 p) - 1) * (q * q) + q),
    Filter.eventually_ge_atTop (2 * R)] with n hn hn2
  obtain ⟨S, hS⟩ := exists_dual_jet_matrices (H := eventual_base_mem K) (fun x => point_chart_det_ne_zero x) (fun x y h => exists_point_chart_separator x y h) q hn
  have loc := sum_intersection_defects_le (M := M) (fun l => transformedStepSubmodule (lineChartMatrix K l) (z l) R n) incidentLine incident_line_injective
    (fun x => monomialJetMatrix (eventual_base_mem K x) q n) S hS (fun x t => transformedChartSubmodule (chartMatrix (embed2 p t)) (z (incidentLine x t)) R q)
    fun x t => by
      obtain ⟨c, hc⟩ := incident_line_chart_row (K := K) x t
      exact map_monomialJetMatrix_le_jet_blocks (by rw [det_chartMatrix]; exact one_ne_zero) hc _ R q n
  rw [Finset.sum_congr rfl fun x _ => prime_field_chart_codim_defect (fun t => hz (incidentLine x t)) le_rfl,
    Finset.sum_sub_distrib, sum_incident_lines fun l => quadraticMomentDeficit (z l) R] at loc
  have col : ∀ l, codim2 (transformedStepSubmodule (lineChartMatrix K l) (z l) R n) = (n + 1) * linearMomentDeficit (z l) R - quadraticMomentDeficit (z l) R :=
    fun l => codim_symPow_integer_steps (line_chart_det_ne_zero l) (hz l) (by omega)
  simp only [col, Finset.sum_sub_distrib, ← Finset.mul_sum] at loc
  unfold codim2 at loc
  rw [dim_top, card_multiIndex_eq_choose] at loc
  linarith

end ConePoints
end AuxiliaryTheory.PrimeCoordinates
