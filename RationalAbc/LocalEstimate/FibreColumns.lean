import RationalAbc.LocalEstimate.FibrePolynomials
import RationalAbc.LocalEstimate.AxisError
import RationalAbc.LocalEstimate.WindowShift
import RationalAbc.LocalEstimate.JetPullback

/-!
# From clipped columns to the three jet constraints

P.M16723:83–115 and 168–188. We test the clipped triple. High weights
supply the test at zero and low weights the reflected test at infinity.
At one, Taylor coefficients below m vanish. For j ≥ m, shifts_at_radius
uses the lowering hypothesis to send the step R − m into step R − j.

The lemma reverse_chart reads coefficients in reverse order at
infinity. To pass to the node chart we change the sign of one
coordinate. The corresponding matrix is lower triangular, so
triangular_product gives the needed inclusion of the triple jets
in the node constraints.
-/

noncomputable section
open Polynomial Matrix RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel Coordinates.GaussianGrid ValuedSpace
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
open WeightWindow JetSteps

namespace IntegralTriple
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

theorem columns_le_jets (T : IntegralTriple M) (e : ℕ) : columns T.A T.A' T.P e T.R ≤ T.jets e := by
  intro f hf
  obtain ⟨h₀, h₁⟩ := mem_columns.1 hf
  rw [jets, ← Finset.inf_univ_eq_iInf, Sub.mem_finset_inf]
  intro v _
  fin_cases v
  · refine ⟨f, GapFrame.product_test.2 fun j => (h₀ j).1, ?_⟩
    change matrixAction M.W (changeMatrix (1 : Matrix (Fin 2) (Fin 2) K) e) f = f
    rw [changeMatrix_one, matrixAction_one_apply]
  · refine ⟨fun j => f j.rev, GapFrame.product_test.2 fun j => ?_, funext fun i => ?_⟩
    · have h := (h₀ j.rev).2
      rw [show e - 1 - j.rev = j by rw [Fin.val_rev]; omega] at h
      exact h
    · exact (reverse_chart e _ i).trans (by rw [Fin.rev_rev])
  · refine ⟨matrixAction M.W (pascal K e) f, GapFrame.product_test.2 fun j => ?_, ?_⟩
    · have h := h₁ j
      rw [P, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h
      exact h
    · change matrixAction M.W (changeMatrix (charts K 2) e) _ = f
      rw [matrixAction_comp_apply, mul_eq_one_comm.1 (pascal_chart e), matrixAction_one_apply]

end IntegralTriple

namespace Fibre
open IntegralTriple

variable {p : ℕ} [Fact p.Prime] {M : ValuedSpace.{0} (PrimeFieldClosure p)}
    (G : IntegerResolution M)

theorem clip_compl (R : ℕ) (m : ℤ) :
    IsCompl ((clipRound R G.upperAtIntegers).step m) ((clipRound R G.lowerAtIntegers).step (1 - m)) := by
  rw [show 1 - (m : ℝ) = (1 - m : ℤ) by push_cast; rfl, step_clipRound_int, step_clipRound_int]
  rcases le_or_gt m (-R) with h | h
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact isCompl_top_bot
  rcases le_or_gt m R with h' | h'
  · rw [ite_eq_right h.not_ge, ite_eq_left h', ite_eq_right (by omega), ite_eq_left (by omega),
      G.step_upperAtIntegers, G.step_lowerAtIntegers, Int.ceil_intCast, Int.ceil_intCast, sub_sub_cancel]
    exact G.isCompl_atLeast_below m
  · rw [ite_eq_right h.not_ge, ite_eq_right h'.not_ge, ite_eq_left (by omega)]
    exact isCompl_bot_top

def clipped (b : M.UnitFiltration) (R : ℕ) : IntegralTriple M :=
  ⟨clipRound R G.upperAtIntegers, clipRound R G.lowerAtIntegers, clipRound R b, R,
    integral_clipRound _ _, integral_clipRound _ _, integral_clipRound _ _, clip_compl G R⟩

def nodeData (T : IntegralTriple M) := atThreeNodes T.x₀ T.x₁ T.x'

theorem jets_le_constraints (T : IntegralTriple M) (e : ℕ) :
    T.jets e ≤ constraints (threeNodes p) id T.R ⊥ (fun v => (nodeData T v).step) e := by
  simp only [constraints, id_eq, Sub.pow_bot, sup_bot_eq]
  refine le_iInf fun v => ?_
  obtain ⟨v, hv⟩ := v
  simp only [threeNodes, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · refine iInf_le_of_le (f := fun i : Fin 3 => (productSpace fun j : Fin e =>
        ((![T.x₀, T.x', T.x₁] i).step (T.R - j))).map (changeMatrix (charts _ i) e)) 0 ?_
    have eq : nodeMatrix ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = charts (PrimeFieldClosure p) 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [nodeMatrix, charts]
    simp [eq, nodeData, atThreeNodes]
  · refine iInf_le_of_le (f := fun i : Fin 3 => (productSpace fun j : Fin e =>
        ((![T.x₀, T.x', T.x₁] i).step (T.R - j))).map (changeMatrix (charts _ i) e)) 2 ?_
    simp [nodeData, atThreeNodes, show nodeMatrix ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) =
      charts (PrimeFieldClosure p) 2 from rfl]
  · refine iInf_le_of_le (f := fun i : Fin 3 => (productSpace fun j : Fin e =>
        ((![T.x₀, T.x', T.x₁] i).step (T.R - j))).map (changeMatrix (charts _ i) e)) 1 ?_
    let H : Matrix (Fin 2) (Fin 2) (PrimeFieldClosure p) := !![1, 0; 0, -1]
    have flip : charts (PrimeFieldClosure p) 1 = H * nodeMatrix OnePoint.infty := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [nodeMatrix, H, charts, Matrix.mul_apply, Fin.sum_univ_two]
    have inf : nodeData T OnePoint.infty = T.x' := by simp [nodeData, atThreeNodes]
    change (productSpace (fun j : Fin e => T.x'.step (T.R - j))).map (changeMatrix (charts _ 1) e) ≤
      (productSpace (fun j : Fin e => (nodeData T OnePoint.infty).step (T.R - j))).map (changeMatrix (nodeMatrix OnePoint.infty) e)
    rw [inf, flip, changeMatrix_mul, ← Sub.map_map]
    exact Sub.map_mono2 _ (triangular_product _ (fun i j hij =>
      T.x'.anti (sub_le_sub_left (Nat.cast_le.2 hij) _)) (show H 0 1 = 0 from rfl))

variable {b : M.UnitFiltration} {v : M.W} {R m : ℕ}

theorem mem_fibreColumns (low : ∀ n, ShiftsFlag (fun l : ℤ => b.step l) n (G.diagonal (chooseWeight (PrimeFieldClosure p) (-1) (-1) n)))
    (fixed : (G.projectOnto (Set.Icc (-R : ℤ) R)).1 v = v) (hb : v ∈ slotSubspace (b.step (R - m : ℤ))) :
    fibreCoefficients G R m v ∈ (columns (clipped G b R).A (clipped G b R).A' (clipped G b R).P (2 * R + m + 1) R).1 := by
  refine mem_columns.2 ⟨fun i => ⟨?_, ?_⟩, fun j => ?_⟩
  · refine slot_mono ?_ (diagonal_high G (i := R - (i : ℕ)) (fun H => coeff_zero_low) v)
    have := le_clipRound (R := R) (IntegerResolution.upperAtIntegers G) (m := R - (i : ℕ)) (by omega)
    rwa [IntegerResolution.step_upperAtIntegers, Int.ceil_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this
  · refine slot_mono ?_ (diagonal_low G (i := 1 - (R - (2 * R + m + 1 - 1 - i : ℕ)))
      (fun H hH => coeff_zero_high (by have := i.2; omega)) v)
    have := le_clipRound (R := R) (IntegerResolution.lowerAtIntegers G) (m := R - (2 * R + m + 1 - 1 - i : ℕ)) (by omega)
    rwa [IntegerResolution.step_lowerAtIntegers, Int.ceil_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this
  · have expansion := map_fibreCoefficients G (R := R) (m := m) v (taylor 1) j
    simp only [taylor_X_pow, C_1, coeff_X_add_one_pow] at expansion
    rw [coefficientAtOne, expansion, diagonal_agree G fixed fun H hH => weightPolynomial_taylor hH j]
    refine slot_mono (le_clipRound b (by omega)) ?_
    split_ifs with hj
    · have anti : Antitone fun l : ℤ => b.step l := fun _ _ h => b.anti (Int.cast_le.2 h)
      have := shifts_at_radius G anti low R (j - m) (R - m) ⟨fun _ => v, hb, rfl⟩
      rwa [show (R - m - (j - m : ℕ) : ℤ) = R - j by omega] at this
    · rw [diagonal_zero]
      exact zero_mem _

end Fibre
end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
end
