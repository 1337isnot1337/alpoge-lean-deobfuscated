/- Reading edition
Verifies nonvanishing and integral-entry properties for coordinate-sum linear forms on
zero-sum tuples without vanishing subsums. With the subspace dichotomy, the two other
outcomes contradict those properties, leaving the zero-sum proximity statement. The
theorem name `unit_equation_reduction` is misleading here. Its statement is that
proximity result, not a unit equation.
-/

module
public import P.Roth.W.WedgeHeightAndRigidSubspaceReductions
public import P.Roth.L.LinearFormSubspaceDichotomy
@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

private theorem apply_ne_zero_of_no_vanishing_subsum (hn : 2 ≤ n) {x : Fin (n + 1) → K}
    (hx : NoVanishingSubsum x) (i : Fin (n + 1)) : x i ≠ 0 := by
  have hSingletonNe : ({i} : Finset (Fin (n + 1))) ≠ Finset.univ := by
    intro h1
    have h2 := congrArg Finset.card h1
    rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h2
    omega
  simpa using hx {i} (Finset.singleton_nonempty i) hSingletonNe

private theorem sum_and_coordinate_forms_dot_tail_ne_zero (hn : 2 ≤ n) {x : Fin (n + 1) → K} (hs : ∑ i, x i = 0)
    (hx : NoVanishingSubsum x) (r : Fin (n + 1)) :
    sumAndCoordinateForms n r ⬝ᵥ (fun j : Fin n => x j.succ) ≠ 0 := by
  cases r using Fin.cases with
  | zero =>
    have e : sumAndCoordinateForms (K := K) n 0 ⬝ᵥ (fun j : Fin n => x j.succ) = -x 0 := by
      have h2 := hs
      rw [Fin.sum_univ_succ] at h2
      simp only [sumAndCoordinateForms, dotProduct, true_or, ite_true, one_mul]
      linear_combination h2
    rw [e]
    exact neg_ne_zero.mpr (apply_ne_zero_of_no_vanishing_subsum hn hx 0)
  | succ k =>
    have e : sumAndCoordinateForms (K := K) n k.succ ⬝ᵥ (fun j : Fin n => x j.succ) = x k.succ := by
      simp [sumAndCoordinateForms, dotProduct, Fin.succ_ne_zero, Fin.succ_inj]
    rw [e]
    exact apply_ne_zero_of_no_vanishing_subsum hn hx _

private theorem sum_and_coordinate_forms_integral_bound :
    IntegralEntryBound (fun r j => ((1 : ℕ) : K) * sumAndCoordinateForms (K := K) n r j)
      (((0 : ℕ) : ℝ) * (1 + listHeight2 (sumAndCoordinateForms (K := K) n))) := by
  intro r j
  simp only [Nat.cast_zero, zero_mul, Real.exp_zero, Nat.cast_one, one_mul]
  unfold sumAndCoordinateForms
  split_ifs
  · exact ⟨isIntegral_one, by simpa using (house_intCast (K := K) 1).le⟩
  · refine ⟨isIntegral_zero, ?_⟩
    have h0 : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
    rw [h0]
    exact zero_le_one

theorem unit_equation_reduction : UniformZeroSumProximityFromHypotheses := by
  intro G C₃ C₇ degreeBound hMin hMk hGenus hSP hLAux hSub n d t hn K _ _ hd x hs hNormV hA T fI fF hF
  have hy : (fun j : Fin n => x j.succ) ≠ 0 := fun h =>
    apply_ne_zero_of_no_vanishing_subsum hn hNormV (Fin.succ ⟨0, by omega⟩) (congrFun h ⟨0, by omega⟩)
  rcases mem_subspace_or_frameProximitySum_le G C₃ C₇ (fun _ _ _ => 0) degreeBound hMin hMk hGenus hSP hLAux hn hd
      (sumAndCoordinateForms n) (fun _ => 1) (fun _ => Nat.one_pos) sum_and_coordinate_forms_integral_bound (fun _ => by simp)
      T fI fF hF hy hA with ⟨r, -, hr⟩ | ⟨U, hU, hyU⟩ | h
  · exact absurd hr (sum_and_coordinate_forms_dot_tail_ne_zero hn hs hNormV r)
  · exact absurd hNormV (hSub n K U hU x hs hyU)
  · exact h

end ArithmeticCore.Roth2.Subspace2
