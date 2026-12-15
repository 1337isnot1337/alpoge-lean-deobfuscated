/- Reading edition
Specializes the auxiliary bound to coordinate forms and their sum using integral
coefficients, nonvanishing evaluations and exclusion of rigid subspaces for nondegenerate
zero-sum vectors.
-/

import P.ExplicitBounds.S.SubspaceTheoremAssemblyStatements
import P.ExplicitBounds.S.ScaledFormsLogarithmicHeightAlternative
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
private theorem coord_ne_zero_of_no_vanishing_subsum (hn : 2 ≤ n) {x : Fin (n + 1) → K}
    (hx : NoVanishingSubsum x) (i : Fin (n + 1)) : x i ≠ 0 := by
  have hSingletonNe : ({i} : Finset (Fin (n + 1))) ≠ Finset.univ := by
    intro h1
    have h2 := congrArg Finset.card h1
    rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h2
    omega
  simpa using hx {i} (Finset.singleton_nonempty i) hSingletonNe

omit [NumberField K] in
private theorem coordinate_sum_form_tail_ne_zero (hn : 2 ≤ n) {x : Fin (n + 1) → K} (hs : ∑ i, x i = 0)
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
    exact neg_ne_zero.mpr (coord_ne_zero_of_no_vanishing_subsum hn hx 0)
  | succ k =>
    have e : sumAndCoordinateForms (K := K) n k.succ ⬝ᵥ (fun j : Fin n => x j.succ) = x k.succ := by
      simp [sumAndCoordinateForms, dotProduct, Fin.succ_ne_zero, Fin.succ_inj]
    rw [e]
    exact coord_ne_zero_of_no_vanishing_subsum hn hx _

private theorem coordinate_sum_forms_integral_house :
    HasIntegralHouseBound (fun r j => ((1 : ℕ) : K) * sumAndCoordinateForms (K := K) n r j)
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

theorem zero_sum_bound_of_rigid_exclusion : UnitEquationReduction := by
  intro G C₃ C₇ degreeBound hMin hMk hGenus hSP hLAux hSub n d t hn K _ _ hd x hs hNormV hA T fI fF hF
  have hy : (fun j : Fin n => x j.succ) ≠ 0 := fun h =>
    coord_ne_zero_of_no_vanishing_subsum hn hNormV (Fin.succ ⟨0, by omega⟩) (congrFun h ⟨0, by omega⟩)
  rcases scaled_forms_height_alternative G C₃ C₇ (fun _ _ _ => 0) degreeBound hMin hMk hGenus hSP hLAux hn hd
      (sumAndCoordinateForms n) (fun _ => 1) (fun _ => Nat.one_pos) coordinate_sum_forms_integral_house (fun _ => by simp)
      T fI fF hF hy hA with ⟨r, -, hr⟩ | ⟨U, hU, hyU⟩ | h
  · exact absurd hr (coordinate_sum_form_tail_ne_zero hn hs hNormV r)
  · exact absurd hNormV (hSub n K U hU x hs hyU)
  · exact h

end ArithBounds.SubspaceTheorem2
