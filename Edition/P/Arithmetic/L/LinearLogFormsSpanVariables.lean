/- Reading edition
Expands the linear forms associated with a tangent frame and uses an invertible augmented
minor to express every variable in their span.
-/

module
public import P.Arithmetic.H.HomogeneousInterpolationAndDeterminantLaws

@[expose] public section

noncomputable section

namespace ArithmeticCore.AmpleCotangent2.TangentHeightLowerBound

open MvPolynomial

variable {K : Type} {κ : Type} {n : ℕ}

theorem logForms_eq_sum [CommRing K] (z : κ → K) (y : Fin n → κ → K) (p : κ × κ) :
    tangentWedgeForm z y p = ∑ j, C (z p.1 * y j p.2 - z p.2 * y j p.1) * X j := by
  simp only [tangentWedgeForm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by simp only [map_sub, map_mul]; ring

theorem logForms_homogeneous [CommRing K] (z : κ → K) (y : Fin n → κ → K) (p : κ × κ) :
    (tangentWedgeForm z y p).IsHomogeneous 1 := by
  have h : ∀ l : κ, (∑ j, C (y j l) * X j : MvPolynomial (Fin n) K).IsHomogeneous 1 :=
    fun l => IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _
  exact ((h p.2).C_mul _).sub ((h p.1).C_mul _)

theorem variable_eq_sum_logForms [Field K] (z : κ → K) (y : Fin n → κ → K) (I : Fin (n + 1) → κ)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (hB : Matrix.of (fun a b => (Fin.cons z y : Fin (n + 1) → κ → K) a (I b)) * B = 1) {i : κ} (hi : z i ≠ 0)
    (j : Fin n) :
    (X j : MvPolynomial (Fin n) K) = ∑ k, ((z i)⁻¹ * B k j.succ) • tangentWedgeForm z y (i, I k) := by
  have key : ∀ j', ∑ k, (z i)⁻¹ * B k j.succ * (z i * y j' (I k) - z (I k) * y j' i) =
      if j' = j then 1 else 0 := by
    intro j'
    have h1 := congrFun (congrFun hB j'.succ) j.succ
    have h0 := congrFun (congrFun hB 0) j.succ
    simp only [Matrix.mul_apply, Matrix.of_apply, Fin.cons_succ, Fin.cons_zero, Matrix.one_apply,
      Fin.succ_inj, (Fin.succ_ne_zero j).symm, ite_false] at h1 h0
    have e : ∑ k, (z i)⁻¹ * B k j.succ * (z i * y j' (I k) - z (I k) * y j' i) =
        (z i)⁻¹ * (z i * ∑ k, y j' (I k) * B k j.succ - y j' i * ∑ k, z (I k) * B k j.succ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e, h1, h0]
    split_ifs <;> simp [hi]
  calc (X j : MvPolynomial (Fin n) K) = ∑ j', C (if j' = j then (1 : K) else 0) * X j' := by
        simp [apply_ite C]
    _ = ∑ j', C (∑ k, (z i)⁻¹ * B k j.succ * (z i * y j' (I k) - z (I k) * y j' i)) * X j' := by
        simp only [key]
    _ = ∑ k, ((z i)⁻¹ * B k j.succ) • tangentWedgeForm z y (i, I k) := by
        simp only [logForms_eq_sum, Finset.smul_sum, smul_eq_C_mul, map_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun k _ => by simp only [map_mul]; ring

theorem logForms_homogeneous_and_spanning : LogFormsHomogeneousAndSpanning := by
  intro K _ r n z y
  refine ⟨fun p => logForms_homogeneous z y p, fun hz j => ?_⟩
  obtain ⟨I, hI⟩ : ∃ I, augmentedMinor z y I ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (funext h)
  set A : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of fun a b => (Fin.cons z y : Fin (n + 1) → Fin (r + 1) → K) a (I b)
  have hDetNeZero : A.det ≠ 0 := hI
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra h
    push Not at h
    exact hDetNeZero (Matrix.det_eq_zero_of_row_eq_zero 0 fun b => by simp [A, h])
  rw [variable_eq_sum_logForms z y I A⁻¹ (Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hDetNeZero)) hi j]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end ArithmeticCore.AmpleCotangent2.TangentHeightLowerBound
