/- Reading edition
Proves height bounds for quotients and shifts by one, then bounds the total height of all
chart coordinates by a multiple of the coordinate heights plus the parameter height and a
degree term.
-/

module
public import P.Consequences.T.TangentExtensionByCoordinateRatios

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta

private lemma logHeight_div_le2 {F : Type} [Field F] [NumberField F] (a b : F) :
    logHeight₁ (a / b) ≤ logHeight₁ a + logHeight₁ b := by
  rw [div_eq_mul_inv, ← logHeight₁_inv b]
  exact logHeight₁_mul_le a b⁻¹

private lemma logHeight_one_add_le {F : Type} [Field F] [NumberField F] (a : F) :
    logHeight₁ (1 + a) ≤ logHeight₁ a + finrank ℚ F * Real.log 2 := by
  have h := logHeight₁_add_le (1 : F) a
  rw [logHeight₁_one, totalWeight_eq_finrank F] at h
  linarith

private lemma sum_logHeight_coords_le {ι F : Type} [Fintype ι] [Field F] [NumberField F]
    {r : ℕ} (x : ι → F) (z : Fin (r + 1) → F) (indexedWittVariables : Fin (r + 1) → ι) (thetaParam : ι)
    (hxc : ∀ l, x (indexedWittVariables l) = z l) (hcov : ∀ i, i = thetaParam ∨ ∃ l, i = indexedWittVariables l) :
    ∑ i, logHeight₁ (x i) ≤ logHeight₁ (x thetaParam) + ∑ l, logHeight₁ (z l) := by
  classical
  have hu : (Finset.univ : Finset ι) =
      Finset.univ.image (fun o : Option (Fin (r + 1)) => o.elim thetaParam indexedWittVariables) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_image, true_iff]
    rcases hcov i with rfl | ⟨l, rfl⟩
    · exact ⟨none, by simp⟩
    · exact ⟨some l, by simp⟩
  rw [hu]
  refine (Finset.sum_image_le_of_nonneg (fun _ _ => zero_le_logHeight₁ _)).trans ?_
  simp [Fintype.sum_option, hxc]

theorem sum_logHeight_chartCoords_le {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    [NumberField F] {r m : ℕ} (T : Finset ι) (x : ι → F) (z : Fin (r + 1) → F)
    (indexedWittVariables : Fin (r + 1) → ι) (thetaParam : ι) (hxc : ∀ l, x (indexedWittVariables l) = z l)
    (hcov : ∀ i, i = thetaParam ∨ ∃ l, i = indexedWittVariables l) (hr : r + 1 ≤ m) :
    ∑ j, logHeight₁ (ratioExtensionPoint T x z j) ≤
      5 * m * ∑ l, logHeight₁ (z l) + logHeight₁ (x thetaParam) + m ^ 2 * finrank ℚ F := by
  have hx := sum_logHeight_coords_le x z indexedWittVariables thetaParam hxc hcov
  set S := ∑ l, logHeight₁ (z l) with hS
  set d : ℝ := (finrank ℚ F : ℝ)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have hdNonneg : 0 ≤ d := Nat.cast_nonneg _
  have hsplit : ∑ j, logHeight₁ (ratioExtensionPoint T x z j) = ∑ i, logHeight₁ (x i) +
      ∑ b, ∑ l, (logHeight₁ (1 + z l / z b) + logHeight₁ (z l / z b)) := by
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, ratioExtensionPoint]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ T) (fun i => logHeight₁ (x i)),
      add_assoc]
    convert rfl
  have hNondeg : ∀ b l, logHeight₁ (1 + z l / z b) + logHeight₁ (z l / z b) ≤
      2 * logHeight₁ (z l) + 2 * logHeight₁ (z b) + d * Real.log 2 := by
    intro b l
    have h1 := logHeight_one_add_le (z l / z b)
    have h2 := logHeight_div_le2 (z l) (z b)
    linarith
  have hBlockEstimate2 : ∑ b, ∑ l, (logHeight₁ (1 + z l / z b) + logHeight₁ (z l / z b)) ≤
      4 * (r + 1) * S + (r + 1) ^ 2 * d * Real.log 2 := by
    refine (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun l _ => hNondeg b l).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← hS]
    push_cast
    ring
  have hm : ((r : ℝ) + 1) ≤ m := by exact_mod_cast hr
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h1 : 4 * ((r : ℝ) + 1) * S ≤ 4 * m * S := by gcongr
  have h2 : S ≤ m * S := le_mul_of_one_le_left hS0 (by linarith)
  have h3 : ((r : ℝ) + 1) ^ 2 * d * Real.log 2 ≤ m ^ 2 * d :=
    calc ((r : ℝ) + 1) ^ 2 * d * Real.log 2 ≤ ((r : ℝ) + 1) ^ 2 * d * 1 := by gcongr
      _ ≤ m ^ 2 * d := by rw [mul_one]; gcongr
  rw [hsplit]
  linarith

end ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
