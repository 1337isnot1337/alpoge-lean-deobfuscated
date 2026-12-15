/- Reading edition
Combines local polynomial evaluation estimates with number field height normalization to
establish arithmetic, polynomial evaluation, and root bounds for algebraic numbers.
-/

import P.AdditionalResults.I.ImportedNamespaceScaffolding
import P.AdditionalResults.E.EffectiveAlgebraicBoundStatements
import P.AdditionalResults.A.AbsoluteLogHeightBasics
import P.AdditionalResults.L.LocalToGlobalPolynomialHeightBounds
set_option autoImplicit false

noncomputable section
namespace BoundConditions
open SupportingFramework EffectiveAlgebra.Vojta Height MvPolynomial
namespace ScalarExtension5
section
variable {K κ : Type} [Field K] [Fintype κ] (w : κ → K) (v : AbsoluteValue K ℝ) {g : ℕ} {P : MvPolynomial κ ℤ}
theorem abs_eval_le_of_bounded (h : Bounded2 g P) : v (eval₂ (Int.castRingHom K) w P) ≤ 2 ^ g * prodMaxOne w v ^ g :=
  (abs_eval_le_coeff_sum_mul_prod_max_pow w v P).trans (mul_le_mul (by exact_mod_cast h.2) (pow_le_pow_right₀ (one_le_coord_product w v) h.1)
    (pow_nonneg (zero_le_one.trans (one_le_coord_product w v)) _) (by positivity))
theorem nonarch_eval_le_of_bounded (n : IsNonarchimedean v) (h : Bounded2 g P) : v (eval₂ (Int.castRingHom K) w P) ≤ prodMaxOne w v ^ g :=
  (nonarch_eval_le_prod_max_pow_total_degree w v n P).trans (pow_le_pow_right₀ (one_le_coord_product w v) h.1)
end
variable (K : BoundContext.HeightElimination) {κ : Type} [Fintype κ]
theorem finrank_cast_pos3 : (0 : ℝ) < Module.finrank ℚ K.F := Nat.cast_pos.2 (by have := K.fin; exact Module.finrank_pos)
theorem total_weight_cast_eq_finrank2 : (totalWeight K.F : ℝ) = Module.finrank ℚ K.F := congrArg Nat.cast (NumberField.totalWeight_eq_finrank K.F)
theorem height_le_of_log_height_le {a : K.F} {w : κ → K.F} {k e : ℕ} (h : logHeight₁ a ≤ k * totalWeight K.F + e * ∑ l, logHeight₁ (w l)) :
    affineHeight3 a ≤ k + e * ∑ l, affineHeight3 (w l) := by
  simp only [SupportingConditions.absHeight_eq_logHeight_div_finrank K]
  rw [← Finset.sum_div, div_le_iff₀ (finrank_cast_pos3 K), add_mul, mul_assoc, div_mul_cancel₀ _ (finrank_cast_pos3 K).ne', ← total_weight_cast_eq_finrank2]
  exact h
theorem add (a b : K.F) : affineHeight3 (a + b : K.F) ≤ affineHeight3 a + affineHeight3 b + 1 := by
  have := div_le_div_of_nonneg_right (logHeight₁_add_le a b) (finrank_cast_pos3 K).le
  rw [add_div, add_div, ← SupportingConditions.absHeight_eq_logHeight_div_finrank K, ← SupportingConditions.absHeight_eq_logHeight_div_finrank K, ← SupportingConditions.absHeight_eq_logHeight_div_finrank K, total_weight_cast_eq_finrank2, mul_div_cancel_left₀ _ (finrank_cast_pos3 K).ne'] at this
  linarith [Real.log_two_lt_d9]
omit [Fintype κ] in
theorem translateWitt (w : κ → K.F) : (aeval fun l => (w l : AlgNumbers) : MvPolynomial κ ℤ →ₐ[ℤ] AlgNumbers).toRingHom =
    (algebraMap K.F AlgNumbers).comp (eval₂Hom (Int.castRingHom K.F) w) :=
  ringHom_ext' (Subsingleton.elim _ _) fun l =>
    (aeval_X (R := ℤ) (fun l => (w l : AlgNumbers)) l).trans (congrArg (algebraMap K.F AlgNumbers) (eval₂_X (Int.castRingHom K.F) w l)).symm
theorem lift (a : AlgNumbers) (w : κ → AlgNumbers) : ∃ (K : BoundContext.HeightElimination) (a' : K.F) (w' : κ → K.F), a = a' ∧ w = fun l => (w' l : AlgNumbers) :=
  ⟨.gen fun o : Option κ => o.elim a w, ⟨a, BoundContext.HeightElimination.mem_gen2 (fun o : Option κ => o.elim a w) none⟩,
    fun l => ⟨w l, BoundContext.HeightElimination.mem_gen2 (fun o : Option κ => o.elim a w) (some l)⟩, rfl, rfl⟩
end ScalarExtension5
open ScalarExtension5
theorem height_arithmetic_and_evaluation_bounds : HeightArithmeticAndEvaluationBounds := by
  refine ⟨fun a b => ⟨BoundContext.normalized_log_height_nonneg3 _, ?_, SupportingConditions.absHeight_mul_le2 a b, SupportingConditions.absHeight_zpow a⟩, fun κ _ g w => ⟨fun P hP => ?_, fun P a hP h0 ha => ?_⟩⟩
  · exact ScalarExtension5.add (.gen ![a, b]) ⟨a, BoundContext.HeightElimination.mem_gen2 ![a, b] 0⟩ ⟨b, BoundContext.HeightElimination.mem_gen2 ![a, b] 1⟩
  · obtain ⟨K, -, w, -, rfl⟩ := ScalarExtension5.lift 0 w
    have := height_le_of_log_height_le K (height_bound_of_local_estimates4 w one_ne_zero (eval₂ (Int.castRingHom K.F) w P) g g (fun v => by
      rw [map_one, one_mul]
      exact max_le (abs_eval_le_of_bounded w v hP) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ (one_le_coord_product w v)))) fun v n => by
      rw [map_one, one_mul]
      exact max_le (nonarch_eval_le_of_bounded w v n hP) (one_le_pow₀ (one_le_coord_product w v)))
    exact (congrArg affineHeight3 (RingHom.congr_fun (ScalarExtension5.translateWitt K w) P)).trans_le (this.trans_eq (by ring))
  · obtain ⟨K, a, w, rfl, rfl⟩ := ScalarExtension5.lift a w
    rw [ScalarExtension5.translateWitt K w] at h0 ha
    have p0 : P.map (eval₂Hom (Int.castRingHom K.F) w) ≠ 0 := fun e => h0 (by rw [← Polynomial.map_map, e, Polynomial.map_zero])
    have pa : (P.map (eval₂Hom (Int.castRingHom K.F) w)).eval a = 0 := (map_eq_zero (algebraMap K.F AlgNumbers)).1 (by
      rw [Polynomial.eval_map, Polynomial.hom_eval₂]
      exact ha)
    have dg : (P.map (eval₂Hom (Int.castRingHom K.F) w)).natDegree ≤ 2 ^ g :=
      (Polynomial.natDegree_map_le.trans hP.1).trans Nat.lt_two_pow_self.le
    have := height_le_of_log_height_le K (height_bound_of_local_estimates4 w (Polynomial.leadingCoeff_ne_zero.2 p0) a g (g + g) (fun v => by
      rw [pow_add, mul_assoc]
      refine exists_root_of_pow_eq v pa (one_le_pow₀ one_le_two) (fun i => ?_) fun f C c h => (abs_sum_le_card_mul v _ f h).trans (mul_le_mul_of_nonneg_right ?_ c)
      · rw [Polynomial.coeff_map]
        exact abs_eval_le_of_bounded w v (hP.2 i)
      · rw [Finset.card_range]
        exact_mod_cast dg) fun v n => by
      refine (exists_root_of_pow_eq v pa le_rfl (fun i => ?_) fun f C c h => (nonarch_sum_le_of_forall_le3 v n _ f c h).trans_eq (one_mul C).symm).trans_eq (one_mul _)
      rw [Polynomial.coeff_map]
      exact nonarch_eval_le_of_bounded w v n (hP.2 i))
    have s : 0 ≤ ∑ l, affineHeight3 (w l) := Finset.sum_nonneg fun l _ => BoundContext.normalized_log_height_nonneg3 _
    have t := mul_nonneg (Nat.cast_nonneg g : (0 : ℝ) ≤ g) s
    rw [Nat.cast_add] at this
    beta_reduce
    nlinarith
end BoundConditions
