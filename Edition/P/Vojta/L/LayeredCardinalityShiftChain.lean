/- Reading edition
Derives the target statement from the hypothesis by showing that cardinalities of layered
index types satisfy the shift chain growth condition, then combining this with the
supplied smallness bounds.
-/

import P.SurfaceInequalities.B.BmyEffectiveInputStatements
import P.Vojta.I.IntegerPolynomialComplexity
import P.SurfaceInequalities.G.GeneratorPencilAndFieldFrames

noncomputable section

namespace ArithmeticCore.Vojta

open BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.TangentFrame Module NumberField Coordinates4 MvPolynomial Height TangentFrameFieldReduction
open scoped Classical

theorem layered_card_statement_holds : FieldFrameReduction := by
  rintro ⟨c₀, hC0Mem, hD⟩
  have hCard16 : ShiftChainCondition fun p : ℕ × ℕ × ℕ × RealWithInverse => Fintype.card (PointCoordinateIndex p.2.1) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    fun_prop
  have hc1 : ∀ d s : ℕ, (1 : ℝ) ≤ (Fintype.card (PointCoordinateIndex s) + 1) * (2 * d + 4) := fun d s =>
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
      (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  have hCardBound : ShiftChainCondition fun p : ℕ × ℕ × ℕ × RealWithInverse => ofReal2 (p.2.2.2.val / ((Fintype.card (PointCoordinateIndex p.2.1) + 1) * (2 * p.1 + 4))) :=
    ShiftChainCondition.bounded_mk_div (by fun_prop) ((hCard16.nat_cast_real.real_add (.const 1)).real_mul (by fun_prop)) fun p => hc1 p.1 p.2.1
  refine ⟨fun p => c₀ (Fintype.card (PointCoordinateIndex p.2.1), max p.1 p.2.1, p.2.2.1 + 6,
    ofReal2 (p.2.2.2.val / ((Fintype.card (PointCoordinateIndex p.2.1) + 1) * (2 * p.1 + 4)))),
    hC0Mem.comp (hCard16.pair2 (ShiftChainCondition.pair2 (by fun_prop) (ShiftChainCondition.pair2 (by fun_prop) hCardBound))), fun d s A ε hε a₀ hA => ?_⟩
  have hc : (0 : ℝ) < (Fintype.card (PointCoordinateIndex s) + 1) * (2 * d + 4) := by positivity
  obtain ⟨Z, hZMem, hZc, H⟩ := hD (PointCoordinateIndex s) (A.image (rename .inl) ∪
    Finset.univ.image (fun π : Fin s × Fin s => X (.inr (.inl π)) - (X (.inl π.1) - X (.inl π.2))) ∪
    Finset.univ.image fun τ : Fin s × Fin s × Fin s =>
      X (.inr (.inr τ)) * X (.inr (.inl (τ.1, τ.2.2))) - X (.inr (.inl (τ.1, τ.2.1)))) (max d s) _ (div_pos hε hc)
      (a₀ + 6) (fun p hp => by
        simp only [Finset.mem_union, Finset.mem_image] at hp
        rcases hp with (⟨q, hq, rfl⟩ | ⟨π, -, rfl⟩) | ⟨τ, -, rfl⟩
        · exact (IntPolyComplexity.complexity_rename_le _ q).trans ((hA q hq).trans (Nat.le_add_right _ _))
        · refine (IntPolyComplexity.complexity_sub_le _ _).trans ((Nat.add_le_add_left (IntPolyComplexity.complexity_sub_le _ _) _).trans ?_)
          rw [IntPolyComplexity.complexity_X, IntPolyComplexity.complexity_X, IntPolyComplexity.complexity_X]
          omega
        · refine (IntPolyComplexity.complexity_sub_le _ _).trans ((Nat.add_le_add_right (IntPolyComplexity.complexity_X_mul_X_le _ _) _).trans ?_)
          rw [IntPolyComplexity.complexity_X]
          omega)
  refine ⟨Z, hZMem, hZc, fun E _ _ b hd hb hDeg => ?_⟩
  have hBImage := pair_difference_ne_zero b hb
  obtain ⟨r, U, h1, h2, h3, h4, h5⟩ := H E (point2 b) (hd.trans (le_max_left _ _)) (by
    rintro (i | π | τ)
    exacts [hDeg i, hBImage π, div_ne_zero (hBImage _) (hBImage _)])
  have e1 : ∀ a (π : Fin s × Fin s), π.1 ≠ π.2 →
      dividedDifference4 b (fun i => U a (.inl i)) π = U a (.inr (.inl π)) / point2 b (.inr (.inl π)) := fun a π hπ => by
    have := h1 a _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ π))))
      (by simp [point2, differenceOrOne, hπ])
    change evalDirectionalDeriv _ _ _ = 0 at this
    rw [generator_pencil_sub, generator_pencil_sub, generator_pencil_var, generator_pencil_var, generator_pencil_var, sub_eq_zero] at this
    simp [dividedDifference4, this, point2, differenceOrOne, hπ]
  have e0 : ∀ a (π : Fin s × Fin s), π.1 = π.2 → dividedDifference4 b (fun i => U a (.inl i)) π = 0 := fun a π hπ => by
    simp [dividedDifference4, hπ]
  have e2 : ∀ a i j l, j ≠ i → l ≠ i → dividedDifference4 b (fun i => U a (.inl i)) (i, j) - dividedDifference4 b (fun i => U a (.inl i)) (i, l) =
      U a (.inr (.inr (i, j, l))) / point2 b (.inr (.inr (i, j, l))) := fun a i j l hj hl => by
    have := h1 a _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j, l))))
      (by simp [point2, hBImage])
    change evalDirectionalDeriv _ _ _ = 0 at this
    rw [generator_pencil_sub, generator_pencil_mul, generator_pencil_var, generator_pencil_var, generator_pencil_var, sub_eq_zero, aeval_X, aeval_X] at this
    rw [e1 a (i, j) hj.symm, e1 a (i, l) hl.symm, ← this]
    have := hBImage (i, j)
    have := hBImage (i, l)
    simp only [point2, Sum.elim_inr, Sum.elim_inl]
    field_simp
    ring
  refine ⟨r, fun a i => U a (.inl i), ⟨fun a p hp h => ?_, fun n hn T => ?_⟩, fun φ i j h a => h3 φ (.inl i) (.inl j) h a,
    fun v a => ?_, fun w p hp hw => ?_⟩
  · have := h1 a _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)))
      (by rw [aeval_rename]; exact h)
    change evalDirectionalDeriv _ _ _ = 0 at this
    rwa [generator_pencil_rename] at this
  · exact h2 n (hn.trans (le_max_right _ _)) (.inl ∘ T)
  · have h0 : 0 ≤ ∑ i, logHeight₁ (b i) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
    have hBezout10 : ∀ l, v (U a l / point2 b l) ≤ Real.exp (ε * (∑ i, logHeight₁ (b i) + 1)) := fun l => by
      refine (h4 v a l).trans (Real.exp_le_exp.2 ?_)
      have := Finset.sum_le_card_nsmul Finset.univ _ _ fun l _ => log_height_point_to_model_le b d hd l
      rw [nsmul_eq_mul, Finset.card_univ] at this
      rw [div_mul_eq_mul_div, div_le_iff₀ hc, mul_assoc]
      refine mul_le_mul_of_nonneg_left (this.trans ?_) hε.le
      have : (0 : ℝ) ≤ (2 * d + 4) * (∑ i, logHeight₁ (b i) + 1) := by positivity
      nlinarith
    refine ⟨fun i => hBezout10 (.inl i), fun π => ?_⟩
    by_cases hπ : π.1 = π.2
    · rw [e0 a π hπ, map_zero]; positivity
    · rw [e1 a π hπ]; exact hBezout10 _
  · obtain ⟨ρ, hρ, hBezout10⟩ := h5 ⟨p, hp⟩
    clear H h1 h2 h3 h4 h5
    choose c hc1 hcBound3 hc3 using hBezout10 w hw
    have hNonarch : IsNonarchimedean w.1 := w.add_le
    have h7 : ∀ a, w.1 (p * ρ a) ≤ 1 := fun a => mul_padic_bounded_le_one w.1 hNonarch p hp hw (ρ a) (hρ a)
    have hValLe := fun a l => abs_mul_bounds_of_approx w.1 hNonarch hw (h7 a) (hc3 l a)
    have hValMul : ∀ a i, w.1 (p * U a (.inl i)) = w.1 (p * (U a (.inl i) / point2 b (.inl i))) * w.1 (b i) := fun a i => by
      rw [← map_mul, mul_assoc]
      exact congrArg (fun y => w.1 (p * y)) (div_mul_cancel₀ _ (hDeg i)).symm
    refine ⟨⟨fun a => ρ a, fun π => if π.1 = π.2 then 0 else c (.inr (.inl π)), h7, fun π => ?_, fun a π => ?_⟩,
      fun a i => ?_, fun a i hi => ?_, fun a i j l hj hl h => ?_⟩
    · dsimp only
      split_ifs
      exacts [by simp, hc1 _]
    · dsimp only
      split_ifs with hπ
      · rw [e0 a π hπ]; simp
      · rw [e1 a π hπ]; exact hc3 _ a
    · exact (hValMul a i).trans_le (mul_le_of_le_one_left (w.1.nonneg _) ((hValLe a _).1 (hc1 _)))
    · refine (hValMul a i).trans_lt ?_
      rw [show w.1 (b i) = 1 from hi, mul_one]
      exact (hValLe a _).2 (hcBound3 (.inl i) hi)
    · rw [e2 a i j l hj hl]
      refine (hValLe a _).2 (hcBound3 _ ?_)
      have := hBImage (i, l)
      simp only [differenceOrOne, hl.symm, if_false] at this
      simp only [point2, Sum.elim_inr, differenceOrOne, hj.symm, hl.symm, if_false, map_div₀, h]
      exact div_self (w.pos_iff.2 this).ne'

end ArithmeticCore.Vojta
