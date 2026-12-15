/- Reading edition
Shows that integral elements have nonarchimedean absolute value at most one, and uses this
to bound absolute values of roots of algebraic equations.
-/

import P.SurfaceInequalities.H.HeightTheoryStatementsBundle

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph.IntegralValuationBound

open Module IntermediateField Coordinates4

theorem abs_value_le_one_of_integral_int {L : Type} [Field L] (v : AbsoluteValue L ℝ) (hWitness : IsNonarchimedean v)
    {y : L} (hy : IsIntegral ℤ y) : v y ≤ 1 := by
  by_contra! h
  obtain ⟨q, hq, hqSpec⟩ := hy
  have hint : ∀ z : ℤ, v (z : L) ≤ 1 := fun z =>
    hWitness.apply_intCast_le_one (by simp) (map_one v) (map_neg_eq_map v)
  have hn : q.natDegree ≠ 0 := by
    intro h0
    rw [hq.natDegree_eq_zero] at h0
    simp [h0] at hqSpec
  rw [hq.as_sum, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at hqSpec
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow] at hqSpec
  have key : y ^ q.natDegree = -∑ i ∈ Finset.range q.natDegree, (q.coeff i : L) * y ^ i := by
    rw [eq_neg_iff_add_eq_zero, ← hqSpec]
    simp
  obtain ⟨i, hi, hle⟩ := hWitness.finset_image_add_of_nonempty (fun i => (q.coeff i : L) * y ^ i)
    (Finset.nonempty_range_iff.mpr hn)
  have hi' : i ≤ q.natDegree - 1 := by simp at hi; omega
  have h1 : v y ^ q.natDegree ≤ v y ^ (q.natDegree - 1) := by
    rw [← map_pow, key, map_neg_eq_map]
    refine hle.trans ?_
    rw [map_mul, map_pow]
    calc v (q.coeff i : L) * v y ^ i ≤ 1 * v y ^ (q.natDegree - 1) := by
          gcongr
          · exact hint _
          · exact h.le
      _ = v y ^ (q.natDegree - 1) := one_mul _
  have h2 : v y ^ (q.natDegree - 1) < v y ^ q.natDegree := pow_lt_pow_right₀ h (by omega)
  linarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph.IntegralValuationBound

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph

open Module IntermediateField Coordinates4 ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph.IntegralValuationBound

theorem algebraic_root_valuation_bound : denominatorClearingReduction := by
  intro hP F _ _ _ c p hp hc
  have hint : IsIntegral F c := (show IsAlgebraic F c from ⟨p, hp, hc⟩).isIntegral
  have : FiniteDimensional F F⟮c⟯ := adjoin.finiteDimensional hint
  have : FiniteDimensional ℚ F⟮c⟯ := Module.Finite.trans F F⟮c⟯
  have : NumberField F⟮c⟯ := {}
  have hFinrankLe : finrank F F⟮c⟯ ≤ p.natDegree := by
    rw [adjoin.finrank hint]
    exact Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F c hp hc)
  have hFinrankMul : finrank ℚ F⟮c⟯ = finrank ℚ F * finrank F F⟮c⟯ :=
    (Module.finrank_mul_finrank ℚ F F⟮c⟯).symm
  set x : F⟮c⟯ := AdjoinSimple.gen F c with hx
  have hUpEq : up x = c := AdjoinSimple.algebraMap_gen F c
  obtain ⟨M, hMNe, hMLeHeight, hIntegral⟩ := NumberField.exists_nat_le_mulHeight₁ x
  have hMPos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hMNe
  have hLogMLe : Real.log M ≤ Height.logHeight₁ x := Real.log_le_log hMPos hMLeHeight
  have hPart := hP.part.2 F⟮c⟯ (Fin 1) ![x] 0
  have hFunEq : (fun i => up (![x] i)) = ![c] := by
    funext i
    fin_cases i
    simpa using hUpEq
  rw [hFunEq] at hPart
  have h0 : 0 ≤ ht ![c] :=
    (hP.part.1 (Fin 1) (Fin 1) ![c] ![c] fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  refine ⟨M, hMNe, ?_, ?_⟩
  · have hle : (finrank ℚ F⟮c⟯ : ℝ) ≤ p.natDegree * finrank ℚ F := by
      rw [hFinrankMul, mul_comm]
      exact_mod_cast Nat.mul_le_mul_right _ hFinrankLe
    calc Real.log M ≤ Height.logHeight₁ x := hLogMLe
      _ ≤ finrank ℚ F⟮c⟯ * ht ![c] := by simpa using hPart
      _ ≤ p.natDegree * finrank ℚ F * ht ![c] := mul_le_mul_of_nonneg_right hle h0
  · intro v hWitness
    have hI : IsIntegral ℤ (up ((M : F⟮c⟯) * x)) :=
      hIntegral.map (algebraMap F⟮c⟯ Qbar).toIntAlgHom
    have he : up ((M : F⟮c⟯) * x) = (M : Qbar) * c := by
      show algebraMap F⟮c⟯ Qbar ((M : F⟮c⟯) * x) = _
      rw [map_mul, map_natCast]
      exact congrArg _ hUpEq
    rw [he] at hI
    rw [← map_mul]
    exact abs_value_le_one_of_integral_int v hWitness hI

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph
