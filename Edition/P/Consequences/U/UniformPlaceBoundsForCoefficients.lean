/- Reading edition
Finds a common denominator and an archimedean bound for finitely many number field
elements under all embeddings, then bounds the finite-place logarithmic contribution.
-/

module
public import Mathlib.NumberTheory.NumberField.ProductFormula

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
namespace ValuationWitnessHeightReduction
open NumberField Module

private theorem finite_place_ring_of_integers_le_one {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (x : 𝓞 F) :
    w (x : F) ≤ 1 := by
  rw [← FinitePlace.mk_maximalIdeal w]
  exact FinitePlace.norm_le_one (K := F) (v := FinitePlace.maximalIdeal w) x

private theorem exists_int_mul_is_integral {k : Type} [Field k] [NumberField k] (c : k) :
    ∃ y : ℤ, y ≠ 0 ∧ IsIntegral ℤ ((y : k) * c) := by
  have hc : IsAlgebraic ℤ c :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ k).mpr (Algebra.IsAlgebraic.isAlgebraic c)
  obtain ⟨y, hy, hint⟩ := hc.exists_integral_multiple
  exact ⟨y, hy, by simpa [zsmul_eq_mul] using hint⟩

theorem exists_uniform_place_bounds {k : Type} [Field k] [NumberField k] (cs : Finset k) :
    ∃ (R : ℕ) (B : ℝ), 0 < R ∧ 1 ≤ B ∧ ∀ (F : Type) [Field F] [NumberField F] (φ : k →+* F),
      (∀ w : FinitePlace F, ∀ c ∈ cs, w (φ c) * w (R : F) ≤ 1) ∧ (∀ v : InfinitePlace F, ∀ c ∈ cs, v (φ c) ≤ B) := by
  choose y hy hint using fun c : k => exists_int_mul_is_integral c
  set R : ℕ := (∏ c ∈ cs, y c).natAbs
  have hR : 0 < R := Int.natAbs_pos.mpr (Finset.prod_ne_zero_iff.mpr fun c _ => hy c)
  have hIntegralMul : ∀ c ∈ cs, IsIntegral ℤ ((R : k) * c) := by
    intro c hc
    obtain ⟨m, hm⟩ : y c ∣ (R : ℤ) :=
      Int.dvd_natAbs.mpr (Finset.dvd_prod_of_mem y hc)
    have : (R : k) * c = (m : k) * ((y c : k) * c) := by
      have h := congrArg (fun n : ℤ => (n : k)) hm
      simp only [Int.cast_natCast, Int.cast_mul] at h
      rw [h]; ring
    rw [this]
    have h := (isIntegral_algebraMap (R := ℤ) (A := k) (x := m)).mul (hint c)
    simpa using h
  refine ⟨R, 1 + ∑ τ : k →+* ℂ, ∑ c ∈ cs, ‖τ c‖, hR, ?_, fun F _ _ φ => ⟨?_, ?_⟩⟩
  · have : 0 ≤ ∑ τ : k →+* ℂ, ∑ c ∈ cs, ‖τ c‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  · intro w c hc
    have hIntegralPhi : IsIntegral ℤ (φ c * (R : F)) := by
      have := (hIntegralMul c hc).map φ.toIntAlgHom
      simpa [mul_comm] using this
    rw [← map_mul]
    exact finite_place_ring_of_integers_le_one w ⟨_, hIntegralPhi⟩
  · intro v c hc
    have h1 : v (φ c) = ‖(v.embedding.comp φ) c‖ := (InfinitePlace.norm_embedding_eq v (φ c)).symm
    have h2 : ‖(v.embedding.comp φ) c‖ ≤ ∑ c ∈ cs, ‖(v.embedding.comp φ) c‖ :=
      Finset.single_le_sum (f := fun c => ‖(v.embedding.comp φ) c‖) (fun _ _ => norm_nonneg _) hc
    have h3 : ∑ c ∈ cs, ‖(v.embedding.comp φ) c‖ ≤ ∑ τ : k →+* ℂ, ∑ c ∈ cs, ‖τ c‖ :=
      Finset.single_le_sum (f := fun τ : k →+* ℂ => ∑ c ∈ cs, ‖τ c‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ _)
    linarith

theorem sum_neg_log_finite_place_nat_cast_le {F : Type} [Field F] [NumberField F] {R : ℕ} (hR : 0 < R) (T : Finset (FinitePlace F)) :
    ∑ w ∈ T, -Real.log (w (R : F)) ≤ finrank ℚ F * Real.log R := by
  classical
  have hx : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hle : ∀ w : FinitePlace F, w (R : F) ≤ 1 := fun w => by
    simpa using finite_place_ring_of_integers_le_one w (R : 𝓞 F)
  have hpos : ∀ w : FinitePlace F, 0 < w (R : F) := fun w => FinitePlace.pos_iff.mpr hx
  have hnn : ∀ w : FinitePlace F, 0 ≤ -Real.log (w (R : F)) := fun w =>
    neg_nonneg.mpr (Real.log_nonpos (hpos w).le (hle w))
  have hfin := FinitePlace.hasFiniteMulSupport hx
  set S := hfin.toFinset ∪ T
  have hProdEq : ∏ᶠ w : FinitePlace F, w (R : F) = ∏ w ∈ S, w (R : F) :=
    finprod_eq_prod_of_mulSupport_subset _ (by
      intro w hw; simp [S, hfin.mem_toFinset.mpr hw])
  have hsum : ∑ w ∈ S, -Real.log (w (R : F)) = finrank ℚ F * Real.log R := by
    rw [Finset.sum_neg_distrib, ← Real.log_prod (fun w _ => (hpos w).ne'), ← hProdEq,
      FinitePlace.prod_eq_inv_abs_norm hx]
    have : (R : F) = algebraMap ℚ F (R : ℚ) := by simp
    rw [this, Algebra.norm_algebraMap]
    simp [Real.log_inv, Real.log_pow]
  rw [← hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right (fun w _ _ => hnn w)

end ValuationWitnessHeightReduction
end ArithmeticResults.LogCotangent2
