/- Reading edition
Combines finite-place integrality with archimedean house estimates for algebraic integers
to derive an upper bound for the sizes of successive minima.
-/

import P.Arithmetic.S.SuccessiveMinimaOverNumberFields

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module Matrix
open ArithmeticCore.NumberFields (fieldConstant2 IntegralScalingEstimates)
open StatementData (ht)

namespace scalingImpliesMinimaHeightBound

variable {F : Type} [Field F] [NumberField F]

theorem finite_place_integer_le_one6 (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one (K := F) (v := FinitePlace.maximalIdeal w) x

theorem finite_place_sum_le_one3 (w : FinitePlace F) {α : Type} (s : Finset α) (f : α → F)
    (hf : ∀ a ∈ s, w (f a) ≤ 1) : w (∑ a ∈ s, f a) ≤ 1 :=
  Finset.sum_induction f (fun x => w x ≤ 1)
    (fun x y hx hy => (FinitePlace.add_le w x y).trans (max_le hx hy)) (by simp) hf

theorem infinite_place_le_house14 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem house_le_exp_log_house (x : 𝓞 F) : house (x : F) ≤ Real.exp (ArithmeticCore.HeightElimination.logHouse x) := by
  rw [ArithmeticCore.HeightElimination.logHouse, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

end scalingImpliesMinimaHeightBound

theorem minima_upper_bound_of_house_bound : scalingImpliesMinimaHeightBound := by
  intro hB F ι _ _ _ _ s V Φ S hS C hC k
  obtain ⟨m, y, hm, -, hy⟩ := hB F (ι × Fin s) Finset.univ (fun p => V p.1 p.2)
  have hm' : (m : F) ≠ 0 := by exact_mod_cast hm
  have hsum : ∑ p ∈ (Finset.univ : Finset (ι × Fin s)), ht (V p.1 p.2) =
      ∑ l, ∑ a, ht (V l a) := Fintype.sum_prod_type _
  have hmul : ∀ i, V *ᵥ Pi.single i (m : F) = fun l => (y (l, i) : F) := by
    intro i
    ext l
    rw [(hy (l, i) (Finset.mem_univ _)).1, mulVec_single]
    simp [mul_comm]
  have hint : ∀ i, Pi.single i (m : F) ∈ integralLattice2 V Φ := by
    intro i w l
    rw [← mulVec_mulVec, hmul i]
    simp only [mulVec, dotProduct]
    refine scalingImpliesMinimaHeightBound.finite_place_sum_le_one3 w _ _ (fun j _ => ?_)
    rw [map_mul]
    calc w (Φ w l j) * w (y (j, i) : F) ≤ 1 * 1 :=
          mul_le_mul ((hS.2 w).2.1 l j) (scalingImpliesMinimaHeightBound.finite_place_integer_le_one6 w _)
            (apply_nonneg _ _) zero_le_one
      _ = 1 := one_mul 1
  have hsize : ∀ i, archimedeanSize V (Pi.single i (m : F)) ≤
      Real.exp (∑ l, ∑ a, ht (V l a) + 2 * fieldConstant2 F) := by
    intro i
    rw [archimedeanSize, hmul i]
    refine Real.iSup_le (fun w => Real.iSup_le (fun l => ?_) (Real.exp_pos _).le) (Real.exp_pos _).le
    refine (scalingImpliesMinimaHeightBound.infinite_place_le_house14 w _).trans
      ((scalingImpliesMinimaHeightBound.house_le_exp_log_house _).trans (Real.exp_le_exp.2 ?_))
    have h := (hy (l, i) (Finset.mem_univ _)).2
    rwa [hsum] at h
  obtain ⟨i, hi⟩ : ∃ i, Pi.single i (m : F) ∉
      Submodule.span F ((fun k' i => C i k') '' {k' | k' < k}) := by
    classical
    by_contra hNonzero
    have h : ∀ i, Pi.single i (m : F) ∈
        Submodule.span F ((fun k' i => C i k') '' {k' | k' < k}) :=
      fun i => by_contra fun hi => hNonzero ⟨i, hi⟩
    set W := Submodule.span F ((fun k' i => C i k') '' {k' | k' < k})
    have htop : W = ⊤ := by
      rw [eq_top_iff, ← (Pi.basisFun F (Fin s)).span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have e : Pi.basisFun F (Fin s) j = (m : F)⁻¹ • Pi.single j (m : F) := by
        ext l
        by_cases hl : l = j <;> simp [hl, hm']
      rw [e]
      exact W.smul_mem _ (h j)
    have hle : finrank F W ≤ k := by
      have h1 := finrank_span_finset_le_card (R := F)
        ((Finset.Iio k).image (fun k' (i : Fin s) => C i k'))
      have h2 : (((Finset.Iio k).image (fun k' (i : Fin s) => C i k') : Finset (Fin s → F)) :
          Set (Fin s → F)) = (fun k' i => C i k') '' {k' | k' < k} := by
        rw [Finset.coe_image, Finset.coe_Iio]
        rfl
      rw [h2] at h1
      exact h1.trans (Finset.card_image_le.trans (Fin.card_Iio k).le)
    rw [htop, finrank_top, Module.finrank_fin_fun] at hle
    exact absurd k.isLt (not_lt.2 hle)
  exact ((hC.2 k).2 _ (hint i) hi).trans (hsize i)

end ArithmeticCore.FixedDegree2
