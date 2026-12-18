/- Reading edition
Shows the class word log-count is antitone, integrable along adapted paths, rescales its
path integral, and bounds a scheme slice quantity by column-weighted path integrals plus a
log term.
-/

module

public import P.Auxiliary.L.LogFiberCardinalityBoundsPart2

@[expose] public section

open Finset MeasureTheory
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.MatrixConstruction2
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ} {j n : ℕ}
  {s : PathScheme BinaryIndex ρ κ} {τ : SchemeVertex E → κ ⊕ ρ → ℕ}

theorem log_class_word_count_antitone {Y Y' : ConfigPartition BinaryIndex} (h : Y ≤ Y') : logClassWordCount Y' I j ≤ logClassWordCount Y I j := by
  cases isEmpty_or_nonempty (CMFieldProperties2 I j)
  · simp [logClassWordCount]
  unfold logClassWordCount
  have hf : (CMFieldProperties2.component2 Y' : CMFieldProperties2 I j → ClassWord I j).FactorsThrough (CMFieldProperties2.component2 Y) :=
    fun _ _ => CMFieldProperties2.class_word_eq_of_le h
  refine Real.log_le_log (Nat.cast_pos.2 (card_pos.2 (univ_nonempty.image _))) (Nat.cast_le.2 ?_)
  refine card_le_card_of_surjOn (Function.extend (CMFieldProperties2.component2 Y) (CMFieldProperties2.component2 Y') id) fun _ hb => ?_
  obtain ⟨ω, -, rfl⟩ := mem_image.1 hb
  exact ⟨_, mem_image_of_mem _ (mem_univ ω), hf.extend_apply id ω⟩

theorem integrableOn_log_class_word_count {x : PartitionPath BinaryIndex} (hx : x.AdaptedTo I) (j : ℕ) :
    IntegrableOn (fun t => logClassWordCount (x t) I j) (Set.Ioi 0) := by
  obtain ⟨t₀, ht₀⟩ := hx.high
  have hanti : Antitone fun t => logClassWordCount (x t) I j := fun _ _ h => log_class_word_count_antitone (hx.mono h)
  refine ((hanti.antitoneOn _).integrableOn_isCompact (isCompact_Icc (a := 0) (b := t₀)))
    |>.of_forall_sdiff_eq_zero measurableSet_Ioi fun t ht => ?_
  rw [top_unique (ht₀.symm.le.trans (hx.mono (not_le.1 fun h => ht.2 ⟨le_of_lt ht.1, h⟩).le)),
    log_class_word_count_top]

theorem scaled_path_log_count_eq_integral (x : PartitionPath BinaryIndex) (I : Finset BinaryIndex) (j : ℕ) :
    scaledPathLogCount x I j = (∫ t in Set.Ioi (0 : ℝ), logClassWordCount (x (t * (dyadicScale j)⁻¹)) I j) / 2 := by
  have h := integral_comp_mul_right_Ioi (fun t => logClassWordCount (x t) I j) 0 (inv_pos.2 (dyadic_scale_pos j))
  simp only [zero_mul, inv_inv, smul_eq_mul] at h
  rw [h, scaledPathLogCount]
  ring

theorem support_integral_le_path_cost_sum (hx : ∀ c, (s.x c).AdaptedTo I) {M : ℝ} (hMNonneg10 : 0 ≤ M) (hM : ∀ e ∈ E, e ≤ M)
    (hn : 0 < n) (h : typeModel s I E j n τ ≠ 0) :
    layerIntegral (typeModel s I E j n τ) (fun e : E => e * dyadicScale j) ≤
      ∑ c, colCount τ c * scaledPathLogCount (s.x c) I j + M * Real.log (Fintype.card κ) * n := by
  have hw := dyadic_scale_pos j
  have hL : 0 ≤ (n : ℝ) * Real.log (Fintype.card κ) :=
    mul_nonneg n.cast_nonneg (Real.log_natCast_nonneg _)
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ,
      A = (Set.Ioc 0 (M * dyadicScale j)).indicator fun _ => n * Real.log (Fintype.card κ) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : κ → ℝ → ℝ,
      B = fun c t => colCount τ c * logClassWordCount (s.x c (t * (dyadicScale j)⁻¹)) I j := ⟨_, rfl⟩
  have hBi (c : κ) : IntegrableOn (B c) (Set.Ioi 0) := by
    subst hB
    exact ((integrableOn_Ioi_comp_mul_right_iff (fun t => logClassWordCount (s.x c t) I j) 0
      (inv_pos.2 hw)).2 (by simpa using integrableOn_log_class_word_count (hx c) j)).const_mul _
  have hIntegrable : IntegrableOn A (Set.Ioi 0) := by
    subst hA
    exact ((integrableOn_const (μ := volume) (s := Set.Ioc 0 (M * dyadicScale j))
      measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
  have hR (t : ℝ) : 0 ≤ A t + ∑ c, B c t := by
    subst hA hB
    exact add_nonneg (Set.indicator_nonneg (fun _ _ => hL) _)
      (sum_nonneg fun c _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
  have hS := integrable_finsetSum univ fun c _ => hBi c
  have key : layerIntegral (typeModel s I E j n τ) (fun e : E => e * dyadicScale j) * 2 ≤
      ∫ t in Set.Ioi 0, (A t + ∑ c, B c t) := by
    rw [layerIntegral, div_mul_cancel₀ _ two_ne_zero]
    refine integral_mono_of_nonneg (ae_of_all _ fun t => Real.iSup_nonneg fun e => ?_) (hIntegrable.add hS)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => Real.iSup_le (fun e => ?_) (hR t))
    · split_ifs
      exacts [log_support_card_nonneg _ _, le_rfl]
    · split_ifs with hte
      · have hScaledTLeE : t * (dyadicScale j)⁻¹ ≤ e := by
          simpa [hw.ne'] using mul_le_mul_of_nonneg_right hte (inv_nonneg.2 hw.le)
        subst hA hB
        dsimp only
        rw [Set.indicator_of_mem (show t ∈ Set.Ioc 0 (M * dyadicScale j) from
          ⟨ht, hte.trans (mul_le_mul_of_nonneg_right (hM e e.2) hw.le)⟩)]
        exact (path_log_support_card_le hn h e).trans (add_le_add le_rfl (sum_le_sum fun c _ =>
          mul_le_mul_of_nonneg_left (log_class_word_count_antitone ((hx c).mono hScaledTLeE)) (Nat.cast_nonneg _)))
      · exact hR t
  have hAint : ∫ t in Set.Ioi 0, A t = M * dyadicScale j * (n * Real.log (Fintype.card κ)) := by
    rw [hA, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 Set.Ioc_subset_Ioi_self,
      setIntegral_const, Real.volume_real_Ioc_of_le (mul_nonneg hMNonneg10 hw.le), smul_eq_mul, sub_zero]
  have hBint (c : κ) : ∫ t in Set.Ioi 0, B c t = 2 * (colCount τ c * scaledPathLogCount (s.x c) I j) := by
    subst hB
    rw [integral_const_mul, scaled_path_log_count_eq_integral]
    ring
  rw [integral_add hIntegrable hS, integral_finsetSum univ fun c _ => hBi c] at key
  simp only [hAint, hBint, ← mul_sum] at key
  nlinarith [variance_le_two j, mul_nonneg hMNonneg10 hL]

end AuxiliaryTheory.PlanarValuation.MatrixConstruction2
