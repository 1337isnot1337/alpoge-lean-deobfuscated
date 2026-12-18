/- Reading edition
Shows standardness is preserved by sums, collects ultrafilter comparison lemmas for
limits, bounds the parameters of an admissible valuation family, and proves elementary
exponential inequalities used in asymptotic arguments.
-/

module

public import P.Auxiliary.S.SchemeLabeledTensorContextPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SchemeValueInequalities
open PartitionTensorValues
variable {ρ κ ρ' κ' : Type} {F : Flat} {I : Finset BinaryIndex} {E : Finset ℝ}

theorem is_standard_sum3 [DecidableEq ρ] [DecidableEq ρ'] {Q : PartitionPath BinaryIndex → Prop} {s : PathScheme BinaryIndex ρ κ}
    {s' : PathScheme BinaryIndex ρ' κ'} (hs : s.IsStandard Q) (hs' : s'.IsStandard Q) : (s.directSum s').IsStandard Q := by
  refine ⟨Sum.rec hs.1 hs'.1, ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := hs.2 j
    exact ⟨.inl i, by rintro (j' | j') <;> simp [PathScheme.directSum, PathScheme.glueWith, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 j
    exact ⟨.inr i, by rintro (j' | j') <;> simp [PathScheme.directSum, PathScheme.glueWith, hi]⟩

theorem positive_labels_of_standard_local [DecidableEq ρ] [Nonempty ρ] {s : PathScheme BinaryIndex ρ κ} (hs : s.IsStandard (Local2 I E)) :
    ∀ e ∈ E, 0 < e :=
  (hs.1 (hs.2 (Classical.arbitrary ρ)).choose).2.2.1

theorem tendsto_dyadic_scale_snd_zero : Tendsto (fun p : ℕ × ℕ => dyadicScale p.2) atTopCurryHyperfilter (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))
  simpa [dyadicScale, Function.comp_def] using
    h.sqrt.comp (tendsto_atTop.2 fun j => (eventually_pos_and_level_ge j).mono fun p hp => hp.2)

theorem tendsto_fst_nat_cast_at_top : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) atTopCurryHyperfilter atTop :=
  tendsto_natCast_atTop_atTop.comp <| tendsto_atTop.2 fun b =>
    eventually_curry_iff.2 <|
      (eventually_ge_atTop b).mono fun _ h => Eventually.of_forall fun _ => h

theorem limit_le_of_vanishing_errors {f g : ℕ × ℕ → ℝ} {a b : ℝ} (hf : Tendsto f ingredientsUltrafilter (𝓝 a))
    (hg : Tendsto g ingredientsUltrafilter (𝓝 b)) (K K' : ℝ)
    (h : ∀ᶠ p in atTopCurryHyperfilter, f p ≤ g p + K * dyadicScale p.2 + K' / p.1) : a ≤ b := by
  have hle : (ingredientsUltrafilter : Filter (ℕ × ℕ)) ≤ atTopCurryHyperfilter := Ultrafilter.of_le atTopCurryHyperfilter
  have h1 := (hg.add ((tendsto_dyadic_scale_snd_zero.const_mul K).mono_left hle)).add
    ((tendsto_const_nhds (x := K')).div_atTop tendsto_fst_nat_cast_at_top |>.mono_left hle)
  simp only [mul_zero, add_zero] at h1
  exact le_of_tendsto_of_tendsto hf h1 (hle h)

theorem limit_eq_of_eventually_eq {f g : ℕ × ℕ → ℝ} {a b : ℝ} (hf : Tendsto f ingredientsUltrafilter (𝓝 a))
    (hg : Tendsto g ingredientsUltrafilter (𝓝 b)) (h : ∀ᶠ p in atTopCurryHyperfilter, f p = g p) : a = b :=
  tendsto_nhds_unique_of_eventuallyEq hf hg (Ultrafilter.of_le atTopCurryHyperfilter h)

variable (Φ : BoundedValuationFamily F I E)

theorem g_univ_eq_G {p : ℕ × ℕ} (hp : 0 < p.1) : (Φ.Φ p).g univ = (Φ.Φ p).G := by
  have : Nonempty (univ : Finset (SchemeVertex E)) := ⟨⟨.inl false, mem_univ _⟩⟩
  rw [Φ.gEq, Flat.g_eq_half_support_integral, Φ.bigGEq p hp, halfSupport_eq_halfPerimeter, halfSupport_eq_halfPerimeter]
  congr 1
  ext
  simp

theorem exists_G_variance_bounds (hE : ∀ e ∈ E, 0 < e) :
    ∃ K : ℝ, ∀ p : ℕ × ℕ, 0 < p.1 → p.1 ≤ (Φ.Φ p).G ∧ (Φ.Φ p).G ≤ p.1 + K * dyadicScale p.2 := by
  obtain ⟨K, hK⟩ := exists_halfPerimeter_bounds hE
  exact ⟨K, fun p hp => by rw [Φ.bigGEq p hp]; exact hK p.2 p.1 (Nat.cast_nonneg _)⟩

theorem exists_g_subset_variance_bound (hE : ∀ e ∈ E, 0 < e) :
    ∃ K : ℝ, ∀ p : ℕ × ℕ, (Φ.Φ p).g (base_proof E) ≤ K * dyadicScale p.2 := by
  obtain ⟨n, e, he⟩ := exists_lp_isometry_of_opposite_pairs hE
  refine ⟨e (Fin.last n), fun p => ?_⟩
  have : Nonempty (base_proof E) := ⟨⟨_, false_mem_nontrue_vertices⟩⟩
  rw [Φ.gEq, Flat.g_eq_half_support_integral]
  exact half_support_nontrue_le hE p.2 (he.nonneg2 _) he.le_last_of_mem

private theorem exp_normalized_term_le {G L K b t c : ℝ} (hL : 0 < L) (hG : L ≤ G) (hK : K ≤ L) (hb : 1 ≤ b)
    (ht : |t| ≤ K) :
    Real.exp ((t / b + L * (Real.log b + c)) / G) ≤
      Real.exp (L * c / G) * (b + t / G + K ^ 2 / (G * L)) := by
  have hGPos3 : 0 < G := hL.trans_le hG
  have hBPos : 0 < b := one_pos.trans_le hb
  set x := t / b / G with hx
  have h1 : |x| ≤ 1 := by
    rw [hx, abs_div, abs_div, abs_of_pos hBPos, abs_of_pos hGPos3, div_div, div_le_one (by positivity)]
    nlinarith
  have hExpLogLeB : Real.exp (L * Real.log b / G) ≤ b := by
    rw [← Real.exp_log hBPos, Real.exp_le_exp, Real.exp_log hBPos, div_le_iff₀ hGPos3]
    nlinarith [Real.log_nonneg hb]
  have hx2 : b * x ^ 2 ≤ K ^ 2 / (G * L) := by
    rw [hx, div_div, div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul (sq_le_sq' (abs_le.1 ht).1 (abs_le.1 ht).2)
      (mul_le_mul_of_nonneg_left (hG.trans (le_mul_of_one_le_left hGPos3.le hb)) (mul_pos hBPos hGPos3).le)
      (by positivity) (sq_nonneg K)]
  rw [show (t / b + L * (Real.log b + c)) / G = L * c / G + (L * Real.log b / G + x) by
    rw [hx]; ring, Real.exp_add, Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  calc _ ≤ b * (1 + x + x ^ 2) := mul_le_mul hExpLogLeB
        (by linarith [(abs_le.1 (Real.abs_exp_sub_one_sub_id_le h1)).2])
        (Real.exp_pos _).le hBPos.le
    _ = b + t / G + b * x ^ 2 := by rw [hx]; field_simp
    _ ≤ _ := by linarith

theorem additive_bound_of_exp_sum {G L K b b' t t' c a : ℝ} (hL : 0 < L) (hG : L ≤ G) (hK : K ≤ L) (hb : 1 ≤ b)
    (hb' : 1 ≤ b') (ht : |t| ≤ K) (ht' : |t'| ≤ K)
    (h : Real.exp (a / G) ≤ Real.exp ((t / b + L * (Real.log b + c)) / G) +
      Real.exp ((t' / b' + L * (Real.log b' + c)) / G)) :
    (b + b') * (a - L * (Real.log (b + b') + c)) ≤
      t + t' + (b + b') * Real.log (b + b') * (G - L) + 2 * K ^ 2 / L := by
  have hGPos3 : 0 < G := hL.trans_le hG
  have hB : 0 < b + b' := by linarith
  set y := a / G - L * c / G - Real.log (b + b') with hy
  have h3 : Real.exp (a / G) = Real.exp (L * c / G) * ((b + b') * Real.exp y) := by
    rw [hy, Real.exp_sub, Real.exp_sub, Real.exp_log hB]
    field_simp
  have h5 : (b + b') * (y + 1) ≤ (b + b') + (t + t') / G + 2 * K ^ 2 / (G * L) := by
    refine le_of_mul_le_mul_left ?_ (Real.exp_pos (L * c / G))
    calc _ ≤ Real.exp (a / G) := h3 ▸ mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.add_one_le_exp y) hB.le) (Real.exp_pos _).le
      _ ≤ _ := h.trans (add_le_add (exp_normalized_term_le hL hG hK hb ht) (exp_normalized_term_le hL hG hK hb' ht'))
      _ = _ := by ring
  have hGMulSubNonneg := mul_nonneg hGPos3.le (sub_nonneg.2 h5)
  have h7 : G * ((b + b') + (t + t') / G + 2 * K ^ 2 / (G * L) - (b + b') * (y + 1)) =
      t + t' + (b + b') * Real.log (b + b') * (G - L) + 2 * K ^ 2 / L -
        (b + b') * (a - L * (Real.log (b + b') + c)) := by
    rw [hy]; field_simp; ring
  linarith

end AuxiliaryTheory.PlanarValuation.SchemeValueInequalities
