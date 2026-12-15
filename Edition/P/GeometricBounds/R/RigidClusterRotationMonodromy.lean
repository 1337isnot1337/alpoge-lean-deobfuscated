/- Reading edition
Orders cluster centers by real part and proves that rigid m-fold rotation of roots inside
real-separated disks produces a monotone cluster coloring realizing the corresponding
cluster-conjugation monodromy.
-/

import P.GeometricBounds.M.MonodromyStepInterface

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace ArithmeticCore.MilnorWood2.RootMonodromy.RigidClusterRotationMonodromy

open ArithmeticCore.MilnorWood2.Order ArithmeticCore.MilnorWood2.Monodromy ArithmeticCore.MilnorWood2.RootMonodromy Complex

open Classical in
private def centerReRank {d : ℕ} (c : Fin d → ℂ) (a : ℂ) : ℕ :=
  ((Finset.univ.filter fun k => (c k).re < a.re).image c).card

private lemma centerReRank_mono {d : ℕ} (c : Fin d → ℂ) {a b : ℂ} (h : a.re ≤ b.re) :
    centerReRank c a ≤ centerReRank c b := by
  classical
  unfold centerReRank
  apply Finset.card_le_card
  apply Finset.image_subset_image
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact lt_of_lt_of_le hk h

private lemma centerReRank_lt_of_re_lt {d : ℕ} (c : Fin d → ℂ) (k : Fin d) {b : ℂ} (h : (c k).re < b.re) :
    centerReRank c (c k) < centerReRank c b := by
  classical
  unfold centerReRank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨c k, Finset.mem_image.mpr ⟨k, by simp [h], rfl⟩, ?_⟩
    intro hk
    obtain ⟨k', hk', he⟩ := Finset.mem_image.mp hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk'
    rw [he] at hk'
    exact lt_irrefl _ hk'
  · apply Finset.image_subset_image
    intro k' hk'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
    exact lt_trans hk' h

private lemma re_mem_center_norm_interval (w c : ℂ) : c.re - ‖w - c‖ ≤ w.re ∧ w.re ≤ c.re + ‖w - c‖ := by
  have h := Complex.abs_re_le_norm (w - c)
  rw [Complex.sub_re] at h
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  constructor <;> linarith

private lemma re_root_mono2 {d : ℕ} (R : RootTrackingData d) (b : SeparableCoeffs d) {p q : Fin d} (h : p ≤ q) :
    (R.y b p).re ≤ (R.y b q).re := by
  have h' := (R.sorted b).monotone h
  rcases Prod.Lex.toLex_le_toLex.mp h' with h'' | ⟨h'', -⟩
  exacts [h''.le, h''.le]

theorem exists_monodromy_col_of_clusters (hB : columnRotationMonodromy) {d : ℕ} (R : RootTrackingData d) (x : ℝ → SeparableCoeffs d)
    (z c : Fin d → ℂ) (m : ℕ) (g : MulAut (Order.InvolutionGroup d)) (hx : Continuous x) (hz : Function.Injective z)
    (hsep : ∀ i j, c i ≠ c j → (c i).re + ‖z i - c i‖ < (c j).re - ‖z j - c j‖ ∨
      (c j).re + ‖z j - c j‖ < (c i).re - ‖z i - c i‖)
    (hRootsProd : ∀ θ : ℝ, monicPolyOfCoeffs (x θ).1 = ∏ i, (X - C (c i + exp (m * θ * I) * (z i - c i))))
    (hg : IsRegularAlong R.K x g) : ∃ col : Fin d → ℕ, Monotone col ∧ isColorTwist col m g ∧
      ∀ p q i j, R.y (x 0) p = z i → R.y (x 0) q = z j → (col p = col q ↔ c i = c j) := by
  classical
  have h0 : monicPolyOfCoeffs (x 0).1 = ∏ i, (X - C (z i)) := by
    rw [hRootsProd 0]
    simp
  have hmem : ∀ p, ∃ i, z i = R.y (x 0) p := by
    intro p
    have hRootEval : (monicPolyOfCoeffs (x 0).1).eval (R.y (x 0) p) = 0 := by
      rw [R.prod (x 0), Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp)
    rw [h0, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hRootEval
    obtain ⟨i, -, hi⟩ := hRootEval
    refine ⟨i, ?_⟩
    simp only [eval_sub, eval_X, eval_C] at hi
    exact (sub_eq_zero.mp hi).symm
  choose σ hσ using hmem
  have hSigmaInj : Function.Injective σ := by
    intro p q h
    apply (R.sorted (x 0)).injective
    show toLex ((R.y (x 0) p).re, (R.y (x 0) p).im) = toLex ((R.y (x 0) q).re, (R.y (x 0) q).im)
    rw [← hσ p, ← hσ q, h]
  have hSigmaBijective : Function.Bijective σ := Finite.injective_iff_bijective.mp hSigmaInj
  have hstrict : ∀ i j, c i ≠ c j → (c i).re < (c j).re ∨ (c j).re < (c i).re := by
    intro i j hij
    rcases hsep i j hij with h | h
    · left; linarith [norm_nonneg (z i - c i), norm_nonneg (z j - c j)]
    · right; linarith [norm_nonneg (z i - c i), norm_nonneg (z j - c j)]
  have hRankInj : ∀ p q, centerReRank c (c (σ p)) = centerReRank c (c (σ q)) → c (σ p) = c (σ q) := by
    intro p q h
    by_contra hNonzero
    rcases hstrict _ _ hNonzero with hl | hl
    · exact (centerReRank_lt_of_re_lt c _ hl).ne h
    · exact (centerReRank_lt_of_re_lt c _ hl).ne' h
  have hmono : Monotone fun p => centerReRank c (c (σ p)) := by
    intro p q hpq
    apply centerReRank_mono
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have hNonzero : c (σ p) ≠ c (σ q) := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have hDistinct := re_root_mono2 R (x 0) hpq
    rw [← hσ p, ← hσ q] at hDistinct
    have bp := re_mem_center_norm_interval (z (σ p)) (c (σ p))
    have hSep := re_mem_center_norm_interval (z (σ q)) (c (σ q))
    rcases hsep _ _ hNonzero with h | h
    · linarith [norm_nonneg (z (σ p) - c (σ p)), norm_nonneg (z (σ q) - c (σ q))]
    · linarith
  have hRankLt : ∀ p q, centerReRank c (c (σ p)) < centerReRank c (c (σ q)) →
      (c (σ p)).re + ‖R.y (x 0) p - c (σ p)‖ < (c (σ q)).re - ‖R.y (x 0) q - c (σ q)‖ := by
    intro p q hpq
    have hNonzero : c (σ p) ≠ c (σ q) := fun h => by rw [h] at hpq; exact lt_irrefl _ hpq
    rw [← hσ p, ← hσ q]
    rcases hsep _ _ hNonzero with h | h
    · exact h
    · exfalso
      have hReLt : (c (σ q)).re < (c (σ p)).re := by
        linarith [norm_nonneg (z (σ p) - c (σ p)), norm_nonneg (z (σ q) - c (σ q))]
      exact absurd (centerReRank_lt_of_re_lt c _ hReLt) (not_lt.mpr hpq.le)
  have hRotation : ∀ θ : ℝ, monicPolyOfCoeffs (x θ).1 =
      ∏ p, (X - C (c (σ p) + exp (m * θ * I) * (R.y (x 0) p - c (σ p)))) := by
    intro θ
    rw [hRootsProd θ]
    exact (Fintype.prod_bijective σ hSigmaBijective _ _ (fun p => by rw [← hσ p])).symm
  refine ⟨fun p => centerReRank c (c (σ p)), hmono,
    hB d R x (fun p => centerReRank c (c (σ p))) (fun p => c (σ p)) m g hx hmono hRankInj hRankLt hRotation hg, ?_⟩
  intro p q i j hp hq
  have hi : i = σ p := hz (hp.symm.trans (hσ p).symm)
  have hj : j = σ q := hz (hq.symm.trans (hσ q).symm)
  subst hi hj
  exact ⟨hRankInj p q, fun h => by simp only [h]⟩

end ArithmeticCore.MilnorWood2.RootMonodromy.RigidClusterRotationMonodromy
