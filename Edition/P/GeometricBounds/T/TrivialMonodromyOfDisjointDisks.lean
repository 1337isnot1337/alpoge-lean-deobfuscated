/- Reading edition
Proves that the monodromy automorphism along a continuous loop of separable monic
polynomials is trivial whenever the roots stay inside disks with pairwise disjoint
real-part projections.
-/

import P.GeometricBounds.M.MonodromyStepInterface

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace ArithmeticCore.MilnorWood2.RootMonodromy.TrivialMonodromyDisjointDisks

open ArithmeticCore.MilnorWood2.Order ArithmeticCore.MilnorWood2.Monodromy Complex

private lemma exists_root_eq_of_prod_linear_eq {d : ℕ} {u v : Fin d → ℂ}
    (h : ∏ i, (X - C (u i)) = ∏ i, (X - C (v i))) (p : Fin d) : ∃ i, u p = v i := by
  have h1 : (∏ i, (X - C (v i))).eval (u p) = 0 := by
    rw [← h, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp)
  rw [eval_prod, Finset.prod_eq_zero_iff] at h1
  obtain ⟨i, -, hi⟩ := h1
  exact ⟨i, by simpa [sub_eq_zero] using hi⟩

private lemma re_root_mono {d : ℕ} (R : RootTrackingData d) (b : SeparableCoeffs d) {p q : Fin d} (h : p ≤ q) :
    (R.y b p).re ≤ (R.y b q).re :=
  (Prod.Lex.toLex_le_toLex'.1 ((R.sorted b).monotone h)).1

private lemma filter_le_eq_filter_lt_append_singleton {d : ℕ} : ∀ (L : List (Fin d)) (p : Fin d), L.Pairwise (· < ·) →
    p ∈ L → L.filter (fun q => decide (q ≤ p)) = L.filter (fun q => decide (q < p)) ++ [p]
  | [], p, _, hp => by simp at hp
  | a :: L, p, hL, hp => by
    rw [List.pairwise_cons] at hL
    rcases lt_trichotomy a p with h | h | h
    · have hp' : p ∈ L := by
        rcases List.mem_cons.1 hp with h' | h'
        · exact absurd h' (ne_of_gt h)
        · exact h'
      simp [h.le, h, filter_le_eq_filter_lt_append_singleton L p hL.2 hp']
    · subst h
      have h1 : L.filter (fun q => decide (q ≤ a)) = [] :=
        List.filter_eq_nil_iff.2 fun q hq => by simpa using hL.1 q hq
      have h2 : L.filter (fun q => decide (q < a)) = [] :=
        List.filter_eq_nil_iff.2 fun q hq => by simpa using (hL.1 q hq).le
      simp [h1, h2]
    · exfalso
      rcases List.mem_cons.1 hp with h' | h'
      · exact (ne_of_gt h) h'.symm
      · exact lt_asymm (hL.1 p h') h

private lemma orderedProd_Iic_eq_Iio_mul_gen {d : ℕ} (p : Fin d) :
    subsetWord (Finset.univ.filter (· ≤ p)) = subsetWord (Finset.univ.filter (· < p)) * gen p := by
  unfold subsetWord wordProduct2
  have e1 : (List.finRange d).filter (fun q => decide (q ∈ Finset.univ.filter (· ≤ p))) =
      (List.finRange d).filter (fun q => decide (q ≤ p)) := by
    apply List.filter_congr; intro q _; simp
  have e2 : (List.finRange d).filter (fun q => decide (q ∈ Finset.univ.filter (· < p))) =
      (List.finRange d).filter (fun q => decide (q < p)) := by
    apply List.filter_congr; intro q _; simp
  rw [e1, e2, filter_le_eq_filter_lt_append_singleton _ p (List.pairwise_lt_finRange d) (List.mem_finRange p)]
  simp

theorem monodromy_eq_one_of_disjoint_re_disks (hC : MonodromyFixesSplits) {d : ℕ} (R : RootTrackingData d) (x : ℝ → SeparableCoeffs d)
    (Z : ℝ → Fin d → ℂ) (c : Fin d → ℂ) (ρ : Fin d → ℝ) (g : MulAut (Order.InvolutionGroup d)) (hx : Continuous x)
    (hDataZ : ∀ θ, monicPolyOfCoeffs (x θ).1 = ∏ i, (X - C (Z θ i))) (hρ : ∀ θ i, ‖Z θ i - c i‖ ≤ ρ i)
    (hsep : ∀ i j, i ≠ j → (c i).re + ρ i < (c j).re - ρ j ∨ (c j).re + ρ j < (c i).re - ρ i)
    (hg : IsRegularAlong R.K x g) : g = 1 := by
  have hRootIndex : ∀ θ p, ∃ i, R.y (x θ) p = Z θ i := fun θ p =>
    exists_root_eq_of_prod_linear_eq ((R.prod (x θ)).symm.trans (hDataZ θ)) p
  have hReBounds : ∀ θ k, (c k).re - ρ k ≤ (Z θ k).re ∧ (Z θ k).re ≤ (c k).re + ρ k := by
    intro θ k
    have h1 := (abs_re_le_norm (Z θ k - c k)).trans (hρ θ k)
    rw [sub_re] at h1
    constructor <;> linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]
  have hRhoNonneg : ∀ k, 0 ≤ ρ k := fun k => (norm_nonneg _).trans (hρ 0 k)
  choose τ hτ using hRootIndex 0
  have hTauInj : Function.Injective τ := fun p q h =>
    (R.sorted (x 0)).injective (by simp only [hτ, h])
  have hSurjective2 := Finite.injective_iff_surjective.1 hTauInj
  have hReAvoid : ∃ a : ℝ, ∀ θ q, (R.y (x θ) q).re ≠ a := by
    refine ⟨1 + ∑ k, (|(c k).re| + |ρ k|), fun θ q hq => ?_⟩
    obtain ⟨k, hk⟩ := hRootIndex θ q
    have h1 := (hReBounds θ k).2
    have h2 : |(c k).re| + |ρ k| ≤ ∑ k, (|(c k).re| + |ρ k|) :=
      Finset.single_le_sum (f := fun k => |(c k).re| + |ρ k|) (fun k _ => by positivity)
        (Finset.mem_univ k)
    rw [hk] at hq
    linarith [le_abs_self (c k).re, le_abs_self (ρ k)]
  have hfix : ∀ p : Fin d, g (subsetWord (Finset.univ.filter (· ≤ p))) =
      subsetWord (Finset.univ.filter (· ≤ p)) := by
    intro p
    by_cases hp : (p : ℕ) + 1 < d
    · set p' : Fin d := ⟨p + 1, hp⟩ with hScale19
      have hpp' : p < p' := Fin.lt_def.2 (by simp [p'])
      have hTauNe : τ p ≠ τ p' := hTauInj.ne (ne_of_lt hpp')
      have hle := re_root_mono R (x 0) hpp'.le
      have hLiftAtP := hReBounds 0 (τ p)
      have hLiftAtPPrime := hReBounds 0 (τ p')
      rw [← hτ] at hLiftAtP hLiftAtPPrime
      have hSeparated : (c (τ p)).re + ρ (τ p) < (c (τ p')).re - ρ (τ p') := by
        rcases hsep _ _ hTauNe with h | h
        · exact h
        · exfalso; linarith
      set a := ((c (τ p)).re + ρ (τ p) + ((c (τ p')).re - ρ (τ p'))) / 2 with ha
      have hReNeA : ∀ θ q, (R.y (x θ) q).re ≠ a := by
        intro θ q hq
        obtain ⟨k, hk⟩ := hRootIndex θ q
        rw [hk] at hq
        have hLiftTheta := hReBounds θ k
        obtain ⟨q', rfl⟩ := hSurjective2 k
        have hTauNeLeft : τ q' ≠ τ p := by
          intro h; rw [h] at hLiftTheta hq; linarith
        have hTauNeRight : τ q' ≠ τ p' := by
          intro h; rw [h] at hLiftTheta hq; linarith
        have h1 : (c (τ p)).re + ρ (τ p) < (c (τ q')).re - ρ (τ q') := by
          rcases hsep _ _ hTauNeLeft with h | h
          · exfalso; linarith [hRhoNonneg (τ p)]
          · exact h
        have h2 : (c (τ q')).re + ρ (τ q') < (c (τ p')).re - ρ (τ p') := by
          rcases hsep _ _ hTauNeRight with h | h
          · exact h
          · exfalso; linarith [hRhoNonneg (τ p')]
        have u1 := hReBounds 0 (τ q')
        rw [← hτ] at u1
        have hPLtQ : p < q' := by
          by_contra hh; have := re_root_mono R (x 0) (not_lt.1 hh); linarith
        have hQLtPPrime : q' < p' := by
          by_contra hh; have := re_root_mono R (x 0) (not_lt.1 hh); linarith
        rw [Fin.lt_def] at hPLtQ hQLtPPrime
        simp only [p'] at hQLtPPrime
        omega
      have hFilterEq : (Finset.univ.filter fun i => (R.y (x 0) i).re < a) =
          Finset.univ.filter (· ≤ p) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hq
          by_contra hh
          have h3 : p' ≤ q := Fin.le_def.2 (by have := Fin.lt_def.1 (not_le.1 hh); simp only [p']; omega)
          have := re_root_mono R (x 0) h3
          linarith
        · intro hq
          have := re_root_mono R (x 0) hq
          linarith
      have h := (hC d R x a g hx hReNeA hg).2
      rw [hFilterEq] at h
      exact h
    · have hu : Finset.univ.filter (· ≤ p) = Finset.univ := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [Fin.le_def]; omega
      obtain ⟨a, ha⟩ := hReAvoid
      rw [hu]
      exact (hC d R x a g hx ha hg).1
  have hgen : ∀ p : Fin d, g (gen p) = gen p := by
    intro p
    have hlt : g (subsetWord (Finset.univ.filter (· < p))) = subsetWord (Finset.univ.filter (· < p)) := by
      by_cases h0 : (p : ℕ) = 0
      · have he : Finset.univ.filter (· < p) = (∅ : Finset (Fin d)) := by
          ext q; simp [Fin.lt_def, h0]
        have h1 : subsetWord (∅ : Finset (Fin d)) = 1 := by simp [subsetWord, wordProduct2]
        rw [he, h1, map_one]
      · have he : Finset.univ.filter (· < p) =
            Finset.univ.filter (· ≤ (⟨p - 1, by omega⟩ : Fin d)) := by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.lt_def, Fin.le_def]; omega
        rw [he]
        exact hfix _
    have h := hfix p
    rw [orderedProd_Iic_eq_Iio_mul_gen, map_mul, hlt] at h
    exact mul_left_cancel h
  have hm : g.toMonoidHom = (1 : MulAut (Order.InvolutionGroup d)).toMonoidHom :=
    PresentedGroup.ext fun i => by simpa [gen] using hgen i
  ext z
  exact DFunLike.congr_fun hm z

end ArithmeticCore.MilnorWood2.RootMonodromy.TrivialMonodromyDisjointDisks
