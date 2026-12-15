/- Reading edition
For rational distance sets containing 0 and 1, shows each point has rational real part and
rational squared imaginary part, encodes it by a monic quadratic over ℚ, and derives a
point bound.
-/

module
public import P.Consequences.R.RationalDistanceLineOrCircleReduction

@[expose] public section

namespace ArithmeticResults.HyperellipticHeights

open Polynomial

private theorem rational_re_and_im_sq_of_rational_dist {S : Set ℂ} (hS : ArithmeticResults.HasRationalComplexDistances S)
    (h0 : 0 ∈ S) (h1 : 1 ∈ S) {z : ℂ} (hz : z ∈ S) :
    ∃ p : ℚ × ℚ, (p.1 : ℝ) = z.re ∧ (p.2 : ℝ) = z.im ^ 2 := by
  obtain ⟨q₀, hq₀⟩ := hS z hz 0 h0
  obtain ⟨q₁, hq₁⟩ := hS z hz 1 h1
  have e₀ := Complex.sq_norm (z - 0)
  have e₁ := Complex.sq_norm (z - 1)
  rw [hq₀, Complex.normSq_apply] at e₀
  rw [hq₁, Complex.normSq_apply] at e₁
  simp only [sub_zero, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im] at e₀ e₁
  have hTailBound : ((q₀ : ℝ) ^ 2 - (q₁ : ℝ) ^ 2 + 1) / 2 = z.re := by linear_combination (e₀ - e₁) / 2
  refine ⟨((q₀ ^ 2 - q₁ ^ 2 + 1) / 2, q₀ ^ 2 - ((q₀ ^ 2 - q₁ ^ 2 + 1) / 2) ^ 2), ?_, ?_⟩
  · push_cast
    exact hTailBound
  · push_cast
    linear_combination e₀ - (((q₀ : ℝ) ^ 2 - (q₁ : ℝ) ^ 2 + 1) / 2 + z.re) * hTailBound

private noncomputable def shiftedQuadratic (p : ℚ × ℚ) : ℚ[X] := (X - C p.1) ^ 2 + C p.2

private theorem shifted_quadratic_monic (p : ℚ × ℚ) : (shiftedQuadratic p).Monic := by
  unfold shiftedQuadratic
  monicity!

private theorem shifted_quadratic_nat_degree (p : ℚ × ℚ) : (shiftedQuadratic p).natDegree = 2 := by
  unfold shiftedQuadratic
  compute_degree!

private theorem shifted_quadratic_irreducible_of_pos {p : ℚ × ℚ} (hp : 0 < p.2) :
    Irreducible (shiftedQuadratic p) := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by simp [shifted_quadratic_nat_degree]) ?_
  intro x hx
  have : (x - p.1) ^ 2 + p.2 = 0 := by simpa [shiftedQuadratic] using hx
  nlinarith [sq_nonneg (x - p.1)]

private theorem shifted_quadratic_injective : Function.Injective shiftedQuadratic := by
  intro p q h
  have hp := congrArg (eval p.1) h
  have hq := congrArg (eval q.1) h
  simp only [shiftedQuadratic, eval_add, eval_pow, eval_sub, eval_X, eval_C] at hp hq
  have h₁ : (p.1 - q.1) ^ 2 = 0 := by linear_combination (hq - hp) / 2
  exact Prod.ext (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₁))
    (by linear_combination hp + h₁)

private theorem mem_pair_conj_of_re_eq_im_sq_eq {z z₀ : ℂ} (hTailBound : z.re = z₀.re)
    (hIndexEq10 : z.im ^ 2 = z₀.im ^ 2) : z ∈ ({z₀, (starRingEnd ℂ) z₀} : Finset ℂ) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hIndexEq10 with h | h
  · exact Finset.mem_insert.2 (Or.inl (Complex.ext hTailBound h))
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 (Complex.ext (by simpa using hTailBound)
      (by simpa using h)))

theorem rational_distance_bound_of_sextic_bound : OffAxisFromSexticBound := by
  intro B hH S hS h0 h1 hB
  by_contra hlt
  obtain ⟨T', hTPrimeSubset, hCardComplement⟩ :=
    Set.exists_subset_encard_eq (Order.add_one_le_of_lt (not_le.1 hlt))
  obtain ⟨T, rfl⟩ := (Set.finite_of_encard_eq_coe hCardComplement).exists_finset_coe
  rw [Set.encard_coe_eq_coe_finsetCard] at hCardComplement
  have hTcard : T.card = 5 := by exact_mod_cast hCardComplement
  have hTS : ∀ z ∈ T, z ∈ S ∧ z.im ≠ 0 := fun z hz ↦ hTPrimeSubset hz
  have key : ∀ z, ∃ p : ℚ × ℚ, z ∈ S → (p.1 : ℝ) = z.re ∧ (p.2 : ℝ) = z.im ^ 2 := by
    intro z
    by_cases hz : z ∈ S
    · obtain ⟨p, hp⟩ := rational_re_and_im_sq_of_rational_dist hS h0 h1 hz
      exact ⟨p, fun _ ↦ hp⟩
    · exact ⟨0, fun h ↦ absurd h hz⟩
  choose g hg using key
  have hFiberSum : ∀ p ∈ T.image g, (T.filter (g · = p)).card ≤ 2 := by
    intro p hp
    obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.1 hp
    refine (Finset.card_le_card (t := {z₀, (starRingEnd ℂ) z₀}) fun z hz ↦ ?_).trans
      Finset.card_le_two
    obtain ⟨hzBound3, hzSpec3⟩ := Finset.mem_filter.1 hz
    obtain ⟨hTailBound, hIndexEq10⟩ := hg z (hTS z hzBound3).1
    obtain ⟨hPowLeOne3, hImEq3⟩ := hg z₀ (hTS z₀ hz₀).1
    exact mem_pair_conj_of_re_eq_im_sq_eq (by rw [← hTailBound, ← hPowLeOne3, hzSpec3]) (by rw [← hIndexEq10, ← hImEq3, hzSpec3])
  have h3 : 3 ≤ (T.image g).card := by
    have := Finset.card_le_mul_card_image T 2 hFiberSum
    omega
  obtain ⟨V, hSubset20, hVBound8⟩ := Finset.exists_subset_card_eq h3
  have hpos : ∀ p ∈ V, 0 < p.2 := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (hSubset20 hp)
    have h := (hg w (hTS w hw).1).2
    have : (0 : ℝ) < ((g w).2 : ℝ) := by
      rw [h]
      exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (hTS w hw).2).symm
    exact_mod_cast this
  set f := ∏ p ∈ V, shiftedQuadratic p with hf
  have hirr : ∀ p ∈ V, Irreducible (shiftedQuadratic p) :=
    fun p hp ↦ shifted_quadratic_irreducible_of_pos (hpos p hp)
  have hsep : f.Separable := by
    refine separable_prod' (fun p hp q _ hNonzero ↦ ?_) fun p hp ↦ (hirr p hp).separable
    refine (hirr p hp).coprime_iff_not_dvd.2 fun hd ↦ hNonzero (shifted_quadratic_injective ?_)
    refine (eq_of_monic_of_dvd_of_natDegree_le (shifted_quadratic_monic p)
      (shifted_quadratic_monic q) hd ?_).symm
    rw [shifted_quadratic_nat_degree, shifted_quadratic_nat_degree]
  have hdeg : f.natDegree = 6 := by
    rw [hf, natDegree_prod_of_monic _ _ fun p _ ↦ shifted_quadratic_monic p]
    simp [shifted_quadratic_nat_degree, hVBound8]
  have hinj : Set.InjOn (fun z ↦ (g z).1) {z ∈ S | z.im = 0} := by
    intro z hz w hw h
    apply Complex.ext
    · rw [← (hg z hz.1).1, ← (hg w hw.1).1]
      exact_mod_cast h
    · rw [hz.2, hw.2]
  have hsub : (fun z ↦ (g z).1) '' {z ∈ S | z.im = 0} ⊆ Prod.fst '' superellipticPoints 2 f := by
    rintro _ ⟨z, ⟨hzLeS, hzIm⟩, rfl⟩
    have hsq : IsSquare (f.eval (g z).1) := by
      rw [hf, eval_prod]
      refine Finset.prod_induction _ IsSquare (fun _ _ ↦ IsSquare.mul) IsSquare.one fun p hp ↦ ?_
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (hSubset20 hp)
      obtain ⟨t, ht⟩ := hS z hzLeS w (hTS w hw).1
      refine ⟨t, ?_⟩
      have e := Complex.sq_norm (z - w)
      rw [ht, Complex.normSq_apply] at e
      simp only [Complex.sub_re, Complex.sub_im, hzIm] at e
      apply Rat.cast_injective (α := ℝ)
      simp only [shiftedQuadratic, eval_add, eval_pow, eval_sub, eval_X, eval_C]
      push_cast
      rw [(hg z hzLeS).1, (hg w (hTS w hw).1).1, (hg w (hTS w hw).1).2]
      linear_combination -e
    obtain ⟨y, hy⟩ := hsq
    exact ⟨((g z).1, y), show y ^ 2 = _ by rw [hy, sq], rfl⟩
  have hle := hinj.encard_image.symm.le.trans
    ((Set.encard_le_encard hsub).trans (Set.encard_image_le _ _))
  exact (hB.trans_le (hle.trans (hH f hdeg hsep.squarefree))).false

end ArithmeticResults.HyperellipticHeights
