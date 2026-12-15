/- Reading edition
Tracks rational height bounds through iterated growth functions under arithmetic
operations, proves a Gram-type identity for squared distances, and bounds heights of
constructed complex points.
-/

module
public import P.Consequences.R.RationalDistanceHeightReductions

@[expose] public section

namespace ArithmeticResults.HomogeneousMap

open ArithmeticCore.V.Vojta

variable {G : ℕ → ℕ} {g i : ℕ} {x y : ℚ}

private theorem bounded_iterate_mono (hG : Good G) (hx : RatHeightBound (G^[i] g) x) {j : ℕ} (hij : i ≤ j) :
    RatHeightBound (G^[j] g) x :=
  hx.mono (hG.iterate_growth_le_tower hij le_rfl)

private theorem bounded_mul_step (hG : Good G) (hx : RatHeightBound (G^[i] g) x)
    (hy : RatHeightBound (G^[i] g) y) : RatHeightBound (G^[i + 1] g) (x * y) :=
  (hx.mul hy).mono (hG.val_prod_le_add le_rfl le_rfl)

private theorem bounded_sq_step (hG : Good G) (hx : RatHeightBound (G^[i] g) x) :
    RatHeightBound (G^[i + 1] g) (x ^ 2) := by
  rw [sq]
  exact bounded_mul_step hG hx hx

private theorem bounded_div_step (hG : Good G) (hx : RatHeightBound (G^[i] g) x)
    (hy : RatHeightBound (G^[i] g) y) : RatHeightBound (G^[i + 1] g) (x / y) :=
  (hx.div3 hy).mono (hG.val_prod_le_add le_rfl le_rfl)

private theorem bounded_add_two_steps (hG : Good G) (hx : RatHeightBound (G^[i] g) x)
    (hy : RatHeightBound (G^[i] g) y) : RatHeightBound (G^[i + 2] g) (x + y) := by
  refine (hx.add hy).mono ?_
  have h := hG.val_add_le (hG.val_prod_le_add (i := i) (b := g) (x := G^[i] g) (y := G^[i] g) le_rfl le_rfl)
    (hG.val_prod_le_add (i := i) (b := g) (x := G^[i] g) (y := G^[i] g) le_rfl le_rfl)
  rw [mul_assoc, two_mul]
  exact h

private theorem bounded_sub_two_steps (hG : Good G) (hx : RatHeightBound (G^[i] g) x)
    (hy : RatHeightBound (G^[i] g) y) : RatHeightBound (G^[i + 2] g) (x - y) := by
  rw [sub_eq_add_neg]
  exact bounded_add_two_steps hG hx hy.neg2

private theorem bounded_small_nat (hG : Good G) {n : ℕ} (hn : n ≤ 999) :
    RatHeightBound (G^[2] g) n :=
  (RatHeightBound.natCast n).mono ((by omega : n + 1 ≤ 1000).trans (hG.thousand_le_iterate g))

private theorem complex_dist_sq_eq_re_sq_add_im_sq (p q : ℂ) : dist p q ^ 2 = (p.re - q.re) ^ 2 + (p.im - q.im) ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

private theorem dist_gram_identity (u₀ u₁ z o : ℂ) :
    (2 * dist u₀ u₁ ^ 2 * (dist z u₀ ^ 2 + dist o u₀ ^ 2 - dist z o ^ 2) -
        (dist z u₀ ^ 2 + dist u₀ u₁ ^ 2 - dist z u₁ ^ 2) *
          (dist o u₀ ^ 2 + dist u₀ u₁ ^ 2 - dist o u₁ ^ 2)) ^ 2 =
      (4 * dist z u₀ ^ 2 * dist u₀ u₁ ^ 2 - (dist z u₀ ^ 2 + dist u₀ u₁ ^ 2 - dist z u₁ ^ 2) ^ 2) *
        (4 * dist o u₀ ^ 2 * dist u₀ u₁ ^ 2 -
          (dist o u₀ ^ 2 + dist u₀ u₁ ^ 2 - dist o u₁ ^ 2) ^ 2) := by
  simp only [complex_dist_sq_eq_re_sq_add_im_sq]
  ring

theorem constructible_point_bounded : TwoAnchorDistanceReduction := by
  rintro G G' hGG' g u₀ u₁ z o hNonzero ⟨e, he, hde⟩ ⟨a, ha, hda⟩ ⟨c, hc, hdc⟩ ⟨b, hb, hdb⟩
    ⟨d, hd, hDegreeLe⟩ ⟨t, hdt⟩
  have hG := hGG'.1
  have he0 : e ≠ 0 := by
    rintro rfl
    exact hNonzero (dist_eq_zero.1 (by exact_mod_cast hde))
  set A := a ^ 2 + e ^ 2 - c ^ 2 with hA
  set B := b ^ 2 + e ^ 2 - d ^ 2 with hB
  set P := (4 * a ^ 2 * e ^ 2 - A ^ 2) * (4 * b ^ 2 * e ^ 2 - B ^ 2) with hP
  set Q := 2 * e ^ 2 * (a ^ 2 + b ^ 2 - t ^ 2) - A * B with hQ
  have hQP : Q ^ 2 = P := by
    have h := dist_gram_identity u₀ u₁ z o
    rw [hde, hda, hdc, hdb, hDegreeLe, hdt] at h
    exact_mod_cast h
  have ht : t ^ 2 = a ^ 2 + b ^ 2 - (A * B + Q) / (2 * e ^ 2) := by
    rw [hQ]
    field_simp
    ring
  have hsq {x : ℚ} (hx : RatHeightBound g x) : RatHeightBound (G^[1] g) (x ^ 2) :=
    bounded_sq_step (i := 0) hG hx
  have hProductBound5 : RatHeightBound (G^[5] g) A :=
    bounded_sub_two_steps hG (bounded_add_two_steps hG (hsq ha) (hsq he))
      (bounded_iterate_mono hG (hsq hc) (by norm_num))
  have hBBound7 : RatHeightBound (G^[5] g) B :=
    bounded_sub_two_steps hG (bounded_add_two_steps hG (hsq hb) (hsq he))
      (bounded_iterate_mono hG (hsq hd) (by norm_num))
  have h4 : RatHeightBound (G^[5] g) 4 :=
    bounded_iterate_mono hG (bounded_small_nat (n := 4) hG (by norm_num)) (by norm_num)
  have hfac {x X : ℚ} (hx : RatHeightBound g x) (hX : RatHeightBound (G^[5] g) X) :
      RatHeightBound (G^[8] g) (4 * x ^ 2 * e ^ 2 - X ^ 2) := by
    rw [mul_assoc]
    exact bounded_sub_two_steps hG (bounded_mul_step hG h4
      (bounded_iterate_mono hG (bounded_mul_step hG (hsq hx) (hsq he)) (by norm_num))) (bounded_sq_step hG hX)
  have hNinthIter : RatHeightBound (G^[9] g) Q := by
    refine RatHeightBound.of_sq ?_
    rw [hQP, hP]
    exact bounded_mul_step hG (hfac ha hProductBound5) (hfac hb hBBound7)
  have hnum : RatHeightBound (G^[11] g) (A * B + Q) :=
    bounded_add_two_steps hG (bounded_iterate_mono hG (bounded_mul_step hG hProductBound5 hBBound7) (by norm_num)) hNinthIter
  have hden : RatHeightBound (G^[11] g) (2 * e ^ 2) := by
    refine bounded_iterate_mono hG (bounded_mul_step hG (bounded_small_nat (n := 2) hG (by norm_num))
      (bounded_iterate_mono hG (hsq he) (by norm_num))) (by norm_num)
  have hFourteenBound2 : RatHeightBound (G^[14] g) t := by
    refine RatHeightBound.of_sq ?_
    rw [ht]
    exact bounded_sub_two_steps hG (bounded_iterate_mono hG (bounded_add_two_steps hG (hsq ha) (hsq hb)) (by norm_num))
      (bounded_div_step hG hnum hden)
  exact ⟨t, hFourteenBound2.mono (hGG'.le le_rfl (by norm_num)), hdt⟩

end ArithmeticResults.HomogeneousMap
