/- Reading edition
Proves that a shifted Gaussian sum at doubled decay is at most twice the squared norms of
the unary theta component, for p ≥ 100 and τ in the fundamental domain, by isolating
dominant terms.
-/

module
public import P.Arithmetic.U.UnaryThetaConcentrationStatements

@[expose] public section

namespace ArithmeticCore.ExtendedVars.HasNormalizerImage

open Real UpperHalfPlane ArithmeticResults
open scoped Classical

namespace UnaryThetaL2LowerBound

private lemma exp_neg_le_half_of_one_le {x : ℝ} (hx : 1 ≤ x) : exp (-x) ≤ 1 / 2 := by
  have h := Real.add_one_le_exp x
  have hpos := Real.exp_pos x
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ hpos (by norm_num)]
  linarith

private lemma summable_gaussian_tail_and_tsum_le (κ : ℝ) (hκ : 0 < κ) (N : ℕ) (hr : exp (-(κ * N / 2)) ≤ 1 / 2) :
    Summable (fun m : ℤ => if (N : ℤ) ≤ |m| then exp (-κ * m ^ 2) else 0) ∧
      ∑' m : ℤ, (if (N : ℤ) ≤ |m| then exp (-κ * m ^ 2) else 0) ≤ 4 * exp (-(κ * N ^ 2 / 2)) := by
  set r := exp (-(κ * N / 2)) with hrDef
  set C := exp (-(κ * N ^ 2 / 2)) with hCDef
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by linarith
  have hCNonneg : 0 ≤ C := (Real.exp_pos _).le
  have hSummable2 : Summable (fun n : ℕ => C * r ^ n) := (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hGeomSummable : Summable (fun n : ℕ => C * r ^ (n + 1)) :=
    (hSummable2.comp_injective (add_left_injective 1) : _)
  have hh : Summable (fun m : ℤ => C * r ^ m.natAbs) := by
    apply Summable.of_nat_of_neg_add_one
    · simpa using hSummable2
    · refine hGeomSummable.congr (fun n => ?_)
      congr 2
  have hle : ∀ m : ℤ, (if (N : ℤ) ≤ |m| then exp (-κ * m ^ 2) else 0) ≤ C * r ^ m.natAbs := by
    intro m
    split_ifs with hm
    · rw [hrDef, hCDef, ← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have ha : ((m.natAbs : ℕ) : ℝ) = |(m : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [ha]
      have hN : (N : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hm
      have hsq : (m : ℝ) ^ 2 = |(m : ℝ)| ^ 2 := (sq_abs _).symm
      have hNNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      rw [hsq]
      nlinarith [mul_le_mul_of_nonneg_left hN hκ.le, mul_le_mul_of_nonneg_left hN hNNonneg,
        mul_le_mul_of_nonneg_left hN (abs_nonneg (m : ℝ))]
    · exact mul_nonneg hCNonneg (pow_nonneg hr0 _)
  have hTermNonneg : ∀ m : ℤ, 0 ≤ (if (N : ℤ) ≤ |m| then exp (-κ * m ^ 2) else 0) := by
    intro m; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]
  have hs := Summable.of_nonneg_of_le hTermNonneg hle hh
  refine ⟨hs, ?_⟩
  calc ∑' m : ℤ, (if (N : ℤ) ≤ |m| then exp (-κ * m ^ 2) else 0)
      ≤ ∑' m : ℤ, C * r ^ m.natAbs := hs.tsum_le_tsum hle hh
    _ = ∑' n : ℕ, C * r ^ n + ∑' n : ℕ, C * r ^ (n + 1) := by
        rw [tsum_of_nat_of_neg_add_one]
        · congr 1
        · simpa using hSummable2
        · exact hGeomSummable.congr (fun n => by congr 2)
    _ ≤ ∑' n : ℕ, C * r ^ n + ∑' n : ℕ, C * r ^ n := by
        refine add_le_add le_rfl ?_
        exact hGeomSummable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hr0 hr1.le (Nat.le_succ n)) hCNonneg) hSummable2
    _ = 2 * (C * (1 - r)⁻¹) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]; ring
    _ ≤ 4 * C := by
        have h1 : (1 - r)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        nlinarith


private lemma norm_theta_exp_eq_gaussian (p : ℕ) (τ : ℍ) (m : ℤ) :
    ‖Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p))‖ =
      exp (-(2 * π * τ.im / (48 * p)) * m ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  have h : (2 * π * Complex.I * τ * m ^ 2 / (48 * p) : ℂ) =
      ((2 * π * m ^ 2 / (48 * p) : ℝ) : ℂ) * (Complex.I * τ) := by
    push_cast; ring
  rw [h, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]
  ring

private lemma eq_or_far_of_congr_48_and_p {p : ℕ} (hp : p.Prime) (hpGe4 : 100 ≤ p) {m m' : ℤ}
    (hModFortyEight : (m : ZMod 48) = m') (hModP : (m : ZMod p) = m') : m = m' ∨ 48 * (p : ℤ) ≤ |m - m'| := by
  have hcop : IsCoprime (48 : ℤ) p := by
    have h : Nat.Coprime 48 p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2
      (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega))
    exact_mod_cast Nat.isCoprime_iff_coprime.2 h
  have hDvdDiff : (48 : ℤ) ∣ m' - m := by exact_mod_cast (ZMod.intCast_eq_intCast_iff_dvd_sub m m' 48).1 hModFortyEight
  have dp : (p : ℤ) ∣ m' - m := (ZMod.intCast_eq_intCast_iff_dvd_sub m m' p).1 hModP
  obtain ⟨k, hk⟩ := hcop.mul_dvd hDvdDiff dp
  rcases eq_or_ne k 0 with rfl | hkReal
  · left; linarith
  · right
    have h1 : 1 ≤ |k| := Int.one_le_abs hkReal
    have hp0 : (0 : ℤ) ≤ p := by positivity
    rw [show m - m' = -(48 * p * k) by linarith, abs_neg, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℤ) ≤ 48 * p)]
    nlinarith

private lemma dominant_term_le_unaryTheta_norm {p : ℕ} [hpf : Fact p.Prime] (hpGe4 : 100 ≤ p) (c : ZMod 48) (τ : ℍ)
    (hy : 4 / 5 ≤ τ.im) (m₀ : ℤ) (hc : (m₀ : ZMod 48) = c) (hm : |m₀| ≤ 12 * p) :
    9 / 10 * exp (-(2 * π * τ.im / (48 * p)) * m₀ ^ 2) ≤ ‖unaryThetaComponent c τ (m₀ : ZMod p)‖ := by
  set β := 2 * π * τ.im / (48 * p) with hβ
  have hp1 : (100 : ℝ) ≤ p := by exact_mod_cast hpGe4
  have hBetaPos2 : 0 < β := by rw [hβ]; have := Real.pi_pos; positivity
  have hBetaP : β * p = π * τ.im / 24 := by rw [hβ]; field_simp; ring
  set f : ℤ → ℂ := fun m => if (m : ZMod 48) = c ∧ (m : ZMod p) = (m₀ : ZMod p) then
    Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p)) else 0 with hf
  have hθ : unaryThetaComponent c τ (m₀ : ZMod p) = ∑' m, f m := rfl
  set g : ℤ → ℝ := fun m => if ((36 * p : ℕ) : ℤ) ≤ |m| then exp (-β * m ^ 2) else 0 with hg
  have hr : exp (-(β * ((36 * p : ℕ) : ℝ) / 2)) ≤ 1 / 2 := by
    apply exp_neg_le_half_of_one_le
    push_cast
    nlinarith [Real.pi_gt_three]
  obtain ⟨hgs, hgt⟩ := summable_gaussian_tail_and_tsum_le β hBetaPos2 (36 * p) hr
  have hbound : ∀ m, ‖(if m = m₀ then 0 else f m)‖ ≤ g m := by
    intro m
    have hg0 : 0 ≤ g m := by
      rw [hg]; dsimp only; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]
    by_cases hmm : m = m₀
    · simpa [hmm] using hg0
    simp only [hmm, ↓reduceIte]
    rw [hf]
    dsimp only
    split_ifs with hCongr8
    · rcases eq_or_far_of_congr_48_and_p hpf.out hpGe4 (hCongr8.1.trans hc.symm) hCongr8.2 with h | h
      · exact absurd h hmm
      · have hmLarge : ((36 * p : ℕ) : ℤ) ≤ |m| := by
          push_cast
          have h3 := abs_sub_le m 0 m₀
          simp only [sub_zero, zero_sub, abs_neg] at h3
          linarith
        rw [hg]
        dsimp only
        simp only [hmLarge, ↓reduceIte]
        rw [norm_theta_exp_eq_gaussian]
    · simpa using hg0
  have hUpdateSummable : Summable (Function.update f m₀ 0) := by
    refine Summable.of_norm_bounded hgs (fun m => ?_)
    rw [Function.update_apply]
    exact hbound m
  have hsplit := hUpdateSummable.tsum_eq_add_tsum_ite' m₀
  have hfm : f m₀ = Complex.exp (2 * π * Complex.I * τ * m₀ ^ 2 / (48 * p)) := by
    rw [hf]; dsimp only; simp only [hc, and_self, ↓reduceIte]
  have hTailBound6 : ‖∑' m, (if m = m₀ then 0 else f m)‖ ≤ 4 * exp (-(β * ((36 * p : ℕ) : ℝ) ^ 2 / 2)) := by
    have hsn : Summable (fun m => ‖(if m = m₀ then 0 else f m)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hgs
    calc _ ≤ ∑' m, ‖(if m = m₀ then 0 else f m)‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' m, g m := hsn.tsum_le_tsum hbound hgs
      _ ≤ _ := hgt
  have hNormF : ‖f m₀‖ = exp (-β * m₀ ^ 2) := by rw [hfm, norm_theta_exp_eq_gaussian]
  have hmSqLe : (m₀ : ℝ) ^ 2 ≤ 144 * (p : ℝ) ^ 2 := by
    have h' : |(m₀ : ℝ)| ≤ 12 * p := by exact_mod_cast hm
    have := sq_abs (m₀ : ℝ)
    nlinarith [abs_nonneg (m₀ : ℝ)]
  have htail : 4 * exp (-(β * ((36 * p : ℕ) : ℝ) ^ 2 / 2)) ≤ 1 / 10 * exp (-β * m₀ ^ 2) := by
    push_cast
    set X := β * (p : ℝ) ^ 2 with hX
    have hTenLe : 10 ≤ X := by
      rw [hX, show β * (p : ℝ) ^ 2 = (β * p) * p by ring, hBetaP,
        show π * τ.im / 24 * p = π * (τ.im * p) / 24 by ring]
      have h1 : 80 ≤ τ.im * p := by nlinarith
      have h2 : 240 ≤ π * (τ.im * p) := by nlinarith [Real.pi_gt_three]
      linarith
    have e1 : exp (-(β * (36 * (p : ℝ)) ^ 2 / 2)) = exp (-(648 * X)) := by rw [hX]; ring_nf
    have e2 : exp (-(144 * X)) ≤ exp (-β * m₀ ^ 2) := by
      apply Real.exp_le_exp.2; rw [hX]; nlinarith
    have hExpSplit2 : exp (-(144 * X)) = exp (504 * X) * exp (-(648 * X)) := by
      rw [← Real.exp_add]; ring_nf
    have hExpLower3 := Real.add_one_le_exp (504 * X)
    have hExpPos5 := Real.exp_pos (-(648 * X))
    rw [e1]
    nlinarith
  rw [hθ, hsplit, ← hNormF]
  have hTriangle : ‖f m₀‖ ≤ ‖f m₀ + ∑' m, (if m = m₀ then 0 else f m)‖ +
      ‖∑' m, (if m = m₀ then 0 else f m)‖ := by
    simpa using norm_add_le (f m₀ + ∑' m, (if m = m₀ then 0 else f m))
      (-∑' m, (if m = m₀ then 0 else f m))
  rw [hNormF] at hTriangle ⊢
  linarith

end UnaryThetaL2LowerBound

open UnaryThetaL2LowerBound in
theorem unary_theta_l2_lower_bound : UnaryThetaL2LowerBound := by
  intro p hpf c τ hpGe4 hτ
  have hy : 4 / 5 ≤ τ.im := by
    have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
    have h0 := τ.im_pos
    nlinarith
  have hp1 : (100 : ℝ) ≤ p := by exact_mod_cast hpGe4
  set β' := 4 * π * τ.im / (48 * p) with hβ'
  have hBetaPos : 0 < β' := by rw [hβ']; have := Real.pi_pos; have := τ.im_pos; positivity
  have hBetaPrimeP : β' * p = π * τ.im / 12 := by rw [hβ']; field_simp; ring
  have hpy : 240 ≤ π * (τ.im * p) := by
    have h1 : 80 ≤ τ.im * p := by nlinarith
    nlinarith [Real.pi_gt_three]
  set S : Finset ℤ := (Finset.Icc (-(12 * p : ℤ)) (12 * p)).filter (fun m => (m : ZMod 48) = c)
    with hS
  set g : ℤ → ℝ := fun m => if ((12 * p : ℕ) : ℤ) ≤ |m| then exp (-β' * m ^ 2) else 0 with hg
  have hr : exp (-(β' * ((12 * p : ℕ) : ℝ) / 2)) ≤ 1 / 2 := by
    apply exp_neg_le_half_of_one_le
    push_cast
    rw [show β' * (12 * p) / 2 = 6 * (β' * p) by ring, hBetaPrimeP]
    nlinarith [Real.pi_gt_three]
  obtain ⟨hgs, hgt⟩ := summable_gaussian_tail_and_tsum_le β' hBetaPos (12 * p) hr
  have hg0 : ∀ m, 0 ≤ g m := fun m => by
    rw [hg]; dsimp only; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]
  set F : ℤ → ℝ := fun m => (if m ∈ S then exp (-β' * m ^ 2) else 0) + g m with hF
  have hRestrictedSummable : Summable (fun m : ℤ => if m ∈ S then exp (-β' * m ^ 2) else 0) :=
    summable_of_ne_finset_zero (s := S) (fun m hm => by simp [hm])
  have hFs : Summable F := hRestrictedSummable.add hgs
  have hF0 : ∀ m, 0 ≤ F m := fun m => by
    rw [hF]; dsimp only
    have := hg0 m
    split_ifs <;> [have := Real.exp_pos (-β' * m ^ 2); skip] <;> linarith
  set i : ℤ → ℤ := fun k => (c.val : ℤ) + 48 * k with hi
  have hinj : Function.Injective i := fun a b h => by simp only [hi] at h; omega
  have hTermLe : ∀ k : ℤ, exp (-β' * ((c.val : ℝ) + 48 * k) ^ 2) ≤ F (i k) := by
    intro k
    have hcast : ((i k : ℤ) : ℝ) = (c.val : ℝ) + 48 * k := by simp [hi]
    have hCongr : ((i k : ℤ) : ZMod 48) = c := by
      have h1 : ((i k : ℤ) : ZMod 48) = ((c.val : ℤ) : ZMod 48) :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 48).2 ⟨-k, by simp only [hi]; push_cast; ring⟩
      rw [h1, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hF]
    dsimp only
    rw [← hcast]
    by_cases hk : |i k| ≤ 12 * p
    · have hmem : i k ∈ S := by
        rw [hS, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨abs_le.1 hk, hCongr⟩
      simp only [hmem, ↓reduceIte]
      linarith [hg0 (i k)]
    · have hikLarge : ((12 * p : ℕ) : ℤ) ≤ |i k| := by push_cast; linarith
      have hgi : g (i k) = exp (-β' * ((i k : ℤ) : ℝ)  ^ 2) := by
        rw [hg]; dsimp only; simp only [hikLarge, ↓reduceIte]
      rw [hgi]
      split_ifs <;> [have := Real.exp_pos (-β' * ((i   k : ℤ) : ℝ) ^ 2); skip] <;> linarith
  have hSummable : Summable (fun k : ℤ => exp (-β' * ((c.val : ℝ) + 48 * k) ^ 2)) :=
    Summable.of_nonneg_of_le (fun k => (Real.exp_pos _).le) hTermLe (hFs.comp_injective hinj)
  have hG : shiftedGaussianSum c β' ≤ ∑ m ∈ S, exp (-β' * m ^ 2) + ∑' m, g m := by
    have h1 : shiftedGaussianSum c β' ≤ ∑' m, F m :=
      Summable.tsum_le_tsum_of_inj i hinj (fun m _ => hF0 m) hTermLe hSummable hFs
    have h2 : (∑ m ∈ S, if m ∈ S then exp (-β' * (m : ℝ) ^ 2) else 0) =
        ∑ m ∈ S, exp (-β' * (m : ℝ) ^ 2) :=
      Finset.sum_congr rfl (fun m hm => by simp only [hm, ↓reduceIte])
    rw [hF, hRestrictedSummable.tsum_add hgs, tsum_eq_sum (s := S) (fun m hm => by simp [hm]), h2] at h1
    exact h1
  have hcMem : (c.val : ℤ) ∈ S := by
    have := ZMod.val_lt c
    rw [hS, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hExpNonneg : ∀ m ∈ S, 0 ≤ exp (-β' * (m : ℝ) ^ 2) := fun m _ => (Real.exp_pos _).le
  have hcle : exp (-β' * ((c.val : ℤ) : ℝ) ^ 2) ≤ ∑ m ∈ S, exp (-β' * m ^ 2) :=
    Finset.single_le_sum hExpNonneg hcMem
  have htail : ∑' m, g m ≤ 1 / 10 * exp (-β' * ((c.val : ℤ) : ℝ) ^ 2) := by
    refine hgt.trans ?_
    push_cast
    set X := β' * (p : ℝ) ^ 2 with hX
    have hTwentyLeX : 20 ≤ X := by
      rw [hX, show β' * (p : ℝ) ^ 2 = (β' * p) * p by ring, hBetaPrimeP,
        show π * τ.im / 12 * p = π * (τ.im * p) / 12 by ring]
      linarith
    have hcSqLe : ((c.val : ℕ) : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 := by
      have := ZMod.val_lt c
      have h' : ((c.val : ℕ) : ℝ) ≤ p := by exact_mod_cast (by omega : c.val ≤ p)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) h' 2
    have e1 : exp (-(β' * (12 * (p : ℝ)) ^ 2 / 2)) = exp (-(72 * X)) := by rw [hX]; ring_nf
    have e2 : exp (-X) ≤ exp (-β' * ((c.val : ℕ) : ℝ) ^ 2) := by
      apply Real.exp_le_exp.2; rw [hX]; nlinarith
    have hExpSplit2 : exp (-X) = exp (71 * X) * exp (-(72 * X)) := by
      rw [← Real.exp_add]; ring_nf
    have hExpLower3 := Real.add_one_le_exp (71 * X)
    have hExpPos5 := Real.exp_pos (-(72 * X))
    rw [e1]
    nlinarith
  have hTermBound : ∀ m ∈ S, 81 / 100 * exp (-β' * (m : ℝ) ^ 2) ≤
      ‖unaryThetaComponent c τ ((m : ℤ) : ZMod p)‖ ^ 2 := by
    intro m hm
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at hm
    have h := dominant_term_le_unaryTheta_norm hpGe4 c τ hy m hm.2 (abs_le.2 hm.1)
    have hsq : 81 / 100 * exp (-β' * (m : ℝ) ^ 2) =
        (9 / 10 * exp (-(2 * π * τ.im / (48 * p)) * m ^ 2)) ^ 2 := by
      rw [mul_pow, sq (exp _), ← Real.exp_add, hβ']
      congr 1 <;> [norm_num; ring_nf]
    rw [hsq]
    exact pow_le_pow_left₀ (by positivity) h 2
  have hInjOn : Set.InjOn (fun m : ℤ => (m : ZMod p)) S := by
    intro x hx y hy' hxy
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx hy'
    rcases eq_or_far_of_congr_48_and_p hpf.out hpGe4 (hx.2.trans hy'.2.symm) hxy with h | h
    · exact h
    · exfalso
      rcases le_abs'.1 h with h' | h' <;> omega
  have hA : 81 / 100 * ∑ m ∈ S, exp (-β' * (m : ℝ) ^ 2) ≤
      ∑ x : ZMod p, ‖unaryThetaComponent c τ x‖ ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ m ∈ S, 81 / 100 * exp (-β' * (m : ℝ) ^ 2)
        ≤ ∑ m ∈ S, ‖unaryThetaComponent c τ ((m : ℤ) : ZMod p)‖ ^ 2 := Finset.sum_le_sum hTermBound
      _ = ∑ x ∈ S.image (fun m : ℤ => (m : ZMod p)), ‖unaryThetaComponent c τ x‖ ^ 2 :=
          (Finset.sum_image (f := fun x => ‖unaryThetaComponent c τ x‖ ^ 2) hInjOn).symm
      _ ≤ ∑ x : ZMod p, ‖unaryThetaComponent c τ x‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg (fun x => by positivity)
  have hsum : 0 ≤ ∑ x : ZMod p, ‖unaryThetaComponent c τ x‖ ^ 2 := by positivity
  linarith


end ArithmeticCore.ExtendedVars.HasNormalizerImage
