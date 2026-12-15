/- Reading edition
Bounds pairs of integer vectors in a box whose quadratic form values agree up to sign
modulo a prime by counting orthogonal pairs and equal slopes.
-/

module

public import P.Consequences.M.ModularRatioCollisionBounds

@[expose] public section

namespace ArithmeticResults

open Finset Real SmallCoefficientHeightCount

private def binaryBilinearForm {p : ℕ} (α β γ : ZMod p) (u t : ℤ × ℤ) : ZMod p :=
  α * (u.1 : ZMod p) * (t.1 : ZMod p) + β * ((u.1 : ZMod p) * (t.2 : ZMod p) +
    (u.2 : ZMod p) * (t.1 : ZMod p)) + γ * (u.2 : ZMod p) * (t.2 : ZMod p)

private lemma binary_bilinear_form_symm {p : ℕ} (α β γ : ZMod p) (u t : ℤ × ℤ) :
    binaryBilinearForm α β γ u t = binaryBilinearForm α β γ t u := by
  unfold binaryBilinearForm; ring

private def orthogonalSlope {p : ℕ} [Fact p.Prime] (α β γ y : ZMod p) : ZMod p :=
  if β + γ * y = 0 then -β / γ else -(α + β * y) / (β + γ * y)

private lemma orthogonal_slope_injective {p : ℕ} [Fact p.Prime] {α β γ : ZMod p} (hγ : γ ≠ 0)
    (hd : α * γ - β ^ 2 ≠ 0) : Function.Injective (orthogonalSlope α β γ) := by
  intro y y' h
  unfold orthogonalSlope at h
  split_ifs at h with h1 h2 h2
  · have : γ * (y - y') = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.mp this with h3 | h3
    · exact absurd h3 hγ
    · exact sub_eq_zero.mp h3
  · exfalso; apply hd
    rw [div_eq_div_iff hγ h2] at h
    linear_combination h
  · exfalso; apply hd
    rw [div_eq_div_iff h1 hγ] at h
    linear_combination -h
  · rw [div_eq_div_iff h1 h2] at h
    have : (α * γ - β ^ 2) * (y - y') = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h3 | h3
    · exact absurd h3 hd
    · exact sub_eq_zero.mp h3

private lemma slope_eq_of_orthogonal {p : ℕ} [Fact p.Prime] {α β γ : ZMod p}
    (hd : α * γ - β ^ 2 ≠ 0) {x₁ x₂ y₁ y₂ : ZMod p} (hx : x₁ ≠ 0) (hy : y₁ ≠ 0)
    (h : α * x₁ * y₁ + β * (x₁ * y₂ + x₂ * y₁) + γ * x₂ * y₂ = 0) :
    x₂ / x₁ = orthogonalSlope α β γ (y₂ / y₁) := by
  have hx2 : x₂ = x₂ / x₁ * x₁ := (div_mul_cancel₀ x₂ hx).symm
  have hy2 : y₂ = y₂ / y₁ * y₁ := (div_mul_cancel₀ y₂ hy).symm
  generalize x₂ / x₁ = x at hx2 ⊢
  generalize y₂ / y₁ = y at hy2 ⊢
  subst hx2 hy2
  have E : α + β * x + β * y + γ * x * y = 0 := by
    have : x₁ * y₁ * (α + β * x + β * y + γ * x * y) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' (mul_ne_zero hx hy)
    · exact h'
  unfold orthogonalSlope
  split_ifs with hb
  · exfalso; apply hd
    have h1 : α + β * y = 0 := by linear_combination E - x * hb
    linear_combination γ * h1 - β * hb
  · rw [eq_div_iff hb]; linear_combination E

private lemma orthogonal_count_left_axis (p : ℕ) [Fact p.Prime] (α β γ : ZMod p) (hγ : γ ≠ 0)
    (N M : ℕ) (hMp : 2 * M < p) :
    #{z ∈ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) ×ˢ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) |
      z.1.1 = 0 ∧ binaryBilinearForm α β γ z.1 z.2 = 0} ≤ 2 * ((2 * N + 1) * (2 * M + 1)) := by
  set BoundedWittIndex := Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M
  have hBEstimate : #BoundedWittIndex = (2 * N + 1) * (2 * M + 1) := by
    rw [card_product, Int.card_Icc, Int.card_Icc]; congr 1 <;> omega
  have hsub : {z ∈ BoundedWittIndex ×ˢ BoundedWittIndex | z.1.1 = 0 ∧ binaryBilinearForm α β γ z.1 z.2 = 0} ⊆
      ({((0 : ℤ), (0 : ℤ))} ×ˢ BoundedWittIndex) ∪
        ({u ∈ BoundedWittIndex | u.1 = 0} ×ˢ {t ∈ BoundedWittIndex | β * (t.1 : ZMod p) + γ * (t.2 : ZMod p) = 0}) := by
    rintro ⟨⟨u₁, secondVolume⟩, ⟨t₁, t₂⟩⟩ hz
    simp only [BoundedWittIndex, mem_filter, mem_product, mem_Icc] at hz
    obtain ⟨⟨⟨⟨hu1, huOne2⟩, hu2, hFirstProduct3⟩, ht⟩, h1, h2⟩ := hz
    subst h1
    simp only [BoundedWittIndex, mem_union, mem_product, mem_singleton, mem_filter, mem_Icc, Prod.mk.injEq]
    by_cases hu : secondVolume = 0
    · exact Or.inl ⟨by simp [hu], ht⟩
    · right
      have hNonzero : (secondVolume : ZMod p) ≠ 0 :=
        int_cast_zmod_ne_zero_of_abs_lt hu (by have := abs_le.mpr ⟨hu2, hFirstProduct3⟩; omega)
      simp only [binaryBilinearForm, Int.cast_zero] at h2
      have h3 : (secondVolume : ZMod p) * (β * t₁ + γ * t₂) = 0 := by linear_combination h2
      exact ⟨⟨⟨⟨hu1, huOne2⟩, hu2, hFirstProduct3⟩, trivial⟩, ht, (mul_eq_zero.mp h3).resolve_left hNonzero⟩
  have hA : #{u ∈ BoundedWittIndex | u.1 = 0} ≤ 2 * M + 1 := by
    have := card_le_card_of_injOn (s := {u ∈ BoundedWittIndex | u.1 = 0}) Prod.snd
      (t := Icc (-(M : ℤ)) M) (by
        intro u hu
        simp only [BoundedWittIndex, coe_filter, mem_product, Set.mem_ofPred_eq] at hu
        exact hu.1.2) (by
        rintro ⟨u₁, secondVolume⟩ hu ⟨w₁, w₂⟩ hw (h : secondVolume = w₂)
        simp only [BoundedWittIndex, coe_filter, Set.mem_ofPred_eq] at hu hw
        rw [hu.2, hw.2, h])
    rw [Int.card_Icc] at this; omega
  have hB : #{t ∈ BoundedWittIndex | β * (t.1 : ZMod p) + γ * (t.2 : ZMod p) = 0} ≤ 2 * N + 1 := by
    have := card_le_card_of_injOn (s := {t ∈ BoundedWittIndex | β * (t.1 : ZMod p) + γ * (t.2 : ZMod p) = 0})
      Prod.fst (t := Icc (-(N : ℤ)) N) (by
        intro u hu
        simp only [BoundedWittIndex, coe_filter, mem_product, Set.mem_ofPred_eq] at hu
        exact hu.1.1) (by
        rintro ⟨u₁, secondVolume⟩ hu ⟨w₁, w₂⟩ hw (h : u₁ = w₁)
        simp only [BoundedWittIndex, coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hu hw
        subst h
        by_contra hNonzero
        have hne' : secondVolume - w₂ ≠ 0 := fun h' => hNonzero (by rw [sub_eq_zero.mp h'])
        have hc := int_cast_zmod_ne_zero_of_abs_lt (p := p) hne' (by
          have := abs_le.mpr (⟨by omega, by omega⟩ : -(2 * (M : ℤ)) ≤ secondVolume - w₂ ∧ secondVolume - w₂ ≤ 2 * M)
          omega)
        apply hc
        have h3 : γ * ((secondVolume - w₂ : ℤ) : ZMod p) = 0 := by
          push_cast; linear_combination hu.2 - hw.2
        exact (mul_eq_zero.mp h3).resolve_left hγ)
    rw [Int.card_Icc] at this; omega
  calc #{z ∈ BoundedWittIndex ×ˢ BoundedWittIndex | z.1.1 = 0 ∧ binaryBilinearForm α β γ z.1 z.2 = 0}
      ≤ #(({((0 : ℤ), (0 : ℤ))} ×ˢ BoundedWittIndex) ∪
        ({u ∈ BoundedWittIndex | u.1 = 0} ×ˢ {t ∈ BoundedWittIndex | β * (t.1 : ZMod p) + γ * (t.2 : ZMod p) = 0})) :=
        card_le_card hsub
    _ ≤ #({((0 : ℤ), (0 : ℤ))} ×ˢ BoundedWittIndex) +
        #({u ∈ BoundedWittIndex | u.1 = 0} ×ˢ {t ∈ BoundedWittIndex | β * (t.1 : ZMod p) + γ * (t.2 : ZMod p) = 0}) :=
        card_union_le _ _
    _ ≤ 2 * ((2 * N + 1) * (2 * M + 1)) := by
        rw [card_product, card_singleton, one_mul, hBEstimate, card_product]
        have := Nat.mul_le_mul hA hB
        nlinarith

private lemma orthogonal_count_right_axis (p : ℕ) [Fact p.Prime] (α β γ : ZMod p) (hγ : γ ≠ 0)
    (N M : ℕ) (hMp : 2 * M < p) :
    #{z ∈ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) ×ˢ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) |
      z.2.1 = 0 ∧ binaryBilinearForm α β γ z.1 z.2 = 0} ≤ 2 * ((2 * N + 1) * (2 * M + 1)) := by
  refine le_trans (card_le_card_of_injOn Prod.swap ?_ ?_) (orthogonal_count_left_axis p α β γ hγ N M hMp)
  · intro z hz
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hz ⊢
    exact ⟨⟨hz.1.2, hz.1.1⟩, hz.2.1, by rw [binary_bilinear_form_symm]; exact hz.2.2⟩
  · intro z _ w _ h
    exact Prod.swap_injective h

private lemma orthogonal_count_le_equal_slope_count (p : ℕ) [Fact p.Prime] (α β γ : ZMod p) (hγ : γ ≠ 0)
    (hd : α * γ - β ^ 2 ≠ 0) (N M : ℕ) (hpBound : N < p) :
    #{z ∈ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) ×ˢ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) |
      z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ binaryBilinearForm α β γ z.1 z.2 = 0} ≤
    #{z ∈ ({a ∈ Icc (-(N : ℤ)) N | a ≠ 0} ×ˢ Icc (-(M : ℤ)) M) ×ˢ
        ({a ∈ Icc (-(N : ℤ)) N | a ≠ 0} ×ˢ Icc (-(M : ℤ)) M) |
        (z.1.2 : ZMod p) / (z.1.1 : ZMod p) = (z.2.2 : ZMod p) / (z.2.1 : ZMod p)} := by
  set S := {a ∈ Icc (-(N : ℤ)) N | a ≠ 0} ×ˢ Icc (-(M : ℤ)) M
  set σ : ℤ × ℤ → ZMod p := fun u => (u.2 : ZMod p) / (u.1 : ZMod p) with hσ
  have hsub : {z ∈ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) ×ˢ
        (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) |
        z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ binaryBilinearForm α β γ z.1 z.2 = 0} ⊆
      {z ∈ S ×ˢ S | σ z.1 = orthogonalSlope α β γ (σ z.2)} := by
    rintro ⟨⟨u₁, secondVolume⟩, ⟨t₁, t₂⟩⟩ hz
    simp only [mem_filter, mem_product, mem_Icc] at hz
    obtain ⟨⟨⟨hu1, hu2⟩, htLower, hSq⟩, h1, h2, h3⟩ := hz
    simp only [S, mem_filter, mem_product, mem_Icc]
    refine ⟨⟨⟨⟨hu1, h1⟩, hu2⟩, ⟨htLower, h2⟩, hSq⟩, ?_⟩
    have hx : (u₁ : ZMod p) ≠ 0 :=
      int_cast_zmod_ne_zero_of_abs_lt h1 (by have := abs_le.mpr hu1; omega)
    have hy : (t₁ : ZMod p) ≠ 0 :=
      int_cast_zmod_ne_zero_of_abs_lt h2 (by have := abs_le.mpr htLower; omega)
    exact slope_eq_of_orthogonal hd hx hy h3
  have h2 := twice_cross_collisions_le_self S S σ (fun t => orthogonalSlope α β γ (σ t))
  have h3 : #{z ∈ S ×ˢ S | orthogonalSlope α β γ (σ z.1) = orthogonalSlope α β γ (σ z.2)} =
      #{z ∈ S ×ˢ S | σ z.1 = σ z.2} := by
    congr 1
    exact filter_congr fun z _ => (orthogonal_slope_injective hγ hd).eq_iff
  have h4 := card_le_card hsub
  change _ ≤ #{z ∈ S ×ˢ S | σ z.1 = σ z.2}
  omega

private lemma auxiliary_count_le (a b P : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) (hbData : 4 * b < P) :
    2 * ((2 * (2 * a) + 1) * (2 * (2 * b) + 1)) + 2 * ((2 * (2 * a) + 1) * (2 * (2 * b) + 1)) +
      (4 * (2 * a) * (2 * b) / P + 1) *
        (8 * (2 * a * (2 * b) * (1 + log (2 * a)) ^ 2) + (2 * (2 * a) + 1) ^ 2) ≤
      10 ^ 5 * (1 + a * b / P) * (a * b) * (1 + log a) ^ 2 := by
  have hb : 1 ≤ b := ha.trans hab
  have hP : 0 < P := by linarith
  have hMulBound23 : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
  have hale : a ≤ a * b := le_mul_of_one_le_right (by linarith) hb
  have hbUpper : b ≤ a * b := le_mul_of_one_le_left (by linarith) ha
  have haLe : a * a ≤ a * b := mul_le_mul_of_nonneg_left hab (by linarith)
  have hLogA2 : 0 ≤ log a := log_nonneg ha
  have hLogTwo : log (2 * a) = log 2 + log a := log_mul two_ne_zero (by linarith)
  have hLogTwo3 : log 2 < 1 := by have := log_two_lt_d9; linarith
  have hLogProdQPrime : 0 < log 2 := log_pos one_lt_two
  have hLBound : 0 ≤ 1 + log (2 * a) := by rw [hLogTwo]; linarith
  have hLBound2 : 1 + log (2 * a) ≤ 2 * (1 + log a) := by rw [hLogTwo]; linarith
  have hL2 : (1 + log (2 * a)) ^ 2 ≤ 4 * (1 + log a) ^ 2 := by
    have := pow_le_pow_left₀ hLBound hLBound2 2
    linarith [show (2 * (1 + log a)) ^ 2 = 4 * (1 + log a) ^ 2 by ring]
  have hEllLower3 : 1 ≤ (1 + log a) ^ 2 := one_le_pow₀ (by linarith)
  have hY : a * b ≤ a * b * (1 + log a) ^ 2 := le_mul_of_one_le_right (by linarith) hEllLower3
  have hMulAux12 : a * b * (1 + log (2 * a)) ^ 2 ≤ a * b * (4 * (1 + log a) ^ 2) :=
    mul_le_mul_of_nonneg_left hL2 (by linarith)
  have e1 : 2 * ((2 * (2 * a) + 1) * (2 * (2 * b) + 1)) = 32 * (a * b) + 8 * a + 8 * b + 2 := by
    ring
  have e2 : 8 * (2 * a * (2 * b) * (1 + log (2 * a)) ^ 2) + (2 * (2 * a) + 1) ^ 2 =
      32 * (a * b * (1 + log (2 * a)) ^ 2) + 16 * (a * a) + 8 * a + 1 := by ring
  have t2 : 8 * (2 * a * (2 * b) * (1 + log (2 * a)) ^ 2) + (2 * (2 * a) + 1) ^ 2 ≤
      153 * (a * b * (1 + log a) ^ 2) := by
    rw [e2]; nlinarith
  have hX : 0 ≤ a * b / P := by positivity
  have hFactorAux4 : 4 * (2 * a) * (2 * b) / P = 16 * (a * b / P) := by ring
  have hEstimate13 := mul_le_mul_of_nonneg_left t2 (by positivity : (0 : ℝ) ≤ 16 * (a * b / P) + 1)
  have hXY : 0 ≤ a * b / P * (a * b * (1 + log a) ^ 2) := by positivity
  rw [hFactorAux4, e1]
  have e3 : 10 ^ 5 * (1 + a * b / P) * (a * b) * (1 + log a) ^ 2 =
      10 ^ 5 * (a * b * (1 + log a) ^ 2) + 10 ^ 5 * (a * b / P * (a * b * (1 + log a) ^ 2)) := by
    ring
  have hEstimate12 : (16 * (a * b / P) + 1) * (153 * (a * b * (1 + log a) ^ 2)) =
      2448 * (a * b / P * (a * b * (1 + log a) ^ 2)) + 153 * (a * b * (1 + log a) ^ 2) := by ring
  rw [e3]
  linarith

private lemma orthogonal_box_count_bound (p : ℕ) [Fact p.Prime] (α β γ : ZMod p) (hγ : γ ≠ 0)
    (hd : α * γ - β ^ 2 ≠ 0) (A B : ℕ) (hA : 1 ≤ A) (hAB : A ≤ B) (hBMax : 4 * B < p) :
    (#{z ∈ (Icc (-((2 * A : ℕ) : ℤ)) ((2 * A : ℕ) : ℤ) ×ˢ
          Icc (-((2 * B : ℕ) : ℤ)) ((2 * B : ℕ) : ℤ))
        ×ˢ (Icc (-((2 * A : ℕ) : ℤ)) ((2 * A : ℕ) : ℤ) ×ˢ
          Icc (-((2 * B : ℕ) : ℤ)) ((2 * B : ℕ) : ℤ)) |
        binaryBilinearForm α β γ z.1 z.2 = 0} : ℝ) ≤
      10 ^ 5 * (1 + A * B / p) * (A * B) * (1 + log A) ^ 2 := by
  set BoundedWittIndex := Icc (-((2 * A : ℕ) : ℤ)) ((2 * A : ℕ) : ℤ) ×ˢ
    Icc (-((2 * B : ℕ) : ℤ)) ((2 * B : ℕ) : ℤ)
  have hsplit : {z ∈ BoundedWittIndex ×ˢ BoundedWittIndex | binaryBilinearForm α β γ z.1 z.2 = 0} ⊆
      ({z ∈ BoundedWittIndex ×ˢ BoundedWittIndex | z.1.1 = 0 ∧ binaryBilinearForm α β γ z.1 z.2 = 0} ∪
        {z ∈ BoundedWittIndex ×ˢ BoundedWittIndex | z.2.1 = 0 ∧ binaryBilinearForm α β γ z.1 z.2 = 0}) ∪
        {z ∈ BoundedWittIndex ×ˢ BoundedWittIndex | z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ binaryBilinearForm α β γ z.1 z.2 = 0} := by
    intro z hz
    simp only [mem_filter, mem_union] at hz ⊢
    by_cases h1 : z.1.1 = 0
    · exact Or.inl (Or.inl ⟨hz.1, h1, hz.2⟩)
    by_cases h2 : z.2.1 = 0
    · exact Or.inl (Or.inr ⟨hz.1, h2, hz.2⟩)
    exact Or.inr ⟨hz.1, h1, h2, hz.2⟩
  have hcard := (card_le_card hsplit).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hA3 := orthogonal_count_left_axis p α β γ hγ (2 * A) (2 * B) (by omega)
  have hBControl := orthogonal_count_right_axis p α β γ hγ (2 * A) (2 * B) (by omega)
  have hTrans := orthogonal_count_le_equal_slope_count p α β γ hγ hd (2 * A) (2 * B) (by omega)
  have hE := modular_ratio_collisions_le p (2 * A) (2 * B) (by omega)
  have combinedOffset : ((2 * A : ℕ) : ℝ) = 2 * (A : ℝ) := by push_cast; ring
  have modelInst : ((2 * B : ℕ) : ℝ) = 2 * (B : ℝ) := by push_cast; ring
  have hBothNonzeroCount : (#{z ∈ BoundedWittIndex ×ˢ BoundedWittIndex | z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ binaryBilinearForm α β γ z.1 z.2 = 0} : ℝ) ≤
      (4 * (2 * (A : ℝ)) * (2 * (B : ℝ)) / p + 1) *
        (8 * (2 * (A : ℝ) * (2 * (B : ℝ)) * (1 + log (2 * (A : ℝ))) ^ 2) +
          (2 * (2 * (A : ℝ)) + 1) ^ 2) := by
    have := (Nat.cast_le (α := ℝ)).mpr hTrans |>.trans hE
    rw [combinedOffset, modelInst] at this
    exact this
  have hLeftZeroCount : (#{z ∈ BoundedWittIndex ×ˢ BoundedWittIndex | z.1.1 = 0 ∧ binaryBilinearForm α β γ z.1 z.2 = 0} : ℝ) ≤
      2 * ((2 * (2 * (A : ℝ)) + 1) * (2 * (2 * (B : ℝ)) + 1)) := by
    have := (Nat.cast_le (α := ℝ)).mpr hA3
    push_cast at this ⊢
    exact this
  have hRightZeroCount : (#{z ∈ BoundedWittIndex ×ˢ BoundedWittIndex | z.2.1 = 0 ∧ binaryBilinearForm α β γ z.1 z.2 = 0} : ℝ) ≤
      2 * ((2 * (2 * (A : ℝ)) + 1) * (2 * (2 * (B : ℝ)) + 1)) := by
    have := (Nat.cast_le (α := ℝ)).mpr hBControl
    push_cast at this ⊢
    exact this
  have hCardLe8 : (#{z ∈ BoundedWittIndex ×ˢ BoundedWittIndex | binaryBilinearForm α β γ z.1 z.2 = 0} : ℝ) ≤
      #{z ∈ BoundedWittIndex ×ˢ BoundedWittIndex | z.1.1 = 0 ∧ binaryBilinearForm α β γ z.1 z.2 = 0} +
      #{z ∈ BoundedWittIndex ×ˢ BoundedWittIndex | z.2.1 = 0 ∧ binaryBilinearForm α β γ z.1 z.2 = 0} +
      #{z ∈ BoundedWittIndex ×ˢ BoundedWittIndex | z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ binaryBilinearForm α β γ z.1 z.2 = 0} := by
    exact_mod_cast hcard
  have := auxiliary_count_le A B p (by exact_mod_cast hA) (by exact_mod_cast hAB) (by exact_mod_cast hBMax)
  linarith

private lemma fin_two_vector_basis_expansion {p : ℕ} (x y : ZMod p) :
    (![x, y] : Fin 2 → ZMod p) = x • ![1, 0] + y • ![0, 1] := by
  ext i; fin_cases i <;> simp

private lemma binary_quadratic_form_expansion {p : ℕ} (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p))
    (x y : ZMod p) :
    Q ![x, y] = Q ![1, 0] * x ^ 2 + QuadraticMap.polar Q ![1, 0] ![0, 1] * x * y +
      Q ![0, 1] * y ^ 2 := by
  have hAdd2 : ∀ v w, Q (v + w) = Q v + Q w + QuadraticMap.polar Q v w := fun v w => by
    simp only [QuadraticMap.polar]; ring
  rw [fin_two_vector_basis_expansion, hAdd2, QuadraticMap.map_smul, QuadraticMap.map_smul,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right]
  simp only [smul_eq_mul]; ring

private lemma binary_polar_form_expansion {p : ℕ} (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p))
    (x y x' y' : ZMod p) :
    QuadraticMap.polar Q ![x, y] ![x', y'] = 2 * Q ![1, 0] * x * x' +
      QuadraticMap.polar Q ![1, 0] ![0, 1] * (x * y' + y * x') + 2 * Q ![0, 1] * y * y' := by
  rw [fin_two_vector_basis_expansion x y, fin_two_vector_basis_expansion x' y']
  simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_add_right,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
    smul_eq_mul, nsmul_eq_mul]
  rw [QuadraticMap.polar_comm (⇑Q) ![0, 1] ![1, 0]]
  push_cast; ring

private lemma polar_det_ne_zero_of_nondegenerate {p : ℕ} [Fact p.Prime]
    (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p))
    (hnd : ∀ v, (∀ u, QuadraticMap.polar Q v u = 0) → v = 0) (hc : Q ![0, 1] ≠ 0)
    (two_ne_zero2 : (2 : ZMod p) ≠ 0) :
    2 * Q ![1, 0] * (2 * Q ![0, 1]) - QuadraticMap.polar Q ![1, 0] ![0, 1] ^ 2 ≠ 0 := by
  intro hdisc
  have hWitness := hnd ![2 * Q ![0, 1], -QuadraticMap.polar Q ![1, 0] ![0, 1]] (fun u => by
    rw [show u = ![u 0, u 1] by ext i; fin_cases i <;> rfl, binary_polar_form_expansion]
    linear_combination (u 0) * hdisc)
  have h0 := congrFun hWitness 0
  simp only [Matrix.cons_val_zero, Pi.zero_apply] at h0
  exact mul_ne_zero two_ne_zero2 hc h0

theorem quadratic_box_signed_collision_bound : SignedQuadraticBoxPairBound := by
  intro p _ Q A B s hnd hc hA hAB hBMax
  have two_ne_zero2 : (2 : ZMod p) ≠ 0 := by
    have := int_cast_zmod_ne_zero_of_abs_lt (p := p) (x := 2) two_ne_zero
      (by rw [abs_two]; exact_mod_cast (by omega : 2 < p))
    simpa using this
  have hγ : 2 * Q ![0, 1] ≠ 0 := mul_ne_zero two_ne_zero2 hc
  have hd := polar_det_ne_zero_of_nondegenerate Q hnd hc two_ne_zero2
  set BoundedWittIndex := Icc (-(A : ℤ)) A ×ˢ Icc (-(B : ℤ)) B with hBoxDef3
  have hs : ((s : ℤ) : ZMod p) ≠ 0 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have h1 := twice_cross_collisions_le_self BoundedWittIndex BoundedWittIndex
    (fun v : ℤ × ℤ => Q ![(v.1 : ZMod p), (v.2 : ZMod p)])
    (fun v : ℤ × ℤ => ((s : ℤ) : ZMod p) * Q ![(v.1 : ZMod p), (v.2 : ZMod p)])
  have hFirst : #{z ∈ BoundedWittIndex ×ˢ BoundedWittIndex | ((s : ℤ) : ZMod p) * Q ![(z.1.1 : ZMod p), (z.1.2 : ZMod p)] =
      ((s : ℤ) : ZMod p) * Q ![(z.2.1 : ZMod p), (z.2.2 : ZMod p)]} =
      #{z ∈ BoundedWittIndex ×ˢ BoundedWittIndex | Q ![(z.1.1 : ZMod p), (z.1.2 : ZMod p)] =
        Q ![(z.2.1 : ZMod p), (z.2.2 : ZMod p)]} := by
    congr 1
    exact filter_congr fun z _ => mul_right_inj' hs
  have h2 : #{z ∈ BoundedWittIndex ×ˢ BoundedWittIndex | Q ![(z.1.1 : ZMod p), (z.1.2 : ZMod p)] =
        Q ![(z.2.1 : ZMod p), (z.2.2 : ZMod p)]} ≤
      #{z ∈ (Icc (-((2 * A : ℕ) : ℤ)) ((2 * A : ℕ) : ℤ) ×ˢ
          Icc (-((2 * B : ℕ) : ℤ)) ((2 * B : ℕ) : ℤ)) ×ˢ
          (Icc (-((2 * A : ℕ) : ℤ)) ((2 * A : ℕ) : ℤ) ×ˢ
          Icc (-((2 * B : ℕ) : ℤ)) ((2 * B : ℕ) : ℤ)) |
        binaryBilinearForm (2 * Q ![1, 0]) (QuadraticMap.polar Q ![1, 0] ![0, 1]) (2 * Q ![0, 1])
          z.1 z.2 = 0} := by
    refine card_le_card_of_injOn
      (fun z => ((z.1.1 - z.2.1, z.1.2 - z.2.2), (z.1.1 + z.2.1, z.1.2 + z.2.2))) ?_ ?_
    · rintro ⟨⟨v₁, v₂⟩, ⟨w₁, w₂⟩⟩ hz
      simp only [BoundedWittIndex, coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hz ⊢
      obtain ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, h7, hAuxBound⟩, h⟩ := hz
      push_cast
      refine ⟨⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega,
        by omega⟩, ?_⟩
      rw [binary_quadratic_form_expansion Q (v₁ : ZMod p) v₂, binary_quadratic_form_expansion Q (w₁ : ZMod p) w₂] at h
      simp only [binaryBilinearForm]
      push_cast
      linear_combination 2 * h
    · rintro ⟨⟨v₁, v₂⟩, ⟨w₁, w₂⟩⟩ _ ⟨⟨v₁', v₂'⟩, ⟨w₁', w₂'⟩⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      simp only [Prod.mk.injEq]
      omega
  have h3 := orthogonal_box_count_bound p _ _ _ hγ hd A B hA hAB hBMax
  have h4 : #{z ∈ BoundedWittIndex ×ˢ BoundedWittIndex | Q ![(z.1.1 : ZMod p), (z.1.2 : ZMod p)] =
      ((s : ℤ) : ZMod p) * Q ![(z.2.1 : ZMod p), (z.2.2 : ZMod p)]} ≤
      #{z ∈ BoundedWittIndex ×ˢ BoundedWittIndex | Q ![(z.1.1 : ZMod p), (z.1.2 : ZMod p)] =
        Q ![(z.2.1 : ZMod p), (z.2.2 : ZMod p)]} := by
    rw [hFirst] at h1; omega
  exact (Nat.cast_le.mpr (h4.trans h2)).trans h3

end ArithmeticResults
