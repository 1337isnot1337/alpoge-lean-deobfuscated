/- Reading edition
Constructs approximate quotient and remainder couplings for uniform modular variables and
bounds errors in centered integer sums, independent residue extraction, and shear
renamings.
-/

module

public import P.PrimeCoordinates.I.IndependentModularCoordinateShears

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiniteProbability
open Locality (determined_comp fst_factors_through_pair factors_through_self prob_and_eq_mul_of_indep same_law_of_nondegenerate sum_prob_eq_and_eq_prob
  nondegenerate_fst_of_pair nondegenerate_snd_of_pair)

variable {Δ : Type} {q r m k : ℕ} [NeZero q] [NeZero r] [NeZero m] [NeZero k]

theorem shift_wraparound_prob_le {X : SampleDomain → ZMod q} {V : SampleDomain → ℤ} (hX : Uniform2 X) (hi : Indep X V) {b : ℝ}
    (hb : ∀ ω, |(V ω : ℝ)| ≤ b) :
    prob (fun ω => (((X ω + V ω).val : ℕ) : ℤ) ≠ (X ω).val + V ω) ≤ b / q := by
  classical
  refine (prob_le_of_card_filter_le2 hX hi (fun (v : ℤ) (x : ZMod q) => ((x + v).val : ℤ) ≠ x.val + v)
    fun ω => ?_).trans_eq (by rw [ZMod.card])
  convert (card_wraparound_le_abs q (V ω)).trans (hb ω)

theorem prob_val_eq_card_div {X : SampleDomain → ZMod q} {Z : SampleDomain → Δ} (hX : Uniform2 X) (hi : Indep X Z) (c : ℤ)
    (P : Δ → ℤ → Prop) : prob (fun ω => P (Z ω) ((X ω).val + c)) =
      𝔼 a ∈ Finset.Ico c (c + q), prob fun ω => P (Z ω) a :=
  (prob_eq_average_of_indep_uniform hX hi fun z (x : ZMod q) => P z (x.val + c)).trans
    (average_zmod_val_add_eq_Ico q c fun a => prob fun ω => P (Z ω) a)

theorem prob_digit_pair_eq_interval_average {E : SampleDomain → ZMod m} {K : SampleDomain → ZMod k} {Z : SampleDomain → Δ} (hE : Uniform2 (pair2 E K))
    (hi : Indep (pair2 E K) Z) (c : ℤ) (P : Δ → ℤ → Prop) :
    prob (fun ω => P (Z ω) ((E ω).val + m * (K ω).val + c)) =
      𝔼 a ∈ Finset.Ico c (c + m * k), prob fun ω => P (Z ω) a :=
  (prob_eq_average_of_indep_uniform hE hi fun z (x : ZMod m × ZMod k) => P z (x.1.val + m * x.2.val + c)).trans
    (average_zmod_pair_eq_Ico m k c fun a => prob fun ω => P (Z ω) a)

theorem exists_pow_two_decay_bound (hk : q / m = k) {X : SampleDomain → ZMod q} {Z : SampleDomain → Δ} (hX : Uniform2 X)
    (hi : Indep X Z) : ∃ (E : SampleDomain → ZMod m) (K : SampleDomain → ZMod k), Uniform2 (pair2 E K) ∧
      Indep (pair2 E K) Z ∧ prob (fun ω => ((X ω).val : ℤ) ≠ (E ω).val + m * (K ω).val) ≤ m / q := by
  classical
  have hN : m * k ≤ q := hk ▸ Nat.mul_div_le q m
  have hm := NeZero.pos m
  have := NeZero.ne (q : ℝ); have := NeZero.ne (m : ℝ); have := NeZero.ne (k : ℝ)
  let d : ℕ → ZMod m × ZMod k := fun n => (n, (n / m : ℕ))
  have hd : ∀ n < m * k, (d n).1.val + m * (d n).2.val = n := fun n hn => by
    simp [d, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hn), Nat.mod_add_div]
  have hc : ∀ c : ZMod m × ZMod k, c.1.val + m * c.2.val < m * k ∧ d (c.1.val + m * c.2.val) = c :=
    fun c => ⟨by nlinarith [ZMod.val_lt c.1, ZMod.val_lt c.2], by
      simp [d, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (ZMod.val_lt c.1)]⟩
  obtain ⟨U, hU, hUAdditional⟩ := exists_nondegenerate_indep (ZMod m × ZMod k) (hX.1.pair2 hi.2.1)
  let W : SampleDomain → ZMod m × ZMod k := fun ω => if (X ω).val < m * k then d (X ω).val else U ω
  have hS : Loc fun ω => (X ω).val < m * k := hX.1.comp fun x => x.val < m * k
  have hW : Loc W := (hX.1.pair2 hU.1).comp fun p => if p.1.val < m * k then d p.1.val else p.2
  have hcard : (Fintype.card (ZMod m × ZMod k) : ℝ) = m * k := by simp
  have h₁ : ∀ (B : Δ → Prop) c, prob (fun ω => W ω = c ∧ B (Z ω) ∧ (X ω).val < m * k) =
      prob (fun ω => B (Z ω)) / q := fun B c => by
    rw [prob_congr (B := fun ω => X ω = ((c.1.val + m * c.2.val : ℕ) : ZMod q) ∧ B (Z ω)) fun ω => ?_,
      prob_and_eq_mul_of_indep hi (· = _) B, hX.2, ZMod.card, one_div_mul_eq_div]
    have e := ZMod.val_natCast_of_lt (n := q) ((hc c).1.trans_le hN)
    constructor
    · rintro ⟨rfl, hB, h⟩
      simp only [W, h, ite_true, hd _ h, ZMod.natCast_zmod_val, hB, and_self]
    · rintro ⟨e', hB⟩
      simp only [W, e', e, (hc c).1, ite_true, (hc c).2, hB, and_self]
  have h₂ : ∀ (B : Δ → Prop) c, prob (fun ω => W ω = c ∧ B (Z ω) ∧ ¬(X ω).val < m * k) =
      prob (fun ω => B (Z ω) ∧ ¬(X ω).val < m * k) / (m * k) := fun B c => by
    rw [prob_congr (B := fun ω => U ω = c ∧ B (pair2 X Z ω).2 ∧ ¬(pair2 X Z ω).1.val < m * k)
      fun ω => by by_cases h : (X ω).val < m * k <;> simp [W, h],
      prob_and_eq_mul_of_indep hUAdditional (· = c) fun p => B p.2 ∧ ¬p.1.val < m * k, hU.2, hcard, one_div_mul_eq_div]
  have h₃ : ∀ B : Δ → Prop, prob (fun ω => B (Z ω) ∧ (X ω).val < m * k) =
      m * k * (prob (fun ω => B (Z ω)) / q) := fun B => by
    rw [← sum_prob_eq_and_eq_prob (A := fun ω => B (Z ω) ∧ (X ω).val < m * k) hW
      ((hi.2.1.pair2 hX.1).comp fun p => B p.1 ∧ p.2.val < m * k) (s := .univ)
      fun _ _ => Finset.mem_univ _]
    simp only [h₁, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have key : ∀ (B : Δ → Prop) c, prob (fun ω => W ω = c ∧ B (Z ω)) =
      prob (fun ω => B (Z ω)) / (m * k) := fun B c => by
    have e := prob_split_of_loc (fun ω => B (Z ω)) hS
    rw [prob_split_of_loc _ hS]
    simp only [and_assoc, h₁, h₂]
    rw [show prob (fun ω => B (Z ω) ∧ ¬(X ω).val < m * k) =
      prob (fun ω => B (Z ω)) - m * k * (prob (fun ω => B (Z ω)) / q) by linarith [h₃ B]]
    field_simp
    ring
  have hu : ∀ c, prob (fun ω => W ω = c) = 1 / (m * k) := fun c => by
    simpa [prob_true] using key (fun _ => True) c
  refine ⟨fun ω => (W ω).1, fun ω => (W ω).2, ⟨hW, fun c => (hu c).trans (by rw [hcard])⟩,
    ⟨hW, hi.2.1, fun c z => (key (· = z) c).trans (by rw [hu c]; ring)⟩, ?_⟩
  have e := prob_split_of_loc (fun _ => True) hS
  have h₄ := h₃ fun _ => True
  simp only [true_and, prob_true] at e h₄
  have hq' : (q : ℝ) ≤ m * k + m := by
    exact_mod_cast (hk ▸ Nat.lt_mul_div_succ q hm).le.trans_eq (by ring)
  refine (prob_mono (B := fun ω => ¬(X ω).val < m * k) fun ω hb h => hb (by
    simp only [W, h, ite_true]; exact_mod_cast (hd _ h).symm)).trans ?_
  calc _ = (1 : ℝ) - m * k * (1 / q) := by linarith
    _ = ((q : ℝ) - m * k) / q := by field_simp
    _ ≤ m / q := by gcongr; linarith

theorem exists_subquotient_orderHom (hm : m ≤ q) {X : SampleDomain → ZMod q} {Z : SampleDomain → Δ} (hX : Uniform2 X) (hi : Indep X Z) :
    ∃ E : SampleDomain → ZMod m, Uniform2 E ∧ Indep E Z ∧ prob (fun ω => E ω ≠ (X ω).val) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hu, hi', h⟩ := exists_pow_two_decay_bound (k := q / m) rfl hX hi
  refine ⟨E, nondegenerate_fst_of_pair hu, hi'.mono (fst_factors_through_pair E K) (factors_through_self Z),
    h.trans' (prob_mono fun ω hE e => hE ?_)⟩
  simpa using (congrArg (Int.cast : ℤ → ZMod m) e).symm

theorem exists_coupled_digits_with_carry {Q : ℕ} [NeZero Q] (hk : q / Q = k) {X : SampleDomain → ZMod q} {Y : SampleDomain → ZMod r}
    (h : Uniform2 (pair2 X Y)) : ∃ (E : SampleDomain → ZMod Q) (Y' : SampleDomain → ZMod r) (K : SampleDomain → ZMod k),
      Uniform2 (pair2 E Y') ∧ Uniform2 K ∧ Indep K (pair2 E Y') ∧
      prob (fun ω => ((X ω).val + Q * (Y ω).val : ℤ) ≠ (E ω).val + Q * (Y' ω).val) ≤
        Q / q + k / r ∧
      prob (fun ω => ((Y' ω).val : ℤ) ≠ (Y ω).val + (K ω).val) ≤ k / r := by
  obtain ⟨-, hY, hXY⟩ := nondegenerate_pair_iff.1 h
  obtain ⟨E, K, hu, hi, h₁⟩ := exists_pow_two_decay_bound hk (nondegenerate_fst_of_pair h) hXY
  obtain ⟨hE, hK, hUComponent⟩ := nondegenerate_pair_iff.1 hu
  obtain ⟨hY', hi'⟩ := hi.symm.shearMatrix hY fun p => Equiv.addRight (((p.2.val : ℤ)) : ZMod r)
  have hPairDeterminedBySwap : ∀ {Γ Θ : Type} (Z : SampleDomain → Γ) (Z' : SampleDomain → Θ), determinedBy (pair2 Z Z') (pair2 Z' Z) :=
    fun _ _ _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  have h₂ := shift_wraparound_prob_le hY (hi.symm.mono (factors_through_self Y) (determined_comp _ fun p => (p.2.val : ℤ)))
    (b := k) fun ω => by rw [Int.cast_natCast, Nat.abs_cast]; exact_mod_cast (ZMod.val_lt _).le
  refine ⟨E, _, K, nondegenerate_pair_iff.2 ⟨hE, hY', (hi'.mono (factors_through_self _) (fst_factors_through_pair E K)).symm⟩, hK,
    ((hi'.mono (factors_through_self _) (hPairDeterminedBySwap _ _)).box_assoc2 hUComponent.symm).2.mono (factors_through_self K) (hPairDeterminedBySwap _ _),
    (event_measure_le_add_of_imp_or fun ω hB hC e => e (by
      rw [not_not] at hB hC; simp only [Equiv.coe_addRight] at hC ⊢
      linear_combination hB - (Q : ℤ) * hC)).trans (add_le_add h₁ h₂), h₂⟩

section PointGrid
variable {A B Q : ℕ} [NeZero Q] {X : SampleDomain → ZMod (2 * A + 1)} {Y : SampleDomain → ZMod (2 * B + 1)}

open Classical in
theorem centered_sum_prob_sub_average_le (hk : (2 * A + 1) / Q = k) (h : Uniform2 (pair2 X Y)) {M : ℕ} (h₁ : Q * B ≤ M)
    (h₂ : M ≤ Q * B + Q) (S : Set ℤ) :
    |prob (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ) ∈ S) -
      𝔼 a ∈ Finset.Icc (-M : ℤ) M, if a ∈ S then (1 : ℝ) else 0| ≤
      Q / (2 * A + 1 : ℕ) + k / (2 * B + 1 : ℕ) + (2 * A + 3 * Q + 1) / (M + 1) := by
  obtain ⟨E, Y', K, hu, -, -, h₃, -⟩ := exists_coupled_digits_with_carry hk h
  have e := prob_digit_pair_eq_interval_average hu (indep_const_unit hu.1) (-(A + Q * B) : ℤ) fun _ a => a ∈ S
  have hb := abs_shifted_centered_average_sub_le (A := A) (f := fun a => if a ∈ S then (1 : ℝ) else 0)
    (NeZero.pos Q) h₁ h₂ (fun a => by split_ifs <;> norm_num) fun a => by split_ifs <;> norm_num
  rw [← Finset.expect_congr rfl fun a _ => show prob (fun _ => a ∈ S) = _ from by
    split_ifs with ha <;> simp [ha, prob_true, prob_eq_zero_of_impossible], ← e] at hb
  have := abs_prob_sub_le_prob_ne (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ))
    (fun ω => (E ω).val + Q * (Y' ω).val + (-(A + Q * B) : ℤ)) (· ∈ S)
  rw [prob_congr (B := fun ω => ((X ω).val + Q * (Y ω).val : ℤ) ≠ (E ω).val + Q * (Y' ω).val)
    fun ω => not_congr ⟨fun e => by linear_combination e, fun e => by linear_combination e⟩] at this
  exact (abs_sub_le _ _ _).trans (add_le_add (this.trans h₃) hb)

theorem exists_indep_centered_residue (hk : (2 * A + 1) / Q = k) (hm : m ≤ k) (h : Uniform2 (pair2 X Y)) :
    ∃ E : SampleDomain → ZMod m, Uniform2 E ∧ Indep E (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ)) ∧
      prob (fun ω => E ω ≠ (((Y ω).val - B : ℤ) : ZMod m)) ≤
        m / k + k / (2 * B + 1 : ℕ) + 2 * (Q / (2 * A + 1 : ℕ) + k / (2 * B + 1 : ℕ)) := by
  obtain ⟨E₀, Y', K, -, hK, hi, h₁, h₂⟩ := exists_coupled_digits_with_carry hk h
  obtain ⟨E₁, hEOne, hi₁, h₃⟩ := exists_subquotient_orderHom hm hK hi
  obtain ⟨hE, hShearIndep⟩ := hi₁.shearMatrix hEOne fun p => Equiv.subLeft (((p.2.val : ℤ) - B : ℤ) : ZMod m)
  obtain ⟨E, hE2, hIndepE4, h₄⟩ := exists_indep_of_conditioning_change
    (L := fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ))
    (L' := fun ω => (E₀ ω).val + Q * (Y' ω).val + (-(A + Q * B) : ℤ))
    (V := fun ω => (((Y ω).val - B : ℤ) : ZMod m))
    (h.1.comp fun p : ZMod (2 * A + 1) × ZMod (2 * B + 1) =>
      ((p.1.val : ℤ) - A + Q * ((p.2.val : ℤ) - B)))
    ((nondegenerate_snd_of_pair h).1.comp fun y : ZMod (2 * B + 1) =>
      (((y.val : ℤ) - B : ℤ) : ZMod m)) hE
    (hShearIndep.mono (factors_through_self _) (determined_comp _
      fun p : ZMod Q × ZMod (2 * B + 1) => (p.1.val + Q * p.2.val + (-(A + Q * B)) : ℤ)))
  have h₅ := (event_measure_le_add_of_imp_or (A := fun ω => Equiv.subLeft
    ((((pair2 E₀ Y' ω).2.val : ℤ) - B : ℤ) : ZMod m) (E₁ ω) ≠ (((Y ω).val - B : ℤ) : ZMod m))
    fun ω hB hC e => e (by
      rw [not_not] at hB hC; simp only [Equiv.subLeft_apply, hB, hC]
      push_cast; ring)).trans (add_le_add h₃ h₂)
  have hL := (prob_congr (A := fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ) ≠
      (E₀ ω).val + Q * (Y' ω).val + (-(A + Q * B) : ℤ))
    (B := fun ω => ((X ω).val + Q * (Y ω).val : ℤ) ≠ (E₀ ω).val + Q * (Y' ω).val) fun ω =>
    not_congr ⟨fun e => by linear_combination e, fun e => by linear_combination e⟩).trans_le h₁
  exact ⟨E, hE2, hIndepE4, by linarith⟩

theorem exists_approx_centered_shear_renaming (h : Uniform2 (pair2 X Y)) (v : ℤ) : ∃ g : RenamingGroup,
    prob (fun ω => rename2 g (fun ω => (((X ω).val - A : ℤ), ((Y ω).val - B : ℤ))) ω ≠
      (((X ω).val - A + v * ((Y ω).val - B) : ℤ), ((Y ω).val - B : ℤ))) ≤
        |(v : ℝ)| * B / (2 * A + 1 : ℕ) := by
  obtain ⟨hX, hY, hi⟩ := nondegenerate_pair_iff.1 h
  obtain ⟨hX', hi'⟩ := hi.shearMatrix hX fun y => Equiv.addRight (((v * ((y.val : ℤ) - B)) : ℤ) : ZMod _)
  have hu := nondegenerate_pair_iff.2 ⟨hX', hY, hi'⟩
  obtain ⟨g, hg⟩ := conj' h.1 hu.1 (same_law_of_nondegenerate h hu)
  refine ⟨g, (shift_wraparound_prob_le hX (V := fun ω => v * ((Y ω).val - B))
    (hi.mono (factors_through_self X) (determined_comp Y fun y => v * ((y.val : ℤ) - B))) fun ω => ?_).trans'
    (prob_mono fun ω hω e => hω ?_)⟩
  · have hy : ((Y ω).val : ℝ) ≤ 2 * B := by exact_mod_cast Nat.lt_succ_iff.1 (ZMod.val_lt (Y ω))
    push_cast; rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [(Y ω).val.cast_nonneg (α := ℝ)],
      by linarith⟩) (abs_nonneg _)
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj (congrFun hg _)
    simp only [rename2, Function.comp_apply] at e₁ e₂ ⊢; rw [e₁, e₂, Equiv.coe_addRight]
    exact Prod.ext (by linear_combination e) rfl

end PointGrid

end AuxiliaryTheory.PrimeCoordinates.FiniteProbability
