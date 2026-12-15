/- Reading edition
Applies a valuation to theta scheme values, showing the character has absolute value one,
building log-ratio envelopes, bounding values by lattice samples, and deducing matrix
congruences from approximate proportionality.
-/

import P.Siegel.T.ThetaPairConsistencyRelations

set_option autoImplicit false

noncomputable section
namespace Siegel2.ValuationGaloisDescent
open Matrix Siegel2.uniformHeightOrSubspace
variable {g : ℕ}

section val
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
  {h : ℤ} {ζ : ℤ → F} {u : AuxVar2 g → F}

lemma valuation_natCast_le_one18 (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; exact v.map_add_le ih (by simp)
lemma valuation_eq_one_of_root_of_unity {ω : F} {n : ℕ} (hn : n ≠ 0) (e : ω ^ n = 1) : v ω = 1 := by
  have := congrArg v e
  rw [map_pow, map_one] at this
  exact (pow_eq_one_iff_of_nonneg zero_le' hn).1 this
lemma char_pow_eq_one (S : Scheme2 h ζ u) (n : ℤ) : ζ n ^ (8 * h.natAbs ^ 2) = 1 := by
  rw [← char_natMul_eq_pow S, ← char_eight_sq_mul_eq_one S n]; congr 1; push_cast; rw [sq_abs]
lemma valuation_char_eq_one (S : Scheme2 h ζ u) (h0 : h ≠ 0) (n : ℤ) : v (ζ n) = 1 :=
  valuation_eq_one_of_root_of_unity v (by have := Int.natAbs_pos.2 h0; positivity) (char_pow_eq_one S n)
lemma root_of_unity_eq_one_of_valuation_sub_lt {ω : F} {n : ℕ} (hn : v (n : F) = 1) (e : ω ^ n = 1) (h1 : v (ω - 1) < 1) : ω = 1 := by
  by_contra hNonzero
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  have hUnit := valuation_eq_one_of_root_of_unity v n0 e
  have a : ∀ i : ℕ, v (ω ^ i - 1) < 1 := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have : ω ^ (i + 1) - 1 = ω * (ω ^ i - 1) + (ω - 1) := by ring
      rw [this]
      exact v.map_add_lt (by rwa [map_mul, hUnit, one_mul]) h1
  have s : ∑ i ∈ Finset.range n, ω ^ i = 0 := by
    have := geom_sum_mul ω n
    rw [e, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hNonzero)
  have t : v (∑ i ∈ Finset.range n, (ω ^ i - 1)) < 1 := v.map_sum_lt one_ne_zero fun i _ => a i
  rw [Finset.sum_sub_distrib, s, zero_sub, Valuation.map_neg] at t
  simp [hn] at t
lemma valuation_shift_invariant (S : Scheme2 h ζ u) (h0 : h ≠ 0) (a n : AuxVar2 g) : v (u (a + (2 * h) • n)) = v (u a) := by
  rw [S.remaining_condition, map_mul, valuation_char_eq_one v S h0, one_mul]
lemma exists_valuation_quartic_ineq (S : Scheme2 h ζ u) (h0 : h ≠ 0) (a b c d y : AuxVar2 g) (e : a + b + c + d + (2 : ℤ) • y = 0) :
    ∃ m : AuxVar2 g, v 2 ^ g * (v (u a) * v (u b) * v (u c) * v (u d)) ≤
      v (u (a + y + h • m)) * v (u (b + y + h • m)) * v (u (c + y + h • m)) * v (u (d + y + h • m)) := by
  obtain ⟨m, hm⟩ := Finite.exists_max fun m : SymplecticIndex g → Fin 2 =>
    v (u (a + y + h • basisThreePointLimit m)) * v (u (b + y + h • basisThreePointLimit m)) * v (u (c + y + h • basisThreePointLimit m)) * v (u (d + y + h • basisThreePointLimit m))
  refine ⟨basisThreePointLimit m, ?_⟩
  have := congrArg v (S.exists_complex_compatible_form.choose_spec a b c d y e)
  simp only [map_mul, map_pow] at this
  rw [this]
  refine v.map_sum_le fun i _ => ?_
  simp only [map_mul, valuation_char_eq_one v S h0, one_mul]
  exact hm i
lemma exists_max_valuation_on_coset (S : Scheme2 h ζ u) (h0 : h ≠ 0) (a : AuxVar2 g) : ∃ m, ∀ m', v (u (a + h • m')) ≤ v (u (a + h • m)) :=
  exists_maximizer (fun m => v (u (a + h • m))) (N := 2) (by norm_num) fun m n => by
    have : a + h • (m + (2 : ℤ) • n) = a + h • m + (2 * h) • n := by module
    rw [this, valuation_shift_invariant v S h0]
lemma exists_log_ratio_structure (S : Scheme2 h ζ u) (h0 : h ≠ 0) (h2 : v 2 = 1) : ∃ ψ, CosetSupremumData h (fun a => v (u a)) ψ := by
  choose m hm using exists_max_valuation_on_coset v S h0
  refine ⟨fun a => v (u (a + h • m a)), fun a => by rw [S.even], fun a b c d y e => ?_, hm, fun a => ⟨m a, rfl⟩⟩
  simpa [h2] using exists_valuation_quartic_ineq v S h0 a b c d y e
lemma profile_ne_zero (H : arithmeticSubgroup h u) {ψ : AuxVar2 g → Γ} (T : CosetSupremumData h (fun a => v (u a)) ψ) (a : AuxVar2 g) : ψ a ≠ 0 := by
  obtain ⟨m, hm⟩ := H a
  intro e
  have := T.le a m
  rw [e, le_zero_iff] at this
  exact hm (by simpa using this)
lemma envelope_eq_at_top {ψ : AuxVar2 g → Γ} (T : CosetSupremumData h (fun a => v (u a)) ψ) {a : AuxVar2 g} (ha : Top v h u a) : ψ a = v (u a) := by
  obtain ⟨m, hm⟩ := T.ex a
  exact le_antisymm (hm ▸ ha m) (T.valuation_aeval_le_one a a 0 (by simp))

lemma valuation_two_pow_mul_le_of_bound (S : Scheme2 h ζ u) (h0 : h ≠ 0) {B : Γ} (hB : ∀ m, v (u (h • m)) ≤ B) (a : AuxVar2 g) :
    v (2 ^ g * u a) ≤ B := by
  obtain ⟨b, hb⟩ := exists_maximizer (fun a => v (u a)) (N := 2 * h) (by omega) (valuation_shift_invariant v S h0)
  rw [map_mul, map_pow]
  refine (mul_le_mul' le_rfl (hb a)).trans ?_
  by_cases z : v (u b) = 0
  · simp [z]
  obtain ⟨m, hm⟩ := exists_valuation_quartic_ineq v S h0 b b b (-b) (-b) (by module)
  rw [add_neg_cancel, zero_add, S.even] at hm
  have h1 : v 2 ^ g * v (u b) ^ 3 * v (u b) ≤ B ^ 3 * v (u b) := by
    refine le_trans (le_of_eq ?_) (hm.trans ((mul_le_mul' (mul_le_mul' (mul_le_mul' (hB m) (hB m)) (hB m)) (hb _)).trans
      (le_of_eq ?_)))
    · rw [pow_three]; ac_rfl
    · rw [pow_three]; ac_rfl
  have h2 := le_of_mul_le_mul_right h1 (zero_lt_iff.2 z)
  have h3 : v 2 ^ g ≤ 1 := pow_le_one' (by simpa using valuation_natCast_le_one18 v 2) g
  refine (pow_le_pow_iff_left₀ zero_le' zero_le' (n := 3) (by norm_num)).1 (le_trans ?_ h2)
  rw [mul_pow]
  refine mul_le_mul' ?_ le_rfl
  rw [pow_three]
  exact mul_le_of_le_one_right' (mul_le_one' h3 h3)
lemma valuation_le_one_of_lattice_bound (S : Scheme2 h ζ u) (h0 : h ≠ 0) (h2 : v 2 = 1) (hB : ∀ m, v (u (h • m)) ≤ 1) (a : AuxVar2 g) :
    v (u a) ≤ 1 := by simpa [h2] using valuation_two_pow_mul_le_of_bound v S h0 hB a
lemma isIntegral_two_pow_mul (S : Scheme2 h ζ u) (h0 : h ≠ 0) (R : Subring F) (hR : ∀ m, u (h • m) ∈ R) (a : AuxVar2 g) :
    IsIntegral R (2 ^ g * u a) := by
  have := iInf_valuationSubring_superset (s := (R : Set F))
  rw [Subring.closure_eq] at this
  have m : 2 ^ g * u a ∈ (integralClosure R F).toSubring := by
    rw [← this, Subring.mem_iInf]
    rintro ⟨V, hV⟩
    exact (V.valuation_le_one_iff _).1
      (valuation_two_pow_mul_le_of_bound V.valuation S h0 (fun m => (V.valuation_le_one_iff _).2 (hV (hR m))) a)
  exact m

variable {l : ℤ}
lemma span_bounded_elements_eq_top (S : Scheme2 (2 * l) ζ u) (H : arithmeticSubgroup (2 * l) u) (hl : Odd l) (h2 : v 2 = 1) {t : Γ} (ht : t ≠ 0) (e : ℕ)
    (hc : ∀ c, u (l • c) ≠ 0 → ∃ n : ℤ, v (u (l • c)) ^ e = t ^ n) :
    ∃ D : ℕ, Odd D ∧ ∀ a, Top v (2 * l) u a → u a ≠ 0 ∧ ∃ k : ℤ, v (u a) ^ (D * e) = t ^ k := by
  have h0 : 2 * l ≠ 0 := by obtain ⟨k, hk⟩ := hl; omega
  obtain ⟨ψ, T⟩ := exists_log_ratio_structure v S h0 h2
  have hψ := profile_ne_zero v H T
  obtain ⟨D, hD, hp⟩ := T.span_bounded_elements_eq_top hl hψ ht e fun c => by
    obtain ⟨m, hm⟩ := T.ex (l • c)
    have e1 : l • c + (2 * l) • m = l • (c + (2 : ℤ) • m) := by module
    simp only [e1] at hm
    rw [← hm]
    refine hc _ fun z => hψ (l • c) ?_
    rw [← hm, z, map_zero]
  refine ⟨D, hD, fun a ha => ?_⟩
  have := envelope_eq_at_top v T ha
  refine ⟨fun z => hψ a (by rw [this, z, map_zero]), ?_⟩
  rw [← this]; exact hp a
lemma valuation_le_one_and_exists_unit (S : Scheme2 (2 * l) ζ u) (H : arithmeticSubgroup (2 * l) u) (hl : l ≠ 0) (h2 : v 2 = 1) (G : Good v l u) (a : AuxVar2 g) :
    v (u a) ≤ 1 ∧ ∃ m, v (u (a + (2 * l) • m)) = 1 := by
  obtain ⟨ψ, T⟩ := exists_log_ratio_structure v S (by omega) h2
  have := T.curve_point_gives_solution hl (profile_ne_zero v H T) (fun c => by
    obtain ⟨m, hm⟩ := T.ex (l • c)
    obtain ⟨m', hm'⟩ := (G c).2
    refine le_antisymm ?_ (hm' ▸ T.le _ m')
    have e1 : l • c + (2 * l) • m = l • (c + (2 : ℤ) • m) := by module
    simp only [e1] at hm
    rw [← hm]; exact (G _).1) a
  exact ⟨this ▸ T.valuation_aeval_le_one a a 0 (by simp), this ▸ T.ex a⟩

lemma residue_eq_zero_iff_valuation_lt_one10 (x : v.valuationSubring) : IsLocalRing.residue v.valuationSubring x = 0 ↔ v (x : F) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact (v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one).symm

lemma congruent_of_theta_values_close (L : ℕ) (hL : Odd L) (S : Scheme2 (2 * L) ζ u) (H : arithmeticSubgroup (2 * L) u) (h2 : v 2 = 1) (hl : v (L : F) = 1)
    (hP : HasExactLevel L ζ) (G : Good v L u) {A B : MatrixFamily g ℤ} (hA : CongruentMod 32 A 1) (hB : CongruentMod 32 B 1) {κ : F} (hκ : v κ ≤ 1)
    (e : ∀ a, v (u (A *ᵥ a) - κ * u (B *ᵥ a)) < 1) : CongruentMod L A B := by
  have hIntLNeZero : (L : ℤ) ≠ 0 := by obtain ⟨k, hk⟩ := hL; omega
  have ga := valuation_le_one_and_exists_unit v S H hIntLNeZero h2 G
  let ζ' : ℤ → v.valuationSubring := fun n => ⟨ζ n, (valuation_char_eq_one v S (by omega) n).le⟩
  let u' : AuxVar2 g → v.valuationSubring := fun a => ⟨u a, (ga a).1⟩
  have S' : Scheme2 (2 * L) ζ' u' := scheme_of_injective_map v.valuationSubring.subtype Subtype.val_injective S
  let r := IsLocalRing.residue v.valuationSubring
  refine congr_of_theta_proportional L hL (scheme_map_ringHom S' r) (fun a => ?_) ?_ (fun n hn => hP n ?_) hA hB (κ := r ⟨κ, hκ⟩) fun a => ?_
  · obtain ⟨m, hm⟩ := (ga a).2
    exact ⟨m, fun z => ((residue_eq_zero_iff_valuation_lt_one10 v _).1 z).ne hm⟩
  · intro z
    have : r 2 = 0 := by rw [map_ofNat]; exact z
    exact ((residue_eq_zero_iff_valuation_lt_one10 v _).1 this).ne h2
  · refine root_of_unity_eq_one_of_valuation_sub_lt v hl ?_ ((residue_eq_zero_iff_valuation_lt_one10 v (ζ' _ - 1)).1 (by rw [map_sub, map_one]; exact sub_eq_zero.2 hn))
    rw [← char_natMul_eq_pow S, ← char_eight_sq_mul_eq_one S n]; congr 1; ring
  · rw [← sub_eq_zero, ← map_mul, ← map_sub]
    exact (residue_eq_zero_iff_valuation_lt_one10 v _).2 (e a)
lemma isNearInteger_neg_of_neg {N : ℕ} {A B : MatrixFamily g ℤ} (H : CongruentMod N A (-B)) : CongruentMod N (-A) B := fun i j => by
  have := (H i j).neg_right
  simp only [Matrix.sub_apply, Matrix.neg_apply] at this ⊢
  convert this using 1; ring
lemma congr_neg_of_neg_congr {N : ℕ} {A B : MatrixFamily g ℤ} (H : CongruentMod N (-A) B) : CongruentMod N A (-B) := by
  simpa using isNearInteger_neg_of_neg (A := -A) (B := -B) (by simpa using H)
lemma linear_combination_not_torsion (L : ℕ) (hL : Odd L) (S : Scheme2 (2 * L) ζ u) (H : arithmeticSubgroup (2 * L) u) (h2 : v 2 = 1) (hl : v (L : F) = 1)
    (hP : HasExactLevel L ζ) (G : Good v L u) {A B : MatrixFamily g ℤ} (hA : CongruentMod 32 A 1 ∨ CongruentMod 32 A (-1))
    (hB : CongruentMod 32 B 1 ∨ CongruentMod 32 B (-1)) {κ : F} (hκ : v κ ≤ 1)
    (e : ∀ a, v (u (A *ᵥ a) - κ * u (B *ᵥ a)) < 1) : CongruentMod L A B ∨ CongruentMod L A (-B) := by
  have n : ∀ (A : MatrixFamily g ℤ) a, u (-A *ᵥ a) = u (A *ᵥ a) := fun A a => by rw [neg_mulVec, S.even]
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact .inl (congruent_of_theta_values_close v L hL S H h2 hl hP G hA hB hκ e)
  · exact .inr (congruent_of_theta_values_close v L hL S H h2 hl hP G hA (isNearInteger_neg_of_neg hB) hκ fun a => by rw [n]; exact e a)
  · exact .inr (congr_neg_of_neg_congr (congruent_of_theta_values_close v L hL S H h2 hl hP G (isNearInteger_neg_of_neg hA) hB hκ fun a => by rw [n]; exact e a))
  · have := congr_neg_of_neg_congr (congruent_of_theta_values_close v L hL S H h2 hl hP G (isNearInteger_neg_of_neg hA) (isNearInteger_neg_of_neg hB) hκ fun a => by rw [n, n]; exact e a)
    exact .inl (by simpa using this)
end val

lemma norm_le_of_scaled_bound2 {h : ℤ} {ζ : ℤ → ℂ} {u : AuxVar2 g → ℂ} (S : Scheme2 h ζ u) (h0 : h ≠ 0) {B : ℝ}
    (hB : ∀ m, ‖u (h • m)‖ ≤ B) (a : AuxVar2 g) : ‖u a‖ ≤ 2 ^ g * B := by
  have nz : ∀ n, ‖ζ n‖ = 1 := fun n =>
    Complex.norm_eq_one_of_pow_eq_one (char_pow_eq_one S n) (by have := Int.natAbs_pos.2 h0; positivity)
  obtain ⟨b, hb⟩ := exists_maximizer (fun a => ‖u a‖) (N := 2 * h) (by omega) fun a n => by rw [S.remaining_condition, norm_mul, nz, one_mul]
  refine (hb a).trans ?_
  have hBNonneg : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  rcases (norm_nonneg (u b)).eq_or_lt with z | z
  · rw [← z]; positivity
  have R := congrArg norm (S.exists_complex_compatible_form.choose_spec b b b (-b) (-b) (by module))
  simp only [add_neg_cancel, zero_add, S.even, norm_mul, norm_pow, Complex.norm_ofNat] at R
  have h1 : 2 ^ g * (‖u b‖ * ‖u b‖ * ‖u b‖ * ‖u b‖) ≤ (2 ^ g * 2 ^ g) * (B * B * B * ‖u b‖) := by
    rw [R]
    refine (norm_sum_le_of_le (n := fun _ => B * B * B * ‖u b‖) _ fun m _ => ?_).trans (le_of_eq ?_)
    · simp only [norm_mul, nz, one_mul]
      have := hB (basisThreePointLimit m)
      have := hb (-b + -b + h • basisThreePointLimit m)
      gcongr
    · simp [pow_add]
  have p : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
  have h2 : ‖u b‖ ^ 3 ≤ 2 ^ g * B ^ 3 := by
    refine le_of_mul_le_mul_right ?_ (mul_pos (zero_lt_one.trans_le p) z)
    calc _ = 2 ^ g * (‖u b‖ * ‖u b‖ * ‖u b‖ * ‖u b‖) := by ring
      _ ≤ _ := h1
      _ = _ := by ring
  refine (pow_le_pow_iff_left₀ z.le (by positivity) (n := 3) (by norm_num)).1 (h2.trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ p (by norm_num)) (by positivity)

end Siegel2.ValuationGaloisDescent
