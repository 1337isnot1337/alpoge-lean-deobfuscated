/- Reading edition
Combines modular averaging and wraparound bounds to approximate centered weighted sums by
uniform integers, extract independent residues, and realize approximate shears by
renaming.
-/

module

public import P.PrimeCoordinates.I.IndependentModularCoordinatesAndShears

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiniteProbability

variable {Δ : Type} {q r m k : ℕ} [NeZero q] [NeZero r] [NeZero m] [NeZero k]

theorem shift_wraparound_prob_le {X : SampleDomain → ZMod q} {V : SampleDomain → ℤ} (hX : Uniform2 X) (hi : Indep X V) {b : ℝ} (hb : ∀ ω, |(V ω : ℝ)| ≤ b) :
    prob (fun ω => (((X ω + V ω).val : ℕ) : ℤ) ≠ (X ω).val + V ω) ≤ b / q := by
  simpa only [ZMod.card] using prob_le_card_ratio_of_indep_uniform hX hi (fun v x => (((x + v).val : ℕ) : ℤ) ≠ x.val + v) fun ω => by
    convert (card_wraparound_le_abs q (V ω)).trans (hb ω)

theorem prob_shifted_val_eq_interval_average {X : SampleDomain → ZMod q} {Z : SampleDomain → Δ} (hX : Uniform2 X) (hi : Indep X Z) (c : ℤ) (P : Δ → ℤ → Prop) :
    prob (fun ω => P (Z ω) ((X ω).val + c)) = 𝔼 a ∈ Finset.Ico c (c + q), prob fun ω => P (Z ω) a :=
  (prob_eq_average_of_indep_uniform hX hi fun z x => P z (x.val + c)).trans (average_zmod_val_add_eq_Ico q c fun a => prob fun ω => P (Z ω) a)

theorem prob_digit_pair_eq_interval_average {E : SampleDomain → ZMod m} {K : SampleDomain → ZMod k} {Z : SampleDomain → Δ} (hE : Uniform2 (pair2 E K)) (hi : Indep (pair2 E K) Z)
    (c : ℤ) (P : Δ → ℤ → Prop) : prob (fun ω => P (Z ω) ((E ω).val + m * (K ω).val + c)) =
      𝔼 a ∈ Finset.Ico c (c + m * k), prob fun ω => P (Z ω) a :=
  (prob_eq_average_of_indep_uniform hE hi fun z x => P z (x.1.val + m * x.2.val + c)).trans
    (average_zmod_pair_eq_Ico m k c fun a => prob fun ω => P (Z ω) a)

theorem exists_digit_splitting (hk : q / m = k) {X : SampleDomain → ZMod q} {Z : SampleDomain → Δ} (hX : Uniform2 X) (hi : Indep X Z) :
    ∃ (E : SampleDomain → ZMod m) (K : SampleDomain → ZMod k), Uniform2 (pair2 E K) ∧ Indep (pair2 E K) Z ∧
      prob (fun ω => ((X ω).val : ℤ) ≠ (E ω).val + m * (K ω).val) ≤ m / q := by
  obtain ⟨W, hW, hWIndep⟩ := exists_uniform_indep (ZMod m × ZMod k) hi.2.1
  have hle : m * k ≤ q := hk ▸ Nat.mul_div_le q m
  have hlt : q < m * k + m := hk ▸ Nat.lt_mul_div_succ q (NeZero.pos m)
  have hpos : 0 < m * k := Nat.mul_pos (NeZero.pos m) (NeZero.pos k)
  obtain ⟨g, hg, hτ⟩ := exists_renaming_of_joint_prob_bound (V := fun ω => ((X ω).val : ℤ))
    (V' := fun ω => ((W ω).1.val + m * (W ω).2.val : ℤ)) hi.2.1 (hX.1.comp fun x => (x.val : ℤ))
    (hW.1.comp fun x => (x.1.val + m * x.2.val : ℤ)) (τ := m / q) fun A => by
      have h₁ := prob_shifted_val_eq_interval_average hX hi 0 fun z a => (z, a) ∈ A
      have h₂ := prob_digit_pair_eq_interval_average (E := fun ω => (W ω).1) (K := fun ω => (W ω).2) hW hWIndep 0 fun z a => (z, a) ∈ A
      simp only [add_zero, zero_add] at h₁ h₂
      rw [h₁, h₂, ← Nat.cast_mul]
      refine (le_abs_self _).trans ((abs_average_sub_le_of_subset (Finset.Ico_subset_Ico le_rfl (by omega))
        (Finset.nonempty_Ico.2 (by omega)) (fun _ => prob_nonneg _) fun _ => prob_le_one2 _).trans ?_)
      simp only [Int.card_Ico, sub_zero, Int.toNat_natCast]
      gcongr
      rw [sub_le_iff_le_add']
      exact_mod_cast hlt.le
  refine ⟨fun ω => (rename2 g W ω).1, fun ω => (rename2 g W ω).2, hW.rename2 g, hg ▸ hWIndep.rename2 g, ?_⟩
  exact (prob_congr fun _ => ne_comm).trans_le hτ

theorem exists_indep_mod_approx (hm : m ≤ q) {X : SampleDomain → ZMod q} {Z : SampleDomain → Δ} (hX : Uniform2 X) (hi : Indep X Z) :
    ∃ E : SampleDomain → ZMod m, Uniform2 E ∧ Indep E Z ∧ prob (fun ω => E ω ≠ (X ω).val) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hE, hIndep, hτ⟩ := exists_digit_splitting (m := m) rfl hX hi
  refine ⟨E, (uniform_pair_iff.1 hE).1, indep_of_determined_left hIndep fun _ _ e => congrArg Prod.fst e,
    prob_not_le_of_imp hτ fun ω e => ?_⟩
  simpa using (congrArg (Int.cast : ℤ → ZMod m) e).symm

theorem exists_coupled_digits_with_carry {Q : ℕ} [NeZero Q] (hk : q / Q = k) {X : SampleDomain → ZMod q} {Y : SampleDomain → ZMod r}
    (h : Uniform2 (pair2 X Y)) : ∃ (E : SampleDomain → ZMod Q) (Y' : SampleDomain → ZMod r) (K : SampleDomain → ZMod k),
      Uniform2 (pair2 E Y') ∧ Uniform2 K ∧ Indep K (pair2 E Y') ∧
      prob (fun ω => ((X ω).val + Q * (Y ω).val : ℤ) ≠ (E ω).val + Q * (Y' ω).val) ≤ Q / q + k / r ∧
      prob (fun ω => ((Y' ω).val : ℤ) ≠ (Y ω).val + (K ω).val) ≤ k / r := by
  obtain ⟨hX, hY, hi⟩ := uniform_pair_iff.1 h
  obtain ⟨E, K, hPairNondegenerate, hIndepY, hτ⟩ := exists_digit_splitting hk hX hi
  obtain ⟨hE, hK, hEIndepK⟩ := uniform_pair_iff.1 hPairNondegenerate
  obtain ⟨hY', hYPrimeIndepEK⟩ := hIndepY.symm.uniform_and_indep_fiberwise_equiv hY fun c => Equiv.addRight ((c.2.val : ℤ) : ZMod r)
  have hw := shift_wraparound_prob_le (V := fun ω => ((K ω).val : ℤ)) (b := k) hY
    (indep_of_determined_right hIndepY.symm fun _ _ e => congrArg (fun c : ZMod Q × ZMod k => (c.2.val : ℤ)) e) fun ω => by
      rw [Int.cast_natCast, Nat.abs_cast]
      exact_mod_cast (ZMod.val_lt _).le
  refine ⟨E, fun ω => Y ω + (((K ω).val : ℤ) : ZMod r), K,
    uniform_pair_iff.2 ⟨hE, hY', (indep_of_determined_right hYPrimeIndepEK fun _ _ e => congrArg Prod.fst e).symm⟩, hK,
    indep_of_determined_right (hYPrimeIndepEK.pair_reassoc hEIndepK).1.symm fun _ _ e => congrArg Prod.swap e,
    (event_measure_le_add_of_imp_or fun ω h₁ h₂ => ?_).trans (add_le_add hτ hw), hw⟩
  rw [not_not] at h₁ h₂ ⊢
  rw [h₁, h₂]
  ring

section CenteredCoordinates
variable {A B Q : ℕ} [NeZero Q] {X : SampleDomain → ZMod (2 * A + 1)} {Y : SampleDomain → ZMod (2 * B + 1)}

open Classical in
theorem centered_sum_prob_sub_average_le (hk : (2 * A + 1) / Q = k) (h : Uniform2 (pair2 X Y)) {M : ℕ} (h₁ : Q * B ≤ M) (h₂ : M ≤ Q * B + Q)
    (S : Set ℤ) : |prob (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ) ∈ S) -
      𝔼 a ∈ Finset.Icc (-M : ℤ) M, if a ∈ S then (1 : ℝ) else 0| ≤
      Q / (2 * A + 1 : ℕ) + k / (2 * B + 1 : ℕ) + (2 * A + 3 * Q + 1) / (M + 1) := by
  obtain ⟨E, Y', -, hE, -, -, hτ, -⟩ := exists_coupled_digits_with_carry hk h
  have hProbDiffLe := (abs_prob_sub_le_prob_ne _ _ fun a : ℤ => a + -(A + Q * B) ∈ S).trans hτ
  have law := prob_digit_pair_eq_interval_average hE (indep_const_unit hE.1) (-(A + Q * B)) fun _ a => a ∈ S
  have ind : ∀ a : ℤ, prob (fun _ => a ∈ S) = if a ∈ S then (1 : ℝ) else 0 := fun a => by
    by_cases ha : a ∈ S <;> simp [prob, ha]
  simp only [ind] at law
  rw [law, prob_congr (B := fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ) ∈ S) fun ω => by ring_nf] at hProbDiffLe
  exact (abs_sub_le _ _ _).trans (add_le_add hProbDiffLe (abs_shifted_centered_average_sub_le (NeZero.pos Q) h₁ h₂
    (fun a => by positivity) fun a => by split_ifs <;> norm_num))

theorem exists_indep_centered_residue (hk : (2 * A + 1) / Q = k) (hm : m ≤ k) (h : Uniform2 (pair2 X Y)) :
    ∃ E : SampleDomain → ZMod m, Uniform2 E ∧ Indep E (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ)) ∧
      prob (fun ω => E ω ≠ (((Y ω).val - B : ℤ) : ZMod m)) ≤
        m / k + k / (2 * B + 1 : ℕ) + 2 * (Q / (2 * A + 1 : ℕ) + k / (2 * B + 1 : ℕ)) := by
  obtain ⟨E, Y', K, -, hK, hi, hτ, hw⟩ := exists_coupled_digits_with_carry hk h
  obtain ⟨E₂, hEShearInput, hi₂, hτ₂⟩ := exists_indep_mod_approx hm hK hi
  obtain ⟨hSheared, hi₃⟩ := hi₂.uniform_and_indep_fiberwise_equiv hEShearInput fun c => Equiv.subLeft (((c.2.val - B : ℤ) : ZMod m))
  obtain ⟨E', hTransformedE, hi', hτ'⟩ := exists_indep_of_conditioning_change (V := fun ω => (((Y ω).val - B : ℤ) : ZMod m))
    (h.1.comp fun c => (c.1.val - A + Q * (c.2.val - B) : ℤ)) (h.1.comp fun c => ((c.2.val - B : ℤ) : ZMod m)) hSheared
    (indep_of_determined_right hi₃ (Y := fun ω => ((E ω).val - A + Q * ((Y' ω).val - B) : ℤ))
      fun _ _ e => congrArg (fun c : ZMod Q × ZMod (2 * B + 1) => (c.1.val - A + Q * (c.2.val - B) : ℤ)) e)
  refine ⟨E', hTransformedE, hi', hτ'.trans (add_le_add ((event_measure_le_add_of_imp_or fun ω h₁ h₂ => ?_).trans (add_le_add hτ₂ hw)) ?_)⟩
  · rw [not_not] at h₁ h₂ ⊢
    simp only [Equiv.subLeft_apply, h₁, h₂]
    push_cast
    ring
  · refine mul_le_mul_of_nonneg_left (prob_not_le_of_imp hτ fun ω e => ?_) zero_le_two
    simp only [Function.comp]
    linarith

theorem exists_approx_centered_shear_renaming (h : Uniform2 (pair2 X Y)) (v : ℤ) : ∃ g : RenamingGroup,
    prob (fun ω => rename2 g (fun ω => (((X ω).val - A : ℤ), ((Y ω).val - B : ℤ))) ω ≠
      (((X ω).val - A + v * ((Y ω).val - B) : ℤ), ((Y ω).val - B : ℤ))) ≤ |(v : ℝ)| * B / (2 * A + 1 : ℕ) := by
  obtain ⟨hX, hY, hi⟩ := uniform_pair_iff.1 h
  obtain ⟨g, hXAction, hYInvariant⟩ := exists_renaming_conditional_perm hX hi fun y => Equiv.addRight ((v * (y.val - B) : ℤ) : ZMod (2 * A + 1))
  have hw := shift_wraparound_prob_le (V := fun ω => v * ((Y ω).val - B)) (b := |(v : ℝ)| * B) hX
    (indep_of_determined_right hi fun _ _ e => by simp only [e]) fun ω => by
      have hlt := ZMod.val_lt (Y ω)
      have hb : |((Y ω).val - B : ℤ)| ≤ B := abs_le.2 ⟨by omega, by omega⟩
      rw [Int.cast_mul, abs_mul]
      gcongr
      exact_mod_cast hb
  refine ⟨g, prob_not_le_of_imp hw fun ω e => ?_⟩
  have hXActionAtOmega : X (g.1.symm ω) = X ω + (v * ((Y ω).val - B) : ℤ) := congrFun hXAction ω
  have hYInvariantAtOmega : Y (g.1.symm ω) = Y ω := congrFun hYInvariant ω
  simp only [Function.comp, hXActionAtOmega, hYInvariantAtOmega, e]
  ring_nf
end CenteredCoordinates

end AuxiliaryTheory.PrimeCoordinates.FiniteProbability
