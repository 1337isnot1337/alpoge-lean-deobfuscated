/- Reading edition
Defines the sup-inf convolution of lattice sequences and splits it into odd and even
levels. Proves a supermodular summation inequality for χ by dyadic induction, then extends
it to integer-indexed convolutions.
-/

module

public import Mathlib

@[expose] public section

open Finset
namespace AuxiliaryTheory.LatticeConvolution

variable {L : Type*} [Lattice L] [OrderBot L]

def outputMatrix (S S' : ℕ → L) (i : ℕ) : L := (range (i + 1)).sup fun j => S j ⊓ S' (i - j)

private def pre (S S' : ℕ → L) (i k : ℕ) : L := (range k).sup fun a => S a ⊓ S' (i - a)

private theorem pre_add_one (S S' : ℕ → L) (i k : ℕ) :
    pre S S' i (k + 1) = S k ⊓ S' (i - k) ⊔ pre S S' i k := by
  simp only [pre, range_add_one, sup_insert]

section Out
variable {S S' : ℕ → L} {i : ℕ} {t : L}

theorem inf_le_convolution_of_add_eq {j j' : ℕ} (h : j + j' = i) : S j ⊓ S' j' ≤ outputMatrix S S' i := by
  obtain rfl : j' = i - j := by omega
  exact le_sup (f := fun j => S j ⊓ S' (i - j)) (mem_range.2 (by omega))

theorem natConv_le (h : ∀ j j', j + j' = i → S j ⊓ S' j' ≤ t) : outputMatrix S S' i ≤ t :=
  Finset.sup_le fun j hj => h j (i - j) (by simp at hj; omega)

theorem natConv_zero : outputMatrix S S' 0 = S 0 ⊓ S' 0 := by
  simp [outputMatrix]

theorem natConv_le_sup_of_sum_eq_succ (hS : Antitone S) (hS' : Antitone S') {j j' : ℕ} (h : j + j' = i + 1) :
    outputMatrix S S' i ≤ S j ⊔ S' j' :=
  natConv_le fun k k' hk => by
    rcases le_or_gt j k with hjk | hjk
    · exact inf_le_left.trans ((hS hjk).trans le_sup_left)
    · exact inf_le_right.trans ((hS' (by omega : j' ≤ k')).trans le_sup_right)

theorem natConv_le_left_zero (hS : Antitone S) : outputMatrix S S' i ≤ S 0 :=
  natConv_le fun j _ _ => inf_le_left.trans (hS (Nat.zero_le j))

theorem natConv_le_right_zero (hS' : Antitone S') : outputMatrix S S' i ≤ S' 0 :=
  natConv_le fun _ j' _ => inf_le_right.trans (hS' (Nat.zero_le j'))

theorem le_natConv_of_le_sup [IsModularLattice L] (hS : Antitone S) (hS' : Antitone S')
    (h₀ : t ≤ S 0) (h₀' : t ≤ S' 0)
    (h : ∀ j j', j + j' + 1 = i → t ≤ S (j + 1) ⊔ S' (j' + 1)) : t ≤ outputMatrix S S' i := by
  have hpre : ∀ k, pre S S' i k ≤ S' (i + 1 - k) := fun k =>
    Finset.sup_le fun a ha => inf_le_right.trans (hS' (by simp at ha; omega))
  have key : ∀ k ≤ i, t ≤ pre S S' i k ⊔ S k := by
    intro k hk
    induction k with
    | zero => simpa [pre] using h₀
    | succ k ih =>
      have h1 := le_inf (ih (by omega)) (h k (i - k - 1) (by omega))
      rw [show i - k - 1 + 1 = i - k by omega, sup_comm (S (k + 1)),
        sup_inf_assoc_of_le _ ((hpre k).trans ((hS' (show i - k ≤ i + 1 - k by omega)).trans
          le_sup_left)), ← inf_sup_assoc_of_le _ (hS k.le_succ)] at h1
      simpa only [pre_add_one, sup_comm, sup_left_comm, sup_assoc] using h1
  have h2 := le_inf (key i le_rfl) h₀'
  rw [sup_inf_assoc_of_le _ ((hpre i).trans (hS' (Nat.zero_le _)))] at h2
  rwa [show outputMatrix S S' i = pre S S' i (i + 1) from rfl, pre_add_one, Nat.sub_self, sup_comm]

theorem natConv_eq_bot_of_two_mul_lt {m : ℕ} (hb : ∀ j, m < j → S j = ⊥ ∧ S' j = ⊥) (hi : 2 * m < i) :
    outputMatrix S S' i = ⊥ :=
  eq_bot_iff.2 <| natConv_le fun j j' h => by
    rcases lt_or_ge m j with hj | hj
    · simp [(hb j hj).1]
    · simp [(hb j' (by omega)).2]

theorem natConv_preserves_predicate {P : L → Prop} (hbot : P ⊥) (hP : ∀ j, P (S j) ∧ P (S' j))
    (hsup : ∀ a b, P a → P b → P (a ⊔ b)) (hinf : ∀ a b, P a → P b → P (a ⊓ b)) (i : ℕ) :
    P (outputMatrix S S' i) :=
  Finset.sup_induction hbot (fun a ha b hb => hsup a b ha hb)
    fun j _ => hinf _ _ (hP j).1 (hP (i - j)).2
end Out

def oddLevels (S : ℕ → L) (j : ℕ) : L := S (2 * j - 1)
def evenLevels (S : ℕ → L) (j : ℕ) : L := S (2 * j)

section SlopeEstimates
variable {S S' : ℕ → L} (hS : Antitone S) (hS' : Antitone S')
include hS

omit [OrderBot L] in
theorem antitone_oddLevels : Antitone (oddLevels S) := fun a b h => hS (by omega)
omit [OrderBot L] in
theorem antitone_evenLevels : Antitone (evenLevels S) := fun a b h => hS (by omega)

include hS'

omit hS hS' in
theorem natConv_oddLevels_one : outputMatrix (oddLevels S) (oddLevels S') 1 = outputMatrix S S' 1 := by
  simp [outputMatrix, oddLevels, range_add_one]

private theorem inf_le_outputMatrix_oddLevels {p q i : ℕ} (h : (p + 1) / 2 + (q + 1) / 2 = i) :
    S p ⊓ S' q ≤ outputMatrix (oddLevels S) (oddLevels S') i :=
  (inf_le_inf (hS (by omega)) (hS' (by omega))).trans (inf_le_convolution_of_add_eq (S := oddLevels S) (S' := oddLevels S') h)

private theorem inf_le_outputMatrix_evenLevels {p q i : ℕ} (h : p / 2 + q / 2 = i) :
    S p ⊓ S' q ≤ outputMatrix (evenLevels S) (evenLevels S') i :=
  (inf_le_inf (hS (by omega)) (hS' (by omega))).trans
    (inf_le_convolution_of_add_eq (S := evenLevels S) (S' := evenLevels S') h)

theorem sup_odd_even_natConv (i : ℕ) :
    outputMatrix (oddLevels S) (oddLevels S') (i + 1) ⊔ outputMatrix (evenLevels S) (evenLevels S') i = outputMatrix S S' (2 * i) := by
  apply le_antisymm
  · refine sup_le (natConv_le fun a b h => ?_) (natConv_le fun a b h => inf_le_convolution_of_add_eq (S := S) (S' := S')
      (by omega))
    exact (inf_le_inf (hS (min_le_left (2 * a - 1) (2 * i)))
      (hS' (show 2 * i - min (2 * a - 1) (2 * i) ≤ 2 * b - 1 by omega))).trans (inf_le_convolution_of_add_eq (by omega))
  · refine natConv_le fun p q h => ?_
    rcases Nat.mod_two_eq_zero_or_one p with hp | hp
    · exact le_sup_of_le_right (inf_le_outputMatrix_evenLevels hS hS' (by omega))
    · exact le_sup_of_le_left (inf_le_outputMatrix_oddLevels hS hS' (by omega))

theorem inf_odd_even_natConv [IsModularLattice L] (i : ℕ) :
    outputMatrix (oddLevels S) (oddLevels S') (i + 1) ⊓ outputMatrix (evenLevels S) (evenLevels S') i = outputMatrix S S' (2 * i + 1) := by
  apply le_antisymm
  · refine le_natConv_of_le_sup hS hS' (inf_le_right.trans (natConv_le_left_zero (antitone_evenLevels hS)))
      (inf_le_right.trans (natConv_le_right_zero (antitone_evenLevels hS'))) fun j j' h => ?_
    rcases Nat.mod_two_eq_zero_or_one j with hj | hj
    · exact inf_le_left.trans ((natConv_le_sup_of_sum_eq_succ (antitone_oddLevels hS) (antitone_oddLevels hS')
        (by omega : j / 2 + 1 + (j' / 2 + 1) = i + 1 + 1)).trans
        (sup_le_sup (hS (by omega)) (hS' (by omega))))
    · exact inf_le_right.trans ((natConv_le_sup_of_sum_eq_succ (antitone_evenLevels hS) (antitone_evenLevels hS')
        (by omega : (j + 1) / 2 + (j' + 1) / 2 = i + 1)).trans
        (sup_le_sup (hS (by omega)) (hS' (by omega))))
  · exact le_inf (natConv_le fun p q h => inf_le_outputMatrix_oddLevels hS hS' (by omega))
      (natConv_le fun p q h => inf_le_outputMatrix_evenLevels hS hS' (by omega))
end SlopeEstimates

theorem sum_range_two_mul_even_odd (f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ range (2 * m), f j = ∑ j ∈ range m, f (2 * j) + ∑ j ∈ range m, f (2 * j + 1) := by
  induction m with
  | zero => simp
  | succ m ih => simp [Nat.mul_succ, sum_range_succ, ih]; ring

theorem sum_natConv_parity_bound [IsModularLattice L] {S S' : ℕ → L} (hS : Antitone S) (hS' : Antitone S')
    (m : ℕ) (hb : outputMatrix (oddLevels S) (oddLevels S') (m + 2) = ⊥) (χ : L → ℝ) (e : ℝ)
    (hχ : ∀ i, χ (outputMatrix (oddLevels S) (oddLevels S') (i + 1)) + χ (outputMatrix (evenLevels S) (evenLevels S') i) - e ≤
      χ (outputMatrix (oddLevels S) (oddLevels S') (i + 1) ⊔ outputMatrix (evenLevels S) (evenLevels S') i) +
        χ (outputMatrix (oddLevels S) (oddLevels S') (i + 1) ⊓ outputMatrix (evenLevels S) (evenLevels S') i)) :
    ∑ i ∈ range (m + 1), χ (outputMatrix (oddLevels S) (oddLevels S') (i + 1)) +
        ∑ i ∈ range (m + 1), χ (outputMatrix (evenLevels S) (evenLevels S') (i + 1)) - m * e ≤
      ∑ i ∈ range (2 * (m + 1)), χ (outputMatrix S S' (i + 1)) := by
  have key : ∑ j ∈ range m, (χ (outputMatrix (oddLevels S) (oddLevels S') (j + 1 + 1)) +
      χ (outputMatrix (evenLevels S) (evenLevels S') (j + 1)) - e) ≤
      ∑ j ∈ range m, (χ (outputMatrix S S' (2 * j + 1 + 1)) + χ (outputMatrix S S' (2 * (j + 1) + 1))) :=
    sum_le_sum fun j _ => by
      simpa only [sup_odd_even_natConv hS hS', inf_odd_even_natConv hS hS', Nat.mul_succ] using hχ (j + 1)
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul] at key
  have hd : outputMatrix (evenLevels S) (evenLevels S') (m + 1) = outputMatrix S S' (2 * m + 1 + 1) := by
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, ← sup_odd_even_natConv hS hS', hb, bot_sup_eq]
  linarith [congrArg χ hd, sum_range_two_mul_even_odd (fun k => χ (outputMatrix S S' (k + 1))) (m + 1),
    congrArg χ (natConv_oddLevels_one : outputMatrix (oddLevels S) (oddLevels S') (0 + 1) = outputMatrix S S' (2 * 0 + 1)),
    sum_range_succ' (fun j => χ (outputMatrix S S' (2 * j + 1))) m,
    sum_range_succ (fun j => χ (outputMatrix S S' (2 * j + 1 + 1))) m,
    sum_range_succ' (fun i => χ (outputMatrix (oddLevels S) (oddLevels S') (i + 1))) m,
    sum_range_succ (fun i => χ (outputMatrix (evenLevels S) (evenLevels S') (i + 1))) m]

theorem sum_natConv_dyadic_bound [IsModularLattice L] (q : ℕ) (S S' : ℕ → L) (hS : Antitone S)
    (hS' : Antitone S') (h0 : S 0 = S' 0) (hb : ∀ j, 2 ^ q < j → S j = ⊥ ∧ S' j = ⊥)
    (P : L → Prop) (hP : ∀ j, P (S j) ∧ P (S' j))
    (hsup : ∀ a b, P a → P b → P (a ⊔ b)) (hinf : ∀ a b, P a → P b → P (a ⊓ b))
    (χ : L → ℝ) (e : ℝ) (hχ : ∀ a b, P a → P b → χ a + χ b - e ≤ χ (a ⊔ b) + χ (a ⊓ b)) :
    ∑ j ∈ range (2 ^ q), (χ (S (j + 1)) + χ (S' (j + 1))) - 2 ^ q * (q + 1) * e ≤
      ∑ i ∈ range (2 ^ (q + 1)), χ (outputMatrix S S' (i + 1)) := by
  have he : 0 ≤ e := by simpa using hχ _ _ (hP 0).1 (hP 0).1
  induction q generalizing S S' with
  | zero =>
    have h1 : outputMatrix S S' 1 = S 1 ⊔ S' 1 := by
      simp [outputMatrix, range_add_one, inf_eq_left.2 ((hS zero_le_one).trans h0.le),
        inf_eq_right.2 ((hS' zero_le_one).trans h0.ge)]
    have h2 : outputMatrix S S' 2 = S 1 ⊓ S' 1 := by simp [outputMatrix, range_add_one, hb 2 (by norm_num)]
    norm_num [sum_range_succ, h1, h2]
    linarith [hχ _ _ (hP 1).1 (hP 1).2]
  | succ q ih =>
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (n := 2 ^ (q + 1)) (by positivity)
    have hbot : P ⊥ := (hb _ (Nat.lt_succ_self _)).1 ▸ (hP (2 ^ (q + 1) + 1)).1
    have ihOdd := ih (oddLevels S) (oddLevels S') (antitone_oddLevels hS) (antitone_oddLevels hS') (by simp [oddLevels, h0])
      (fun j hj => hb _ (by omega)) (fun j => hP _)
    have ihEven := ih (evenLevels S) (evenLevels S') (antitone_evenLevels hS) (antitone_evenLevels hS') (by simp [evenLevels, h0])
      (fun j hj => hb _ (by omega)) (fun j => hP _)
    have hbc : outputMatrix (oddLevels S) (oddLevels S') (m + 2) = ⊥ :=
      natConv_eq_bot_of_two_mul_lt (m := 2 ^ q) (fun j hj => hb _ (by omega)) (by omega)
    have hL := sum_natConv_parity_bound hS hS' m hbc χ e fun i => hχ _ _
      (natConv_preserves_predicate hbot (fun j => hP _) hsup hinf _)
      (natConv_preserves_predicate hbot (fun j => hP _) hsup hinf _)
    have hA : ∑ j ∈ range (2 ^ (q + 1)), (χ (S (j + 1)) + χ (S' (j + 1))) =
        ∑ j ∈ range (2 ^ q), (χ (oddLevels S (j + 1)) + χ (oddLevels S' (j + 1))) +
        ∑ j ∈ range (2 ^ q), (χ (evenLevels S (j + 1)) + χ (evenLevels S' (j + 1))) := by
      rw [pow_succ', sum_range_two_mul_even_odd]
      rfl
    have hMCastEq : (m : ℝ) = 2 * 2 ^ q - 1 :=
      eq_sub_of_add_eq (by rw [← pow_succ']; exact_mod_cast hm.symm)
    rw [hm] at ihOdd ihEven
    rw [hA, pow_succ' _ (q + 1), hm]
    rw [hMCastEq] at hL
    push_cast
    rw [pow_succ]
    linarith

def conv (r : ℕ) (Y Z : ℤ → L) (i : ℤ) : L := (Icc (-(r : ℤ)) r).sup fun j => Y j ⊓ Z (i - j)

structure BoundedFiltration (r : ℕ) (Y : ℤ → L) : Prop where
  anti : Antitone Y
  top : ∀ j, Y j ≤ Y (-r)
  bot : ∀ j, (r : ℤ) < j → Y j = ⊥

section Int
variable {r : ℕ} {Y Z : ℤ → L} (hY : BoundedFiltration r Y) (hDataZ : BoundedFiltration r Z)

include hY in
theorem inf_le_conv (hDataZ : Antitone Z) (i j : ℤ) : Y j ⊓ Z (i - j) ≤ conv r Y Z i := by
  rcases lt_or_ge (r : ℤ) j with h | h
  · simp [hY.bot j h]
  rcases lt_or_ge j (-(r : ℤ)) with h' | h'
  · exact (inf_le_inf (hY.top j) (hDataZ (by omega : i - -(r : ℤ) ≤ i - j))).trans
      (le_sup (f := fun j => Y j ⊓ Z (i - j)) (mem_Icc.2 ⟨le_rfl, by omega⟩))
  · exact le_sup (f := fun j => Y j ⊓ Z (i - j)) (mem_Icc.2 ⟨h', h⟩)

include hDataZ in
theorem conv_eq_bot_of_two_mul_lt {i : ℤ} (hi : 2 * (r : ℤ) < i) : conv r Y Z i = ⊥ :=
  eq_bot_iff.2 <| Finset.sup_le fun j hj => by
    have := mem_Icc.1 hj
    simp [hDataZ.bot (i - j) (by omega)]

include hY hDataZ in
theorem natConv_shift_eq_conv (i : ℕ) :
    outputMatrix (fun j => Y (j - r)) (fun j => Z (j - r)) i = conv r Y Z (i - 2 * r) := by
  apply le_antisymm
  · refine natConv_le fun j j' h => ?_
    convert inf_le_conv hY hDataZ.anti (i - 2 * r : ℤ) (j - r) using 3
    omega
  · refine Finset.sup_le fun k hk => ?_
    have hk := mem_Icc.1 hk
    rcases le_or_gt (k + r) i with hki | hki
    · convert inf_le_convolution_of_add_eq (S := fun j : ℕ => Y (j - r)) (S' := fun j : ℕ => Z (j - r)) (i := i)
        (j := (k + r).toNat) (j' := i - (k + r).toNat) (by omega) using 3 <;> omega
    · refine (inf_le_inf (hY.anti (by omega : (i : ℤ) - r ≤ k)) ((hDataZ.top _).trans ?_)).trans
        (inf_le_convolution_of_add_eq (S := fun j : ℕ => Y (j - r)) (S' := fun j : ℕ => Z (j - r)) (i := i) (j := i)
          (j' := 0) (by omega))
      simp

theorem sum_range_shift_eq_sum_Ioc (f : ℤ → ℝ) {r n : ℕ} (hn : 2 * r ≤ n)
    (hf : ∀ j, (r : ℤ) < j → f j = 0) :
    ∑ j ∈ range n, f ((j + 1 : ℕ) - r) = ∑ i ∈ Ioc (-(r : ℤ)) r, f i := by
  have hz : ∑ j ∈ Ico (2 * r) n, f (((j + 1 : ℕ) : ℤ) - r) = 0 :=
    sum_eq_zero fun j hj => hf _ (by simp at hj; omega)
  rw [← sum_range_add_sum_Ico _ hn, hz, add_zero]
  refine sum_nbij' (fun j : ℕ => ((j + 1 : ℕ) : ℤ) - r) (fun i => (i + r - 1).toNat) ?_ ?_ ?_ ?_
    fun _ _ => rfl <;> intro a ha <;> simp at ha ⊢ <;> omega

include hY hDataZ in
theorem sum_conv_dyadic_bound [IsModularLattice L] {q : ℕ} (hq : 2 * r ≤ 2 ^ q) (h0 : Y (-r) = Z (-r))
    (P : L → Prop) (hP : ∀ j, P (Y j) ∧ P (Z j))
    (hsup : ∀ a b, P a → P b → P (a ⊔ b)) (hinf : ∀ a b, P a → P b → P (a ⊓ b))
    (χ : L → ℝ) (h₀ : χ ⊥ = 0) (e : ℝ)
    (hχ : ∀ a b, P a → P b → χ a + χ b - e ≤ χ (a ⊔ b) + χ (a ⊓ b)) :
    ∑ i ∈ Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) - 2 ^ q * (q + 1) * e ≤
      ∑ i ∈ Ioc (-(2 * r : ℤ)) (2 * r), χ (conv r Y Z i) := by
  have hShiftedSequences := sum_natConv_dyadic_bound q (fun j : ℕ => Y (j - r)) (fun j : ℕ => Z (j - r))
    (fun a b hab => hY.anti (by omega))
    (fun a b hab => hDataZ.anti (by omega)) (by simpa using h0)
    (fun j hj => ⟨hY.bot _ (by omega), hDataZ.bot _ (by omega)⟩) P (fun j => hP _) hsup hinf χ e hχ
  have hL := sum_range_shift_eq_sum_Ioc (fun i => χ (Y i) + χ (Z i)) hq
    fun j hj => by simp [hY.bot j hj, hDataZ.bot j hj, h₀]
  have hR := sum_range_shift_eq_sum_Ioc (fun i => χ (conv r Y Z i)) (r := 2 * r) (n := 2 ^ (q + 1))
    (by rw [pow_succ]; omega) fun j hj => by rw [conv_eq_bot_of_two_mul_lt hDataZ (by push_cast at hj; omega), h₀]
  simp only [Nat.cast_mul, Nat.cast_ofNat, ← natConv_shift_eq_conv hY hDataZ] at hR
  linarith
end Int

end AuxiliaryTheory.LatticeConvolution
