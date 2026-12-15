/- Reading edition
Defines a bijective randomized splitting of coordinate vectors into low and high base-s
parts, proves it preserves nondegeneracy and independence, and bounds the integer-lift
borrow probability.
-/

module
public import P.ZeroEstimates.C.CoordinateReductionMod

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroEstimates.Field
open AuxiliaryTheory PrimeCoordinates

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

def splitLowDigits (s : ℕ) {N N₁ : ℕ} (x : ResidueVector D N) (r : ResidueVector D (N₁ / s)) : ResidueVector D N₁ :=
  fun j => (((x j).val % s + s * (r j).val : ℕ) : ZMod N₁)

def splitHighDigits (s : ℕ) {N N₁ : ℕ} (x : ResidueVector D N) (r : ResidueVector D (N₁ / s)) : ResidueVector D (N / s) :=
  fun j => (((x j).val / s : ℕ) : ZMod (N / s)) - (((r j).val : ℕ) : ZMod (N / s))

private theorem pos_of_dvd_neZero2 {s N₁ : ℕ} [NeZero N₁] (hs₁ : s ∣ N₁) : 0 < s :=
  Nat.pos_of_ne_zero fun h => NeZero.ne N₁ (Nat.eq_zero_of_zero_dvd (h ▸ hs₁))

private theorem div_ne_zero_of_dvd {s N₁ : ℕ} [NeZero N₁] (hs₁ : s ∣ N₁) : N₁ / s ≠ 0 :=
  (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N₁)) hs₁) (pos_of_dvd_neZero2 hs₁)).ne'

private theorem splitLowDigits_val {s N N₁ : ℕ} [NeZero N₁] (hs₁ : s ∣ N₁) (x : ResidueVector D N) (r : ResidueVector D (N₁ / s))
    (j : D) : (splitLowDigits s x r j).val = (x j).val % s + s * (r j).val := by
  haveI : NeZero (N₁ / s) := ⟨div_ne_zero_of_dvd hs₁⟩
  have hs0 : 0 < s := pos_of_dvd_neZero2 hs₁
  have hr : (r j).val + 1 ≤ N₁ / s := (r j).val_lt
  have h1 : s * (r j).val + s ≤ N₁ := by
    calc s * (r j).val + s = s * ((r j).val + 1) := by ring
      _ ≤ s * (N₁ / s) := Nat.mul_le_mul_left _ hr
      _ = N₁ := Nat.mul_div_cancel' hs₁
  have h2 := Nat.mod_lt (x j).val hs0
  exact ZMod.val_natCast_of_lt (by linarith)

private theorem splitHighDigits_val {s N N₁ : ℕ} [NeZero N] (hs : s ∣ N) {x : ResidueVector D N} {r : ResidueVector D (N₁ / s)} {j : D}
    (h : (r j).val ≤ (x j).val / s) : (splitHighDigits s x r j).val = (x j).val / s - (r j).val := by
  have hs0 : 0 < s := pos_of_dvd_neZero2 hs
  have hb : (x j).val / s < N / s :=
    (Nat.div_lt_iff_lt_mul hs0).2 (by rw [Nat.div_mul_cancel hs]; exact (x j).val_lt)
  unfold splitHighDigits
  rw [← Nat.cast_sub h]
  exact ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hb)

private theorem splitDigits_bijective {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)] [NeZero (N₁ / s)]
    (hs : s ∣ N) (hs₁ : s ∣ N₁) :
    Function.Bijective fun p : ResidueVector D N × ResidueVector D (N₁ / s) => (splitLowDigits s p.1 p.2, splitHighDigits s p.1 p.2) := by
  have hs0 : 0 < s := pos_of_dvd_neZero2 hs
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨x, r⟩ ⟨x', r'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hr : ∀ j, r j = r' j := by
      intro j
      have e1 := congrArg (fun y => (y j).val) h1
      have em : (x j).val % s = (x' j).val % s := by
        have := congrArg (· % s) e1
        simpa only [splitLowDigits_val hs₁, Nat.add_mul_mod_self_left, Nat.mod_mod] using this
      simp only [splitLowDigits_val hs₁, em] at e1
      exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hs0 (Nat.add_left_cancel e1))
    have hREq : r = r' := funext hr
    subst hREq
    have hx : ∀ j, x j = x' j := by
      intro j
      have e1 := congrArg (fun y => (y j).val) h1
      have em : (x j).val % s = (x' j).val % s := by
        have := congrArg (· % s) e1
        simpa only [splitLowDigits_val hs₁, Nat.add_mul_mod_self_left, Nat.mod_mod] using this
      have e2 := congrFun h2 j
      simp only [splitHighDigits, sub_left_inj] at e2
      have hb : ∀ y : ResidueVector D N, (y j).val / s < N / s := fun y =>
        (Nat.div_lt_iff_lt_mul hs0).2 (by rw [Nat.div_mul_cancel hs]; exact (y j).val_lt)
      have hValEq := congrArg ZMod.val e2
      rw [ZMod.val_natCast_of_lt (hb x), ZMod.val_natCast_of_lt (hb x')] at hValEq
      apply ZMod.val_injective
      rw [← Nat.mod_add_div (x j).val s, ← Nat.mod_add_div (x' j).val s, em, hValEq]
    exact Prod.ext (funext hx) rfl
  · have key : N * (N₁ / s) = N₁ * (N / s) := by
      rw [← Nat.mul_div_assoc _ hs₁, ← Nat.mul_div_assoc _ hs, mul_comm]
    simp only [ResidueVector, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    rw [← mul_pow, ← mul_pow, key]

private theorem prob_val_lt_le2 {N : ℕ} [NeZero N] (N₁ : ℕ) :
    FiniteEntropy.prob (fun a : ZMod N => a.val < N₁) ≤ (N₁ : ℝ) / N := by
  unfold FiniteEntropy.prob
  rw [ZMod.card]
  gcongr
  norm_cast
  calc _ ≤ (Finset.range N₁).card := by
        refine Finset.card_le_card_of_injOn ZMod.val ?_ (ZMod.val_injective N).injOn
        intro a ha
        simpa using ha
    _ = N₁ := Finset.card_range N₁

theorem splitLowDigits_val_mod {s N N₁ : ℕ} [NeZero N] [NeZero N₁] (hs : s ∣ N) (hs₁ : s ∣ N₁)
    (x : ResidueVector D N) (r : ResidueVector D (N₁ / s)) (j : D) :
    (splitLowDigits s x r j).val % s = (x j).val % s := by
  rw [splitLowDigits_val hs₁]
  rw [Nat.add_mul_mod_self_left, Nat.mod_mod]

theorem nondegenerate_splitDigits {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)] [NeZero (N₁ / s)]
    (hs : s ∣ N) (hs₁ : s ∣ N₁) {L : SampleDomain → ResidueVector D N} {R₁ : SampleDomain → ResidueVector D (N₁ / s)} (hL : Uniform2 L)
    (hR : Uniform2 R₁) (hIndep62 : Indep L R₁) :
    Uniform2 (pair2 (fun ω => splitLowDigits s (L ω) (R₁ ω)) fun ω => splitHighDigits s (L ω) (R₁ ω)) := by
  have hp : Uniform2 (pair2 L R₁) := nondegenerate_pair_iff.mpr ⟨hL, hR, hIndep62⟩
  exact Locality.nondegenerate_comp_equiv hp (Equiv.ofBijective _ (splitDigits_bijective (D := D) hs hs₁))

theorem nondegenerate_indep_splitDigits {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)] [NeZero (N₁ / s)]
    (hs : s ∣ N) (hs₁ : s ∣ N₁) {L : SampleDomain → ResidueVector D N} {R₁ : SampleDomain → ResidueVector D (N₁ / s)} (hL : Uniform2 L)
    (hR : Uniform2 R₁) (hIndep62 : Indep L R₁) {Θ : Type} {W : SampleDomain → Θ} (hW : Indep (pair2 L R₁) W) :
    Uniform2 (pair2 (fun ω => splitLowDigits s (L ω) (R₁ ω)) fun ω => splitHighDigits s (L ω) (R₁ ω)) ∧
      Indep (pair2 (fun ω => splitLowDigits s (L ω) (R₁ ω)) fun ω => splitHighDigits s (L ω) (R₁ ω)) W := by
  refine ⟨nondegenerate_splitDigits hs hs₁ hL hR hIndep62, Indep.mono hW (fun ω ω' h => ?_) (fun _ _ h => h)⟩
  simp only [Prod.mk.injEq] at h
  show (splitLowDigits s (L ω) (R₁ ω), splitHighDigits s (L ω) (R₁ ω)) = (splitLowDigits s (L ω') (R₁ ω'), splitHighDigits s (L ω') (R₁ ω'))
  rw [h.1, h.2]

theorem prob_splitDigits_lift_ne_le (b : Module.Basis D ℤ O) {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)]
    [NeZero (N₁ / s)] (hs : s ∣ N) (hs₁ : s ∣ N₁) {L : SampleDomain → ResidueVector D N} {R₁ : SampleDomain → ResidueVector D (N₁ / s)}
    (hL : Uniform2 L) (hR : Uniform2 R₁) (hIndep62 : Indep L R₁) :
    prob (fun ω => lift2 b (L ω) ≠ lift2 b (splitLowDigits s (L ω) (R₁ ω)) + (s : O) * lift2 b (splitHighDigits s (L ω) (R₁ ω))) ≤
      Fintype.card D * (N₁ : ℝ) / N := by
  have hsub : ∀ ω, lift2 b (L ω) ≠ lift2 b (splitLowDigits s (L ω) (R₁ ω)) + (s : O) * lift2 b (splitHighDigits s (L ω) (R₁ ω)) →
      ∃ j, (L ω j).val < N₁ := by
    intro ω hOmega
    by_contra hcon
    push_neg at hcon
    refine hOmega ?_
    have hle : ∀ c, (R₁ ω c).val ≤ (L ω c).val / s := fun c =>
      ((R₁ ω c).val_lt.le.trans (Nat.div_le_div_right (hcon c)))
    simp only [lift2, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [splitLowDigits_val hs₁, splitHighDigits_val hs (hle c)]
    have key : ((L ω c).val : O) = (((L ω c).val % s : ℕ) : O) + (s : O) * (((L ω c).val / s : ℕ) : O) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
    simp only [zsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (hle c), Int.cast_add, Int.cast_mul,
      Int.cast_sub, Int.cast_natCast]
    linear_combination (b c) * key
  refine (FiniteProbability.prob_mono hsub).trans ?_
  have hU : PrimeCoordinates.prob (fun ω => ∃ j, (L ω j).val < N₁) ≤ ∑ j, PrimeCoordinates.prob (fun ω => (L ω j).val < N₁) := by
    unfold PrimeCoordinates.prob
    have : {ω | ∃ j, (L ω j).val < N₁} = ⋃ j, {ω | (L ω j).val < N₁} := by ext; simp
    rw [this]
    exact MeasureTheory.measureReal_iUnion_fintype_le _
  refine hU.trans ?_
  have hL' : Uniform2 (fun ω j => (fun j ω => L ω j) j ω) := hL
  have hSmallValueProbLe : ∀ j, PrimeCoordinates.prob (fun ω => (L ω j).val < N₁) ≤ (N₁ : ℝ) / N := by
    intro j
    rw [Locality.prob_uniform_pred ((nondegenerate_family_iff.mp hL').1 j) (fun a : ZMod N => a.val < N₁)]
    exact prob_val_lt_le2 N₁
  calc ∑ j, PrimeCoordinates.prob (fun ω => (L ω j).val < N₁) ≤ ∑ _j : D, (N₁ : ℝ) / N :=
        Finset.sum_le_sum fun j _ => hSmallValueProbLe j
    _ = Fintype.card D * (N₁ : ℝ) / N := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end ZeroEstimates.Field
