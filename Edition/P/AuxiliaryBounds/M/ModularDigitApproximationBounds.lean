/- Reading edition
Bounds probabilities that modular digit reductions, carries or shifted recombinations
fail, using uniformity of the underlying variables, and shows a mixed base combination
stays nondegenerate.
-/

module

public import P.AuxiliaryBounds.M.ModularDigitRealizationNormBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates.DigitApproximation
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates MixedRadixRenaming

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem eq_of_mul_add_eq {D a b x y : ℕ} (hD : 0 < D) (hx : x < D) (hy : y < D)
    (h : a * D + x = b * D + y) : a = b ∧ x = y := by
  have h1 : (a * D + x) / D = (b * D + y) / D := by rw [h]
  have h2 : (a * D + x) % D = (b * D + y) % D := by rw [h]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hx, zero_add] at h1
  rw [Nat.add_comm (b * D), Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hy, zero_add] at h1
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx] at h2
  rw [Nat.add_comm (b * D), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy] at h2
  exact ⟨h1, h2⟩

theorem dualCore_lt_two_pow {D m a x : ℕ} (ha : a < m) (hx : x < D) : a * D + x < D * m := by
  have h1 : (a + 1) * D ≤ m * D := Nat.mul_le_mul_right D ha
  nlinarith

theorem natCast_zmod_inj_of_lt {n a b : ℕ} (ha : a < n) (hb : b < n) (h : (a : ZMod n) = (b : ZMod n)) :
    a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

theorem nondegenerate_digit_combine {h : ℕ} {D hU2 : σ → ℕ} [NeZero h] [∀ α, NeZero (D α)] [∀ α, NeZero (hU2 α)]
    [∀ α, NeZero (D α * h ^ 2)] {U : SampleDomain → ∀ α, ZMod (hU2 α)} {V₀ : SampleDomain → ∀ _ : σ, ZMod (h ^ 2)}
    {shiftIndex3 : SampleDomain → ∀ _ : σ, ZMod h} {L : SampleDomain → ∀ α, ZMod (D α)} (hG : Uniform2 (pair2 U (pair2 V₀ (pair2 shiftIndex3 L)))) :
    Uniform2 fun ω α => (((V₀ ω α + (((shiftIndex3 ω α).val : ℕ) : ZMod (h ^ 2))).val * D α + (L ω α).val : ℕ) :
      ZMod (D α * h ^ 2)) := by
  let f : ((∀ α, ZMod (hU2 α)) × ((∀ _ : σ, ZMod (h ^ 2)) × ((∀ _ : σ, ZMod h) × (∀ α, ZMod (D α))))) →
      (∀ α, ZMod (D α * h ^ 2)) × ((∀ α, ZMod (hU2 α)) × (∀ _ : σ, ZMod h)) := fun p =>
    (fun α => (((p.2.1 α + (((p.2.2.1 α).val : ℕ) : ZMod (h ^ 2))).val * D α + (p.2.2.2 α).val : ℕ) :
      ZMod (D α * h ^ 2)), (p.1, p.2.2.1))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hh, l⟩ ⟨u', v', hh', l'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨hy, hu, hValLtH⟩ := he
      subst hu hValLtH
      have key : ∀ α, v α = v' α ∧ l α = l' α := by
        intro α
        have e1 := congrFun hy α
        have hD : 0 < D α := Nat.pos_of_ne_zero (NeZero.ne _)
        have := natCast_zmod_inj_of_lt (dualCore_lt_two_pow (ZMod.val_lt _) (l α).val_lt)
          (dualCore_lt_two_pow (ZMod.val_lt _) (l' α).val_lt) e1
        obtain ⟨h1, h2⟩ := eq_of_mul_add_eq hD (l α).val_lt (l' α).val_lt this
        exact ⟨add_right_cancel (ZMod.val_injective _ h1), ZMod.val_injective _ h2⟩
      simp only [Prod.mk.injEq]
      exact ⟨trivial, funext fun α => (key α).1, trivial, funext fun α => (key α).2⟩
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card]
      rw [Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  have := Locality.nondegenerate_fst_of_pair (Locality.nondegenerate_comp_equiv hG (Equiv.ofBijective f hf))
  exact this

theorem prob_val_lt_le {n : ℕ} [NeZero n] {E : SampleDomain → ZMod n} (hE : Uniform2 E) (c : ℕ) :
    prob (fun ω => (E ω).val < c) ≤ (c : ℝ) / n := by
  classical
  rw [Locality.prob_uniform_pred hE (fun u => u.val < c), FiniteEntropy.prob, ZMod.card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hcard : (Finset.univ.filter fun u : ZMod n => u.val < c).card ≤ (Finset.range c).card := by
    apply Finset.card_le_card_of_injOn (fun u : ZMod n => u.val)
    · intro u hu
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu
      simpa using hu
    · intro a _ b _ hab
      exact ZMod.val_injective n hab
  rw [Finset.card_range] at hcard
  have h' : ((Finset.univ.filter fun u : ZMod n => u.val < c).card : ℝ) ≤ c := by exact_mod_cast hcard
  convert h'

theorem prob_le_val_add_le {n : ℕ} [NeZero n] {E : SampleDomain → ZMod n} (hE : Uniform2 E) (c : ℕ) :
    prob (fun ω => n ≤ (E ω).val + c) ≤ (c : ℝ) / n := by
  classical
  rw [Locality.prob_uniform_pred hE (fun u => n ≤ u.val + c), FiniteEntropy.prob, ZMod.card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hcard : (Finset.univ.filter fun u : ZMod n => n ≤ u.val + c).card ≤ (Finset.Ico (n - c) n).card := by
    apply Finset.card_le_card_of_injOn (fun u : ZMod n => u.val)
    · intro u hu
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨by omega, u.val_lt⟩
    · intro a _ b _ hab
      exact ZMod.val_injective n hab
  rw [Nat.card_Ico] at hcard
  have : n - (n - c) ≤ c := by omega
  have h' : ((Finset.univ.filter fun u : ZMod n => n ≤ u.val + c).card : ℝ) ≤ c := by
    exact_mod_cast hcard.trans this
  convert h'

theorem prob_integerLift_ne_le2 {q hU2 N : ℕ} [NeZero q] [NeZero hU2] [NeZero N] {P : ℕ} {τ₁ τ₂ : ℝ}
    {Z X : SampleDomain → ZMod q} {U : SampleDomain → ZMod hU2} {Y : SampleDomain → ZMod N} (hDataZ : Uniform2 Z) (hU : Uniform2 U)
    (hX : ∀ ω, X ω = Z ω + (((U ω).val : ℕ) : ZMod q) - ((P * (Y ω).val : ℕ) : ZMod q))
    (h1 : (P : ℝ) * N ≤ τ₁ * hU2) (h2 : (hU2 : ℝ) ≤ τ₂ * q) :
    prob (fun ω => lift2 X ω ≠ lift2 Z ω + lift2 (fun ω => U ω - ((P * (Y ω).val : ℕ) : ZMod hU2)) ω) ≤ τ₁ + τ₂ := by
  classical
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hModPos : (0 : ℝ) < hU2 := Nat.cast_pos.mpr (NeZero.pos hU2)
  have hA := prob_val_lt_le hU (P * N)
  have hB := prob_le_val_add_le hDataZ hU2
  have hmono : prob (fun ω => lift2 X ω ≠ lift2 Z ω + lift2 (fun ω => U ω - ((P * (Y ω).val : ℕ) : ZMod hU2)) ω) ≤
      prob (fun ω => (U ω).val < P * N ∨ q ≤ (Z ω).val + hU2) := by
    unfold prob
    refine MeasureTheory.measureReal_mono (fun ω hMem => ?_) (MeasureTheory.measure_ne_top _ _)
    simp only [Set.mem_ofPred_eq] at hMem ⊢
    by_contra hc
    push Not at hc
    obtain ⟨hc1, hcRight⟩ := hc
    apply hMem
    have hy : P * (Y ω).val ≤ (U ω).val := le_trans (Nat.mul_le_mul_left P (Y ω).val_lt.le) hc1
    have hZModSubCast : U ω - ((P * (Y ω).val : ℕ) : ZMod hU2) = (((U ω).val - P * (Y ω).val : ℕ) : ZMod hU2) := by
      rw [Nat.cast_sub hy, ZMod.natCast_zmod_val]
    have hSubValLt : (U ω).val - P * (Y ω).val < hU2 := lt_of_le_of_lt (Nat.sub_le _ _) (U ω).val_lt
    have hSubValEq : (U ω - ((P * (Y ω).val : ℕ) : ZMod hU2)).val = (U ω).val - P * (Y ω).val := by
      rw [hZModSubCast, ZMod.val_natCast, Nat.mod_eq_of_lt hSubValLt]
    have hX' : X ω = (((Z ω).val + ((U ω).val - P * (Y ω).val) : ℕ) : ZMod q) := by
      rw [hX ω, Nat.cast_add, Nat.cast_sub hy, ZMod.natCast_zmod_val]
      ring
    have hlt : (Z ω).val + ((U ω).val - P * (Y ω).val) < q := by omega
    show ((X ω).val : ℤ) = ((Z ω).val : ℤ) + ((U ω - ((P * (Y ω).val : ℕ) : ZMod hU2)).val : ℤ)
    rw [hSubValEq, hX', ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    push_cast
    ring
  have hEventBound : prob (fun ω => (U ω).val < P * N ∨ q ≤ (Z ω).val + hU2) ≤
      prob (fun ω => (U ω).val < P * N) + prob (fun ω => q ≤ (Z ω).val + hU2) := by
    unfold prob
    rw [Set.ofPred_or]
    exact MeasureTheory.measureReal_union_le _ _
  have e1 : (((P * N : ℕ) : ℝ)) / hU2 ≤ τ₁ := by
    rw [div_le_iff₀ hModPos]
    push_cast
    linarith
  have e2 : (hU2 : ℝ) / q ≤ τ₂ := by
    rw [div_le_iff₀ hq]
    linarith
  linarith

theorem prob_mono10 {A B : SampleDomain → Prop} (h : ∀ ω, A ω → B ω) : prob A ≤ prob B := by
  unfold prob
  exact MeasureTheory.measureReal_mono (fun ω hω => h ω hω)

theorem prob_le_val_le {N : ℕ} [NeZero N] {Y : SampleDomain → ZMod N} (hY : Uniform2 Y) (t : ℕ) :
    prob (fun ω => t ≤ (Y ω).val) ≤ ((N - t : ℕ) : ℝ) / N := by
  rw [Locality.prob_uniform_pred hY (fun y => t ≤ y.val)]
  unfold FiniteEntropy.prob
  rw [ZMod.card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc : (Finset.univ.filter (fun y : ZMod N => t ≤ y.val)).card ≤ (Finset.Ico t N).card := by
    apply Finset.card_le_card_of_injOn (fun y : ZMod N => y.val)
    · intro y hy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hy
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨hy, ZMod.val_lt y⟩
    · intro a _ b _ hab
      exact ZMod.val_injective N hab
  rw [Nat.card_Ico] at hc
  have hc' : ((Finset.univ.filter (fun y : ZMod N => t ≤ y.val)).card : ℝ) ≤ ((N - t : ℕ) : ℝ) := by
    exact_mod_cast hc
  convert hc'

theorem prob_eq_zero_le {h : ℕ} [NeZero h] {Y : SampleDomain → ZMod h} (hY : Uniform2 Y) :
    prob (fun ω => Y ω = 0) ≤ 1 / h := by
  rw [Locality.prob_uniform_pred hY (fun y => y = 0)]
  unfold FiniteEntropy.prob
  rw [ZMod.card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc : (Finset.univ.filter (fun y : ZMod h => y = 0)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [ha, hb]
  have hc' : ((Finset.univ.filter (fun y : ZMod h => y = 0)).card : ℝ) ≤ 1 := by exact_mod_cast hc
  convert hc'

theorem prob_shift_ne_le {q N M : ℕ} [NeZero q] [NeZero N] [NeZero M] {P : ℕ} {τ : ℝ}
    {X X' : SampleDomain → ZMod q} {Y : SampleDomain → ZMod N} {W : SampleDomain → ZMod M} (hY : Uniform2 Y)
    (hX' : ∀ ω, X' ω = X ω + ((P * (Y ω).val : ℕ) : ZMod q) -
      ((P * (Y ω + (((W ω).val : ℕ) : ZMod N)).val : ℕ) : ZMod q))
    (hM : (M : ℝ) ≤ τ * N) :
    prob (fun ω => X' ω ≠ shift2 X (fun ω => -((P * (W ω).val : ℕ) : ℤ)) ω) ≤ τ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have key : ∀ ω, X' ω ≠ shift2 X (fun ω => -((P * (W ω).val : ℕ) : ℤ)) ω → N - M ≤ (Y ω).val := by
    intro ω hNonzero
    by_contra hlt'
    have hlt := not_le.mp hlt'
    apply hNonzero
    have hW : (W ω).val < M := ZMod.val_lt _
    have hsum : (Y ω).val + (W ω).val < N := by omega
    have hWValLtN : (W ω).val < N := by omega
    have hAddValEq : (Y ω + (((W ω).val : ℕ) : ZMod N)).val = (Y ω).val + (W ω).val := by
      rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_natCast, Nat.mod_eq_of_lt hWValLtN]
      exact hsum
    rw [hX' ω, hAddValEq]
    simp only [shift2]
    push_cast
    ring
  have hMN : N - (N - M) ≤ M := by omega
  calc prob _ ≤ prob (fun ω => N - M ≤ (Y ω).val) := prob_mono10 key
    _ ≤ ((N - (N - M) : ℕ) : ℝ) / N := prob_le_val_le hY _
    _ ≤ (M : ℝ) / N := by
        apply div_le_div_of_nonneg_right _ hN.le
        exact_mod_cast hMN
    _ ≤ τ := by rw [div_le_iff₀ hN]; exact hM

theorem prob_digit_recombine_ne_le {h D : ℕ} [NeZero h] [NeZero D] [NeZero (D * h ^ 2)] [NeZero (h * D)]
    {V₀ : SampleDomain → ZMod (h ^ 2)} {shiftIndex3 : SampleDomain → ZMod h} {L Y₀ : SampleDomain → ZMod D} (hH : Uniform2 shiftIndex3) :
    prob (fun ω => (((V₀ ω).val * D + (Y₀ ω).val : ℕ) : ZMod (D * h ^ 2)) +
             (((((((shiftIndex3 ω).val * D + (L ω).val : ℕ) : ZMod (h * D)) - (((Y₀ ω).val : ℕ) : ZMod (h * D))).val : ℕ) :
               ZMod (D * h ^ 2))) ≠
      (((V₀ ω + (((shiftIndex3 ω).val : ℕ) : ZMod (h ^ 2))).val * D + (L ω).val : ℕ) : ZMod (D * h ^ 2))) ≤ 1 / h := by
  have key : ∀ ω, (((V₀ ω).val * D + (Y₀ ω).val : ℕ) : ZMod (D * h ^ 2)) +
        (((((((shiftIndex3 ω).val * D + (L ω).val : ℕ) : ZMod (h * D)) - (((Y₀ ω).val : ℕ) : ZMod (h * D))).val : ℕ) :
          ZMod (D * h ^ 2))) ≠
      (((V₀ ω + (((shiftIndex3 ω).val : ℕ) : ZMod (h ^ 2))).val * D + (L ω).val : ℕ) : ZMod (D * h ^ 2)) → shiftIndex3 ω = 0 := by
    intro ω hNonzero
    by_contra h0
    apply hNonzero
    have hOneLeVal : 1 ≤ (shiftIndex3 ω).val := Nat.one_le_iff_ne_zero.mpr fun e => h0 ((ZMod.val_eq_zero _).mp e)
    have hValLtH : (shiftIndex3 ω).val < h := ZMod.val_lt _
    have hy : (Y₀ ω).val < D := ZMod.val_lt _
    have hl : (L ω).val < D := ZMod.val_lt _
    have hD1 : D ≤ (shiftIndex3 ω).val * D := Nat.le_mul_of_pos_left D hOneLeVal
    have hle : (Y₀ ω).val ≤ (shiftIndex3 ω).val * D + (L ω).val := by omega
    have hValSuccMulDLe : ((shiftIndex3 ω).val + 1) * D ≤ h * D := Nat.mul_le_mul_right D hValLtH
    have hlt : (shiftIndex3 ω).val * D + (L ω).val - (Y₀ ω).val < h * D := by
      have : (shiftIndex3 ω).val * D + (L ω).val < ((shiftIndex3 ω).val + 1) * D := by rw [add_mul, one_mul]; omega
      omega
    have hW : ((((shiftIndex3 ω).val * D + (L ω).val : ℕ) : ZMod (h * D)) - (((Y₀ ω).val : ℕ) : ZMod (h * D))).val =
        (shiftIndex3 ω).val * D + (L ω).val - (Y₀ ω).val := by
      rw [← Nat.cast_sub hle, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have hValLtHSq : (shiftIndex3 ω).val < h ^ 2 := lt_of_lt_of_le hValLtH (Nat.le_self_pow two_ne_zero h)
    have hV : (V₀ ω + (((shiftIndex3 ω).val : ℕ) : ZMod (h ^ 2))).val = ((V₀ ω).val + (shiftIndex3 ω).val) % h ^ 2 := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hValLtHSq]
    have hZModMulEq : ((((V₀ ω).val + (shiftIndex3 ω).val) % h ^ 2 * D : ℕ) : ZMod (D * h ^ 2)) =
        ((((V₀ ω).val + (shiftIndex3 ω).val) * D : ℕ) : ZMod (D * h ^ 2)) := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mul_comm D (h ^ 2), Nat.mul_mod_mul_right, Nat.mul_mod_mul_right,
        Nat.mod_mod]
    have hsum : (V₀ ω).val * D + (Y₀ ω).val + ((shiftIndex3 ω).val * D + (L ω).val - (Y₀ ω).val) =
        ((V₀ ω).val + (shiftIndex3 ω).val) * D + (L ω).val := by
      rw [add_assoc, Nat.add_sub_cancel' hle]
      ring
    rw [hW, hV, ← Nat.cast_add, hsum, Nat.cast_add, Nat.cast_add, hZModMulEq]
  calc prob _ ≤ prob (fun ω => shiftIndex3 ω = 0) := prob_mono10 key
    _ ≤ 1 / h := prob_eq_zero_le hH

end ZeroEstimates.DigitApproximation
