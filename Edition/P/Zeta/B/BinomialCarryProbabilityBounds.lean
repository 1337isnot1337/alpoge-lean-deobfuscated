/- Reading edition
Bounds probabilities for uniform residues, defines the binomial carry added when shifting
a residue vector by b, and controls when the shifted vector wraps around its moduli.
-/

module
public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.ZeroEstimates.S.SparseConeSumsAndModularIndependence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.CarryTransformProbability

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem prob_mono8 {A B : SampleDomain → Prop} (h : ∀ o, A o → B o) : prob A ≤ prob B := by
  unfold prob
  exact measureReal_mono (fun o ho => h o ho)

theorem prob_or_le_add (A B : SampleDomain → Prop) : prob (fun o => A o ∨ B o) ≤ prob A + prob B := by
  unfold prob
  rw [show {o | A o ∨ B o} = {o | A o} ∪ {o | B o} from Set.ofPred_or]
  exact measureReal_union_le _ _

theorem prob_exists_finset_le_sum {ι : Type} [Fintype ι] (A : ι → SampleDomain → Prop) :
    prob (fun o => ∃ i, A i o) ≤ ∑ i, prob (A i) := by
  unfold prob
  rw [show {o | ∃ i, A i o} = ⋃ i, {o | A i o} by ext; simp]
  exact measureReal_iUnion_fintype_le _

theorem prob_le_card_div_of_val_mem2 {n : ℕ} [NeZero n] {P : ZMod n → Prop} (s : Finset ℕ)
    (h : ∀ y, P y → y.val ∈ s) : FiniteEntropy.prob P ≤ (s.card : ℝ) / n := by
  classical
  unfold FiniteEntropy.prob
  rw [ZMod.card]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply div_le_div_of_nonneg_right _ hn.le
  exact_mod_cast Finset.card_le_card_of_injOn (fun y : ZMod n => y.val)
    (fun y hy => h y (Finset.mem_filter.mp hy).2)
    (fun y _ z _ hyz => ZMod.val_injective n hyz)

theorem prob_near_boundary_le {q : ℕ} [NeZero q] {X : SampleDomain → ZMod q} (hX : Uniform2 X) {D : ℝ} (hD : 0 ≤ D) :
    prob (fun o => ((X o).val : ℝ) < D ∨ (q : ℝ) - D ≤ (X o).val) ≤ 2 * (D + 1) / q := by
  classical
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  set c : ℕ := ⌈D⌉₊ with hc
  have hCLtDAddOne : (c : ℝ) < D + 1 := Nat.ceil_lt_add_one hD
  have hDLeC : D ≤ c := Nat.le_ceil D
  rw [Locality.prob_uniform_pred hX (fun y => (y.val : ℝ) < D ∨ (q : ℝ) - D ≤ y.val)]
  refine le_trans (prob_le_card_div_of_val_mem2 (Finset.range c ∪ Finset.Ico (q - c) q) ?_) ?_
  · intro y hy
    rcases hy with hy | hy
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by exact_mod_cast hy.trans_le hDLeC))
    · refine Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨?_, ZMod.val_lt y⟩)
      have : (q : ℝ) ≤ y.val + c := by linarith
      have : q ≤ y.val + c := by exact_mod_cast this
      omega
  · have hcard : ((Finset.range c ∪ Finset.Ico (q - c) q).card : ℝ) ≤ 2 * c := by
      have h1 := Finset.card_union_le (Finset.range c) (Finset.Ico (q - c) q)
      rw [Finset.card_range, Nat.card_Ico] at h1
      have h2 : c + (q - (q - c)) ≤ 2 * c := by omega
      exact_mod_cast h1.trans h2
    calc ((Finset.range c ∪ Finset.Ico (q - c) q).card : ℝ) / q ≤ 2 * c / q :=
          div_le_div_of_nonneg_right hcard hq.le
      _ ≤ 2 * (D + 1) / q := by gcongr

def binomialCarry {κ m : ℕ} {Q : Fin (m + 1) → ℕ} (b : ℤ) (X : ResidueBox (κ := κ) Q) (k : Fin κ) (i : Fin (m + 1)) : ℤ :=
  ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l), ((l : ℕ).choose i : ℤ) * b ^ ((l : ℕ) - i) *
    ((X (k, l)).val : ℤ)

theorem abs_binomialCarry_le {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {K : ℝ} (hK : 0 ≤ K)
    (hF : isModuliDominated K Q) {b : ℤ} (hb : |b| ≤ 2) (X : ResidueBox (κ := κ) Q) (k : Fin κ) (i : Fin (m + 1)) :
    K * |((binomialCarry b X k i : ℤ) : ℝ)| ≤ Q i := by
  have hb' : |(b : ℝ)| ≤ 3 := by
    have : ((|b| : ℤ) : ℝ) ≤ 2 := by exact_mod_cast hb
    rw [← Int.cast_abs]; linarith
  have habs : |((binomialCarry b X k i : ℤ) : ℝ)| ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
      ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l := by
    unfold binomialCarry
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
    have hValLeQ : (((X (k, l)).val : ℕ) : ℝ) ≤ Q l := by exact_mod_cast (ZMod.val_lt (X (k, l))).le
    have hp : |(b : ℝ)| ^ ((l : ℕ) - i) ≤ 3 ^ ((l : ℕ) - i) := pow_le_pow_left₀ (abs_nonneg _) hb' _
    gcongr
  calc K * |((binomialCarry b X k i : ℤ) : ℝ)|
      ≤ K * ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
          ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l := mul_le_mul_of_nonneg_left habs hK
    _ = ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
          ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l * K := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    _ ≤ Q i := hF i

theorem shiftedVector_apply {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] (b : ℤ) (X : ResidueBox (κ := κ) Q)
    (k : Fin κ) (i : Fin (m + 1)) :
    binomialShift b X (k, i) = ((((X (k, i)).val : ℤ) + binomialCarry b X k i : ℤ) : ZMod (Q i)) := by
  simp only [binomialShift, binomialCarry]
  push_cast
  simp

theorem shifted_val_eq_of_bounds {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] (b : ℤ) (X : ResidueBox (κ := κ) Q)
    (k : Fin κ) (i : Fin (m + 1)) (h0 : 0 ≤ ((X (k, i)).val : ℤ) + binomialCarry b X k i)
    (h1 : ((X (k, i)).val : ℤ) + binomialCarry b X k i < Q i) :
    ((binomialShift b X (k, i)).val : ℤ) = ((X (k, i)).val : ℤ) + binomialCarry b X k i := by
  rw [shiftedVector_apply, ZMod.val_intCast, Int.emod_eq_of_lt h0 (by exact_mod_cast h1)]

theorem prob_carry_overflow_le {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {K : ℝ} (hK : 0 < K)
    (hF : isModuliDominated K Q) {b : ℤ} (hb : |b| ≤ 2) {B : SampleDomain → ResidueBox (κ := κ) Q} (hB : Uniform2 B) (k : Fin κ)
    (i : Fin (m + 1)) :
    prob (fun o => ¬ (0 ≤ ((B o (k, i)).val : ℤ) + binomialCarry b (B o) k i ∧
      ((B o (k, i)).val : ℤ) + binomialCarry b (B o) k i < Q i)) ≤ 2 / K + 2 / Q i := by
  have hQ : (0 : ℝ) < Q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q i))
  have hBc : Uniform2 fun o => B o (k, i) := (nondegenerate_family_iff.1 hB).1 (k, i)
  have hD : 0 ≤ (Q i : ℝ) / K := div_nonneg hQ.le hK.le
  calc _ ≤ prob (fun o => (((B o (k, i)).val : ℕ) : ℝ) < (Q i : ℝ) / K ∨
        (Q i : ℝ) - (Q i : ℝ) / K ≤ (((B o (k, i)).val : ℕ) : ℝ)) := by
        refine prob_mono8 fun o ho => ?_
        have hs := abs_binomialCarry_le hK.le hF hb (B o) k i
        have hs' : |((binomialCarry b (B o) k i : ℤ) : ℝ)| ≤ (Q i : ℝ) / K := by
          rw [le_div_iff₀ hK]; linarith
        have hab := abs_le.mp hs'
        by_contra hc
        push Not at hc
        apply ho
        constructor
        · have : (0 : ℝ) ≤ (((B o (k, i)).val : ℕ) : ℝ) + ((binomialCarry b (B o) k i : ℤ) : ℝ) := by linarith
          exact_mod_cast this
        · have : (((B o (k, i)).val : ℕ) : ℝ) + ((binomialCarry b (B o) k i : ℤ) : ℝ) < Q i := by linarith
          exact_mod_cast this
    _ ≤ 2 * ((Q i : ℝ) / K + 1) / Q i := prob_near_boundary_le hBc hD
    _ = 2 / K + 2 / Q i := by field_simp

theorem shifted_vector_nondegenerate {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {K : ℝ} (hK : 0 < K)
    (hF : isModuliDominated K Q) {b : ℤ} (hb : |b| ≤ 2) {B : SampleDomain → ResidueBox (κ := κ) Q} (hB : Uniform2 B) {M : ℕ} [NeZero M]
    {τ : ℝ} {E : CoordIndex2 κ m → SampleDomain → ZMod M} (hE : Bounds5 τ E (fun α o => ((B o α).val : ℤ))) (k : Fin κ)
    (i : Fin (m + 1)) :
    prob (fun o => binomialShift (κ := κ) (Q := fun _ : Fin (m + 1) => M) b (fun β => E β o) (k, i) ≠
             project2 M (lift2 fun o => binomialShift b (B o) (k, i)) o) ≤ (m + 1) * τ + (2 / K + 2 / Q i) := by
  classical
  calc _ ≤ prob (fun o => (∃ l : Fin (m + 1), E (k, l) o ≠ project2 M (fun o => ((B o (k, l)).val : ℤ)) o) ∨
        ¬ (0 ≤ ((B o (k, i)).val : ℤ) + binomialCarry b (B o) k i ∧
          ((B o (k, i)).val : ℤ) + binomialCarry b (B o) k i < Q i)) := by
        refine prob_mono8 fun o ho => ?_
        by_contra hc
        push Not at hc
        obtain ⟨hl, h0, h1⟩ := hc
        apply ho
        simp only [project2] at hl
        simp only [project2, lift2]
        rw [shifted_val_eq_of_bounds b (B o) k i h0 h1, shiftedVector_apply (κ := κ) (Q := fun _ : Fin (m + 1) => M) b (fun β => E β o) k i]
        simp only [binomialCarry]
        push_cast
        simp [hl]
    _ ≤ prob (fun o => ∃ l : Fin (m + 1), E (k, l) o ≠ project2 M (fun o => ((B o (k, l)).val : ℤ)) o) +
        prob (fun o => ¬ (0 ≤ ((B o (k, i)).val : ℤ) + binomialCarry b (B o) k i ∧
          ((B o (k, i)).val : ℤ) + binomialCarry b (B o) k i < Q i)) := prob_or_le_add _ _
    _ ≤ (m + 1) * τ + (2 / K + 2 / Q i) := by
        gcongr
        · refine (prob_exists_finset_le_sum _).trans ?_
          calc ∑ l : Fin (m + 1), prob (fun o => E (k, l) o ≠ project2 M (fun o => ((B o (k, l)).val : ℤ)) o)
              ≤ ∑ _l : Fin (m + 1), τ := Finset.sum_le_sum fun l _ => hE.2 (k, l)
            _ = (m + 1) * τ := by simp
        · exact prob_carry_overflow_le hK hF hb hB k i

end ZetaTheory.CarryTransformProbability
