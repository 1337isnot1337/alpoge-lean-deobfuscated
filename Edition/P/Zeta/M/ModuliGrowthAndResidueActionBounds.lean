/- Reading edition
Bounds scaled binomial shifts under a hierarchical moduli growth condition and
establishes three residue-box error bounds for shifted and unshifted actions. Proves
injectivity of partial binomial residue-box updates via upper-triangular coordinate
recovery, and of reversed-translation updates by coordinate reversal.
-/

module
public import P.Zeta.C.CoordinateStackShiftAndPrefixBounds
public import P.PrimeCoordinates.M.ModularDigitCouplingsAndShears

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Bounds5

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

variable {κ m N : ℕ} {𝓔 : Finset (CoordIndex2 κ m → ℤ)} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]

omit [∀ i, NeZero (Q i)] in
private theorem last_modulus_le {ρ : ℝ} (hρ : 1 ≤ ρ) (hF : isModuliDominated ρ Q) (j : Fin (m + 1)) :
    (Q (Fin.last m) : ℝ) ≤ Q j := by
  by_cases hj : j = Fin.last m
  · rw [hj]
  · have hlt : j < Fin.last m := lt_of_le_of_ne (Fin.le_last j) hj
    have h := hF j
    have hmem : Fin.last m ∈ Finset.univ.filter (fun l : Fin (m + 1) => j < l) := by simp [hlt]
    have hTermLeSum := Finset.single_le_sum (f := fun l : Fin (m + 1) =>
      ((l : ℕ).choose j : ℝ) * 3 ^ ((l : ℕ) - j) * Q l * ρ)
      (fun l _ => by positivity) hmem
    have h1 : (1 : ℝ) ≤ ((Fin.last m : ℕ).choose j : ℝ) := by
      exact_mod_cast Nat.choose_pos (by exact_mod_cast hlt.le)
    have h2 : (1 : ℝ) ≤ 3 ^ ((Fin.last m : ℕ) - j) := one_le_pow₀ (by norm_num)
    have hQLastNonneg : (0 : ℝ) ≤ Q (Fin.last m) := by positivity
    have : (Q (Fin.last m) : ℝ) ≤ ((Fin.last m : ℕ).choose j : ℝ) * 3 ^ ((Fin.last m : ℕ) - j) *
        Q (Fin.last m) * ρ := by
      have h12 : (1 : ℝ) ≤ ((Fin.last m : ℕ).choose j : ℝ) * 3 ^ ((Fin.last m : ℕ) - j) := by nlinarith
      have h3 := le_mul_of_one_le_left hQLastNonneg h12
      have h4 : ((Fin.last m : ℕ).choose j : ℝ) * 3 ^ ((Fin.last m : ℕ) - j) * Q (Fin.last m) ≤
          ((Fin.last m : ℕ).choose j : ℝ) * 3 ^ ((Fin.last m : ℕ) - j) * Q (Fin.last m) * ρ :=
        le_mul_of_one_le_right (by positivity) hρ
      linarith
    linarith

private theorem binomial_matrix_eq_self_add_sum_gt (a : ℤ) (Z : Fin (m + 1) → ℤ) (i : Fin (m + 1)) :
    binomialMatrix a Z i = Z i + ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
      ((l : ℕ).choose i : ℤ) * a ^ ((l : ℕ) - i) * Z l := by
  classical
  simp only [binomialMatrix, pascalShiftMatrix, Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul]
  congr 1
  refine (Finset.sum_subset (fun l hl => ?_) (fun l hl hl' => ?_)).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact Finset.mem_erase.2 ⟨ne_of_gt hl, Finset.mem_univ _⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hl'
    have hLNeI := (Finset.mem_erase.1 hl).1
    have hlt : (l : ℕ) < i := lt_of_le_of_ne (by exact_mod_cast hl') (fun h => hLNeI (Fin.ext h))
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp

omit [∀ i, NeZero (Q i)] in
private theorem abs_mul_binomialMatrix_le {ρ radius9 : ℝ} (hρ : 1 ≤ ρ) (hF : isModuliDominated ρ Q) (a b : ℤ) (ha : |a| ≤ 2)
    (Z : Fin (m + 1) → ℤ) (hDataZ : ∀ l, |(Z l : ℝ)| ≤ radius9) (hb : |(b : ℝ)| * radius9 * ρ ≤ Q (Fin.last m))
    (i : Fin (m + 1)) : |((b * binomialMatrix a Z i : ℤ) : ℝ)| ≤ 2 * Q i / ρ := by
  have hRhoPos : 0 < ρ := lt_of_lt_of_le one_pos hρ
  have hAbsBoundNonneg : 0 ≤ radius9 := le_trans (abs_nonneg _) (hDataZ 0)
  have hAbsBMulBoundLeQDiv : ∀ l, |(b : ℝ)| * radius9 ≤ Q l / ρ := fun l => by
    rw [le_div_iff₀ hRhoPos]; exact hb.trans (last_modulus_le hρ hF l)
  have hAbsBMulNonneg : 0 ≤ |(b : ℝ)| * radius9 := mul_nonneg (abs_nonneg _) hAbsBoundNonneg
  set s := Finset.univ.filter (fun l : Fin (m + 1) => i < l) with hs
  have hsum := hF i
  rw [binomial_matrix_eq_self_add_sum_gt]
  push_cast
  rw [abs_mul]
  have ha' : |(a : ℝ)| ≤ 2 := by exact_mod_cast ha
  have hChooseTermBound : ∀ l ∈ s, |(b : ℝ)| * |((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)| ≤
      ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l / ρ := by
    intro l _
    rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    have h1 : |(a : ℝ)| ^ ((l : ℕ) - i) ≤ 3 ^ ((l : ℕ) - i) :=
      pow_le_pow_left₀ (abs_nonneg _) (ha'.trans (by norm_num)) _
    have h2 : |(b : ℝ)| * |(Z l : ℝ)| ≤ Q l / ρ :=
      (mul_le_mul_of_nonneg_left (hDataZ l) (abs_nonneg _)).trans (hAbsBMulBoundLeQDiv l)
    have hc0 : (0 : ℝ) ≤ ((l : ℕ).choose i : ℝ) := by positivity
    calc |(b : ℝ)| * (((l : ℕ).choose i : ℝ) * |(a : ℝ)| ^ ((l : ℕ) - i) * |(Z l : ℝ)|)
        = ((l : ℕ).choose i : ℝ) * |(a : ℝ)| ^ ((l : ℕ) - i) * (|(b : ℝ)| * |(Z l : ℝ)|) := by ring
      _ ≤ ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * (Q l / ρ) := by
        gcongr
      _ = ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l / ρ := by ring
  have hS : |(b : ℝ)| * |∑ l ∈ s, ((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)| ≤
      Q i / ρ := by
    calc |(b : ℝ)| * |∑ l ∈ s, ((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)|
        ≤ |(b : ℝ)| * ∑ l ∈ s, |((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ = ∑ l ∈ s, |(b : ℝ)| * |((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)| := by
          rw [Finset.mul_sum]
      _ ≤ ∑ l ∈ s, ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l / ρ := Finset.sum_le_sum hChooseTermBound
      _ = (∑ l ∈ s, ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l * ρ) / ρ ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun l _ => ?_
          field_simp
      _ ≤ Q i / ρ ^ 2 := by gcongr
      _ ≤ Q i / ρ := by
          gcongr
          · exact le_self_pow₀ hρ (by norm_num)
  have hI : |(b : ℝ)| * |(Z i : ℝ)| ≤ Q i / ρ := (mul_le_mul_of_nonneg_left (hDataZ i) (abs_nonneg _)).trans (hAbsBMulBoundLeQDiv i)
  calc |(b : ℝ)| * |(Z i : ℝ) + ∑ l ∈ s, ((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)|
      ≤ |(b : ℝ)| * (|(Z i : ℝ)| + |∑ l ∈ s, ((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
    _ ≤ Q i / ρ + Q i / ρ := by rw [mul_add]; exact add_le_add hI hS
    _ = 2 * Q i / ρ := by ring

theorem residue_unshifted_bound [NeZero N] {ρ radius9 : ℝ} (hρ : 1 ≤ ρ) (hF : isModuliDominated ρ Q) (b : ℤ)
    (hT : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) (hb : |(b : ℝ)| * radius9 * ρ ≤ Q (Fin.last m))
    (A : SampleDomain → ResidueBox (κ := κ) Q) (X : SampleDomain → weightedSimplex 𝓔 N) (hUniformPairAX : Uniform2 (pair2 A X)) (α : CoordIndex2 κ m) :
    prob (fun o => lift2 (fun o => revModVector (A o) α +
             ((b * gridLiftInt 𝓔 N (X o) (α.1, Fin.rev α.2) : ℤ) : ZMod (Q (Fin.rev α.2)))) o ≠
      b * gridLiftInt 𝓔 N (X o) (α.1, Fin.rev α.2) + lift2 (fun o => revModVector (A o) α) o) ≤ 1 / ρ := by
  obtain ⟨hA, -, hAIndepX⟩ := nondegenerate_pair_iff.1 hUniformPairAX
  have hRhoPos : 0 < ρ := lt_of_lt_of_le one_pos hρ
  have hY : Uniform2 (fun o => A o (α.1, Fin.rev α.2)) :=
    ((nondegenerate_family_iff (E := fun β o => A o β)).1 hA).1 (α.1, Fin.rev α.2)
  have hI : Indep (fun o => A o (α.1, Fin.rev α.2)) (fun o => b * gridLiftInt 𝓔 N (X o) (α.1, Fin.rev α.2)) :=
    hAIndepX.mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
  have hV : ∀ o, |((b * gridLiftInt 𝓔 N (X o) (α.1, Fin.rev α.2) : ℤ) : ℝ)| ≤ |(b : ℝ)| * radius9 := by
    intro o; push_cast; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hT _ _) (abs_nonneg _)
  have hw := shift_wraparound_prob_le hY hI hV
  have hQPos : (0 : ℝ) < Q (Fin.rev α.2) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hQ := last_modulus_le hρ hF (Fin.rev α.2)
  refine le_trans (le_of_eq ?_) (hw.trans ?_)
  · congr 1
    funext o
    simp only [lift2, shift2, revModVector, add_comm]
  · rw [div_le_div_iff₀ hQPos hRhoPos, one_mul]
    linarith

theorem residue_binomial_shift_bound [NeZero N] {ρ radius9 : ℝ} (hρ : 1 ≤ ρ) (hF : isModuliDominated ρ Q) (a b : ℤ) (ha : |a| ≤ 2)
    (hT : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) (hb : |(b : ℝ)| * radius9 * ρ ≤ Q (Fin.last m))
    (A : SampleDomain → ResidueBox (κ := κ) Q) (X : SampleDomain → weightedSimplex 𝓔 N) (hUniformPairAX : Uniform2 (pair2 A X)) (α : CoordIndex2 κ m) :
    prob (fun o => lift2 (fun o => binomialShift a (A o) α +
             ((b * binomialMatrix a (fun l => gridLiftInt 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ZMod (Q α.2))) o ≠
      b * binomialMatrix a (fun l => gridLiftInt 𝓔 N (X o) (α.1, l)) α.2 + lift2 (fun o => binomialShift a (A o) α) o) ≤ 2 / ρ := by
  obtain ⟨hA, -, hAIndepX⟩ := nondegenerate_pair_iff.1 hUniformPairAX
  have hRhoPos : 0 < ρ := lt_of_lt_of_le one_pos hρ
  have hC : Uniform2 (fun o => binomialShift a (A o)) :=
    TransferCertificate.nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv (Equiv.ofBijective _ (binomial_shear_bijective (κ := κ) (Q := Q) a))) A hA
  have hY : Uniform2 (fun o => binomialShift a (A o) α) :=
    ((nondegenerate_family_iff (E := fun β o => binomialShift a (A o) β)).1 hC).1 α
  have hI : Indep (fun o => binomialShift a (A o) α) (fun o => b * binomialMatrix a (fun l => gridLiftInt 𝓔 N (X o) (α.1, l)) α.2) :=
    hAIndepX.mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
  have hV : ∀ o, |((b * binomialMatrix a (fun l => gridLiftInt 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ℝ)| ≤ 2 * Q α.2 / ρ :=
    fun o => abs_mul_binomialMatrix_le hρ hF a b ha _ (fun l => hT _ _) hb α.2
  have hw := shift_wraparound_prob_le hY hI hV
  have hQPos : (0 : ℝ) < Q α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  refine le_trans (le_of_eq ?_) (hw.trans ?_)
  · congr 1
    funext o
    simp only [lift2, shift2, add_comm]
  · rw [div_div, mul_comm ρ, ← div_div, mul_div_assoc, div_self hQPos.ne', mul_one]

theorem residue_binomial_error_bound [NeZero N] {ρ radius9 : ℝ} (hρ : 1 ≤ ρ) (hF : isModuliDominated ρ Q) (a b : ℤ) (ha : |a| ≤ 2)
    (hT : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) (hb : |(b : ℝ)| * radius9 * ρ ≤ Q (Fin.last m))
    (A : SampleDomain → ResidueBox (κ := κ) Q) (X : SampleDomain → weightedSimplex 𝓔 N) (hUniformPairAX : Uniform2 (pair2 A X)) (α : CoordIndex2 κ m) :
    prob (fun o => lift2 (fun o => binomialShift a (shiftModVector b (A o) (X o)) α) o ≠
      lift2 (fun o => binomialShift a (A o) α +
        ((b * binomialMatrix a (fun l => gridLiftInt 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ZMod (Q α.2))) o) ≤ m / ρ := by
  classical
  obtain ⟨hA, -, hAIndepX⟩ := nondegenerate_pair_iff.1 hUniformPairAX
  have hRhoPos : 0 < ρ := lt_of_lt_of_le one_pos hρ
  set s := Finset.univ.filter (fun l : Fin (m + 1) => α.2 < l) with hs
  let W : Fin (m + 1) → SampleDomain → Prop := fun l o =>
    (((A o (α.1, l) + ((b * gridLiftInt 𝓔 N (X o) (α.1, l) : ℤ) : ZMod (Q l))).val : ℕ) : ℤ) ≠
      (((A o (α.1, l)).val : ℕ) : ℤ) + b * gridLiftInt 𝓔 N (X o) (α.1, l)
  have hEqOfNoEvent : ∀ o, (∀ l ∈ s, ¬ W l o) → binomialShift a (shiftModVector b (A o) (X o)) α =
      binomialShift a (A o) α + ((b * binomialMatrix a (fun l => gridLiftInt 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ZMod (Q α.2)) := by
    intro o h
    have hsum : (∑ l ∈ s, ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) *
        (((A o (α.1, l) + ((b * gridLiftInt 𝓔 N (X o) (α.1, l) : ℤ) : ZMod (Q l))).val : ℕ) : ℤ)) =
        (∑ l ∈ s, ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) * (((A o (α.1, l)).val : ℕ) : ℤ)) +
        b * ∑ l ∈ s, ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) * gridLiftInt 𝓔 N (X o) (α.1, l) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl' := not_not.1 (h l hl)
      rw [hl']
      ring
    simp only [binomialShift, shiftModVector]
    rw [hsum, binomial_matrix_eq_self_add_sum_gt]
    push_cast
    ring
  have hW : ∀ l ∈ s, prob (W l) ≤ 1 / ρ := by
    intro l _
    have hY : Uniform2 (fun o => A o (α.1, l)) := ((nondegenerate_family_iff (E := fun β o => A o β)).1 hA).1 (α.1, l)
    have hI : Indep (fun o => A o (α.1, l)) (fun o => b * gridLiftInt 𝓔 N (X o) (α.1, l)) :=
      hAIndepX.mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
    have hV : ∀ o, |((b * gridLiftInt 𝓔 N (X o) (α.1, l) : ℤ) : ℝ)| ≤ |(b : ℝ)| * radius9 := by
      intro o; push_cast; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hT _ _) (abs_nonneg _)
    have hw := FiniteProbability.shift_wraparound_prob_le hY hI hV
    have hQPos : (0 : ℝ) < Q l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hQ := last_modulus_le hρ hF l
    refine hw.trans ?_
    rw [div_le_div_iff₀ hQPos hRhoPos, one_mul]
    linarith
  have hcard : (s.card : ℝ) ≤ m := by
    have h1 : s ⊆ Finset.univ.erase α.2 := fun l hl => by
      simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      exact Finset.mem_erase.2 ⟨ne_of_gt hl, Finset.mem_univ _⟩
    have h2 := Finset.card_le_card h1
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h2
    exact_mod_cast (by omega : s.card ≤ m)
  calc prob (fun o => lift2 (fun o => binomialShift a (shiftModVector b (A o) (X o)) α) o ≠
        lift2 (fun o => binomialShift a (A o) α +
          ((b * binomialMatrix a (fun l => gridLiftInt 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ZMod (Q α.2))) o)
      ≤ pairConsistencyIndicator.real (⋃ l ∈ s, {o | W l o}) := by
        unfold prob
        refine measureReal_mono (fun o ho => ?_) (measure_ne_top _ _)
        simp only [Set.mem_ofPred_eq] at ho
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
        by_contra hno
        push Not at hno
        exact ho (by simp only [lift2]; rw [hEqOfNoEvent o hno])
    _ ≤ ∑ l ∈ s, pairConsistencyIndicator.real {o | W l o} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ l ∈ s, (1 / ρ) := Finset.sum_le_sum fun l hl => hW l hl
    _ = s.card / ρ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ m / ρ := by gcongr


omit [∀ i, NeZero (Q i)] in
private theorem coord_eq_of_binomial_shift_eq (a : ℤ) {B B' : ResidueBox (κ := κ) Q} (α : CoordIndex2 κ m)
    (hhi : ∀ l : Fin (m + 1), α.2 < l → B (α.1, l) = B' (α.1, l)) (h : binomialShift a B α = binomialShift a B' α) :
    B α = B' α := by
  unfold binomialShift at h
  have hs := Finset.sum_congr (s₁ := Finset.univ.filter (fun l : Fin (m + 1) => α.2 < l)) rfl
    (f := fun l => ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) * ((B (α.1, l)).val : ℤ))
    (g := fun l => ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) * ((B' (α.1, l)).val : ℤ))
    (fun l hl => by simp only [hhi l (Finset.mem_filter.1 hl).2])
  rw [hs] at h
  exact add_right_cancel h

theorem partial_binomial_act_injective (a b : ℤ) (S : Finset (CoordIndex2 κ m)) (x : weightedSimplex 𝓔 N) :
    Function.Injective fun A : ResidueBox (κ := κ) Q => partialActCoord (binomialShift a) (shiftModVector (𝓔 := 𝓔) (N := N) b) S A x := by
  intro A A' h
  have hc : ∀ α, partialActCoord (binomialShift a) (shiftModVector (𝓔 := 𝓔) (N := N) b) S A x α =
      partialActCoord (binomialShift a) (shiftModVector (𝓔 := 𝓔) (N := N) b) S A' x α := fun α => congrFun h α
  have key : ∀ d : ℕ, ∀ (φ : Fin κ) (l : Fin (m + 1)), m + 1 - d ≤ (l : ℕ) → A (φ, l) = A' (φ, l) := by
    intro d
    induction d with
    | zero => intro φ l hl; exfalso; have := l.2; omega
    | succ d ih =>
      intro φ l hl
      by_cases hl' : m + 1 - d ≤ (l : ℕ)
      · exact ih φ l hl'
      · have hhi : ∀ l' : Fin (m + 1), l < l' → A (φ, l') = A' (φ, l') := fun l' hll' =>
          ih φ l' (by have : (l : ℕ) < l' := hll'; omega)
        have hα := hc (φ, l)
        unfold partialActCoord at hα
        split_ifs at hα with hS
        · have h1 := coord_eq_of_binomial_shift_eq (B := shiftModVector (𝓔 := 𝓔) (N := N) b A x)
            (B' := shiftModVector (𝓔 := 𝓔) (N := N) b A' x) a (φ, l)
            (fun l' hll' => by simp only [shiftModVector, hhi l' hll']) hα
          simp only [shiftModVector] at h1
          exact add_right_cancel h1
        · exact coord_eq_of_binomial_shift_eq a (φ, l) hhi hα
  funext α
  exact key (m + 1) α.1 α.2 (by omega)

theorem partial_translation_act_injective (b : ℤ) (S : Finset (CoordIndex2 κ m)) (x : weightedSimplex 𝓔 N) :
    Function.Injective fun A : ResidueBox (κ := κ) Q => partialActCoord revModVector (shiftModVector (𝓔 := 𝓔) (N := N) b) S A x := by
  intro A A' h
  funext β
  obtain ⟨φ, i⟩ := β
  obtain ⟨j, rfl⟩ : ∃ j, i = Fin.rev j := ⟨Fin.rev i, (Fin.rev_rev i).symm⟩
  have hα := congrFun h (φ, j)
  simp only [partialActCoord, revModVector, shiftModVector] at hα
  split_ifs at hα
  · exact add_right_cancel hα
  · exact hα

end ZetaTheory.Bounds5
