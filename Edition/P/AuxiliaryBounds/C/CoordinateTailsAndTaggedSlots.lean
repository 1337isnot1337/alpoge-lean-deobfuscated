/- Reading edition
Defines tail sums of weight arrays, proves an induction principle for tail-dominated
pairs, and shows weighted generator sums satisfy tagged slot shear relations and partition
order bounds.
-/

module

public import P.AuxiliaryBounds.G.GeneratedConeGramIdentities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ExpansionData2
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

open MetricCone

section Estimates26

variable {ι : Type} {n : ℕ}

def upperTailAggregate (A : ι × Fin n → ℝ≥0) (l : ι) (m : ℕ) : ℝ≥0 :=
  ∑ j : Fin n, if m ≤ (j : ℕ) then A (l, j) else 0

theorem upper_tail_aggregate_add (A B : ι × Fin n → ℝ≥0) (l : ι) (m : ℕ) :
    upperTailAggregate (A + B) l m = upperTailAggregate A l m + upperTailAggregate B l m := by
  simp only [upperTailAggregate, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

theorem entry_le_upper_tail_aggregate (A : ι × Fin n → ℝ≥0) (l : ι) {m : ℕ} {j : Fin n} (h : m ≤ j) :
    A (l, j) ≤ upperTailAggregate A l m := by
  simpa [h, upperTailAggregate] using Finset.single_le_sum (f := fun j : Fin n => if m ≤ (j : ℕ) then A (l, j)
    else 0) (fun _ _ => zero_le) (Finset.mem_univ j)

theorem upper_tail_aggregate_eq_zero {A : ι × Fin n → ℝ≥0} {l : ι} {m : ℕ}
    (h : ∀ j : Fin n, m ≤ j → A (l, j) = 0) : upperTailAggregate A l m = 0 :=
  Finset.sum_eq_zero fun j _ => by split_ifs with hj; exacts [h j hj, rfl]

variable [DecidableEq ι]

theorem upper_tail_aggregate_single (l₀ : ι) (j₀ : Fin n) (t : ℝ≥0) (l : ι) (m : ℕ) :
    upperTailAggregate (Pi.single (l₀, j₀) t) l m = if l = l₀ ∧ m ≤ j₀ then t else 0 := by
  rw [upperTailAggregate, Finset.sum_eq_single j₀ (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
  by_cases hl : l = l₀ <;> by_cases hm : m ≤ (j₀ : ℕ) <;> simp [Pi.single_apply, hl, hm]

variable [Fintype ι]

private def size (A : ι × Fin n → ℝ≥0) : ℕ := (Finset.univ.filter fun q => A q ≠ 0).card

private theorem split (C : ι × Fin n → ℝ≥0) (q : ι × Fin n) {t : ℝ≥0} (ht : t ≤ C q) :
    C = Pi.single q t + (C - Pi.single q t) ∧ size (C - Pi.single q t) ≤ size C ∧
      (t = C q → C q ≠ 0 → size (C - Pi.single q t) < size C) := by
  have sub : (Finset.univ.filter fun r => (C - Pi.single q t : ι × Fin n → ℝ≥0) r ≠ 0) ⊆
      Finset.univ.filter fun r => C r ≠ 0 := fun r => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact fun h h0 => h (by simp [h0])
  refine ⟨funext fun r => ?_, Finset.card_le_card sub, fun e h0 =>
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).2 ⟨q, by simpa using h0, by simp [e]⟩)⟩
  by_cases hr : r = q
  · subst hr; simp [add_tsub_cancel_of_le ht]
  · simp [Pi.single_apply, hr]

theorem induction_of_shifted_tail_le (i : ℕ) {P : (ι × Fin n → ℝ≥0) → (ι × Fin n → ℝ≥0) → Prop}
    (add : ∀ A B A' B', P A B → P A' B' → P (A + A') (B + B')) (zero : ∀ B, P 0 B)
    (low : ∀ l (j : Fin n) t, (j : ℕ) < i → P (Pi.single (l, j) t) 0)
    (pair : ∀ l (j j' : Fin n) t, (j : ℕ) ≤ j' + i → P (Pi.single (l, j) t) (Pi.single (l, j') t))
    {A B : ι × Fin n → ℝ≥0} (h : ∀ l m, upperTailAggregate A l (m + i) ≤ upperTailAggregate B l m) : P A B := by
  induction hs : size A + size B using Nat.strong_induction_on generalizing A B with
  | _ s ih =>
  by_cases hA : A = 0
  · exact hA ▸ zero B
  obtain ⟨⟨l, j⟩, hq⟩ : ∃ q, A q ≠ 0 := by by_contra! c; exact hA (funext c)
  obtain ⟨k, hk, top⟩ := Finset.exists_max_image (Finset.univ.filter fun k : Fin n => A (l, k) ≠ 0)
    (fun k => (k : ℕ)) ⟨j, by simpa using hq⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk top
  have top' : ∀ k' : Fin n, (k : ℕ) < k' → A (l, k') = 0 := fun k' hk' => by_contra fun c => by
    have := top k' c; omega
  rcases lt_or_ge (k : ℕ) i with hki | hki
  · obtain ⟨e, -, lt⟩ := split A (l, k) le_rfl
    have key := add _ _ _ _ (low l k (A (l, k)) hki) (ih _ (hs ▸ Nat.add_lt_add_right (lt rfl hk) _)
      (B := B) (fun l' m => le_add_self.trans ((upper_tail_aggregate_add _ _ _ _).symm.trans_le (e ▸ h l' m))) rfl)
    rwa [← e, zero_add] at key
  obtain ⟨k', hk', hB⟩ : ∃ k' : Fin n, (k : ℕ) - i ≤ k' ∧ B (l, k') ≠ 0 := by
    by_contra! c
    have := (entry_le_upper_tail_aggregate A l (le_refl (k : ℕ))).trans (Nat.sub_add_cancel hki ▸ h l ((k : ℕ) - i))
    exact hk (le_antisymm (upper_tail_aggregate_eq_zero (fun j hj => c j hj) ▸ this) zero_le)
  obtain ⟨eA, hSplitA2, hSplitARemainder⟩ := split A (l, k) (min_le_left (A (l, k)) (B (l, k')))
  obtain ⟨eB, hSplitB2, hSplitBRemainder⟩ := split B (l, k') (min_le_right (A (l, k)) (B (l, k')))
  set t := min (A (l, k)) (B (l, k'))
  have key := add _ _ _ _ (pair l k k' t (by omega)) (ih _ ?_ (A := A - Pi.single (l, k) t)
    (B := B - Pi.single (l, k') t) (fun l' m => ?_) rfl)
  · rwa [← eA, ← eB] at key
  · rcases min_choice (A (l, k)) (B (l, k')) with e | e
    · exact hs ▸ Nat.add_lt_add_of_lt_of_le (hSplitARemainder e hk) hSplitB2
    · exact hs ▸ Nat.add_lt_add_of_le_of_lt hSplitA2 (hSplitBRemainder e hB)
  have hm := h l' m
  rw [eA, eB, upper_tail_aggregate_add, upper_tail_aggregate_add, upper_tail_aggregate_single, upper_tail_aggregate_single] at hm
  by_cases c1 : l' = l ∧ m + i ≤ k <;> by_cases c2 : l' = l ∧ m ≤ k'
  · rw [if_pos c1, if_pos c2] at hm; exact (add_le_add_iff_left t).1 hm
  · exact absurd ⟨c1.1, by omega⟩ c2
  · have : ¬m + i ≤ k := fun hh => c1 ⟨c2.1, hh⟩
    obtain rfl := c2.1
    rw [upper_tail_aggregate_eq_zero fun j' hj' => by simp [top' j' (by omega)]]; exact zero_le
  · rwa [if_neg c1, if_neg c2, zero_add, zero_add] at hm

end Estimates26

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportData W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def IsShiftCompatible (κ : ZMod (p ^ n)) (x y : DigitFamily W n) : Prop :=
  ∀ E E', Uniform2 (pair2 E E') → x (fun ω => E ω + κ * E' ω) ⊞₂ y E' = x E ⊞₂ y E'

theorem nondegenerate_update_unimodular {E E' : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E E')) (β : (ZMod (p ^ n))ˣ)
    (κ : ZMod (p ^ n)) : Uniform2 (pair2 (fun ω => β * E ω + κ * E' ω) E') :=
  hE.shearMatrix fun c => (Units.mulLeft β).trans (Equiv.addRight (κ * c))

theorem nondegenerate_pair_add_mul {E E' : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E E')) (κ : ZMod (p ^ n)) :
    Uniform2 (pair2 (fun ω => E ω + κ * E' ω) E') :=
  hE.pair_add_comp_left fun c => κ * c

theorem IsShiftCompatible.smul {κ : ZMod (p ^ n)} {x y : DigitFamily W n} (h : IsShiftCompatible κ x y) (t : ℝ≥0) :
    IsShiftCompatible κ (fun E => t • x E) fun E => t • y E :=
  fun E E' hE => by rw [← smul_box, ← smul_box, h E E' hE]

theorem IsShiftCompatible.mul {κ : ZMod (p ^ n)} {x y : DigitFamily W n} (h : IsShiftCompatible κ x y) (χ : ZMod (p ^ n)) :
    IsShiftCompatible (κ * χ) x y := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have key : ∀ m : ℕ, IsShiftCompatible (κ * (m : ZMod (p ^ n))) x y := fun m => by
    induction m with
    | zero => intro E E' _; simp
    | succ m ih =>
      intro E E' hE
      have e : (fun ω => E ω + κ * ((m + 1 : ℕ) : ZMod (p ^ n)) * E' ω) =
          fun ω => E ω + κ * m * E' ω + κ * E' ω := by funext ω; push_cast; ring
      rw [e, h _ _ (nondegenerate_pair_add_mul hE (κ * m)), ih E E' hE]
  simpa using key χ.val

theorem IsShiftCompatible.congr {κ : ZMod (p ^ n)} {x y x' y' : DigitFamily W n} (h : IsShiftCompatible κ x y)
    (hx : ∀ E, Uniform2 E → x' E = x E) (hy : ∀ E, Uniform2 E → y' E = y E) :
    IsShiftCompatible κ x' y' := fun E E' hE => by
  rw [hx _ (nondegenerate_pair_add_mul hE κ).of_pair_left, hx _ hE.of_pair_left, hy _ hE.snd]; exact h E E' hE

theorem shift_compatible_one_iff_le {x y : DigitFamily W n} : IsShiftCompatible 1 x y ↔ Le x y := by simp only [IsShiftCompatible, Le, one_mul]

theorem shift_compatible_generators_of_le_add {l : ℝ} (T : WindowTower D n η l) (i : Fin 2) (χ : ZMod (p ^ n)) {j j' : ℕ}
    (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) :
    IsShiftCompatible ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (T.G j) (T.G j') := by
  have := i.2
  rcases le_or_gt j j' with hOrder | hOrder
  · rw [← one_mul ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ)]
    exact (shift_compatible_one_iff_le.2 (T.level_mono_weight_and_index j j' hOrder hj')).mul _
  · obtain rfl : j = j' + 1 := by omega
    rw [show (i : ℕ) = 1 by omega, pow_one]
    exact IsShiftCompatible.mul (fun L L' hL => T.G_shift j' (by omega) L L' hL) χ

variable [W.IsDense] (T : ∀ l : Λ, WindowTower D n η l) (h : SeparatedOrthogonalWindows p η Λ)

include h

omit T in
theorem box_translation_interchange {T : ∀ l : Λ, WindowTower D n η l} {E E' : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E E'))
    {x x' y y' : W.M.F} (hx : x ∈ cone2 T E) (hx' : x' ∈ cone2 T E) (hy : y ∈ cone2 T E')
    (hy' : y' ∈ cone2 T E') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  have c := fun {E₀ : SampleDomain → ZMod (p ^ n)} (h₀ : Uniform2 E₀) {z} (hz : z ∈ cone2 T E₀) => in_polar_and_fixed_of_mem_cone h₀ h hz
  exact (indep_product_formulas hE.linear_independent_of_cover (c hE.of_pair_left hx).1 (c hE.of_pair_left hx').1
    (c hE.of_pair_left ((flat_subcone_cone T hE.of_pair_left h).box _ hx _ hx')).1
    (c hE.of_pair_left hx).2 (c hE.of_pair_left hx').2 (c hE.snd hy).2 (c hE.snd hy').2).2.2.symm

open Classical in
theorem shift_compatible_of_shifted_tail_le (i : Fin 2) (χ : ZMod (p ^ n)) {A B : Λ × Fin n → ℝ≥0}
    (hAB : ∀ l m, upperTailAggregate A l (m + i) ≤ upperTailAggregate B l m) :
    IsShiftCompatible ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (weightedGeneratorSum T A) (weightedGeneratorSum T B) := by
  refine induction_of_shifted_tail_le (i : ℕ)
    (P := fun A B => IsShiftCompatible ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (weightedGeneratorSum T A) (weightedGeneratorSum T B)) ?_ ?_ ?_ ?_ hAB
  · intro A B A' B' hA hA' E E' hE
    have h1 := nondegenerate_pair_add_mul hE ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ)
    rw [weighted_generator_sum_add T h1.of_pair_left h, weighted_generator_sum_add T hE.snd h, weighted_generator_sum_add T hE.of_pair_left h,
      box_translation_interchange h h1 (weighted_sum_mem T _ A) (weighted_sum_mem T _ A') (weighted_sum_mem T _ B) (weighted_sum_mem T _ B'),
      hA E E' hE, hA' E E' hE,
      ← box_translation_interchange h hE (weighted_sum_mem T _ A) (weighted_sum_mem T _ A') (weighted_sum_mem T _ B) (weighted_sum_mem T _ B')]
  · intro B E E' _; rw [weighted_generator_sum_zero, weighted_generator_sum_zero]
  · intro l j t hj E E' _
    rw [weighted_generator_sum_eq_of_pow_dvd_sub T _ (E' := E) fun l' j' hIndexMem ω => ?_]
    obtain ⟨-, rfl⟩ : l' = l ∧ j' = j :=
      Prod.mk.inj (by by_contra c; exact hIndexMem (by simp [Pi.single_apply, c]))
    rw [show E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω - E ω =
      (p : ZMod (p ^ n)) ^ (i : ℕ) * (χ * E' ω) by ring]
    exact (pow_dvd_pow _ (by omega)).mul_right _
  · intro l j j' t hj
    have := j.2; have := j'.2
    refine ((shift_compatible_generators_of_le_add (T l) i χ (j := j + 1) (j' := j' + 1) (by omega) (by omega) (by omega)).smul
      t).congr (fun E hE => ?_) fun E hE => ?_
    · rw [weighted_generator_sum_of_single_support T hE h (l, j) fun q hq => by simp [Pi.single_apply, hq]]; simp
    · rw [weighted_generator_sum_of_single_support T hE h (l, j') fun q hq => by simp [Pi.single_apply, hq]]; simp

theorem weighted_generator_sum_le_self (a : Λ × Fin n → ℝ≥0) : Le (weightedGeneratorSum T a) (weightedGeneratorSum T a) :=
  shift_compatible_one_iff_le.1 (by simpa using shift_compatible_of_shifted_tail_le T h 0 1 (A := a) (B := a) fun _ _ => le_rfl)

private def lastDigitWeights (Λ : Finset ℝ) (n : ℕ) (ϱ : ℝ≥0) : Λ × Fin n → ℝ≥0 :=
  fun q => if (q.2 : ℕ) + 1 = n then ϱ else 0

theorem weighted_generator_sum_le_smul_partition (a : Λ × Fin n → ℝ≥0) {ϱ : ℝ≥0} (ha : ∀ l, ∑ j, a (l, j) ≤ ϱ) :
    Le (weightedGeneratorSum T a) fun E => ϱ • partitionValue W E := by
  rcases n with _ | k
  · intro E E' _; simp only [show a = 0 from funext fun q => q.2.elim0, weighted_generator_sum_zero]
  have hL : Le (weightedGeneratorSum T a) (weightedGeneratorSum T (lastDigitWeights Λ (k + 1) ϱ)) := shift_compatible_one_iff_le.1 (by
    simpa using shift_compatible_of_shifted_tail_le T h 0 1 (A := a) (B := lastDigitWeights Λ (k + 1) ϱ) fun l m => by
      by_cases hm : m ≤ k
      · refine (Finset.sum_le_sum fun j _ => ?_).trans ((ha l).trans ?_)
        · split_ifs <;> simp
        · simpa [lastDigitWeights] using entry_le_upper_tail_aggregate (lastDigitWeights Λ (k + 1) ϱ) l (j := Fin.last k) hm
      · rw [upper_tail_aggregate_eq_zero fun j hj => absurd j.2 (by omega)]; exact zero_le)
  intro E E' hE
  have hSumPairNondeg : Uniform2 (pair2 (fun ω => E ω + E' ω) E') := hE.pair_add_comp_left fun c => c
  have K := flat_subcone_cone T hE.snd h
  have hc : weightedGeneratorSum T (lastDigitWeights Λ (k + 1) ϱ) E' = coneSum Finset.univ fun l => ϱ • (T l).G (k + 1) E' := by
    show coneSum Finset.univ
      (fun q : Λ × Fin (k + 1) => lastDigitWeights Λ (k + 1) ϱ q • (T q.1).G (q.2 + 1) E') = _
    refine (K.finsetBoxSum_embedding ⟨fun l => (l, Fin.last k), by intro _ _ e; exact (Prod.mk.inj e).1⟩
      (fun q => K.smul _ _ (generator_mem_cone2 T _ _ (by have := q.2.2; omega))) fun q hq => ?_).trans
      (finsetBoxSum_congr fun l _ => ?_)
    · have : (q.2 : ℕ) ≠ k := fun e => hq ⟨q.1, Prod.ext rfl (Fin.ext e.symm)⟩
      simp [lastDigitWeights, this]
    · show (if ((Fin.last k : Fin (k + 1)) : ℕ) + 1 = k + 1 then ϱ else 0) • _ = _
      rw [if_pos (by simp)]; rfl
  have hF : ϱ • partitionValue W E' = weightedGeneratorSum T (lastDigitWeights Λ (k + 1) ϱ) E' ⊞₂ ϱ • remainingDigitSum D (k + 1) η Λ E' := by
    rw [hc, ← generator_sum_box_complement_eq_partition T hE.snd h, smul_box, smul_box_sum]
  have hr : ϱ • remainingDigitSum D (k + 1) η Λ E' ∈ cone2 T E' := K.smul _ _ ⟨_, .gen .combined_hypotheses⟩
  have hSumPairAux := box_translation_interchange h hSumPairNondeg (weighted_sum_mem T _ a) (flat_subcone_cone T hSumPairNondeg.of_pair_left h).zero
    (weighted_sum_mem T E' (lastDigitWeights Λ (k + 1) ϱ)) hr
  have hEAux := box_translation_interchange h hE (weighted_sum_mem T _ a) (flat_subcone_cone T hE.of_pair_left h).zero
    (weighted_sum_mem T E' (lastDigitWeights Λ (k + 1) ϱ)) hr
  simp only [box_zero, zero_box] at hSumPairAux hEAux
  beta_reduce; rw [hF, hSumPairAux, hL E E' hE, ← hEAux]

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ExpansionData2
