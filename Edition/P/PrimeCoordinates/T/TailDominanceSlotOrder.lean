/- Reading edition
Defines tail sums and κ-shear absorption on LevelFunction, proving tail-dominance
induction. For dense W and SeparatedWindows, lifts shifted tail dominance (i < 2) to
weightedGeneratorSum and bounds it in Le by ϱ • partitionValue if ∑ j, a (l, j) ≤ ϱ.
-/

module

public import P.PrimeCoordinates.T.TowerGeneratorCone

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.DigitCombination
open MetricCone

section TailDominance
variable {ι : Type} {n : ℕ}
def coordinateTail (A : ι × Fin n → ℝ≥0) (l : ι) (m : ℕ) : ℝ≥0 := ∑ j : Fin n, if m ≤ (j : ℕ) then A (l, j) else 0

theorem coordinate_tail_add (A B : ι × Fin n → ℝ≥0) (l : ι) (m : ℕ) : coordinateTail (A + B) l m = coordinateTail A l m + coordinateTail B l m := by
  simp only [coordinateTail, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
theorem le_coordinateTail (A : ι × Fin n → ℝ≥0) (l : ι) {m : ℕ} {j : Fin n} (h : m ≤ j) : A (l, j) ≤ coordinateTail A l m :=
  (ite_eq_left h).ge.trans (Finset.single_le_sum (f := fun j : Fin n => if m ≤ (j : ℕ) then A (l, j) else 0)
    (fun _ _ => zero_le) (Finset.mem_univ j))
theorem coordinateTail_eq_zero {A : ι × Fin n → ℝ≥0} {l : ι} {m : ℕ} (h : ∀ j : Fin n, m ≤ j → A (l, j) = 0) :
    coordinateTail A l m = 0 := Finset.sum_eq_zero fun j _ => ite_eq_right_iff.2 (h j)

variable [DecidableEq ι]
theorem coordinateTail_single (l₀ : ι) (j₀ : Fin n) (t : ℝ≥0) (l : ι) (m : ℕ) :
    coordinateTail (Pi.single (l₀, j₀) t) l m = if l = l₀ ∧ m ≤ j₀ then t else 0 := by
  rw [coordinateTail, Finset.sum_eq_single j₀ (fun j _ e => by simp [e]) (by simp)]
  by_cases e : l = l₀ <;> simp [e]

private theorem exists_split_off_single {κ : Type} [DecidableEq κ] (A : κ → ℝ≥0) (q : κ) {t : ℝ≥0} (h : t ≤ A q) :
    ∃ A' : κ → ℝ≥0, A = A' + Pi.single q t ∧ A' q = A q - t ∧ ∀ q' ≠ q, A' q' = A q' := by
  refine ⟨Function.update A q (A q - t), funext fun q' => ?_, by simp, fun q' e => by simp [e]⟩
  rcases eq_or_ne q' q with rfl | e
  · simp [tsub_add_cancel_of_le h]
  · simp [e]

variable [Fintype ι]
private def size (A : ι × Fin n → ℝ≥0) : ℕ := (Finset.univ.filter fun q => A q ≠ 0).card
omit [DecidableEq ι] in
private theorem size_sub_single_le_and_lt {A A' : ι × Fin n → ℝ≥0} {q t} (h : A' q = A q - t) (h' : ∀ q' ≠ q, A' q' = A q') :
    size A' ≤ size A ∧ (A q ≠ 0 → t = A q → size A' < size A) := by
  have sub : (Finset.univ.filter fun q => A' q ≠ 0) ⊆ Finset.univ.filter fun q => A q ≠ 0 :=
    Finset.monotone_filter_right _ fun q' _ hq' e => hq' (by
      rcases eq_or_ne q' q with rfl | ne
      · rw [h, e, zero_tsub]
      · rw [h' q' ne, e])
  exact ⟨Finset.card_le_card sub, fun h0 e => Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset sub).2 ⟨q, by simpa using h0, by simp [h, e]⟩)⟩

theorem tail_dominance_induction (i : ℕ) {P : (ι × Fin n → ℝ≥0) → (ι × Fin n → ℝ≥0) → Prop}
    (add : ∀ A B A' B', P A B → P A' B' → P (A + A') (B + B')) (zero : ∀ B, P 0 B)
    (low : ∀ l (j : Fin n) t, (j : ℕ) < i → P (Pi.single (l, j) t) 0)
    (pair : ∀ l (j j' : Fin n) t, (j : ℕ) ≤ j' + i → P (Pi.single (l, j) t) (Pi.single (l, j') t))
    {A B : ι × Fin n → ℝ≥0} (h : ∀ l m, coordinateTail A l (m + i) ≤ coordinateTail B l m) : P A B := by
  induction hs : size A + size B using Nat.strong_induction_on generalizing A B with
  | _ N ih =>
  rcases (Finset.univ.filter fun q => A q ≠ 0).eq_empty_or_nonempty with e | ne
  · rw [show A = 0 from funext fun q => by simpa using Finset.filter_eq_empty_iff.1 e (Finset.mem_univ q)]
    exact zero B
  obtain ⟨⟨l, j⟩, hq, max⟩ := Finset.exists_max_image _ (fun q : ι × Fin n => q.2) ne
  replace hq : A (l, j) ≠ 0 := by simpa using hq
  rcases lt_or_ge (j : ℕ) i with hj | hj
  · obtain ⟨A', e, h₁, h₂⟩ := exists_split_off_single A (l, j) le_rfl
    have lt := (size_sub_single_le_and_lt h₁ h₂).2 hq rfl
    have := add _ _ _ _ (ih _ (by omega) (A := A') (B := B) (fun l' m => le_trans ?_ (h l' m)) rfl)
      (low l j (A (l, j)) hj)
    · rwa [← e, add_zero] at this
    · rw [e, coordinate_tail_add]; exact le_self_add
  obtain ⟨j', hj', hB⟩ : ∃ j' : Fin n, (j : ℕ) - i ≤ j' ∧ B (l, j') ≠ 0 := by
    by_contra! none
    have := (le_coordinateTail A l (Nat.sub_add_cancel hj).le).trans (h l (j - i))
    exact hq (le_zero_iff.1 (this.trans_eq (coordinateTail_eq_zero none)))
  obtain ⟨A', eA, a₁, a₂⟩ := exists_split_off_single A (l, j) (min_le_left _ (B (l, j')))
  obtain ⟨B', eB, b₁, b₂⟩ := exists_split_off_single B (l, j') (min_le_right (A (l, j)) _)
  have lt : size A' + size B' < size A + size B := by
    rcases le_total (A (l, j)) (B (l, j')) with hle | hle
    · exact add_lt_add_of_lt_of_le ((size_sub_single_le_and_lt a₁ a₂).2 hq (min_eq_left hle)) (size_sub_single_le_and_lt b₁ b₂).1
    · exact add_lt_add_of_le_of_lt (size_sub_single_le_and_lt a₁ a₂).1 ((size_sub_single_le_and_lt b₁ b₂).2 hB (min_eq_right hle))
  have := add _ _ _ _ (ih _ (hs ▸ lt) (A := A') (B := B') (fun l' m => ?_) rfl)
    (pair l j j' (min (A (l, j)) (B (l, j'))) (by omega))
  · rwa [← eA, ← eB] at this
  rcases le_or_gt (m + i) j with hm | hm
  · have := h l' m
    generalize min (A (l, j)) (B (l, j')) = t at eA eB
    rw [eA, eB, coordinate_tail_add, coordinate_tail_add, coordinateTail_single, coordinateTail_single] at this
    simpa only [hm, show m ≤ j' by omega, add_le_add_iff_right] using this
  · refine (coordinateTail_eq_zero fun k hk => ?_).trans_le zero_le
    have hk' : j < k := hm.trans_le hk
    rw [a₂ _ fun e => hk'.ne' (congrArg Prod.snd e)]
    by_contra hA
    exact (max (l', k) (by simpa using hA)).not_gt hk'
end TailDominance

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def ShearInvariant (κ : ZMod (p ^ n)) (x y : LevelFunction W n) : Prop :=
  ∀ E E', Uniform2 (pair2 E E') → x (fun ω => E ω + κ * E' ω) ⊞₂ y E' = x E ⊞₂ y E'

theorem nondegenerate_update_unimodular {E E' : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E E')) (β : (ZMod (p ^ n))ˣ) (κ : ZMod (p ^ n)) :
    Uniform2 (pair2 (fun ω => β * E ω + κ * E' ω) E') := by
  obtain ⟨h, h', ind⟩ := uniform_pair_iff.1 hE
  have := ind.uniform_and_indep_fiberwise_equiv h fun y => β.mulLeft.trans (Equiv.addRight (κ * y))
  exact uniform_pair_iff.2 ⟨this.1, h', this.2⟩
theorem nondegenerate_shear2 {E E' : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E E')) (κ : ZMod (p ^ n)) :
    Uniform2 (pair2 (fun ω => E ω + κ * E' ω) E') := by simpa using nondegenerate_update_unimodular hE 1 κ

theorem ShearInvariant.smul {κ : ZMod (p ^ n)} {x y : LevelFunction W n} (h : ShearInvariant κ x y) (t : ℝ≥0) :
    ShearInvariant κ (fun E => t • x E) fun E => t • y E := fun E E' hE => by rw [← smul_box, h E E' hE, smul_box]
theorem ShearInvariant.mul {κ : ZMod (p ^ n)} {x y : LevelFunction W n} (h : ShearInvariant κ x y) (χ : ZMod (p ^ n)) : ShearInvariant (κ * χ) x y := by
  have nat : ∀ m : ℕ, ShearInvariant (κ * (m : ZMod (p ^ n))) x y := fun m => by
    induction m with
    | zero => exact fun E E' _ => by simp
    | succ m ih =>
      intro E E' hE
      rw [← ih E E' hE, ← h _ E' (nondegenerate_shear2 hE (κ * m))]
      simp only [Nat.cast_succ, mul_add, mul_one, add_mul, add_assoc]
  exact ZMod.natCast_zmod_val χ ▸ nat χ.val
theorem ShearInvariant.congr {κ : ZMod (p ^ n)} {x y x' y' : LevelFunction W n} (h : ShearInvariant κ x y) (hx : ∀ E, Uniform2 E → x' E = x E)
    (hy : ∀ E, Uniform2 E → y' E = y E) : ShearInvariant κ x' y' := fun E E' hE => by
  rw [hx _ (uniform_pair_iff.1 (nondegenerate_shear2 hE κ)).1, hx _ (uniform_pair_iff.1 hE).1, hy _ (uniform_pair_iff.1 hE).2.1,
    h E E' hE]
theorem shearInvariant_one_iff_le {x y : LevelFunction W n} : ShearInvariant 1 x y ↔ Le x y := by simp only [ShearInvariant, Le, one_mul]

theorem tower_shearLe {l : ℝ} (T : IntervalDimensionModel D n η l) (i : Fin 2) (χ : ZMod (p ^ n)) {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n)
    (h : j ≤ j' + i) : ShearInvariant ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (T.G j) (T.G j') := by
  rcases le_or_gt j j' with hle | hlt
  · simpa using (shearInvariant_one_iff_le.2 (T.generator_mono j j' hle hj')).mul ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ)
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = j' + 1 := by omega
    simpa using ShearInvariant.mul (κ := p) (T.shiftAdd j' hj) χ

variable [W.IsDense] (T : ∀ l : Λ, IntervalDimensionModel D n η l) (h : SeparatedWindows p η Λ)
include h
omit T in
theorem box_translation_interchange {T : ∀ l : Λ, IntervalDimensionModel D n η l} {E E' : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E E')) {x x' y y' : W.M.F}
    (hx : x ∈ cone2 T E) (hx' : x' ∈ cone2 T E) (hy : y ∈ cone2 T E') (hy' : y' ∈ cone2 T E') :
    (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := uniform_pair_iff.1 hE
  exact (indep_product_formulas ind (mem_cone_polar_and_fixed h₁ h hx).1 (mem_cone_polar_and_fixed h₁ h hx').1
    (mem_cone_polar_and_fixed h₁ h ((cone_flat T h₁ h).box _ hx _ hx')).1 (mem_cone_polar_and_fixed h₁ h hx).2 (mem_cone_polar_and_fixed h₁ h hx').2
    (mem_cone_polar_and_fixed h₂ h hy).2 (mem_cone_polar_and_fixed h₂ h hy').2).2.2.symm

open Classical in
theorem weightedGeneratorSum_shearLe (i : Fin 2) (χ : ZMod (p ^ n)) {A B : Λ × Fin n → ℝ≥0} (hAB : ∀ l m, coordinateTail A l (m + i) ≤ coordinateTail B l m) :
    ShearInvariant ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (weightedGeneratorSum T A) (weightedGeneratorSum T B) := by
  have single : ∀ l j t E, Uniform2 E → weightedGeneratorSum T (Pi.single (l, j) t) E = t • (T l).G (j + 1) E := fun l j t E hE => by
    rw [weightedGeneratorSum_single T hE h (l, j) fun _ e => by simp [e], Pi.single_eq_same]
  refine tail_dominance_induction (P := fun A B => ShearInvariant ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (weightedGeneratorSum T A) (weightedGeneratorSum T B)) i
    (fun A B A' B' s s' E E' hE => ?_) (fun B E E' _ => by rw [digit_combination_zero, digit_combination_zero]) (fun l j t hj => ?_)
    (fun l j j' t hj => ?_) hAB
  · have hShearedPair := nondegenerate_shear2 hE ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ)
    have m := weightedGeneratorSum_mem_cone2 T
    rw [weightedGeneratorSum_add T (uniform_pair_iff.1 hShearedPair).1 h, weightedGeneratorSum_add T (uniform_pair_iff.1 hE).1 h,
      weightedGeneratorSum_add T (uniform_pair_iff.1 hE).2.1 h, box_translation_interchange h hShearedPair (m _ _) (m _ _) (m _ _) (m _ _),
      box_translation_interchange h hE (m _ _) (m _ _) (m _ _) (m _ _), s E E' hE, s' E E' hE]
  · exact ((tower_shearLe (T l) i χ j.2 n.zero_le (by omega)).smul t).congr (single l j t) fun E _ => by
      rw [digit_combination_zero, (T l).generator_zero_level, MetricCone.smul_zero2]
  · exact ((tower_shearLe (T l) i χ j.2 j'.2 (by omega)).smul t).congr (single l j t) (single l j' t)

theorem weightedGeneratorSum_le_self (a : Λ × Fin n → ℝ≥0) : Le (weightedGeneratorSum T a) (weightedGeneratorSum T a) := by
  simpa [shearInvariant_one_iff_le] using weightedGeneratorSum_shearLe T h 0 1 (A := a) fun _ _ => le_rfl

private def topLevelWeights (Λ : Finset ℝ) (n : ℕ) (ϱ : ℝ≥0) : Λ × Fin n → ℝ≥0 := fun q => if (q.2 : ℕ) + 1 = n then ϱ else 0

private theorem weightedGeneratorSum_topLevel (ϱ : ℝ≥0) {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) :
    weightedGeneratorSum T (topLevelWeights Λ n ϱ) E = ϱ • coneSum Finset.univ fun l => (T l).G n E := by
  have flat := cone_flat T hE h
  rw [weightedGeneratorSum, flat.finsetBoxSum_prod fun q => flat.smul _ _ (generator_mem_cone2 T E q.1 q.2.2), smul_finset_box_sum2]
  refine finsetBoxSum_congr fun l _ => ?_
  cases n with
  | zero => rw [(T l).generator_zero_level, MetricCone.smul_zero2, Finset.univ_eq_empty, finsetBoxSum_empty]
  | succ m =>
    rw [flat.finsetBoxSum_eq_single (Finset.mem_univ (Fin.last m)) (flat.smul _ _ (generator_mem_cone2 T E l (Fin.last m).2))
      fun j _ e => by rw [topLevelWeights, ite_eq_right fun e' => e (Fin.ext (by simpa using e')), MetricCone.zero_smul2]]
    simp [topLevelWeights]

theorem weightedGeneratorSum_le_top (a : Λ × Fin n → ℝ≥0) {ϱ : ℝ≥0} (ha : ∀ l, ∑ j, a (l, j) ≤ ϱ) :
    Le (weightedGeneratorSum T a) fun E => ϱ • partitionValue W E := fun E E' hE => by
  have h₂ := (uniform_pair_iff.1 hE).2.1
  have top : weightedGeneratorSum T a (fun ω => E ω + E' ω) ⊞₂ weightedGeneratorSum T (topLevelWeights Λ n ϱ) E' =
      weightedGeneratorSum T a E ⊞₂ weightedGeneratorSum T (topLevelWeights Λ n ϱ) E' := by
    refine shearInvariant_one_iff_le.1 ?_ E E' hE
    simpa using weightedGeneratorSum_shearLe T h 0 1 (A := a) (B := topLevelWeights Λ n ϱ) fun l m => by
      rcases le_or_gt n m with hm | hm
      · exact (coordinateTail_eq_zero fun j hj => absurd (j.2.trans_le (hm.trans hj)) (lt_irrefl _)).trans_le zero_le
      · have last := le_coordinateTail (topLevelWeights Λ n ϱ) l (j := ⟨n - 1, Nat.sub_one_lt hm.ne_zero⟩) (Nat.le_sub_one_of_lt hm)
        rw [topLevelWeights, ite_eq_left (Nat.sub_one_add_one hm.ne_zero)] at last
        refine le_trans (Finset.sum_le_sum fun j _ => ?_) ((ha l).trans last)
        split_ifs <;> simp
  have assoc : ∀ L, Uniform2 (pair2 L E') → weightedGeneratorSum T a L ⊞₂ ϱ • partitionValue W E' =
      (weightedGeneratorSum T a L ⊞₂ weightedGeneratorSum T (topLevelWeights Λ n ϱ) E') ⊞₂ ϱ • complementWindowLevel D n η Λ E' := fun L hL => by
    obtain ⟨h₁, -, ind⟩ := uniform_pair_iff.1 hL
    have mem := mem_cone_polar_and_fixed h₁ h (weightedGeneratorSum_mem_cone2 T L a)
    rw [← box_generators_complement_eq_top T h₂ h, smul_box, ← weightedGeneratorSum_topLevel T h ϱ h₂]
    exact (dist_box_and_assoc_of_indep ind mem.1 mem.2 (mem_cone_polar_and_fixed h₂ h (weightedGeneratorSum_mem_cone2 T E' _)).2
      ((stabilizer_fixed_closed_subcone E').1.smul ϱ _ (digit_combination_fixed_by_stabilizer h₂))).2
  beta_reduce
  rw [assoc E hE, assoc _ (by simpa using nondegenerate_shear2 hE 1), top]

end AuxiliaryTheory.PrimeCoordinates.DigitCombination
