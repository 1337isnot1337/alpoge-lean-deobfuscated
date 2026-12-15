import EffectiveRoth.AuxiliaryCounting

/-!
# Auxiliary Witt polynomial existence via weighted lattice counting

Reading edition of project 11:
- `P.M66337` (lines 11–142), `P.M19582` (lines 14–34), and `P.M28137` (lines 73–85):
  finiteness and simplex volume bounds for weighted `ℕ`-vectors
- `P.M09670` (lines 8–308): splitting two-variable Witt indices into the base coordinate `(1, 0)`
  and `Fin n ⊕ Fin (n - 1)`, bounding `exactWeightFirstSlotLt` using tilted weights `lam`,
  lower-bounding `exactWeightIndices`, and proving `auxiliary_witt_polynomial_exists`
- `P.M75506` (lines 63–66): the tilted-weight auxiliary polynomial existence statement
-/

open MvPolynomial
open RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace EffectiveRothReading

section LatticeVolume

-- Project 11 · P.M66337 · lines 11–142
private theorem single_mul_weight_le {σ : Type} {w : σ → ℝ} (hw : ∀ v, 0 < w v)
    (a : σ →₀ ℕ) (v : σ) : (a v : ℝ) * w v ≤ Finsupp.weight w a := by
  classical
  by_cases hv : v ∈ a.support
  · rw [Finsupp.weight_apply, Finsupp.sum]
    simpa only [nsmul_eq_mul] using
      Finset.single_le_sum (f := fun u => a u • w u)
        (fun u _ => nsmul_nonneg (hw u).le _) hv
  · rw [Finsupp.notMem_support_iff.mp hv, Nat.cast_zero, zero_mul, Finsupp.weight_apply]
    exact Finset.sum_nonneg fun u _ => nsmul_nonneg (hw u).le _

private theorem finsupp_weight_nonneg {σ : Type} {w : σ → ℝ} (hw : ∀ v, 0 < w v)
    (a : σ →₀ ℕ) : 0 ≤ Finsupp.weight w a := by
  rw [Finsupp.weight_apply]
  exact Finset.sum_nonneg fun u _ => nsmul_nonneg (hw u).le _

private theorem finite_weight_le_of_pos {σ : Type} [Finite σ] {w : σ → ℝ} (hw : ∀ v, 0 < w v)
    (T : ℝ) : {a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.Finite := by
  classical
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun v => ⌈T / w v⌉₊ : σ →₀ ℕ)).subset
    fun a ha v => ?_
  have h : (a v : ℝ) ≤ T / w v := (le_div_iff₀ (hw v)).mpr ((single_mul_weight_le hw a v).trans ha)
  have : (a v : ℝ) ≤ (⌈T / w v⌉₊ : ℕ) := h.trans (Nat.le_ceil _)
  simpa using this

private def supportedWeightSet {σ : Type} (w : σ → ℝ) (s : Finset σ) (P : ℝ → Prop) :
    Set (σ →₀ ℕ) :=
  {a | a.support ⊆ s ∧ P (Finsupp.weight w a)}

private theorem finite_supportedWeightSet {σ : Type} [Finite σ] {w : σ → ℝ} (hw : ∀ v, 0 < w v)
    (s : Finset σ) {P : ℝ → Prop} {T : ℝ} (hP : ∀ x, P x → x ≤ T) :
    (supportedWeightSet w s P).Finite :=
  (finite_weight_le_of_pos hw T).subset fun _ ha => hP _ ha.2

private theorem supportedWeightSet_univ {σ : Type} [Fintype σ] (w : σ → ℝ) (P : ℝ → Prop) :
    supportedWeightSet w Finset.univ P = {a | P (Finsupp.weight w a)} := by
  ext a; simp [supportedWeightSet]

private theorem supportedWeightSet_empty {σ : Type} (w : σ → ℝ) {P : ℝ → Prop} (h : P 0) :
    supportedWeightSet w ∅ P = {0} := by
  ext a
  constructor
  · intro ha; simpa using ha.1
  · rintro rfl; exact ⟨by simp, by simpa using h⟩

private theorem supportedWeightSet_insert {σ : Type} [DecidableEq σ] (w : σ → ℝ) (s : Finset σ)
    (v : σ) (P : ℝ → Prop) :
    supportedWeightSet w (insert v s) P =
      supportedWeightSet w s P ∪
        (· + Finsupp.single v 1) '' supportedWeightSet w (insert v s) fun x => P (x + w v) := by
  have hwt : ∀ b : σ →₀ ℕ, Finsupp.weight w (b + Finsupp.single v 1) = Finsupp.weight w b + w v :=
    fun b => by rw [map_add, Finsupp.weight_single, one_smul]
  ext a
  constructor
  · rintro ⟨hs, hP⟩
    by_cases hv : a v = 0
    · refine Or.inl ⟨fun u hu => (Finset.mem_insert.mp (hs hu)).resolve_left ?_, hP⟩
      rintro rfl
      exact Finsupp.mem_support_iff.mp hu hv
    · have e := Finsupp.sub_add_single_one_cancel hv
      refine Or.inr ⟨a - Finsupp.single v 1, ⟨Finsupp.support_tsub.trans hs, ?_⟩, e⟩
      show P _
      rwa [← hwt, e]
  · rintro (⟨hs, hP⟩ | ⟨b, ⟨hs, hP⟩, rfl⟩)
    · exact ⟨hs.trans (Finset.subset_insert _ _), hP⟩
    · refine ⟨Finsupp.support_add.trans (Finset.union_subset hs ?_), by rw [hwt]; exact hP⟩
      exact Finsupp.support_single_subset.trans (by simp)

private theorem ncard_supportedWeightSet_insert {σ : Type} [Finite σ] [DecidableEq σ] {w : σ → ℝ}
    (hw : ∀ v, 0 < w v) {s : Finset σ} {v : σ} (hv : v ∉ s) {P : ℝ → Prop} {T : ℝ}
    (hP : ∀ x, P x → x ≤ T) :
    (supportedWeightSet w (insert v s) P).ncard =
      (supportedWeightSet w s P).ncard +
        (supportedWeightSet w (insert v s) fun x => P (x + w v)).ncard := by
  have h₂ : (supportedWeightSet w (insert v s) fun x => P (x + w v)).Finite :=
    finite_supportedWeightSet hw _ (T := T - w v) fun x hx => le_sub_iff_add_le.mpr (hP _ hx)
  rw [supportedWeightSet_insert w s v P,
    Set.ncard_union_eq _ (finite_supportedWeightSet hw s hP) (h₂.image _),
    Set.ncard_image_of_injective _ (add_left_injective _)]
  rw [Set.disjoint_left]
  rintro _ ha ⟨b, -, rfl⟩
  exact hv (ha.1 (by simp))

private theorem real_step_induction {c : ℝ} (hc : 0 < c) {Q : ℝ → Prop}
    (h : ∀ T, (0 ≤ T - c → Q (T - c)) → Q T) (T : ℝ) : Q T := by
  have key : ∀ m : ℕ, ∀ T : ℝ, T < m * c → Q T := by
    intro m
    induction m with
    | zero => exact fun T hT => h T fun h0 => absurd hT (by rw [Nat.cast_zero, zero_mul]; linarith)
    | succ m ih => exact fun T hT => h T fun _ => ih _ (by rw [Nat.cast_succ] at hT; linarith)
  obtain ⟨m, hm⟩ := exists_nat_gt (T / c)
  exact key m T ((div_lt_iff₀ hc).mp hm)

private theorem pow_le_factorial_prod_ncard_lt {σ : Type} [Finite σ] {w : σ → ℝ}
    (hw : ∀ v, 0 < w v) (s : Finset σ) :
    ∀ T : ℝ, 0 < T →
      T ^ s.card ≤ (s.card.factorial * ∏ v ∈ s, w v) * (supportedWeightSet w s (· < T)).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => intro T hT; simp [supportedWeightSet_empty w (P := (· < T)) hT]
  | insert v s hv ih =>
    have hwv := hw v
    have hP : 0 < ∏ u ∈ s, w u := Finset.prod_pos fun u _ => hw u
    rw [Finset.card_insert_of_notMem hv, Finset.prod_insert hv, Nat.factorial_succ]
    refine real_step_induction hwv fun T hrec hT => ?_
    rw [ncard_supportedWeightSet_insert hw hv (T := T) fun _ hx => hx.le]
    simp only [← lt_sub_iff_add_lt]
    have h₁ := mul_le_mul_of_nonneg_left (ih T hT) (show (0 : ℝ) ≤ (s.card + 1) * w v by positivity)
    have h₂ : T ^ (s.card + 1) - (s.card + 1) * w v * T ^ s.card ≤
        (((s.card + 1) * s.card.factorial : ℕ) * (w v * ∏ u ∈ s, w u)) *
          (supportedWeightSet w (insert v s) (· < T - w v)).ncard := by
      rcases lt_or_ge 0 (T - w v) with h | h
      · refine le_trans ?_ (hrec h.le h)
        have := pow_add_mul_le_add_pow hT.le (b := -w v) (by linarith) (s.card + 1)
        rw [← sub_eq_add_neg, Nat.add_sub_cancel, Nat.cast_succ] at this
        linarith
      · refine le_trans ?_ (by positivity)
        have : T ≤ (s.card + 1) * w v := by nlinarith [(Nat.cast_nonneg s.card : (0 : ℝ) ≤ _)]
        rw [pow_succ', sub_nonpos]
        exact mul_le_mul_of_nonneg_right this (by positivity)
    push_cast at h₂ ⊢
    linarith

private theorem factorial_prod_ncard_le_pow {σ : Type} [Finite σ] {w : σ → ℝ}
    (hw : ∀ v, 0 < w v) (s : Finset σ) :
    ∀ T : ℝ, 0 ≤ T →
      (s.card.factorial * ∏ v ∈ s, w v) * (supportedWeightSet w s (· ≤ T)).ncard ≤
        (T + ∑ v ∈ s, w v) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => intro T hT; simp [supportedWeightSet_empty w (P := (· ≤ T)) hT]
  | insert v s hv ih =>
    have hwv := hw v
    have hS : 0 ≤ ∑ u ∈ s, w u := Finset.sum_nonneg fun u _ => (hw u).le
    rw [Finset.card_insert_of_notMem hv, Finset.prod_insert hv, Finset.sum_insert hv,
      Nat.factorial_succ]
    refine real_step_induction hwv fun T hrec hT => ?_
    rw [ncard_supportedWeightSet_insert hw hv (T := T) fun _ hx => hx]
    simp only [← le_sub_iff_add_le]
    have h₁ := mul_le_mul_of_nonneg_left (ih T hT) (show (0 : ℝ) ≤ (s.card + 1) * w v by positivity)
    have h₂ : (((s.card + 1) * s.card.factorial : ℕ) * (w v * ∏ u ∈ s, w u)) *
        (supportedWeightSet w (insert v s) (· ≤ T - w v)).ncard ≤
          (T + ∑ u ∈ s, w u) ^ (s.card + 1) := by
      rcases le_or_gt 0 (T - w v) with h | h
      · exact (hrec h h).trans_eq (by congr 1; ring)
      · have : supportedWeightSet w (insert v s) (· ≤ T - w v) = ∅ :=
          Set.eq_empty_of_forall_notMem fun a ha => absurd ((finsupp_weight_nonneg hw a).trans ha.2) h.not_ge
        rw [this, Set.ncard_empty, Nat.cast_zero, mul_zero]
        positivity
    have h₃ := pow_add_mul_le_add_pow (add_nonneg hT hS) (b := w v) (by positivity) (s.card + 1)
    rw [Nat.add_sub_cancel, add_assoc, add_comm _ (w v)] at h₃
    push_cast at h₂ h₃ ⊢
    linarith

-- Project 11 · P.M19582 · lines 18–34
private theorem volume_le_ncard_weight_lt {σ : Type} [Fintype σ] {w : σ → ℝ}
    (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 < T) :
    T ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) ≤
      {a : σ →₀ ℕ | Finsupp.weight w a < T}.ncard := by
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have h := pow_le_factorial_prod_ncard_lt hw Finset.univ T hT
  rw [supportedWeightSet_univ, Finset.card_univ] at h
  rwa [div_le_iff₀' (by positivity)]

private theorem ncard_weight_le_bound {σ : Type} [Fintype σ] {w : σ → ℝ}
    (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 ≤ T) :
    ({a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.ncard : ℝ) ≤
      (T + ∑ v, w v) ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) := by
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have h := factorial_prod_ncard_le_pow hw Finset.univ T hT
  rw [supportedWeightSet_univ, Finset.card_univ] at h
  rwa [le_div_iff₀' (by positivity)]

-- Project 11 · P.M28137 · lines 73–85
private theorem finite_indexWeight_one_le {p : ℕ} [Fact p.Prime] {ι : Type} [Finite ι]
    {dep : ι → ℕ} (γ : ℝ) : {a : WittMultiIndex dep | indexWeight p 1 a ≤ γ}.Finite :=
  finite_weight_le_of_pos (fun v => by
    simpa only [Pi.one_apply, one_mul] using coordWeight_pos (p := p) v) γ

end LatticeVolume

section Count

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

-- Project 11 · P.M09670 · lines 11–75
/-- Coordinates in two-variable depth-`n` Witt polynomials other than the base index `(1, 0)`. -/
def nonbaseCoord : Fin n ⊕ Fin (n - 1) → WittCoordIdx (constantDepth 2 n)
  | .inl j => ⟨(0, j.1), j.2⟩
  | .inr j => ⟨(1, j.1 + 1), by have := j.2; show j.1 + 1 < n; omega⟩

/-- The base coordinate `(1, 0)` of minimal weight `p / p ^ n`. -/
def baseCoord (hn : 1 ≤ n) : WittCoordIdx (constantDepth 2 n) := ⟨(1, 0), hn⟩

theorem nonbaseCoord_injective : Function.Injective (nonbaseCoord (n := n)) := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (Fin.ext (congrArg (fun v : WittCoordIdx (constantDepth 2 n) => v.1.2) h))
  · exact absurd (congrArg (fun v : WittCoordIdx (constantDepth 2 n) => v.1.1) h) (by simp [nonbaseCoord])
  · exact absurd (congrArg (fun v : WittCoordIdx (constantDepth 2 n) => v.1.1) h) (by simp [nonbaseCoord])
  · have h' : i.1 + 1 = j.1 + 1 := congrArg (fun v : WittCoordIdx (constantDepth 2 n) => v.1.2) h
    exact congrArg Sum.inr (Fin.ext (by omega))

theorem nonbaseCoord_ne_base (hn : 1 ≤ n) (s : Fin n ⊕ Fin (n - 1)) :
    nonbaseCoord s ≠ baseCoord hn := by
  intro h
  rcases s with j | j
  · have h' : (0 : Fin 2) = 1 := congrArg (fun v : WittCoordIdx (constantDepth 2 n) => v.1.1) h
    exact absurd h' (by decide)
  · have h' : j.1 + 1 = 0 := congrArg (fun v : WittCoordIdx (constantDepth 2 n) => v.1.2) h
    omega

theorem exists_nonbaseCoord_of_ne (hn : 1 ≤ n) (v : WittCoordIdx (constantDepth 2 n))
    (hv : v ≠ baseCoord hn) : ∃ s, nonbaseCoord s = v := by
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hj' : j < n := hj
  fin_cases l
  · exact ⟨.inl ⟨j, hj'⟩, rfl⟩
  · rcases j with _ | j
    · exact absurd rfl hv
    · exact ⟨.inr ⟨j, by omega⟩, rfl⟩

theorem sum_split_base (hn : 1 ≤ n) (f : WittCoordIdx (constantDepth 2 n) → ℝ) :
    ∑ v, f v = f (baseCoord hn) + ∑ s, f (nonbaseCoord s) := by
  classical
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ (baseCoord hn))]
  congr 1
  have h : Finset.univ.erase (baseCoord hn) = Finset.univ.image nonbaseCoord := by
    ext v
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
    exact ⟨exists_nonbaseCoord_of_ne hn v, by rintro ⟨s, rfl⟩; exact nonbaseCoord_ne_base hn s⟩
  rw [h, Finset.sum_image fun a _ b _ hab => nonbaseCoord_injective hab]

theorem finsupp_weight_eq_sum_mul {σ : Type} [Fintype σ] (w : σ → ℝ) (a : σ →₀ ℕ) :
    Finsupp.weight w a = ∑ v, (a v : ℝ) * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ fun i => zero_smul ℕ (w i)]
  simp [nsmul_eq_mul]

omit [Fact p.Prime] in
theorem indexWeight_split_base (hn : 1 ≤ n) (ω : Fin 2 → ℝ) (a : WittMultiIndex (constantDepth 2 n)) :
    indexWeight p ω a = a (baseCoord hn) * (ω 1 * coordWeight p (baseCoord hn)) +
      ∑ s, (a (nonbaseCoord s) : ℝ) * (ω (nonbaseCoord s).1.1 * coordWeight p (nonbaseCoord s)) := by
  unfold indexWeight
  rw [finsupp_weight_eq_sum_mul, sum_split_base hn]
  rfl

theorem firstSlotIndicator_one : firstSlotIndicator 1 = 0 := by
  simp [firstSlotIndicator]

omit [Fact p.Prime] in
theorem coordWeight_base (hn : 1 ≤ n) : coordWeight p (baseCoord hn) = (p : ℝ) / (p : ℝ) ^ n := by
  show (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n = _
  rw [zero_add, pow_one]

/-- Tilted coordinate weights on the nonbase coordinates for parameter `lam ≥ 0`. -/
def tiltedWeight (p n : ℕ) (lam : ℝ) (s : Fin n ⊕ Fin (n - 1)) : ℝ :=
  (1 + lam * firstSlotIndicator (nonbaseCoord s).1.1) * coordWeight p (nonbaseCoord s)

theorem tiltedWeight_pos {lam : ℝ} (hlam : 0 ≤ lam) (s : Fin n ⊕ Fin (n - 1)) :
    0 < tiltedWeight p n lam s := by
  have hx : 0 ≤ firstSlotIndicator (nonbaseCoord s).1.1 := by
    unfold firstSlotIndicator; split_ifs <;> norm_num
  exact mul_pos (by nlinarith) (coordWeight_pos (p := p) _)

/-- Restriction of a two-variable Witt multi-index to the `2n - 1` nonbase coordinates. -/
def restrictNonbase (a : WittMultiIndex (constantDepth 2 n)) : (Fin n ⊕ Fin (n - 1)) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun s => a (nonbaseCoord s)

theorem restrictNonbase_apply (a : WittMultiIndex (constantDepth 2 n)) (s : Fin n ⊕ Fin (n - 1)) :
    restrictNonbase a s = a (nonbaseCoord s) :=
  rfl

-- Project 11 · P.M09670 · lines 89–171
omit [Fact p.Prime] in
theorem weight_restrictNonbase (hn : 1 ≤ n) (lam : ℝ) (a : WittMultiIndex (constantDepth 2 n)) :
    Finsupp.weight (tiltedWeight p n lam) (restrictNonbase a) =
      indexWeight p 1 a - a (baseCoord hn) * coordWeight p (baseCoord hn) +
        lam * indexWeight p firstSlotIndicator a := by
  rw [finsupp_weight_eq_sum_mul, indexWeight_split_base hn 1 a,
    indexWeight_split_base hn firstSlotIndicator a]
  simp only [restrictNonbase_apply, tiltedWeight, Pi.one_apply, one_mul,
    firstSlotIndicator_one, zero_mul, mul_zero, zero_add]
  have h : ∀ s, (a (nonbaseCoord s) : ℝ) *
      ((1 + lam * firstSlotIndicator (nonbaseCoord s).1.1) * coordWeight p (nonbaseCoord s)) =
      a (nonbaseCoord s) * coordWeight p (nonbaseCoord s) +
        lam * (a (nonbaseCoord s) *
          (firstSlotIndicator (nonbaseCoord s).1.1 * coordWeight p (nonbaseCoord s))) :=
    fun s => by ring
  rw [Finset.sum_congr rfl fun s _ => h s, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

omit [Fact p.Prime] in
theorem prod_tiltedWeight (lam : ℝ) :
    ∏ s, tiltedWeight p n lam s = (1 + lam) ^ n * ∏ s, coordWeight p (nonbaseCoord (n := n) s) := by
  simp only [tiltedWeight, Finset.prod_mul_distrib]
  congr 1
  rw [Fintype.prod_sum_type]
  simp [nonbaseCoord, firstSlotIndicator]

theorem card_nonbaseCoord (hn : 1 ≤ n) : Fintype.card (Fin n ⊕ Fin (n - 1)) = 2 * n - 1 := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

theorem sum_pow_succ_le_two_mul_pow {q : ℝ} (hq : 2 ≤ q) (m : ℕ) :
    ∑ j ∈ Finset.range m, q ^ (j + 1) ≤ 2 * q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ q m]
    have h0 : 0 ≤ q ^ m := pow_nonneg (by linarith) m
    nlinarith

theorem sum_tiltedWeight_le (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∑ s, tiltedWeight p n lam s ≤ 2 * (2 + lam) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpn : 0 < (p : ℝ) ^ n := pow_pos (by linarith) n
  have hA : ∑ j : Fin n, (p : ℝ) ^ (j.1 + 1) / (p : ℝ) ^ n ≤ 2 := by
    rw [← Finset.sum_div, div_le_iff₀ hpn, Fin.sum_univ_eq_sum_range (fun j => (p : ℝ) ^ (j + 1)) n]
    exact sum_pow_succ_le_two_mul_pow hp2 n
  have hB : ∑ j : Fin (n - 1), (p : ℝ) ^ (j.1 + 1 + 1) / (p : ℝ) ^ n ≤ 2 := by
    rw [← Finset.sum_div, div_le_iff₀ hpn,
      Fin.sum_univ_eq_sum_range (fun j => (p : ℝ) ^ (j + 1 + 1)) (n - 1)]
    have h1 : ∑ j ∈ Finset.range (n - 1), (p : ℝ) ^ (j + 1 + 1) =
        p * ∑ j ∈ Finset.range (n - 1), (p : ℝ) ^ (j + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : (p : ℝ) ^ n = p * (p : ℝ) ^ (n - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h1, h2]
    nlinarith [sum_pow_succ_le_two_mul_pow hp2 (n - 1)]
  rw [Fintype.sum_sum_type]
  have eA : ∑ j : Fin n, tiltedWeight p n lam (.inl j) =
      (1 + lam) * ∑ j : Fin n, (p : ℝ) ^ (j.1 + 1) / (p : ℝ) ^ n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      simp [tiltedWeight, nonbaseCoord, firstSlotIndicator, coordWeight, constantDepth]
  have eB : ∑ j : Fin (n - 1), tiltedWeight p n lam (.inr j) =
      ∑ j : Fin (n - 1), (p : ℝ) ^ (j.1 + 1 + 1) / (p : ℝ) ^ n :=
    Finset.sum_congr rfl fun j _ => by
      simp [tiltedWeight, nonbaseCoord, firstSlotIndicator, coordWeight, constantDepth]
  rw [eA, eB]
  nlinarith

theorem eq_of_restrictNonbase_eq_of_weight_eq (hn : 1 ≤ n)
    {a b : WittMultiIndex (constantDepth 2 n)} {γ : ℝ}
    (ha : indexWeight p 1 a = γ) (hb : indexWeight p 1 b = γ)
    (h : restrictNonbase a = restrictNonbase b) : a = b := by
  have hs : ∀ s, a (nonbaseCoord s) = b (nonbaseCoord s) := fun s => DFunLike.congr_fun h s
  ext v
  by_cases hv : v = baseCoord hn
  · subst hv
    have e1 := indexWeight_split_base (p := p) hn 1 a
    have e2 := indexWeight_split_base (p := p) hn 1 b
    simp only [hs, Pi.one_apply, one_mul] at e1 e2
    have hd := coordWeight_pos (p := p) (baseCoord hn)
    have h' : (a (baseCoord hn) : ℝ) * coordWeight p (baseCoord hn) =
        b (baseCoord hn) * coordWeight p (baseCoord hn) := by linarith
    exact_mod_cast mul_right_cancel₀ hd.ne' h'
  · obtain ⟨s, rfl⟩ := exists_nonbaseCoord_of_ne hn v hv
    exact hs s

-- Project 11 · P.M09670 · lines 172–303
theorem ncard_exactWeightFirstSlotLt_le (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) (e ν : ℕ) :
    ((exactWeightFirstSlotLt p n e ν).ncard : ℝ) ≤
      ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n - 1) /
        ((2 * n - 1).factorial * ((1 + lam) ^ n * ∏ s, coordWeight p (nonbaseCoord (n := n) s))) := by
  have hw := tiltedWeight_pos (p := p) (n := n) hlam
  have hT : 0 ≤ (e : ℝ) + lam * ν := by
    have := mul_nonneg hlam (Nat.cast_nonneg (α := ℝ) ν)
    have := Nat.cast_nonneg (α := ℝ) e
    linarith
  have h1 :
      (exactWeightFirstSlotLt p n e ν).ncard ≤
        {b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ |
          Finsupp.weight (tiltedWeight p n lam) b ≤ (e : ℝ) + lam * ν}.ncard := by
    refine Set.ncard_le_ncard_of_injOn restrictNonbase ?_ ?_ (finite_weight_le_of_pos hw _)
    · rintro a ⟨ha1, ha2⟩
      change Finsupp.weight (tiltedWeight p n lam) (restrictNonbase a) ≤ (e : ℝ) + lam * ν
      rw [weight_restrictNonbase hn, ha1]
      have h0 : 0 ≤ (a (baseCoord hn) : ℝ) * coordWeight p (baseCoord hn) :=
        mul_nonneg (Nat.cast_nonneg _) (coordWeight_pos (p := p) _).le
      have h2 : lam * indexWeight p firstSlotIndicator a ≤ lam * ν :=
        mul_le_mul_of_nonneg_left ha2.le hlam
      linarith
    · rintro a ⟨ha, -⟩ b ⟨hb, -⟩ hab
      exact eq_of_restrictNonbase_eq_of_weight_eq hn ha hb hab
  have h2 := ncard_weight_le_bound hw hT
  rw [card_nonbaseCoord hn, prod_tiltedWeight] at h2
  refine (Nat.cast_le.2 h1).trans (h2.trans ?_)
  have hS : 0 ≤ ∑ s, tiltedWeight p n lam s := Finset.sum_nonneg fun s _ => (hw s).le
  have hLamPos : 0 < 1 + lam := by linarith
  have hP : 0 < ∏ s, coordWeight p (nonbaseCoord (n := n) s) :=
    Finset.prod_pos fun s _ => coordWeight_pos (p := p) _
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by linarith) (by linarith [sum_tiltedWeight_le (p := p) hn hlam]) _

/-- Complete a nonbase exponent vector `b` to exact normalized weight `e` via the base coordinate. -/
def completeNonbase (p : ℕ) (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ) :
    WittMultiIndex (constantDepth 2 n) :=
  Finsupp.single (baseCoord hn) (e * p ^ (n - 1) - ∑ s, b s * p ^ (nonbaseCoord s).1.2) +
    Finsupp.mapDomain nonbaseCoord b

omit [Fact p.Prime] in
theorem completeNonbase_nonbase (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ)
    (s : Fin n ⊕ Fin (n - 1)) : completeNonbase p hn e b (nonbaseCoord s) = b s := by
  rw [completeNonbase, Finsupp.add_apply, Finsupp.single_eq_of_ne (nonbaseCoord_ne_base hn s),
    zero_add]
  exact Finsupp.mapDomain_apply_of_injective nonbaseCoord_injective b s

omit [Fact p.Prime] in
theorem completeNonbase_base (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ) :
    completeNonbase p hn e b (baseCoord hn) =
      e * p ^ (n - 1) - ∑ s, b s * p ^ (nonbaseCoord s).1.2 := by
  rw [completeNonbase, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨s, hs⟩; exact nonbaseCoord_ne_base hn s hs),
    add_zero]

theorem indexWeight_completeNonbase (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ)
    (hb : Finsupp.weight (fun s => coordWeight p (nonbaseCoord s)) b < e) :
    indexWeight p 1 (completeNonbase p hn e b) = e := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpn : (p : ℝ) ^ n = p * (p : ℝ) ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have key : ∑ s, (b s : ℝ) * coordWeight p (nonbaseCoord s) =
      p * ((∑ s, b s * p ^ (nonbaseCoord s).1.2 : ℕ) : ℝ) / (p : ℝ) ^ n := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    show (b s : ℝ) * ((p : ℝ) ^ ((nonbaseCoord s).1.2 + 1) / (p : ℝ) ^ n) = _
    rw [pow_succ]
    ring
  rw [finsupp_weight_eq_sum_mul, key] at hb
  have hM : ∑ s, b s * p ^ (nonbaseCoord s).1.2 ≤ e * p ^ (n - 1) := by
    have h1 := (div_lt_iff₀ (pow_pos hp n)).1 hb
    rw [hpn] at h1
    have h2 : (p : ℝ) * ((∑ s, b s * p ^ (nonbaseCoord s).1.2 : ℕ) : ℝ) <
        p * ((e : ℝ) * (p : ℝ) ^ (n - 1)) := by
      linarith
    exact_mod_cast (lt_of_mul_lt_mul_left h2 hp.le).le
  rw [indexWeight_split_base hn 1, completeNonbase_base]
  simp only [completeNonbase_nonbase, Pi.one_apply, one_mul]
  rw [key, Nat.cast_sub hM, coordWeight_base, hpn]
  push_cast
  field_simp
  ring

theorem ncard_exactWeightIndices_ge (hn : 1 ≤ n) (e : ℕ) (he : 0 < e) :
    (e : ℝ) ^ (2 * n - 1) / ((2 * n - 1).factorial * ∏ s, coordWeight p (nonbaseCoord (n := n) s)) ≤
      (exactWeightIndices p n e).ncard := by
  have hw : ∀ s, 0 < coordWeight p (nonbaseCoord (n := n) s) := fun s => coordWeight_pos (p := p) _
  have h1 := volume_le_ncard_weight_lt hw (T := (e : ℝ)) (by exact_mod_cast he)
  rw [card_nonbaseCoord hn] at h1
  refine h1.trans (Nat.cast_le.2 ?_)
  refine Set.ncard_le_ncard_of_injOn (completeNonbase p hn e)
    (fun b hb => indexWeight_completeNonbase hn e b hb) ?_
    ((finite_indexWeight_one_le (p := p) (dep := constantDepth 2 n) (e : ℝ)).subset
      fun a (ha : indexWeight p 1 a = e) => ha.le)
  intro b _ b' _ h
  ext s
  rw [← completeNonbase_nonbase (p := p) hn e b s, h, completeNonbase_nonbase]

theorem count_comparison_of_tilted_balance (hn : 1 ≤ n) {d e ν : ℕ} {lam : ℝ}
    (he : 0 < e) (hlam : 0 ≤ lam)
    (h : (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n)) :
    d * (exactWeightFirstSlotLt p n e ν).ncard < (exactWeightIndices p n e).ncard := by
  have hWeightEstimate := ncard_exactWeightFirstSlotLt_le (p := p) hn hlam e ν
  have hDegreeEstimate := ncard_exactWeightIndices_ge (p := p) hn e he
  obtain ⟨E, hE⟩ : ∃ E, E = (e : ℝ) + lam * ν + 2 * (2 + lam) := ⟨_, rfl⟩
  rw [← hE] at h hWeightEstimate
  have hePos : (0 : ℝ) < e := by exact_mod_cast he
  have heE : (e : ℝ) ≤ E := by
    have := mul_nonneg hlam (Nat.cast_nonneg (α := ℝ) ν)
    linarith
  have hEpos : 0 < E := hePos.trans_le heE
  have hLamPos : 0 < 1 + lam := by linarith
  have hN : 2 * n = (2 * n - 1) + 1 := by omega
  have h' : (d : ℝ) * E ^ (2 * n - 1) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) := by
    rw [hN, pow_succ, pow_succ] at h
    have h2 : (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) * e ≤
        (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) * E :=
      mul_le_mul_of_nonneg_left heE (mul_nonneg (pow_pos hLamPos n).le (pow_nonneg hePos.le _))
    have h3 : (d : ℝ) * E ^ (2 * n - 1) * E < (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) * E :=
      calc (d : ℝ) * E ^ (2 * n - 1) * E = d * (E ^ (2 * n - 1) * E) := by ring
        _ < (1 + lam) ^ n * ((e : ℝ) ^ (2 * n - 1) * e) := h
        _ = (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) * e := by ring
        _ ≤ _ := h2
    exact lt_of_mul_lt_mul_right h3 hEpos.le
  have hP : 0 < ∏ s, coordWeight p (nonbaseCoord (n := n) s) :=
    Finset.prod_pos fun s _ => coordWeight_pos (p := p) _
  have hF : (0 : ℝ) < (2 * n - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hmid : (d : ℝ) *
      (E ^ (2 * n - 1) /
        ((2 * n - 1).factorial * ((1 + lam) ^ n * ∏ s, coordWeight p (nonbaseCoord (n := n) s)))) <
      (e : ℝ) ^ (2 * n - 1) /
        ((2 * n - 1).factorial * ∏ s, coordWeight p (nonbaseCoord (n := n) s)) := by
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h4 := mul_lt_mul_of_pos_right h' (mul_pos hF hP)
    nlinarith
  have hfin : ((d * (exactWeightFirstSlotLt p n e ν).ncard : ℕ) : ℝ) <
      (exactWeightIndices p n e).ncard := by
    push_cast
    exact (mul_le_mul_of_nonneg_left hWeightEstimate (Nat.cast_nonneg d)).trans_lt
      (hmid.trans_le hDegreeEstimate)
  exact_mod_cast hfin

end Count

-- Project 11 · P.M75506 · lines 63–66
/-- Tilted-weight criterion guaranteeing existence of a nonzero exact-weight auxiliary polynomial
vanishing to order `ν` on any `d` primitive linear Witt forms. -/
def AuxiliaryWittPolynomialExists : Prop :=
  ∀ (n d e ν : ℕ) (lam : ℝ), 1 ≤ n → 0 < e → 0 ≤ lam →
    (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n) →
    AuxiliaryWittPolynomialAt n d e ν

-- Project 11 · P.M09670 · lines 306–308
/-- Proof of `AuxiliaryWittPolynomialExists` by tilted-weight lattice counting and the
matrix-embedding dimension criterion. -/
theorem auxiliary_witt_polynomial_exists : AuxiliaryWittPolynomialExists := by
  intro n d e ν lam hn he hlam h
  exact auxiliary_witt_polynomial_at_of_count n d e ν fun p _ =>
    count_comparison_of_tilted_balance (p := p) hn he hlam h

end EffectiveRothReading
