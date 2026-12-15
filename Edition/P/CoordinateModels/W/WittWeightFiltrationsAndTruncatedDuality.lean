/- Reading edition
Develops arithmetic, multiplicative, derivative, and translation properties of weighted
Witt polynomial submodules, constructs integer weight and vanishing filtrations,
establishes finite-dimensional dual coannihilator identities on truncated spaces, and
proves a nonvanishing-factor cancellation lemma.
-/

module
public import P.CoordinateModels.W.WittPolynomialEvaluationAndDerivatives
public import Q.SpecialSubvarieties.S.ShiftedTeichmullerVanishing

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem prime_cast_pos : (0 : ℝ) < p := by
  exact_mod_cast (Fact.out : p.Prime).pos
omit [Fact p.Prime] in
private theorem multiIndexWeight_single (ω : ι → ℝ) (v : CoordIndex dep) (k : ℕ) :
    indexWeight p ω (Finsupp.single v k) = k * (ω v.1.1 * coordWeight p v) := by
  simp [indexWeight, Finsupp.weight_single]
omit [Fact p.Prime] in
private theorem index_weight_zero (ω : ι → ℝ) : indexWeight p ω (0 : WittMultiIndex dep) = 0 := by
  simp [indexWeight]
omit [Fact p.Prime] in
private theorem index_weight_eq_sum_support (ω : ι → ℝ) (a : WittMultiIndex dep) :
    indexWeight p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * coordWeight p v) := by
  simp [indexWeight, Finsupp.weight_apply, Finsupp.sum]
omit [Fact p.Prime] in
private theorem index_weight_add_weights (ω₁ ω₂ : ι → ℝ) (a : WittMultiIndex dep) :
    indexWeight p (fun l => ω₁ l + ω₂ l) a = indexWeight p ω₁ a + indexWeight p ω₂ a := by
  simp [index_weight_eq_sum_support, add_mul, mul_add, Finset.sum_add_distrib]
omit [Fact p.Prime] in
private theorem slot_degree_zero [DecidableEq ι] (l : ι) : slotDegree p (0 : WittMultiIndex dep) l = 0 := by
  simp [slotDegree]
omit [Fact p.Prime] in
private theorem slot_degree_add [DecidableEq ι] (a b : WittMultiIndex dep) (l : ι) : slotDegree p (a + b) l = slotDegree p a l + slotDegree p
    b l := by
  simp [slotDegree]
omit [Fact p.Prime] in
private theorem slot_degree_single [DecidableEq ι] (v : CoordIndex dep) (k : ℕ) (l : ι) :
    slotDegree p (Finsupp.single v k) l = if v.1.1 = l then k * p ^ v.1.2 else 0 := by
  simp [slotDegree, Finsupp.weight_single, smul_ite]
theorem coord_weight_pos (v : CoordIndex dep) : 0 < coordWeight p v := by
  exact div_pos (pow_pos prime_cast_pos _) (pow_pos prime_cast_pos _)
theorem coord_weight_le_one (v : CoordIndex dep) : coordWeight p v ≤ 1 := by
  exact div_le_one_of_le₀ (pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) v.2)
    (pow_pos prime_cast_pos _).le
theorem multiIndexWeight_add (ω : ι → ℝ) (a b : WittMultiIndex dep) : indexWeight p ω (a + b) = indexWeight p ω a + indexWeight p ω b := by
  simp [indexWeight]
theorem indexWeight_nonneg {ω : ι → ℝ} (h : ∀ l, 0 ≤ ω l) (a : WittMultiIndex dep) : 0 ≤ indexWeight p ω a := by
  rw [index_weight_eq_sum_support]
  exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (h _) (coord_weight_pos v).le)
theorem indexWeight_mono {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) (a : WittMultiIndex dep) : indexWeight p ω a ≤ indexWeight p ω' a := by
  simp only [index_weight_eq_sum_support]
  exact Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h _) (coord_weight_pos v).le) (Nat.cast_nonneg _)
private theorem weight_mul_pow_eq_sum_slot_degree {R : Type} [CommSemiring R] [Fintype ι] [DecidableEq ι] (c : ι → R)
    (a : WittMultiIndex dep) :
    Finsupp.weight (fun v : CoordIndex dep => c v.1.1 * (p : R) ^ v.1.2) a = ∑ l, c l * (slotDegree p a l : R) :=
      by
  induction a using Finsupp.induction_linear with
  | zero => simp [slot_degree_zero]
  | add a b ha hb => simp [slot_degree_add, ha, hb, mul_add, Finset.sum_add_distrib]
  | single v k => simp [slot_degree_single, Finsupp.weight_single] <;> ring
theorem indexWeight_eq_sum [Fintype ι] [DecidableEq ι] (ω : ι → ℝ) (a : WittMultiIndex dep) :
    indexWeight p ω a = ∑ l, ω l * ((slotDegree p a l : ℝ) * p / (p : ℝ) ^ dep l) := by
  rw [indexWeight, show (fun v : CoordIndex dep => ω v.1.1 * coordWeight p v) =
      fun v => ω v.1.1 * p / p ^ dep v.1.1 * (p : ℝ) ^ v.1.2 from funext fun v => by
        rw [coordWeight, pow_succ]; ring, weight_mul_pow_eq_sum_slot_degree (fun l => ω l * p / p ^ dep l)]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem finite_index_weight_le [Finite ι] (γ : ℝ) : {a : WittMultiIndex dep | indexWeight p 1 a ≤ γ}.Finite := by
  classical
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun v => ⌈γ / coordWeight p v⌉₊)).subset
    fun a ha => Finsupp.le_def.2 fun v => ?_
  have h : (a v : ℝ) * coordWeight p v ≤ indexWeight p 1 a := by
    simp only [indexWeight, Finsupp.weight_eq_sum, Pi.one_apply, one_mul, nsmul_eq_mul]
    exact Finset.single_le_sum (fun u _ => mul_nonneg (Nat.cast_nonneg _) (coord_weight_pos u).le)
      (Finset.mem_univ v)
  exact_mod_cast ((le_div_iff₀ (coord_weight_pos v)).2 (h.trans ha)).trans (Nat.le_ceil _)
section ring
variable {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ} {Q R : CoordPolynomial K dep}

theorem mem_weightAtMost_iff : Q ∈ weightAtMost p dep K ω γ ↔ ∀ a ∈ Q.support, indexWeight p ω a ≤ γ := Iff.rfl
theorem mem_weight_lt_iff : Q ∈ weightBelow p dep K ω γ ↔ ∀ a ∈ Q.support, indexWeight p ω a < γ := Iff.rfl
theorem mem_weightedDegGeOne : Q ∈ weightAtLeast p dep K ω γ ↔ ∀ a ∈ Q.support, γ ≤ indexWeight p ω a := Iff.rfl
theorem mem_weight_gt_iff : Q ∈ weightAbove p dep K ω γ ↔ ∀ a ∈ Q.support, γ < indexWeight p ω a := Iff.rfl
theorem mem_exactWeight_iff : Q ∈ exactWeight p dep K ω γ ↔ ∀ a ∈ Q.support, indexWeight p ω a = γ := Iff.rfl
theorem exists_add_of_mem_mul_support {a : WittMultiIndex dep} (ha : a ∈ (Q * R).support) :
    ∃ b ∈ Q.support, ∃ c ∈ R.support, a = b + c := by
  classical
  obtain ⟨b, hb, c, hc, e⟩ := Finset.mem_add.1 (support_mul Q R ha)
  exact ⟨b, hb, c, hc, e.symm⟩
theorem mul_mem_weightAtMost (h : Q ∈ weightAtMost p dep K ω γ) (h' : R ∈ weightAtMost p dep K ω γ') : Q * R ∈ weightAtMost p dep K ω (γ +
    γ') := by
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := exists_add_of_mem_mul_support ha
  rw [multiIndexWeight_add]; linarith [mem_weightAtMost_iff.1 h b hb, mem_weightAtMost_iff.1 h' c hc]
theorem mul_mem_weight_lt_of_le_lt (h : Q ∈ weightAtMost p dep K ω γ) (h' : R ∈ weightBelow p dep K ω γ') : Q * R ∈ weightBelow p dep K ω
    (γ + γ') := by
  refine mem_weight_lt_iff.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := exists_add_of_mem_mul_support ha
  rw [multiIndexWeight_add]; linarith [mem_weightAtMost_iff.1 h b hb, mem_weight_lt_iff.1 h' c hc]
theorem mul_mem_weight_ge (h : Q ∈ weightAtLeast p dep K ω γ) (h' : R ∈ weightAtLeast p dep K ω γ') : Q * R ∈ weightAtLeast p dep K ω (γ +
    γ') := by
  refine mem_weightedDegGeOne.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := exists_add_of_mem_mul_support ha
  rw [multiIndexWeight_add]; linarith [mem_weightedDegGeOne.1 h b hb, mem_weightedDegGeOne.1 h' c hc]
theorem mul_mem_weight_gt_of_gt_ge (h : Q ∈ weightAbove p dep K ω γ) (h' : R ∈ weightAtLeast p dep K ω γ') : Q * R ∈ weightAbove p dep K ω
    (γ + γ') := by
  refine mem_weight_gt_iff.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := exists_add_of_mem_mul_support ha
  rw [multiIndexWeight_add]; linarith [mem_weight_gt_iff.1 h b hb, mem_weightedDegGeOne.1 h' c hc]
theorem weightedHomog_mul_mem (h : Q ∈ exactWeight p dep K ω γ) (h' : R ∈ exactWeight p dep K ω γ') : Q * R ∈ exactWeight p dep K ω (γ +
    γ') := by
  refine mem_exactWeight_iff.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := exists_add_of_mem_mul_support ha
  rw [multiIndexWeight_add]; linarith [mem_exactWeight_iff.1 h b hb, mem_exactWeight_iff.1 h' c hc]
omit [Fact p.Prime] in
private theorem weight_of_mem_one_support {a : WittMultiIndex dep} (ha : a ∈ (1 : CoordPolynomial K dep).support) : indexWeight p ω a
    = 0 := by
  classical
  rw [mem_support_iff, coeff_one] at ha
  split_ifs at ha with h
  exacts [h ▸ index_weight_zero ω, absurd rfl ha]
theorem pow_mem_weight_le (h : Q ∈ weightAtMost p dep K ω γ) (k : ℕ) : Q ^ k ∈ weightAtMost p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact mem_weightAtMost_iff.2 fun a ha => (weight_of_mem_one_support ha).le
  | succ k ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact mul_mem_weightAtMost ih h
theorem pow_mem_weight_ge (h : Q ∈ weightAtLeast p dep K ω γ) (k : ℕ) : Q ^ k ∈ weightAtLeast p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact mem_weightedDegGeOne.2 fun a ha => (weight_of_mem_one_support ha).ge
  | succ k ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact mul_mem_weight_ge ih h
theorem weightedHomog_pow_mem (h : Q ∈ exactWeight p dep K ω γ) (k : ℕ) : Q ^ k ∈ exactWeight p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact mem_exactWeight_iff.2 fun a ha => weight_of_mem_one_support ha
  | succ k ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact weightedHomog_mul_mem ih h
variable [Fintype ι] [DecidableEq ι]

private theorem weight_of_mem_diff_support {I a : WittMultiIndex dep} (ha : a ∈ (D p K I Q).support) (ω : ι → ℝ) :
    ∃ b ∈ Q.support, indexWeight p ω a = indexWeight p ω b - indexWeight p ω I := by
  obtain ⟨b, hb, e⟩ := slot_degree_of_mem_diff_support ha
  refine ⟨b, hb, ?_⟩
  simp only [indexWeight_eq_sum, e, Pi.add_apply, Nat.cast_add, add_mul, add_div, mul_add,
    Finset.sum_add_distrib]
  ring
private theorem weight_le_of_mem_translate_support (hω : ∀ l, 0 ≤ ω l) {y : CoordinateFamily p ι K} {a : WittMultiIndex dep} (ha : a ∈ (translateWitt dep K y
    Q).support) :
    ∃ b ∈ Q.support, indexWeight p ω a ≤ indexWeight p ω b := by
  obtain ⟨b, hb, h, -⟩ := slot_degree_of_mem_translate_support ha
  refine ⟨b, hb, ?_⟩
  simp only [indexWeight_eq_sum]
  exact Finset.sum_le_sum fun l _ => by have := h l; gcongr; exact hω l
private theorem weight_eq_of_mem_translate_support {y : CoordinateFamily p ι K} (hy : ∀ l, ω l ≠ 0 → y l = 0) {a : WittMultiIndex dep}
    (ha : a ∈ (translateWitt dep K y Q).support) : ∃ b ∈ Q.support, indexWeight p ω a = indexWeight p ω b := by
  obtain ⟨b, hb, -, e⟩ := slot_degree_of_mem_translate_support ha
  refine ⟨b, hb, ?_⟩
  simp only [indexWeight_eq_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases eq_or_ne (ω l) 0 with h | h
  · simp [h]
  · rw [e l (hy l h)]
theorem deriv_mem_weightedDegLe (I : WittMultiIndex dep) (h : Q ∈ weightAtMost p dep K ω γ) : D p K I Q ∈ weightAtMost p dep K ω (γ - indexWeight p ω I)
    := by
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := weight_of_mem_diff_support ha ω
  rw [e]; linarith [mem_weightAtMost_iff.1 h b hb]
theorem diff_mem_weight_eq (I : WittMultiIndex dep) (h : Q ∈ exactWeight p dep K ω γ) : D p K I Q ∈ exactWeight p dep K ω (γ - indexWeight p ω I)
    := by
  refine mem_exactWeight_iff.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := weight_of_mem_diff_support ha ω
  rw [e]; linarith [mem_exactWeight_iff.1 h b hb]
theorem translate_mem_weight_lt (hω : ∀ l, 0 ≤ ω l) (y : CoordinateFamily p ι K) (h : Q ∈ weightBelow p dep K ω γ) : translateWitt dep K y Q ∈ weightBelow p
    dep K ω γ := by
  refine mem_weight_lt_iff.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := weight_le_of_mem_translate_support hω ha
  linarith [mem_weight_lt_iff.1 h b hb]

omit [Fintype ι] [DecidableEq ι] in
private theorem mem_vanishing_iff_translate {y : CoordinateFamily p ι K} : Q ∈ translatedWeightAbove dep K y ω γ ↔ translateWitt dep K y Q ∈ weightAbove p dep K ω
    γ := Iff.rfl
theorem mem_vanishing_iff_ev_diff_eq_zero {y : CoordinateFamily p ι K} :
    Q ∈ translatedWeightAbove dep K y ω γ ↔ ∀ I : WittMultiIndex dep, indexWeight p ω I ≤ γ → ev K dep y (D p K I Q) = 0 := by
  simp only [mem_vanishing_iff_translate, mem_weight_gt_iff, mem_support_iff, ← coeff_translate_witt, ← not_le, ne_eq, not_imp_not]
theorem vanishing_space_zero : translatedWeightAbove dep K (0 : CoordinateFamily p ι K) ω γ = weightAbove p dep K ω γ := by
  ext; simp [mem_vanishing_iff_translate, translate_witt_zero]
theorem mul_mem_vanishing_space (hω : ∀ l, 0 ≤ ω l) {y : CoordinateFamily p ι K} (h : Q ∈ translatedWeightAbove dep K y ω γ) (R : CoordPolynomial K dep) :
    Q * R ∈ translatedWeightAbove dep K y ω γ := by
  rw [mem_vanishing_iff_translate, map_mul, ← add_zero γ]
  exact mul_mem_weight_gt_of_gt_ge h (mem_weightedDegGeOne.2 fun a _ => indexWeight_nonneg hω a)
theorem diff_mem_vanishing_space {y : CoordinateFamily p ι K} (I : WittMultiIndex dep) (h : Q ∈ translatedWeightAbove dep K y ω γ) :
    D p K I Q ∈ translatedWeightAbove dep K y ω (γ - indexWeight p ω I) := by
  rw [mem_vanishing_iff_translate, translate_witt_diff]
  refine mem_weight_gt_iff.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := weight_of_mem_diff_support ha ω
  rw [e]; linarith [mem_weight_gt_iff.1 (mem_vanishing_iff_translate.1 h) b hb]
private theorem vanishing_le_of_truncate_eq {y y' : CoordinateFamily p ι K}
    (h : ∀ l, ω l ≠ 0 → WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    translatedWeightAbove dep K y ω γ ≤ translatedWeightAbove dep K y' ω γ := by
  classical
  intro Q hQ
  let d : CoordinateFamily p ι K := fun l => if ω l = 0 then y' l - y l else 0
  have e : translateWitt dep K y' = translateWitt dep K (d + y) := translate_witt_eq_of_truncate_eq fun l => by
    by_cases hl : ω l = 0 <;> simp [d, hl, h]
  rw [mem_vanishing_iff_translate, e, translate_witt_add]
  exact mem_weight_gt_iff.2 fun a ha => by
    obtain ⟨b, hb, hab⟩ := weight_eq_of_mem_translate_support (fun l hl => if_neg hl) ha
    rw [hab]; exact hQ hb
theorem vanishing_eq_of_truncate_eq {y y' : CoordinateFamily p ι K}
    (h : ∀ l, ω l ≠ 0 → WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    translatedWeightAbove dep K y ω γ = translatedWeightAbove dep K y' ω γ := by
  exact le_antisymm (vanishing_le_of_truncate_eq h)
    (vanishing_le_of_truncate_eq fun l hl => (h l hl).symm)
theorem mem_vanishing_of_weight_split {y : CoordinateFamily p ι K} {ω₁ ω₂ : ι → ℝ} (h₂ : ∀ l, 0 ≤ ω₂ l) (hω : ∀ l, ω l ≤ ω₁ l + ω₂ l)
    (h : Q ∈ translatedWeightAbove dep K y ω (γ + γ')) (h' : Q ∈ weightBelow p dep K ω₂ γ') : Q ∈ translatedWeightAbove dep K y ω₁ γ := by
  rw [mem_vanishing_iff_translate]
  refine mem_weight_gt_iff.2 fun a ha => ?_
  obtain ⟨b, hb, hab⟩ := weight_le_of_mem_translate_support h₂ ha
  linarith [mem_weight_gt_iff.1 (mem_vanishing_iff_translate.1 h) a ha, mem_weight_lt_iff.1 h' b hb, indexWeight_mono (p := p) hω a,
    index_weight_add_weights (p := p) ω₁ ω₂ a]

variable (p) in
def scaledCoordWeight (n : ℕ) (T : Finset ι) (v : CoordIndex dep) : ℕ := if v.1.1 ∈ T then p ^ (v.1.2 + (n - dep
    v.1.1)) else 0

omit [Fintype ι] in
theorem scaled_weight_eq_index_weight_mul {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : WittMultiIndex dep) :
    (Finsupp.weight (scaledCoordWeight p n T) a : ℝ) * p = indexWeight p (indicatorWeight2 T) a * (p : ℝ) ^ n := by
  simp only [Finsupp.weight_apply, index_weight_eq_sum_support, Finsupp.sum, Nat.cast_sum, Finset.sum_mul,
    smul_eq_mul, Nat.cast_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  have := (prime_cast_pos (p := p)).ne'
  have e : (p : ℝ) ^ n = p ^ (n - dep v.1.1) * p ^ dep v.1.1 := by
    rw [← pow_add, Nat.sub_add_cancel (hn _)]
  simp only [scaledCoordWeight, indicatorWeight2, coordWeight, e]
  split_ifs <;> push_cast <;> field_simp <;> ring
variable (p dep K) in
def weightFiltration (n : ℕ) (T : Finset ι) : WittAuxiliary.Filtration2 (CoordPolynomial K dep) := WittAuxiliary.weightFiltration2 K fun v => (scaledCoordWeight p n T v : ℤ)

variable (dep K) in
def vanishingFiltration (n : ℕ) (T : Finset ι) (y : CoordinateFamily p ι K) : WittAuxiliary.Filtration2 (CoordPolynomial K dep) where
  F x := ((WittAuxiliary.weightFiltration2 K fun v : CoordIndex dep => -(scaledCoordWeight p n T v : ℤ)).F x).comap (translateWitt dep K y : CoordPolynomial K dep →+*
    CoordPolynomial K dep).toAddMonoidHom
  one := by simpa using (WittAuxiliary.weightFiltration2 K fun v : CoordIndex dep => -(scaledCoordWeight p n T v : ℤ)).one
  mul := fun ha hb => by
    simpa using (WittAuxiliary.weightFiltration2 K fun v : CoordIndex dep => -(scaledCoordWeight p n T v : ℤ)).mul ha hb

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem witt_variables_coeff_eq_X (l : ι) {j : ℕ} (hj : j < dep l) :
    (wittVariables p dep K l).coeff j = X (⟨(l, j), hj⟩ : CoordIndex dep) := by
  simp [wittVariables, hj]; rfl
omit [Fact p.Prime] [Fintype ι] in
private theorem scaled_coord_weight_eq_mul (n : ℕ) (T : Finset ι) (l : ι) {j : ℕ} (hj : j < dep l) :
    (scaledCoordWeight p n T (⟨(l, j), hj⟩ : CoordIndex dep) : ℤ) = (if l ∈ T then (p : ℤ) ^ (n - dep l) else 0) * (p :
      ℤ) ^ j := by
  simp only [scaledCoordWeight]
  split_ifs <;> push_cast [pow_add] <;> ring
theorem genericWitt_degreeBound {n : ℕ} (T : Finset ι) (l : ι) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p dep K n T) (if l ∈ T then (p : ℤ) ^ (n - dep l) else 0) m (wittVariables p dep K l) :=
      by
  intro j _
  by_cases hj : j < dep l
  · rw [witt_variables_coeff_eq_X l hj, ← scaled_coord_weight_eq_mul n T l hj]; exact WittAuxiliary.X_mem_weightFiltration _ _
  · simp [wittVariables, hj]
omit [Fintype ι] [DecidableEq ι] in
private theorem translate_sub_const_coeff (y : CoordinateFamily p ι K) (l : ι) {j : ℕ} (hj : j < dep l) :
    translateWitt dep K y ((wittVariables p dep K l - CoordinateFamily.map (C : K →+* CoordPolynomial K dep) y l).coeff j) = X (⟨(l, j), hj⟩ : CoordIndex
      dep) := by
  have h1 : WittVector.truncate (dep l) (WittVector.map (translateWitt dep K y : CoordPolynomial K dep →+* CoordPolynomial K dep)
      (wittVariables p dep K l)) = WittVector.truncate (dep l)
        ((CoordinateFamily.map (C : K →+* CoordPolynomial K dep) y + wittVariables p dep K : CoordinateFamily p ι (CoordPolynomial K dep)) l) :=
    truncate_map_ev_genericWitt _ l
  have hc (c : K) : translateWitt dep K y (C c) = C c := (translateWitt dep K y).commutes c
  have h2 : WittVector.map (translateWitt dep K y : CoordPolynomial K dep →+* CoordPolynomial K dep) (CoordinateFamily.map (C : K →+* CoordPolynomial K dep) y l) =
      CoordinateFamily.map (C : K →+* CoordPolynomial K dep) y l := by
    ext; simp [CoordinateFamily.map, hc]
  have h3 : WittVector.truncate (dep l) (WittVector.map (translateWitt dep K y : CoordPolynomial K dep →+* CoordPolynomial K dep)
      (wittVariables p dep K l - CoordinateFamily.map (C : K →+* CoordPolynomial K dep) y l)) =
        WittVector.truncate (dep l) (wittVariables p dep K l) := by
    rw [map_sub, map_sub, h1, h2, Pi.add_apply, map_add, add_sub_cancel_left]
  have h4 := congrArg (fun w => w.coeff ⟨j, hj⟩) h3
  simp only [WittVector.coeff_truncate, WittVector.map_coeff, witt_variables_coeff_eq_X l hj] at h4
  exact h4
theorem sub_const_vanishing_degree_bound {n : ℕ} (T : Finset ι) (y : CoordinateFamily p ι K) (l : ι) {m : ℕ} (hm : m < dep l) :
    WittAuxiliary.HasWittDegreeBound (vanishingFiltration dep K n T y) (if l ∈ T then -(p : ℤ) ^ (n - dep l) else 0) m
      (wittVariables p dep K l - CoordinateFamily.map (C : K →+* CoordPolynomial K dep) y l) := by
  intro j hj
  refine AddSubgroup.mem_comap.2 ?_
  show translateWitt dep K y _ ∈ _
  rw [translate_sub_const_coeff y l (hj.trans_lt hm)]
  refine WittAuxiliary.mem_weightFiltration_iff.2 fun a ha => ?_
  rw [WittAuxiliary.WeightedBounds.eq_single_of_mem_support_X ha]
  refine (WittAuxiliary.WeightedBounds.weight_single_one _ _).trans_le ?_
  simp only [scaled_coord_weight_eq_mul]
  split_ifs <;> simp
theorem ev_mem_filtration_of_slot_bound {S : Type} [CommRing S] [Algebra K S] (Φ : WittAuxiliary.Filtration2 S) (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : CoordinateFamily p ι S} {g : ι → ℤ}
    (hz : ∀ l, ∀ j < dep l, (z l).coeff j ∈ Φ.F (g l * (p : ℤ) ^ j)) {x : ℤ}
    (hQ : ∀ a ∈ Q.support, ∑ l, g l * (slotDegree p a l : ℤ) ≤ x) : ev K dep z Q ∈ Φ.F x := by
  exact WittAuxiliary.Filtration2.aeval_mem_of_weight_le Φ hm hK (fun v : CoordIndex dep => g v.1.1 * (p : ℤ) ^ v.1.2) _ x Q
    (fun v _ => hz _ _ v.2) fun a ha => (weight_mul_pow_eq_sum_slot_degree g a).trans_le (hQ a ha)
end ring

section field
variable {K : Type} [Field K] [Finite ι] {N : ℝ}

theorem finite_bounded_weight_space (N : ℝ) : Module.Finite K (truncatedSpace p dep K N) := by
  have h : {a : WittMultiIndex dep | indexWeight p 1 a < N}.Finite := (finite_index_weight_le (p := p) N).subset
    (Set.setOf_subset_setOf.2 fun _ h => h.le)
  have := h.to_subtype
  change Module.Finite K (restrictSupport K {a : WittMultiIndex dep | indexWeight p 1 a < N})
  exact Module.Finite.of_basis (basisRestrictSupport K _)
instance (N : ℝ) : Module.Finite K (truncatedSpace p dep K N) := finite_bounded_weight_space N

variable (p dep K) in
def boundedCoannihilator (N : ℝ) (b : Submodule K (TruncatedDual p dep K N)) : Submodule K (CoordPolynomial K dep) :=
  b.dualCoannihilator.map (truncatedSpace p dep K N).subtype

theorem bounded_coannihilator_annihilator (M : Submodule K (CoordPolynomial K dep)) : boundedCoannihilator p dep K N (truncatedAnnihilator p dep K N M) = M ⊓ truncatedSpace p dep K N
    := by
  rw [boundedCoannihilator, truncatedAnnihilator, Subspace.dualAnnihilator_dualCoannihilator_eq, Submodule.map_comap_subtype,
    inf_comm]
theorem bounded_coannihilator_sup (a b : Submodule K (TruncatedDual p dep K N)) : boundedCoannihilator p dep K N (a ⊔ b) = boundedCoannihilator p dep K N a ⊓ boundedCoannihilator
    p dep K N b := by
  rw [boundedCoannihilator, Submodule.dualCoannihilator_sup_eq,
    Submodule.map_inf _ (Submodule.injective_subtype _)]
  rfl
private theorem dual_coannihilator_inf {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (a b : Submodule K (Module.Dual K V)) :
    (a ⊓ b).dualCoannihilator = a.dualCoannihilator ⊔ b.dualCoannihilator := by
  conv_lhs => rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := a),
    ← Subspace.dualCoannihilator_dualAnnihilator_eq (W := b)]
  rw [← Submodule.dualAnnihilator_sup_eq, Subspace.dualAnnihilator_dualCoannihilator_eq]
theorem bounded_coannihilator_inf (a b : Submodule K (TruncatedDual p dep K N)) : boundedCoannihilator p dep K N (a ⊓ b) = boundedCoannihilator p dep K N a ⊔ boundedCoannihilator
    p dep K N b := by
  rw [boundedCoannihilator, dual_coannihilator_inf, Submodule.map_sup]
  rfl
theorem le_iff_bounded_coannihilator_le {a b : Submodule K (TruncatedDual p dep K N)} : a ≤ b ↔ boundedCoannihilator p dep K N b ≤ boundedCoannihilator p dep K N a
    := by
  rw [boundedCoannihilator, boundedCoannihilator, Submodule.map_le_map_iff_of_injective (Submodule.injective_subtype _)]
  exact ⟨Submodule.dualCoannihilator_anti, fun h => by
    simpa [Subspace.dualCoannihilator_dualAnnihilator_eq] using Submodule.dualAnnihilator_anti h⟩
private theorem finite_bounded_coannihilator (b : Submodule K (TruncatedDual p dep K N)) : Module.Finite K (boundedCoannihilator p dep K N b) :=
    by
  exact Module.Finite.map _ _
private theorem finrank_add_bounded_coannihilator (b : Submodule K (TruncatedDual p dep K N)) :
    Module.finrank K b + Module.finrank K (boundedCoannihilator p dep K N b) = Module.finrank K (truncatedSpace p dep K N) := by
  rw [boundedCoannihilator, Submodule.finrank_map_subtype_eq,
    Subspace.finrank_add_finrank_dualCoannihilator_eq]
theorem finrank_add_le_sup_of_disjoint {a b : Submodule K (TruncatedDual p dep K N)} {M : Submodule K (CoordPolynomial K dep)} (hb : M ≤
    boundedCoannihilator p dep K N b)
    (ha : Disjoint M (boundedCoannihilator p dep K N a)) :
    Module.finrank K M + Module.finrank K b ≤ Module.finrank K ↥(a ⊔ b) := by
  have := finite_bounded_coannihilator a
  have := finite_bounded_coannihilator b
  have := Submodule.finiteDimensional_of_le hb
  have h1 := finrank_add_bounded_coannihilator b
  have h2 := finrank_add_bounded_coannihilator (a ⊔ b)
  rw [bounded_coannihilator_sup] at h2
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq M (boundedCoannihilator p dep K N a ⊓ boundedCoannihilator p dep K N b)
  have h4 := Submodule.finrank_mono (sup_le hb (inf_le_right : boundedCoannihilator p dep K N a ⊓ _ ≤ _))
  rw [(ha.mono_right inf_le_left).eq_bot, finrank_bot] at h3
  omega
private theorem exists_nat_weights_for_weight_gt [DecidableEq ι] (γ : ℝ) : ∃ (w : CoordIndex dep → ℕ) (s : ℕ),
    ∀ Q : CoordPolynomial K dep, Q ∈ weightAbove p dep K 1 γ ↔ WittAuxiliary.WeightedOrderAtLeast w s Q := by
  have := Fintype.ofFinite ι
  obtain ⟨M, hM⟩ := Finite.bddAbove_range dep
  refine ⟨scaledCoordWeight p M Finset.univ, (⌊γ * p ^ M / p⌋ + 1).toNat,
    fun Q => forall₂_congr fun a _ => ?_⟩
  have h := scaled_weight_eq_index_weight_mul (p := p) (fun l => hM ⟨l, rfl⟩) Finset.univ a
  rw [show indicatorWeight2 (Finset.univ : Finset ι) = 1 from
    funext fun l => if_pos (Finset.mem_univ l)] at h
  rw [Int.toNat_le, Int.add_one_le_iff, Int.floor_lt, Int.cast_natCast, div_lt_iff₀ prime_cast_pos,
    h]
  exact (mul_lt_mul_iff_left₀ (pow_pos prime_cast_pos M)).symm
theorem mem_vanishing_of_mul_of_ev_ne_zero [DecidableEq ι] {y : CoordinateFamily p ι K} {F Q : CoordPolynomial K dep} {γ : ℝ} (hF : ev K dep y F ≠ 0)
    (h : F * Q ∈ translatedWeightAbove dep K y 1 γ) : Q ∈ translatedWeightAbove dep K y 1 γ := by
  obtain ⟨w, s, hw⟩ := exists_nat_weights_for_weight_gt (p := p) (K := K) (dep := dep) γ
  rw [mem_vanishing_iff_translate, hw] at h ⊢
  rw [map_mul] at h
  refine WittAuxiliary.WeightedOrderAtLeast.of_const_mul_error h ?_
  rw [constantCoeff_eq, coeff_translate_witt, D_zero]
  exact hF
end field

end AuxiliaryTheory.CoordinateModels.WittPolynomials
