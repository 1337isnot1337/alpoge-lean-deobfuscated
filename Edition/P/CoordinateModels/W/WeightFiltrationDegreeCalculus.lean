/- Reading edition
Develops renaming, monomial weights, and membership lemmas for weight-bounded subspaces,
linking indicator weights with integer degree filtrations to bound evaluations and
translated monomials.
-/

module
public import P.CoordinateModels.W.WittWeightFiltrationsAndTruncatedDuality

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.SevenSlotEmbedding
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {depPrime : κ → ℕ} {K : Type} [CommRing K]

def mapCoordIndex (φ : κ → ι) (h : ∀ k, depPrime k = dep (φ k)) (v : CoordIndex depPrime) : CoordIndex dep :=
  ⟨(φ v.1.1, v.1.2), h v.1.1 ▸ v.2⟩

variable {φ : κ → ι} (h : ∀ k, depPrime k = dep (φ k))

omit [Fact p.Prime] in
theorem ev_genericWitt_eq_rename : ev K depPrime (fun k => wittVariables p dep K (φ k)) = rename (mapCoordIndex φ h) :=
  MvPolynomial.algHom_ext fun v => by rw [ev_X, rename_X]; exact dite_eq_left (h v.1.1 ▸ v.2)

theorem wittMap_rename_genericWitt (k : κ) :
    WittVector.map (rename (mapCoordIndex φ h) : CoordPolynomial K depPrime →ₐ[K] CoordPolynomial K dep).toRingHom (wittVariables p depPrime K k) =
      wittVariables p dep K (φ k) := by
  ext1 j
  simp only [WittVector.map_coeff, wittVariables, WittVector.coeff_mk]
  split_ifs with h1 h2 h2
  exacts [rename_X _ _, absurd (by rwa [h k] at h1) h2, absurd (by rwa [h k]) h1, map_zero _]

omit [Fact p.Prime] in
theorem indexWeight_mapDomain_reindex (ω : ι → ℝ) (a : WittMultiIndex depPrime) :
    indexWeight p ω (Finsupp.mapDomain (mapCoordIndex φ h) a) = indexWeight p (fun k => ω (φ k)) a := by
  induction a using Finsupp.induction_linear with
  | zero => rw [Finsupp.mapDomain_zero, indexWeight, indexWeight, map_zero, map_zero]
  | add a b ha hb => simp only [Finsupp.mapDomain_add, indexWeight, map_add] at ha hb ⊢; rw [ha, hb]
  | single v c =>
    rw [Finsupp.mapDomain_single, indexWeight, indexWeight, Finsupp.weight_single, Finsupp.weight_single]
    simp only [mapCoordIndex, coordWeight, h]

omit [Fact p.Prime] in
theorem rename_mem_weightedSubmodule {ω : ι → ℝ} {γ : ℝ} {Q : CoordPolynomial K depPrime} (hQ : Q ∈ weightAtMost p depPrime K (fun k => ω (φ k)) γ) :
    rename (mapCoordIndex φ h) Q ∈ weightAtMost p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  exact (indexWeight_mapDomain_reindex h ω b).trans_le (hQ (mem_support_iff.2 hb))

variable {ω : ι → ℝ} {γ γ' : ℝ} {Q : CoordPolynomial K dep}

omit [Fact p.Prime] in
theorem multiIndexWeight_single (v : CoordIndex dep) (k : ℕ) :
    indexWeight p ω (Finsupp.single v k) = k * (ω v.1.1 * coordWeight p v) := by
  simp only [indexWeight, Finsupp.weight_single, nsmul_eq_mul]

theorem X_pow_mem_weightedHomog (v : CoordIndex dep) (k : ℕ) :
    (X v ^ k : CoordPolynomial K dep) ∈ exactWeight p dep K ω (k * (ω v.1.1 * coordWeight p v)) := by
  classical
  rw [mem_exactWeight_iff, X_pow_eq_monomial]
  exact fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha), multiIndexWeight_single]

theorem exactWeight_implies_upper_bound (hQ : Q ∈ exactWeight p dep K ω γ) : Q ∈ weightAtMost p dep K ω γ :=
  mem_weightAtMost_iff.2 fun a ha => le_of_eq (mem_exactWeight_iff.1 hQ a ha)

theorem mem_weightAtLeast_of_exact (hQ : Q ∈ exactWeight p dep K ω γ) : Q ∈ weightAtLeast p dep K ω γ :=
  mem_weightedDegGeOne.2 fun a ha => ge_of_eq (mem_exactWeight_iff.1 hQ a ha)

theorem mem_weightAbove_of_atLeast (hQ : Q ∈ weightAtLeast p dep K ω γ) (hγ : γ' < γ) : Q ∈ weightAbove p dep K ω γ' :=
  mem_weight_gt_iff.2 fun a ha => lt_of_lt_of_le hγ (mem_weightedDegGeOne.1 hQ a ha)

theorem mem_weightBelow_of_atMost (hQ : Q ∈ weightAtMost p dep K ω γ) (hγ : γ < γ') : Q ∈ weightBelow p dep K ω γ' :=
  mem_weight_lt_iff.2 fun a ha => lt_of_le_of_lt (mem_weightAtMost_iff.1 hQ a ha) hγ

theorem mul_mem_weightAbove (hω : ∀ l, 0 ≤ ω l) (hQ : Q ∈ weightAbove p dep K ω γ) (R : CoordPolynomial K dep) :
    Q * R ∈ weightAbove p dep K ω γ := by
  simpa only [add_zero] using mul_mem_weight_gt_of_gt_ge hQ (R := R) (mem_weightedDegGeOne.2 fun a _ => indexWeight_nonneg hω a)

theorem mem_weightBelow_of_X_pow_mul {v : CoordIndex dep} {k : ℕ} (hQ : X v ^ k * Q ∈ weightBelow p dep K ω γ) :
    Q ∈ weightBelow p dep K ω (γ - k * (ω v.1.1 * coordWeight p v)) := by
  refine mem_weight_lt_iff.2 fun a ha => ?_
  have hm : Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
    rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.1 ha
  have := mem_weight_lt_iff.1 hQ _ hm
  rw [multiIndexWeight_add, multiIndexWeight_single] at this
  linarith

theorem exists_X_pow_mul_of_support_le {σ : Type} {A : MvPolynomial σ K} {v : σ} {k : ℕ}
    (hA : ∀ a ∈ A.support, k ≤ a v) : X v ^ k ∣ A := by
  rw [A.as_sum, X_pow_eq_monomial]
  exact Finset.dvd_sum fun a ha =>
    monomial_dvd_monomial.2 ⟨Or.inr (Finsupp.single_le_iff.2 (hA a ha)), one_dvd _⟩

theorem indicatorWeight_nonneg [DecidableEq ι] (T : Finset ι) (l : ι) : 0 ≤ indicatorWeight2 T l :=
  ite_nonneg zero_le_one le_rfl

theorem indicatorWeight_univ [Fintype ι] [DecidableEq ι] : indicatorWeight2 (Finset.univ : Finset ι) = 1 :=
  funext fun l => ite_eq_left (Finset.mem_univ l)

variable [DecidableEq ι] {n : ℕ} {T : Finset ι}

private theorem prime_cast_pos2 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos

private theorem indexWeight_indicator_eq_scaled (hn : ∀ l, dep l ≤ n) (a : WittMultiIndex dep) :
    indexWeight p (indicatorWeight2 T) a = (Finsupp.weight (scaledCoordWeight p n T) a : ℝ) * p / (p : ℝ) ^ n := by
  rw [eq_div_iff (pow_pos prime_cast_pos2 n).ne', scaled_weight_eq_index_weight_mul hn]

omit [Fact p.Prime] in
theorem filtration_mono : Monotone (weightFiltration p dep K n T).F := WittAuxiliary.weightFiltration_monotone _

omit [Fact p.Prime] in
theorem algebraMap_mem_weightFiltration_zero (c : K) : algebraMap K (CoordPolynomial K dep) c ∈ (weightFiltration p dep K n T).F 0 :=
  WittAuxiliary.C_mem_weightFiltration _ c

theorem translateFiltration_monotone (y : CoordinateFamily p ι K) : Monotone (vanishingFiltration dep K n T y).F :=
  fun _ _ hx _ hQ => WittAuxiliary.weightFiltration_monotone (R := K) (fun v : CoordIndex dep => -(scaledCoordWeight p n T v : ℤ)) hx hQ

theorem algebraMap_mem_translateFiltration_zero (y : CoordinateFamily p ι K) (c : K) : algebraMap K (CoordPolynomial K dep) c ∈ (vanishingFiltration dep K n T y).F 0 := by
  change translateWitt dep K y (algebraMap K (CoordPolynomial K dep) c) ∈
    (WittAuxiliary.weightFiltration2 K fun v : CoordIndex dep => -(scaledCoordWeight p n T v : ℤ)).F 0
  rw [AlgHom.commutes]
  exact WittAuxiliary.C_mem_weightFiltration _ c

theorem mem_weightAtMost_of_filtration (hn : ∀ l, dep l ≤ n) {x : ℤ} (hQ : Q ∈ (weightFiltration p dep K n T).F x) :
    Q ∈ weightAtMost p dep K (indicatorWeight2 T) (x * p / (p : ℝ) ^ n) := by
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  have h1 := WittAuxiliary.mem_weightFiltration_iff.1 hQ a ha
  rw [WittAuxiliary.weight_nat_cast] at h1
  rw [indexWeight_indicator_eq_scaled hn, div_le_div_iff_of_pos_right (pow_pos prime_cast_pos2 n)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (Nat.cast_nonneg p)

theorem translate_mem_weightAtLeast_of_filtration (hn : ∀ l, dep l ≤ n) {y : CoordinateFamily p ι K} {s : ℕ}
    (hQ : Q ∈ (vanishingFiltration dep K n T y).F (-s)) :
    translateWitt dep K y Q ∈ weightAtLeast p dep K (indicatorWeight2 T) (s * p / (p : ℝ) ^ n) := by
  refine mem_weightedDegGeOne.2 fun a ha => ?_
  have h1 : s ≤ Finsupp.weight (scaledCoordWeight p n T) a := WittAuxiliary.mem_negWeightFiltration_iff_order.1 hQ a ha
  rw [indexWeight_indicator_eq_scaled hn, div_le_div_iff_of_pos_right (pow_pos prime_cast_pos2 n)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (Nat.cast_nonneg p)

variable [Fintype ι] [Fintype κ] [DecidableEq κ] {m : ℕ}

theorem indexWeight_constantDepth (a : WittMultiIndex fun _ : κ => m + 1) :
    indexWeight p 1 a = (∑ l, slotDegree p a l : ℕ) * p / (p : ℝ) ^ (m + 1) := by
  simp only [indexWeight_eq_sum, Pi.one_apply, one_mul, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]

theorem ev_mem_degreeSubmodule (hn : ∀ l, dep l ≤ m + 1) {c : ℕ} {z : CoordinateFamily p κ (CoordPolynomial K dep)}
    (hz : ∀ l, WittAuxiliary.HasWittDegreeBound (weightFiltration p dep K (m + 1) Finset.univ) c m (z l)) {A : CoordPolynomial K fun _ : κ => m + 1}
    (hA : A ∈ weightAtMost p _ K 1 γ) : ev K _ z A ∈ weightAtMost p dep K 1 (c * γ) := by
  have hPowPos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos prime_cast_pos2 m
  have key : ∀ a ∈ A.support, ((∑ l, slotDegree p a l : ℕ) : ℝ) ≤ γ * (p : ℝ) ^ m := fun a ha => by
    have h := mem_weightAtMost_iff.1 hA a ha
    rwa [indexWeight_constantDepth, pow_succ, mul_div_mul_right _ _ prime_cast_pos2.ne', div_le_iff₀ hPowPos] at h
  have h1 := ev_mem_filtration_of_slot_bound (Q := A) (weightFiltration p dep K (m + 1) Finset.univ) filtration_mono algebraMap_mem_weightFiltration_zero (z := z)
    (g := fun _ => (c : ℤ)) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊c * γ * (p : ℝ) ^ m⌋) fun a ha => by
      rw [Int.le_floor]
      push_cast
      rw [← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast key a ha) (Nat.cast_nonneg c)
  have h2 := mem_weightAtMost_of_filtration hn h1
  rw [indicatorWeight_univ] at h2
  refine mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h2 a ha).trans ?_
  rw [pow_succ, mul_div_mul_right _ _ prime_cast_pos2.ne', div_le_iff₀ hPowPos]
  exact Int.floor_le _

omit [Fintype ι] in
theorem translate_ev_monomial_mem_weightAtLeast (hn : ∀ l, dep l ≤ m + 1) {y : CoordinateFamily p ι K} {η : CoordinateFamily p κ (CoordPolynomial K dep)}
    (hη : ∀ l, WittAuxiliary.HasWittDegreeBound (vanishingFiltration dep K (m + 1) T y) (-1) m (η l)) (I : WittMultiIndex fun _ : κ => m + 1) :
    translateWitt dep K y (ev K _ η (monomial I 1)) ∈ weightAtLeast p dep K (indicatorWeight2 T) (indexWeight p 1 I) := by
  classical
  rw [indexWeight_constantDepth]
  refine translate_mem_weightAtLeast_of_filtration hn (ev_mem_filtration_of_slot_bound _ (translateFiltration_monotone y) (algebraMap_mem_translateFiltration_zero y) (g := fun _ => -1)
    (fun l j hj => hη l j (Nat.lt_succ_iff.1 hj)) fun a ha => ?_)
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha)
  simp

end AuxiliaryTheory.CoordinateModels.WittPolynomials.SevenSlotEmbedding
