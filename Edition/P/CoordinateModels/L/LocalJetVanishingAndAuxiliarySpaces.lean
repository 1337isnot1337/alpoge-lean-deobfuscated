/- Reading edition
Defines local jet vanishing spaces, bounded auxiliary polynomial submodules, and their
product spans on two-slot Witt polynomials, proving multiplicative closure,
differential-operator stability, total weight bounds, and existence of nonzero
exact-weight elements.
-/

module
public import P.CoordinateModels.W.WittWeightFiltrationsAndTruncatedDuality
public import P.CoordinateModels.P.PrimeLatticeDistanceConstraintsPart2

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

abbrev constantDepth (d n : ℕ) : Fin d → ℕ := fun _ => n

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def localJetTuple (v : Fin 3) (e : ℕ) : CoordinateFamily p (Fin 2) (CoordPolynomial K (constantDepth 3 (m + 1))) :=
  ![sig v e (wittVariables p (constantDepth 3 (m + 1)) K) 0, sig v e (wittVariables p (constantDepth 3 (m + 1)) K) 1]

def parameterCoord : CoordIndex (constantDepth 3 (m + 1)) := ⟨(1, 0), Nat.succ_pos m⟩

def supportLowerBound (s : ℝ) : Submodule K (CoordPolynomial K (constantDepth 3 (m + 1))) :=
  restrictSupport K {a | s ≤ (a (parameterCoord m) : ℝ) / (p : ℝ) ^ m}

def vanishingConditions (v : Fin 3) (e : ℕ) (g : ℝ) : Submodule K (CoordPolynomial K (constantDepth 2 (m + 1))) :=
  ⨅ I : WittMultiIndex (constantDepth 2 (m + 1)), (supportLowerBound p K m (g - (e + m + 1) * indexWeight p 1 I)).comap
    ((ev K _ (localJetTuple p K m v e)).toLinearMap ∘ₗ D p K I)

def hasSizeBound (r : ℕ) (l T s : ℝ) : Submodule K (CoordPolynomial K (constantDepth 2 (m + 1))) :=
  (⨅ i : Fin 2, weightAtMost p _ K (indicatorWeight2 {i}) (T * (l + s))) ⊓
    ⨅ (v : Fin 3) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), vanishingConditions p K m v e (T * ((e - 1) * l - s * e))

def auxiliaryProductSpace (r : ℕ) (l T s δ : ℝ) : Submodule K (CoordPolynomial K (constantDepth 2 (m + 1))) :=
  Submodule.span K {x | ∃ P ∈ hasSizeBound p K m r l T s, ∃ A ∈ weightAtMost p _ K 1 δ, x = P * A}

variable {p K m} {r : ℕ} {l T T' s s' δ δ' : ℝ} {P P' : CoordPolynomial K (constantDepth 2 (m + 1))}

theorem mem_vanishingConditions_iff {v : Fin 3} {e : ℕ} {g : ℝ} : P ∈ vanishingConditions p K m v e g ↔
    ∀ I, ev K _ (localJetTuple p K m v e) (D p K I P) ∈ supportLowerBound p K m (g - (e + m + 1) * indexWeight p 1 I) := by
  simp only [vanishingConditions, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp,
    Function.comp_apply, AlgHom.toLinearMap_apply]

theorem mem_auxiliary_space_iff : P ∈ hasSizeBound p K m r l T s ↔ (∀ i : Fin 2, P ∈ weightAtMost p _ K (indicatorWeight2 {i}) (T * (l + s))) ∧
    ∀ (v : Fin 3) (e : ℕ), 1 ≤ e → e ≤ r → P ∈ vanishingConditions p K m v e (T * ((e - 1) * l - s * e)) := by
  simp only [hasSizeBound, Submodule.mem_inf, Submodule.mem_iInf]

omit [Fact p.Prime] in
private theorem mem_middle_order_ge_iff {Q : CoordPolynomial K (constantDepth 3 (m + 1))} :
    Q ∈ supportLowerBound p K m s ↔ ∀ a ∈ Q.support, s ≤ (a (parameterCoord m) : ℝ) / (p : ℝ) ^ m := Iff.rfl

omit [Fact p.Prime] in
private theorem mem_middle_order_ge_of_le {Q : CoordPolynomial K (constantDepth 3 (m + 1))} (h : Q ∈ supportLowerBound p K m s) (hs : s' ≤ s) :
    Q ∈ supportLowerBound p K m s' :=
  mem_middle_order_ge_iff.2 fun a ha => hs.trans (mem_middle_order_ge_iff.1 h a ha)

omit [Fact p.Prime] in
private theorem mem_middle_order_ge_of_nonpos (Q : CoordPolynomial K (constantDepth 3 (m + 1))) (hs : s ≤ 0) : Q ∈ supportLowerBound p K m s :=
  mem_middle_order_ge_iff.2 fun _ _ => hs.trans (by positivity)

omit [Fact p.Prime] in
private theorem mul_mem_middle_order_ge {Q R : CoordPolynomial K (constantDepth 3 (m + 1))} (h : Q ∈ supportLowerBound p K m s)
    (h' : R ∈ supportLowerBound p K m s') : Q * R ∈ supportLowerBound p K m (s + s') := by
  refine mem_middle_order_ge_iff.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := exists_add_of_mem_mul_support ha
  rw [Finsupp.add_apply, Nat.cast_add, add_div]
  exact add_le_add (mem_middle_order_ge_iff.1 h b hb) (mem_middle_order_ge_iff.1 h' c hc)

private theorem mem_weight_le_of_le {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : CoordPolynomial K dep}
    (h : Q ∈ weightAtMost p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ weightAtMost p dep K ω γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h a ha).trans hγ

private theorem one_mem_weight_le_zero {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} :
    (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K ω 0 := by
  simpa using pow_mem_weight_le (Submodule.zero_mem (weightAtMost p dep K ω 0)) 0

private theorem unit_index_weight_nonneg {ι : Type} {dep : ι → ℕ} (a : WittMultiIndex dep) : 0 ≤ indexWeight p 1 a :=
  indexWeight_nonneg (fun _ => by norm_num) a

private theorem mem_local_jet_space_of_le {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ vanishingConditions p K m v e g)
    (hg : g' ≤ g) : P ∈ vanishingConditions p K m v e g' :=
  mem_vanishingConditions_iff.2 fun I => mem_middle_order_ge_of_le (mem_vanishingConditions_iff.1 h I) (sub_le_sub_right hg _)

private theorem mem_local_jet_space_zero (v : Fin 3) (e : ℕ) (P : CoordPolynomial K (constantDepth 2 (m + 1))) :
    P ∈ vanishingConditions p K m v e 0 :=
  mem_vanishingConditions_iff.2 fun I => mem_middle_order_ge_of_nonpos _ (sub_nonpos.2 (mul_nonneg (by positivity)
    (unit_index_weight_nonneg I)))

theorem mul_mem_local_jet_space {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ vanishingConditions p K m v e g)
    (h' : P' ∈ vanishingConditions p K m v e g') : P * P' ∈ vanishingConditions p K m v e (g + g') := by
  classical
  refine mem_vanishingConditions_iff.2 fun I => ?_
  rw [diff_mul, map_sum]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [map_mul]
  refine mem_middle_order_ge_of_le (mul_mem_middle_order_ge (mem_vanishingConditions_iff.1 h q.1) (mem_vanishingConditions_iff.1 h' q.2)) (le_of_eq ?_)
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, multiIndexWeight_add]
  ring

theorem derivative_vanishingConditions {v : Fin 3} {e : ℕ} {g : ℝ} (h : P ∈ vanishingConditions p K m v e g)
    (I : WittMultiIndex (constantDepth 2 (m + 1))) : D p K I P ∈ vanishingConditions p K m v e (g - (e + m + 1) * indexWeight p 1 I) := by
  classical
  refine mem_vanishingConditions_iff.2 fun J => ?_
  have hJI : D p K J (D p K I P) = (D p K J * D p K I) P := rfl
  rw [hJI, diff_mul_diff_eq_sum, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ (mem_middle_order_ge_of_le (mem_vanishingConditions_iff.1 h L) (le_of_eq ?_))
  have hSlotDegreeAdd : slotDegree p (J + I) = slotDegree p J + slotDegree p I :=
    funext fun i => by simp only [slotDegree, Pi.add_apply, map_add]
  have hSlotValueEq : indexWeight p 1 L = indexWeight p 1 (J + I) := by
    rw [indexWeight_eq_sum, indexWeight_eq_sum 1 (J + I), (Set.Finite.mem_toFinset _).1 hL, hSlotDegreeAdd]
  rw [hSlotValueEq, multiIndexWeight_add]
  ring

theorem one_mem_auxiliary_space_zero : (1 : CoordPolynomial K (constantDepth 2 (m + 1))) ∈ hasSizeBound p K m r l 0 s := by
  refine mem_auxiliary_space_iff.2 ⟨fun _ => mem_weight_le_of_le one_mem_weight_le_zero (by simp), fun v e _ _ => ?_⟩
  rw [zero_mul]; exact mem_local_jet_space_zero v e 1

theorem mul_mem_auxiliary_space (h : P ∈ hasSizeBound p K m r l T s) (h' : P' ∈ hasSizeBound p K m r l T' s) :
    P * P' ∈ hasSizeBound p K m r l (T + T') s := by
  obtain ⟨hd, hWitness⟩ := mem_auxiliary_space_iff.1 h
  obtain ⟨hd', hv'⟩ := mem_auxiliary_space_iff.1 h'
  refine mem_auxiliary_space_iff.2 ⟨fun i => ?_, fun v e h1 h2 => ?_⟩
  · rw [add_mul]; exact mul_mem_weightAtMost (hd i) (hd' i)
  · rw [add_mul]; exact mul_mem_local_jet_space (hWitness v e h1 h2) (hv' v e h1 h2)

theorem diff_mem_auxiliary_space (h : P ∈ hasSizeBound p K m r l T s) {I : WittMultiIndex (constantDepth 2 (m + 1))}
    (hI : 2 * (m + 1) * indexWeight p 1 I ≤ T) : D p K I P ∈ hasSizeBound p K m r l T (s + 1) := by
  obtain ⟨hd, hWitness⟩ := mem_auxiliary_space_iff.1 h
  have hIndexBound := unit_index_weight_nonneg (p := p) I
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hTNonneg : 0 ≤ T := le_trans (mul_nonneg (by positivity) hIndexBound) hI
  refine mem_auxiliary_space_iff.2 ⟨fun i => mem_weight_le_of_le (deriv_mem_weightedDegLe I (hd i)) ?_, fun v e h1 h2 =>
    mem_local_jet_space_of_le (derivative_vanishingConditions (hWitness v e h1 h2) I) ?_⟩
  · have : 0 ≤ indexWeight p (indicatorWeight2 {i}) I := indexWeight_nonneg (fun _ => by unfold indicatorWeight2; split_ifs <;> norm_num) I
    nlinarith
  · have he : (1 : ℝ) ≤ e := Nat.one_le_cast.2 h1
    have he0 : (0 : ℝ) ≤ e := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 hI) he0, mul_nonneg (mul_nonneg hIndexBound (sub_nonneg.2 he)) hm0,
      mul_nonneg hIndexBound (sub_nonneg.2 he), mul_nonneg (mul_nonneg hIndexBound he0) hm0]

theorem auxiliary_space_le_of_scale_gap (hl : 0 ≤ l) (hs : 0 ≤ s) (h0 : 0 ≤ T') (hT : T' ≤ T) (hd : (T - T') * l ≤ T) :
    hasSizeBound p K m r l T' s ≤ hasSizeBound p K m r l T (s + 1) := by
  intro Q hQ
  obtain ⟨hIndexCond, hVanishingCond⟩ := mem_auxiliary_space_iff.1 hQ
  refine mem_auxiliary_space_iff.2 ⟨fun i => mem_weight_le_of_le (hIndexCond i) ?_, fun v e h1 h2 => mem_local_jet_space_of_le (hVanishingCond v e h1 h2) ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right hT (add_nonneg hl hs)]
  · have he : (1 : ℝ) ≤ e := Nat.one_le_cast.2 h1
    nlinarith [mul_le_mul_of_nonneg_right hd (sub_nonneg.2 he),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hT) hs) (by linarith : (0 : ℝ) ≤ e)]

private theorem index_weight_one_eq_add_indicators (a : WittMultiIndex (constantDepth 2 (m + 1))) :
    indexWeight p 1 a = indexWeight p (indicatorWeight2 {0}) a + indexWeight p (indicatorWeight2 {1}) a := by
  simp [indexWeight_eq_sum, Fin.sum_univ_two, indicatorWeight2]

theorem auxiliary_space_le_weight_le : hasSizeBound p K m r l T s ≤ weightAtMost p _ K 1 (2 * (T * (l + s))) := by
  intro Q hQ
  have hd := (mem_auxiliary_space_iff.1 hQ).1
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  have h0 := mem_weightAtMost_iff.1 (hd 0) a ha
  have h1 := mem_weightAtMost_iff.1 (hd 1) a ha
  rw [index_weight_one_eq_add_indicators a]
  linarith

variable (p m) in
private def outerSlotWeight (v : CoordIndex (constantDepth 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem slot_filtration_bound (σ : ℤ) (t : Fin 3) :
    WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K fun v => σ * outerSlotWeight p m v) (if t = 1 then 0 else σ) m
      (wittVariables p (constantDepth 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < constantDepth 3 (m + 1) t := Nat.lt_succ_of_le hj
  have hc : (wittVariables p (constantDepth 3 (m + 1)) K t).coeff j = X (⟨(t, j), hj'⟩ : CoordIndex (constantDepth 3 (m + 1))) := by
    simp [wittVariables, hj]
    rfl
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * outerSlotWeight p m ⟨(t, j), hj'⟩ := by
    by_cases ht : t = 1 <;> simp [outerSlotWeight, ht]
  rw [hc, hw]
  exact WittAuxiliary.X_mem_weightFiltration _ _

private theorem coordinate_filtration_bound (σ : ℤ) (v : Fin 3) (e : ℕ) (i : Fin 2) :
    WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K fun v => σ * outerSlotWeight p m v) σ m (localJetTuple p K m v e i) := by
  have h0 : WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K fun v => σ * outerSlotWeight p m v) σ m (wittVariables p (constantDepth 3 (m + 1)) K 0) :=
    (slot_filtration_bound σ 0).of_eq2 (by simp)
  have h1 : WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K fun v => σ * outerSlotWeight p m v) 0 m (wittVariables p (constantDepth 3 (m + 1)) K 1) :=
    (slot_filtration_bound σ 1).of_eq2 (by simp)
  have h2 : WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K fun v => σ * outerSlotWeight p m v) σ m (wittVariables p (constantDepth 3 (m + 1)) K 2) :=
    (slot_filtration_bound σ 2).of_eq2 (by simp)
  have hw : WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K fun v => σ * outerSlotWeight p m v) σ m
      (wittVariables p (constantDepth 3 (m + 1)) K 1 ^ e * wittVariables p (constantDepth 3 (m + 1)) K 2) :=
    ((h1.pow e).mul h2).of_eq2 (by ring)
  have hd : WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K fun v => σ * outerSlotWeight p m v) σ m
      (wittVariables p (constantDepth 3 (m + 1)) K 1 ^ e * wittVariables p (constantDepth 3 (m + 1)) K 2 -
        wittVariables p (constantDepth 3 (m + 1)) K 0) := by
    rw [sub_eq_add_neg]
    exact hw.add h0.neg2
  fin_cases v <;> fin_cases i <;> simp [localJetTuple, sig] <;> first | exact hw | exact h0 | exact hd

private theorem eval_monomial_outer_weight {v : Fin 3} {e : ℕ} {a : WittMultiIndex (constantDepth 2 (m + 1))} {c : K}
    {b : WittMultiIndex (constantDepth 3 (m + 1))} (hb : b ∈ (ev K _ (localJetTuple p K m v e) (monomial a c)).support) :
    Finsupp.weight (outerSlotWeight p m) b = ∑ i, (slotDegree p a i : ℤ) := by
  have key : ∀ σ : ℤ, Finsupp.weight (fun v => σ * outerSlotWeight p m v) b ≤ σ * ∑ i, (slotDegree p a i : ℤ) := by
    intro σ
    refine WittAuxiliary.mem_weightFiltration_iff.1 (ev_mem_filtration_of_slot_bound (Q := monomial a c) (WittAuxiliary.weightFiltration2 K fun v => σ * outerSlotWeight p m v)
      (WittAuxiliary.weightFiltration_monotone _) (fun c => ?_) (z := localJetTuple p K m v e) (g := fun _ => σ)
      (fun i j hj => coordinate_filtration_bound σ v e i j (Nat.le_of_lt_succ hj)) ?_) b hb
    · rw [MvPolynomial.algebraMap_eq]
      exact WittAuxiliary.C_mem_weightFiltration _ c
    · intro a' ha'
      obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha')
      exact le_of_eq (Finset.mul_sum _ _ _).symm
  have hWeightScale : ∀ σ : ℤ, Finsupp.weight (fun v => σ * outerSlotWeight p m v) b =
      σ * Finsupp.weight (outerSlotWeight p m) b := by
    intro σ
    simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h1 := key 1
  have h2 := key (-1)
  rw [hWeightScale] at h1 h2
  linarith

private theorem weight_of_mem_jet_diff_support {v : Fin 3} {e : ℕ} {I : WittMultiIndex (constantDepth 2 (m + 1))}
    {b : WittMultiIndex (constantDepth 3 (m + 1))} (hb : b ∈ (ev K _ (localJetTuple p K m v e) (D p K I P)).support) :
    ∃ a ∈ P.support, indexWeight p 1 a =
      (Finsupp.weight (outerSlotWeight p m) b : ℤ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) + indexWeight p 1 I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, hAuxA⟩ := slot_degree_of_mem_diff_support ha'
  refine ⟨a, ha, ?_⟩
  rw [eval_monomial_outer_weight hb', indexWeight_eq_sum, indexWeight_eq_sum 1 I, hAuxA]
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.one_apply, one_mul, constantDepth]
  push_cast
  ring

private theorem homogeneous_part_mem_local_jet_space {v : Fin 3} {e : ℕ} {g γ : ℝ} (h : P + P' ∈ vanishingConditions p K m v e g)
    (hP : ∀ a ∈ P.support, indexWeight p 1 a = γ) (hP' : ∀ a ∈ P'.support, indexWeight p 1 a ≠ γ) :
    P ∈ vanishingConditions p K m v e g := by
  refine mem_vanishingConditions_iff.2 fun I => mem_middle_order_ge_iff.2 fun b hb => ?_
  refine mem_middle_order_ge_iff.1 (mem_vanishingConditions_iff.1 h I) b ?_
  have h0 : (ev K _ (localJetTuple p K m v e) (D p K I P')).coeff b = 0 := by
    by_contra hNonzero
    obtain ⟨a', ha', e'⟩ := weight_of_mem_jet_diff_support (mem_support_iff.2 hNonzero)
    obtain ⟨a, ha, e⟩ := weight_of_mem_jet_diff_support hb
    exact hP' a' ha' (e'.trans (e.symm.trans (hP a ha)))
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h0,
    add_zero]
  exact mem_support_iff.1 hb

theorem exists_nonzero_homogeneous_auxiliary (h : P ∈ hasSizeBound p K m r l T s) (h0 : P ≠ 0) :
    ∃ P₁ γ, P₁ ≠ 0 ∧ P₁ ∈ hasSizeBound p K m r l T s ∧ P₁ ∈ exactWeight p _ K 1 γ := by
  classical
  obtain ⟨a₀, ha₀⟩ := ne_zero_iff.1 h0
  set P₁ := weightedHomogeneousComponent
    (fun v : CoordIndex (constantDepth 2 (m + 1)) => (1 : Fin 2 → ℝ) v.1.1 * coordWeight p v) (indexWeight p 1 a₀) P
  have c1 : ∀ a, indexWeight p 1 a = indexWeight p 1 a₀ → P₁.coeff a = P.coeff a := fun a ha =>
    (coeff_weightedHomogeneousComponent _ _ _).trans (ite_eq_left ha)
  have c2 : ∀ a, indexWeight p 1 a ≠ indexWeight p 1 a₀ → P₁.coeff a = 0 := fun a ha =>
    (coeff_weightedHomogeneousComponent _ _ _).trans (ite_eq_right ha)
  have s1 : ∀ a ∈ P₁.support, indexWeight p 1 a = indexWeight p 1 a₀ ∧ a ∈ P.support := by
    intro a ha
    have hNonzero := mem_support_iff.1 ha
    by_cases hd : indexWeight p 1 a = indexWeight p 1 a₀
    · exact ⟨hd, mem_support_iff.2 (c1 a hd ▸ hNonzero)⟩
    · exact absurd (c2 a hd) hNonzero
  have s2 : ∀ a ∈ (P - P₁).support, indexWeight p 1 a ≠ indexWeight p 1 a₀ := by
    intro a ha hd
    rw [mem_support_iff, MvPolynomial.coeff_sub, c1 a hd, sub_self] at ha
    exact ha rfl
  obtain ⟨hd, hWitness⟩ := mem_auxiliary_space_iff.1 h
  have hsum : P₁ + (P - P₁) = P := by ring
  refine ⟨P₁, indexWeight p 1 a₀, ne_zero_iff.2 ⟨a₀, by rwa [c1 a₀ rfl]⟩, mem_auxiliary_space_iff.2 ⟨fun i =>
    mem_weightAtMost_iff.2 fun a ha => mem_weightAtMost_iff.1 (hd i) a (s1 a ha).2, fun v e h1 h2 =>
    homogeneous_part_mem_local_jet_space (by rw [hsum]; exact hWitness v e h1 h2) (fun a ha => (s1 a ha).1) s2⟩,
    mem_exactWeight_iff.2 fun a ha => (s1 a ha).1⟩

theorem mul_mem_auxiliary_product_space (h : P ∈ auxiliaryProductSpace p K m r l T s δ) (h' : P' ∈ auxiliaryProductSpace p K m r l T' s δ') :
    P * P' ∈ auxiliaryProductSpace p K m r l (T + T') s (δ + δ') := by
  have hmem := Submodule.mul_mem_mul h h'
  rw [auxiliaryProductSpace, auxiliaryProductSpace, Submodule.span_mul_span] at hmem
  refine Submodule.span_mono ?_ hmem
  rintro _ ⟨_, ⟨P₁, h₁, A₁, hA₁, rfl⟩, _, ⟨P₂, h₂, A₂, hA₂, rfl⟩, rfl⟩
  exact ⟨P₁ * P₂, mul_mem_auxiliary_space h₁ h₂, A₁ * A₂, mul_mem_weightAtMost hA₁ hA₂, by ring⟩

theorem pow_mem_auxiliary_product_space (h : P ∈ auxiliaryProductSpace p K m r l T s δ) (k : ℕ) :
    P ^ k ∈ auxiliaryProductSpace p K m r l (k * T) s (k * δ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul]
    exact Submodule.subset_span ⟨1, one_mem_auxiliary_space_zero, 1, one_mem_weight_le_zero, (mul_one 1).symm⟩
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul, add_one_mul]
    exact mul_mem_auxiliary_product_space ih h

theorem auxiliary_product_space_mono (h : hasSizeBound p K m r l T s ≤ hasSizeBound p K m r l T' s') (hδ : δ ≤ δ') :
    auxiliaryProductSpace p K m r l T s δ ≤ auxiliaryProductSpace p K m r l T' s' δ' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨P₁, h₁, A, hA, rfl⟩
  exact ⟨P₁, h h₁, A, mem_weight_le_of_le hA hδ, rfl⟩

end AuxiliaryTheory.CoordinateModels.WittPolynomials
