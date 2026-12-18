/- Reading edition
Proves shearInverse (shearForward Q) = Q and evaluates shearInverse on variables
via relationWittTuple. For 2 ≤ r, bounds uniform weight of shearInverse by 6r^4 x
from x and of shearForward by x + 6r^4 y, preserving {prodA, prodB}-weight y ≥ 0.
-/

import P.ExplicitBounds.A.AlgebraicStepDefinitions
import P.ExplicitBounds.W.WittPolynomialWeightFiltration
import P.CoordinateModels.R.ReindexingAndWeightFiltrations
import P.CoordinateModels.W.WittAdditionPullbackVariables
import P.ExplicitBounds.A.ArithmeticRelationPolynomialBounds

section

noncomputable section

namespace ArithBounds.AlgebraicStep

open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithBounds.WittPolynomials
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

section Preliminaries7

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittAuxiliary.Filtration2 S} {m : ℕ}

private theorem has_witt_degree_bound_int_cast2 (c : ℤ) : WittAuxiliary.HasWittDegreeBound Φ 0 m (c : WittVector p S) := by
  induction c using Int.induction_on with
  | zero => simpa using WittAuxiliary.HasWittDegreeBound.zero_wittVector
  | succ i ih => push_cast; exact ih.add WittAuxiliary.HasWittDegreeBound.one2
  | pred i ih => simpa [sub_eq_add_neg] using ih.add WittAuxiliary.HasWittDegreeBound.one2.neg2

private theorem hasWittDegreeBound_prod {ι : Type} (t : Finset ι) {c : ι → WittVector p S} {γ : ι → ℤ}
    (h : ∀ i ∈ t, WittAuxiliary.HasWittDegreeBound Φ (γ i) m (c i)) : WittAuxiliary.HasWittDegreeBound Φ (∑ i ∈ t, γ i) m (∏ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using WittAuxiliary.HasWittDegreeBound.one2
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

private theorem has_witt_degree_bound_aeval_int (hm : Monotone Φ.F) {σ : Type} {U : σ → WittVector p S} {e : ℤ}
    (he : 0 ≤ e) (hU : ∀ s, WittAuxiliary.HasWittDegreeBound Φ e m (U s)) (f : MvPolynomial σ ℤ) :
    WittAuxiliary.HasWittDegreeBound Φ (f.totalDegree * e) m (aeval U f) := by
  classical
  rw [show aeval U f = ∑ a ∈ f.support, aeval U (monomial a (f.coeff a)) by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]]
  refine WittAuxiliary.HasWittDegreeBound.sum2 fun a ha => ?_
  rw [aeval_monomial]
  have h1 : WittAuxiliary.HasWittDegreeBound Φ (∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e) m (∏ n ∈ a.support, U n ^ a n) :=
    hasWittDegreeBound_prod _ fun n _ => (hU n).pow (a n)
  have h2 := (has_witt_degree_bound_int_cast2 (Φ := Φ) (p := p) (m := m) (f.coeff a)).mul h1
  rw [zero_add] at h2
  have h3 : ∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e ≤ f.totalDegree * e := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ he
    have := le_totalDegree ha
    simp only [Finsupp.sum] at this
    exact_mod_cast this
  exact WittAuxiliary.HasWittDegreeBound.mono hm (by simpa [algebraMap_int_eq, Finsupp.prod] using h2) h3

end Preliminaries7

private theorem map_aeval_int {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (g : σ → A)
    (f : MvPolynomial σ ℤ) : φ (aeval g f) = aeval (fun s => φ (g s)) f :=
  AlgHom.congr_fun (comp_aeval g φ.toIntAlgHom) f

section Points

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

private def shearForwardFamily : CoordinateFamily p (ArithmeticCore.HeightElimination.AuxVar2 r) (CoordPolynomial K (uniformDepth r m)) := fun y =>
  if y = ArithmeticCore.HeightElimination.AuxVar2.prodA then
    wittVariables p (uniformDepth r m) K ArithmeticCore.HeightElimination.AuxVar2.prodA + aeval (wittVariables p (uniformDepth r m) K) (shiftPolyFirst
            r)
  else if y = ArithmeticCore.HeightElimination.AuxVar2.prodB then
    wittVariables p (uniformDepth r m) K ArithmeticCore.HeightElimination.AuxVar2.prodB + aeval (wittVariables p (uniformDepth r m) K) (shiftPolySecond
            r)
  else wittVariables p (uniformDepth r m) K y

private def shearInverseFamily : CoordinateFamily p (ArithmeticCore.HeightElimination.AuxVar2 r) (CoordPolynomial K (uniformDepth r m)) := fun y =>
  if y = ArithmeticCore.HeightElimination.AuxVar2.prodA then
    wittVariables p (uniformDepth r m) K ArithmeticCore.HeightElimination.AuxVar2.prodA - aeval (wittVariables p (uniformDepth r m) K) (shiftPolyFirst
            r)
  else if y = ArithmeticCore.HeightElimination.AuxVar2.prodB then
    wittVariables p (uniformDepth r m) K ArithmeticCore.HeightElimination.AuxVar2.prodB - aeval (wittVariables p (uniformDepth r m) K) (shiftPolySecond
            r)
  else wittVariables p (uniformDepth r m) K y

private theorem shearForward_eq_ev :
    shearForward p K r m = ev (p := p) K (uniformDepth r m) (shearForwardFamily p K r m) := rfl

private theorem shearInverse_eq_ev :
    shearInverse p K r m = ev (p := p) K (uniformDepth r m) (shearInverseFamily p K r m) := rfl

end Points

private theorem rel_zero_eq_X_sub_shiftFirst (r : ℕ) : ArithmeticCore.HeightElimination.rel r 0 = X ArithmeticCore.HeightElimination.AuxVar2.prodA - shiftPolyFirst r := rfl

private theorem rel_one_eq_sub_shift_poly_second (r : ℕ) : ArithmeticCore.HeightElimination.rel r 1 = X ArithmeticCore.HeightElimination.AuxVar2.prodB - shiftPolySecond r := rfl

private theorem aeval_shift_polys_congr {r : ℕ} {A : Type} [CommRing A] {f f' : ArithmeticCore.HeightElimination.AuxVar2 r → A}
    (h : ∀ y, y ≠ ArithmeticCore.HeightElimination.AuxVar2.prodA → y ≠ ArithmeticCore.HeightElimination.AuxVar2.prodB → f y = f' y) :
    aeval f (shiftPolyFirst r) = aeval f' (shiftPolyFirst r) ∧
      aeval f (shiftPolySecond r) = aeval f' (shiftPolySecond r) := by
  have hu : ∀ v j, f (ArithmeticCore.HeightElimination.AuxVar2.u v j) = f' (ArithmeticCore.HeightElimination.AuxVar2.u v j) :=
      fun v j => h _ (by simp) (by simp)
  have hq : ∀ i, f (ArithmeticCore.HeightElimination.AuxVar2.q i) = f' (ArithmeticCore.HeightElimination.AuxVar2.q i) :=
      fun i => h _ (by simp) (by simp)
  have hAtIndexEq : f ArithmeticCore.HeightElimination.AuxVar2.unitA = f' ArithmeticCore.HeightElimination.AuxVar2.unitA := h _ (by simp) (by simp)
  have hbe : f ArithmeticCore.HeightElimination.AuxVar2.unitB = f' ArithmeticCore.HeightElimination.AuxVar2.unitB := h _ (by simp) (by simp)
  constructor <;> simp [shiftPolyFirst, shiftPolySecond, ArithmeticCore.HeightElimination.scale2, map_prod, hu, hq, hAtIndexEq, hbe]

section Points

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

private theorem shear_families_apply_of_ne {y : ArithmeticCore.HeightElimination.AuxVar2 r} (ha : y ≠ ArithmeticCore.HeightElimination.AuxVar2.prodA) (hb : y ≠
    ArithmeticCore.HeightElimination.AuxVar2.prodB) :
    shearForwardFamily p K r m y = wittVariables p (uniformDepth r m) K y ∧
      shearInverseFamily p K r m y = wittVariables p (uniformDepth r m) K y := by
  simp [shearForwardFamily, shearInverseFamily, ha, hb]

private theorem shearInverseFamily_first_eq_rel :
    shearInverseFamily p K r m ArithmeticCore.HeightElimination.AuxVar2.prodA = relationWittTuple p K r m 0 := by
  simp [shearInverseFamily, relationWittTuple, rel_zero_eq_X_sub_shiftFirst, map_sub]

private theorem shearInverseFamily_second_eq_rel :
    shearInverseFamily p K r m ArithmeticCore.HeightElimination.AuxVar2.prodB = relationWittTuple p K r m 1 := by
  simp [shearInverseFamily, relationWittTuple, rel_one_eq_sub_shift_poly_second, map_sub]

end Points

theorem shearInverse_shearForward (p : ℕ) [Fact p.Prime] (r m : ℕ) (Q : CoordPolynomial (PrimeFieldClosure p) (uniformDepth r m)) :
    shearInverse p (PrimeFieldClosure p) r m (shearForward p (PrimeFieldClosure p) r m Q) = Q := by
  set K := PrimeFieldClosure p
  set φ : CoordPolynomial K (uniformDepth r m) →+* CoordPolynomial K (uniformDepth r m) := (shearInverse p K r m).toRingHom
  set U := wittVariables p (uniformDepth r m) K
  set z := shearInverseFamily p K r m
  have hT : ∀ l, WittVector.truncate (m + 1) (WittVector.map φ (U l)) =
      WittVector.truncate (m + 1) (z l) := truncate_map_ev_genericWitt (K := K) z
  have hR : ∀ R : MvPolynomial (ArithmeticCore.HeightElimination.AuxVar2 r) ℤ, aeval z R = aeval U R →
      WittVector.truncate (m + 1) (WittVector.map φ (aeval U R)) =
        WittVector.truncate (m + 1) (aeval U R) := by
    intro R hEvalEq
    rw [map_aeval_int, map_aeval_int (WittVector.truncate (m + 1))]
    simp only [hT]
    rw [← map_aeval_int (WittVector.truncate (m + 1)) z R, hEvalEq]
  have hc := aeval_shift_polys_congr (f := z) (f' := U) fun y ha hb =>
    (shear_families_apply_of_ne ha hb).2
  have h : ∀ l, WittVector.truncate (uniformDepth r m l) (CoordinateFamily.map φ (shearForwardFamily p K r m) l) =
      WittVector.truncate (uniformDepth r m l) (U l) := by
    intro l
    change WittVector.truncate (m + 1) (WittVector.map φ (shearForwardFamily p K r m l)) = _
    by_cases ha : l = ArithmeticCore.HeightElimination.AuxVar2.prodA
    · subst ha
      rw [show shearForwardFamily p K r m ArithmeticCore.HeightElimination.AuxVar2.prodA = U ArithmeticCore.HeightElimination.AuxVar2.prodA + aeval U
          (shiftPolyFirst r) by simp [shearForwardFamily, U],
        map_add, map_add, hR _ hc.1, hT,
        show z ArithmeticCore.HeightElimination.AuxVar2.prodA = U ArithmeticCore.HeightElimination.AuxVar2.prodA - aeval U (shiftPolyFirst r)
            by simp [z, shearInverseFamily, U],
        map_sub, sub_add_cancel]
    by_cases hb : l = ArithmeticCore.HeightElimination.AuxVar2.prodB
    · subst hb
      rw [show shearForwardFamily p K r m ArithmeticCore.HeightElimination.AuxVar2.prodB = U ArithmeticCore.HeightElimination.AuxVar2.prodB + aeval U
          (shiftPolySecond r) by
          simp [shearForwardFamily, U],
        map_add, map_add, hR _ hc.2, hT,
        show z ArithmeticCore.HeightElimination.AuxVar2.prodB = U ArithmeticCore.HeightElimination.AuxVar2.prodB - aeval U (shiftPolySecond r)
            by simp [z, shearInverseFamily, U],
        map_sub, sub_add_cancel]
    rw [(shear_families_apply_of_ne ha hb).1, hT]
    exact congrArg _ (shear_families_apply_of_ne ha hb).2
  calc shearInverse p K r m (shearForward p K r m Q)
      = ev K (uniformDepth r m) (CoordinateFamily.map φ (shearForwardFamily p K r m)) Q := by
        rw [shearForward_eq_ev]; exact ev_map_eq _ _ _
    _ = ev K (uniformDepth r m) U Q := by rw [ev_eq_of_truncate_eq h]
    _ = Q := ev_witt_variables Q

theorem shearInverse_X_first_coord (p : ℕ) [Fact p.Prime] (r m j : ℕ) (hj : j < m + 1) :
    shearInverse p (PrimeFieldClosure p) r m (X ⟨(ArithmeticCore.HeightElimination.AuxVar2.prodA, j), hj⟩) = (relationWittTuple p _ r m 0).coeff
        j := by
  refine (ev_X (p := p) (K := PrimeFieldClosure p) (dep := uniformDepth r m) _ ⟨(ArithmeticCore.HeightElimination.AuxVar2.prodA, j),
      hj⟩).trans ?_
  change (shearInverseFamily p (PrimeFieldClosure p) r m ArithmeticCore.HeightElimination.AuxVar2.prodA).coeff j = _
  rw [shearInverseFamily_first_eq_rel]

theorem shearInverse_X_second_coord (p : ℕ) [Fact p.Prime] (r m j : ℕ) (hj : j < m + 1) :
    shearInverse p (PrimeFieldClosure p) r m (X ⟨(ArithmeticCore.HeightElimination.AuxVar2.prodB, j), hj⟩) = (relationWittTuple p _ r m 1).coeff
        j := by
  refine (ev_X (p := p) (K := PrimeFieldClosure p) (dep := uniformDepth r m) _ ⟨(ArithmeticCore.HeightElimination.AuxVar2.prodB, j),
      hj⟩).trans ?_
  change (shearInverseFamily p (PrimeFieldClosure p) r m ArithmeticCore.HeightElimination.AuxVar2.prodB).coeff j = _
  rw [shearInverseFamily_second_eq_rel]

theorem shearInverse_X_of_ne (p : ℕ) [Fact p.Prime] (r m : ℕ) (y : ArithmeticCore.HeightElimination.AuxVar2 r) (j : ℕ) (hj : j <
    m + 1)
    (ha : y ≠ ArithmeticCore.HeightElimination.AuxVar2.prodA) (hb : y ≠ ArithmeticCore.HeightElimination.AuxVar2.prodB) :
    shearInverse p (PrimeFieldClosure p) r m (X ⟨(y, j), hj⟩) = X ⟨(y, j), hj⟩ := by
  refine (ev_X (p := p) (K := PrimeFieldClosure p) (dep := uniformDepth r m) _ ⟨(y, j), hj⟩).trans ?_
  change (shearInverseFamily p (PrimeFieldClosure p) r m y).coeff j = _
  rw [(shear_families_apply_of_ne ha hb).2]
  exact AdditionPullback.wittVariables_coeff (p := p) (K := PrimeFieldClosure p) (dep := uniformDepth r m) (l := y) hj

section Degrees

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

private theorem ev_mem_weightAtMost_of_degree_bounds {T : Finset (ArithmeticCore.HeightElimination.AuxVar2 r)} {g : ArithmeticCore.HeightElimination.AuxVar2 r → ℕ}
    {z : CoordinateFamily p (ArithmeticCore.HeightElimination.AuxVar2 r) (CoordPolynomial K (uniformDepth r m))}
    (hz : ∀ l, WittAuxiliary.HasWittDegreeBound (weightFiltration p (uniformDepth r m) K (m + 1) T) (g l) m (z l))
    {A : CoordPolynomial K (uniformDepth r m)} {γ : ℝ}
    (hA : A ∈ weightAtMost p (uniformDepth r m) K (fun l => (g l : ℝ)) γ) :
    ev (p := p) K (uniformDepth r m) z A ∈ weightAtMost p (uniformDepth r m) K (indicatorWeight2 T) γ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := ev_mem_filtration_of_slot_bound (Q := A) (weightFiltration p (uniformDepth r m) K (m + 1) T)
    SevenSlotEmbedding.filtration_mono SevenSlotEmbedding.algebraMap_mem_weightFiltration_zero (z := z) (g := fun l => (g l : ℤ))
    (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) (x := ⌊γ * (p : ℝ) ^ (m + 1) / p⌋)
    fun a ha => by
      have h2 := mem_weightAtMost_iff.1 hA a ha
      rw [indexWeight_eq_sum] at h2
      have e : ∑ l, (g l : ℝ) * ((slotDegree p a l : ℝ) * p / (p : ℝ) ^ (uniformDepth r m l)) =
          (∑ l, (g l : ℝ) * (slotDegree p a l : ℝ)) * p / (p : ℝ) ^ (m + 1) := by
        rw [Finset.sum_mul, Finset.sum_div]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [e, div_le_iff₀ (by positivity)] at h2
      rw [Int.le_floor, le_div_iff₀ hp]
      push_cast
      linarith
  refine mem_weightAtMost_iff.2 fun a ha =>
    (mem_weightAtMost_iff.1 (SevenSlotEmbedding.mem_weightAtMost_of_filtration (fun _ => le_rfl) h1) a ha).trans ?_
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀ hp]
  exact Int.floor_le _

private theorem has_witt_degree_bound_variable_indicator (T : Finset (ArithmeticCore.HeightElimination.AuxVar2 r)) (l : ArithmeticCore.HeightElimination.AuxVar2 r) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (uniformDepth r m) K (m + 1) T) (if l ∈ T then 1 else 0) m
      (wittVariables p (uniformDepth r m) K l) :=
  (genericWitt_degreeBound (p := p) (K := K) T l m).of_eq2 (by split_ifs <;> simp)

private theorem witt_variable_degree_bound_univ (l : ArithmeticCore.HeightElimination.AuxVar2 r) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (uniformDepth r m) K (m + 1) Finset.univ) 1 m
      (wittVariables p (uniformDepth r m) K l) := by
  simpa using has_witt_degree_bound_variable_indicator (p := p) (K := K) (m := m) Finset.univ l

private theorem aeval_degree_bound_of_totalDegree (f : MvPolynomial (ArithmeticCore.HeightElimination.AuxVar2 r) ℤ) {c : ℕ} (hf : f.totalDegree ≤ c)
    :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (uniformDepth r m) K (m + 1) Finset.univ) c m
      (aeval (wittVariables p (uniformDepth r m) K) f) :=
  (has_witt_degree_bound_aeval_int SevenSlotEmbedding.filtration_mono zero_le_one witt_variable_degree_bound_univ f).mono
    SevenSlotEmbedding.filtration_mono (by rw [mul_one]; exact_mod_cast hf)

private theorem shift_polys_totalDegree_le (hr : 2 ≤ r) :
    (shiftPolyFirst r).totalDegree ≤ 6 * r ^ 4 ∧ (shiftPolySecond r).totalDegree ≤ 6 * r ^ 4 := by
  have h1 : 1 ≤ 6 * r ^ 4 := by have := Nat.one_le_pow 4 r (by omega); omega
  have hX (y : ArithmeticCore.HeightElimination.AuxVar2 r) := (totalDegree_X (R := ℤ) y).trans_le h1
  constructor
  · rw [show shiftPolyFirst r = X ArithmeticCore.HeightElimination.AuxVar2.prodA - ArithmeticCore.HeightElimination.rel r 0 by rw [rel_zero_eq_X_sub_shiftFirst]; ring]
    exact (totalDegree_sub _ _).trans (max_le (hX _) (relation_polynomial_bounds hr 0).1)
  · rw [show shiftPolySecond r = X ArithmeticCore.HeightElimination.AuxVar2.prodB - ArithmeticCore.HeightElimination.rel r 1 by rw [rel_one_eq_sub_shift_poly_second]; ring]
    exact (totalDegree_sub _ _).trans (max_le (hX _) (relation_polynomial_bounds hr 1).1)

end Degrees

theorem shearInverse_mem_weightAtMost (p : ℕ) [Fact p.Prime] (r m : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (Q : CoordPolynomial (PrimeFieldClosure p) (uniformDepth r m)) (hQ : Q ∈ weightAtMost p (uniformDepth r m) _ 1 x) :
    shearInverse p (PrimeFieldClosure p) r m Q ∈ weightAtMost p (uniformDepth r m) _ 1 (6 * r ^ 4 * x) := by
  have h1 : (1 : ℤ) ≤ ((6 * r ^ 4 : ℕ) : ℤ) := by
    exact_mod_cast (show 1 ≤ 6 * r ^ 4 by have := Nat.one_le_pow 4 r (by omega); omega)
  have hz : ∀ l, WittAuxiliary.HasWittDegreeBound (weightFiltration p (uniformDepth r m) (PrimeFieldClosure p) (m + 1) Finset.univ)
      ((6 * r ^ 4 : ℕ) : ℤ) m (shearInverseFamily p (PrimeFieldClosure p) r m l) := by
    intro l
    by_cases ha : l = ArithmeticCore.HeightElimination.AuxVar2.prodA
    · subst ha; rw [shearInverseFamily_first_eq_rel]; exact aeval_degree_bound_of_totalDegree _ (relation_polynomial_bounds hr 0).1
    by_cases hb : l = ArithmeticCore.HeightElimination.AuxVar2.prodB
    · subst hb; rw [shearInverseFamily_second_eq_rel]; exact aeval_degree_bound_of_totalDegree _ (relation_polynomial_bounds hr 1).1
    rw [(shear_families_apply_of_ne ha hb).2]
    exact witt_variable_degree_bound_univ l |>.mono SevenSlotEmbedding.filtration_mono h1
  have := SevenSlotEmbedding.ev_mem_weightAtMost (fun _ => le_rfl) hz hQ
  rw [shearInverse_eq_ev]
  convert this using 2
  push_cast; ring

theorem shearForward_mem_weightAtMost (p : ℕ) [Fact p.Prime] (r m : ℕ) (hr : 2 ≤ r) (x y : ℝ)
    (Q : CoordPolynomial (PrimeFieldClosure p) (uniformDepth r m)) (hy : 0 ≤ y) (hx : Q ∈ weightAtMost p (uniformDepth r m) _ 1 x)
    (hQ : Q ∈ weightAtMost p (uniformDepth r m) _ (indicatorWeight2 {ArithmeticCore.HeightElimination.AuxVar2.prodA, ArithmeticCore.HeightElimination.AuxVar2.prodB}) y) :
    shearForward p (PrimeFieldClosure p) r m Q ∈ weightAtMost p (uniformDepth r m) _ 1 (x + 6 * r ^ 4 * y) ∧
      shearForward p (PrimeFieldClosure p) r m Q ∈ weightAtMost p (uniformDepth r m) _ (indicatorWeight2 {ArithmeticCore.HeightElimination.AuxVar2.prodA,
          ArithmeticCore.HeightElimination.AuxVar2.prodB}) y := by
  set K := PrimeFieldClosure p
  set T : Finset (ArithmeticCore.HeightElimination.AuxVar2 r) := {ArithmeticCore.HeightElimination.AuxVar2.prodA, ArithmeticCore.HeightElimination.AuxVar2.prodB}
  set U := wittVariables p (uniformDepth r m) K
  set z := shearForwardFamily p K r m
  obtain ⟨hA, hB⟩ := shift_polys_totalDegree_le hr
  rw [shearForward_eq_ev]
  constructor
  ·
    set g : ArithmeticCore.HeightElimination.AuxVar2 r → ℕ := fun l => if l ∈ T then 1 + 6 * r ^ 4 else 1
    have hz : ∀ l, WittAuxiliary.HasWittDegreeBound (weightFiltration p (uniformDepth r m) K (m + 1) Finset.univ) (g l) m (z l) := by
      intro l
      have hU := witt_variable_degree_bound_univ (p := p) (K := K) (m := m) l
      by_cases ha : l = ArithmeticCore.HeightElimination.AuxVar2.prodA
      · subst ha
        simp only [g, z, shearForwardFamily, T, Finset.mem_insert_self, ↓reduceIte]
        push_cast
        exact (hU.mono SevenSlotEmbedding.filtration_mono (by simp)).add
          ((aeval_degree_bound_of_totalDegree _ hA).mono SevenSlotEmbedding.filtration_mono (by simp))
      by_cases hb : l = ArithmeticCore.HeightElimination.AuxVar2.prodB
      · subst hb
        simp only [g, z, shearForwardFamily, T, ha, Finset.mem_insert, Finset.mem_singleton, or_true,
          ↓reduceIte]
        push_cast
        exact (hU.mono SevenSlotEmbedding.filtration_mono (by simp)).add
          ((aeval_degree_bound_of_totalDegree _ hB).mono SevenSlotEmbedding.filtration_mono (by simp))
      simpa [g, z, T, ha, hb, (shear_families_apply_of_ne ha hb).1] using hU
    have hg : Q ∈ weightAtMost p (uniformDepth r m) K (fun l => (g l : ℝ)) (x + 6 * r ^ 4 * y) := by
      refine mem_weightAtMost_iff.2 fun a ha => ?_
      have e : indexWeight p (fun l => (g l : ℝ)) a = indexWeight p 1 a + 6 * (r : ℝ) ^ 4 * indexWeight p (indicatorWeight2 T) a := by
        rw [indexWeight_eq_sum, indexWeight_eq_sum, indexWeight_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l ∈ T
        · simp [g, indicatorWeight2, hl]; ring
        · simp [g, indicatorWeight2, hl]
      rw [e]
      have := mem_weightAtMost_iff.1 hx a ha
      have := mem_weightAtMost_iff.1 hQ a ha
      have : (0 : ℝ) ≤ 6 * (r : ℝ) ^ 4 := by positivity
      nlinarith
    simpa [SevenSlotEmbedding.indicatorWeight_univ] using ev_mem_weightAtMost_of_degree_bounds hz hg
  ·
    set U' : ArithmeticCore.HeightElimination.AuxVar2 r → WittVector p (CoordPolynomial K (uniformDepth r m)) :=
        fun s => if s ∈ T then 0 else U s
    have hU' : ∀ s, WittAuxiliary.HasWittDegreeBound (weightFiltration p (uniformDepth r m) K (m + 1) T) 0 m (U' s) := by
      intro s
      by_cases hs : s ∈ T
      · simpa [U', hs] using WittAuxiliary.HasWittDegreeBound.zero_wittVector
      · simpa [U', hs] using has_witt_degree_bound_variable_indicator (p := p) (K := K) (m := m) T s
    have hc := aeval_shift_polys_congr (f := U) (f' := U') fun s ha hb => by simp [U', T, ha, hb]
    have h0 : ∀ R : MvPolynomial (ArithmeticCore.HeightElimination.AuxVar2 r) ℤ, aeval U R = aeval U' R →
        WittAuxiliary.HasWittDegreeBound (weightFiltration p (uniformDepth r m) K (m + 1) T) 1 m (aeval U R) := by
      intro R hR
      rw [hR]
      exact (has_witt_degree_bound_aeval_int SevenSlotEmbedding.filtration_mono le_rfl hU' R).mono SevenSlotEmbedding.filtration_mono (by simp)
    set w : ArithmeticCore.HeightElimination.AuxVar2 r → ℕ := fun l => if l ∈ T then 1 else 0
    have hz : ∀ l, WittAuxiliary.HasWittDegreeBound (weightFiltration p (uniformDepth r m) K (m + 1) T) (w l) m (z l) := by
      intro l
      by_cases ha : l = ArithmeticCore.HeightElimination.AuxVar2.prodA
      · subst ha
        simpa [w, z, shearForwardFamily, T] using
          (has_witt_degree_bound_variable_indicator (p := p) (K := K) (m := m) T ArithmeticCore.HeightElimination.AuxVar2.prodA).add (h0 _ hc.1)
      by_cases hb : l = ArithmeticCore.HeightElimination.AuxVar2.prodB
      · subst hb
        simpa [w, z, shearForwardFamily, T, ha] using
          (has_witt_degree_bound_variable_indicator (p := p) (K := K) (m := m) T ArithmeticCore.HeightElimination.AuxVar2.prodB).add (h0 _ hc.2)
      simpa [w, z, (shear_families_apply_of_ne ha hb).1] using has_witt_degree_bound_variable_indicator (p := p) (K := K) (m := m) T l
    refine ev_mem_weightAtMost_of_degree_bounds (g := w) hz ?_
    convert hQ using 2
    funext l
    simp only [w, indicatorWeight2]
    split_ifs <;> simp

end ArithBounds.AlgebraicStep
