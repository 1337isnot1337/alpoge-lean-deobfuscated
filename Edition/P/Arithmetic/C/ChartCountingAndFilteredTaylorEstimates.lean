/- Reading edition
Derives a generating series for cumulative chart counts, establishes filtered Taylor
bounds and their Witt coefficient consequence, and normalizes the chart weight series.
-/

import P.Arithmetic.C.ChartWeightSeriesAndLowerTailBounds
import Q.AdditionalResults.S.ShiftedTeichmullerExpansions
import Q.AdditionalResults.G.GeometricSeriesMassBounds

section

noncomputable section
open scoped ENNReal

namespace ArithmeticCore.UniformSelection.AuxVar.ChartWeightCounting

variable (p : ℕ) [Fact p.Prime]

open Classical in
def indicatorWeightTerm {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop)
    (b : Fin s × Fin m →₀ ℕ) : ℝ≥0∞ :=
  if A b then x ^ Finsupp.weight (chartVariableWeight p) b else 0

theorem chartWeightSeries_eq_tsum {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    chartWeightSeries p x A = ∑' b, indicatorWeightTerm p x A b := rfl

theorem chart_weight_ne_zero {s m : ℕ} (v : Fin s × Fin m) : chartVariableWeight p v ≠ 0 := by
  simp [chartVariableWeight, (Fact.out : p.Prime).ne_zero]

theorem finite_weight_le_of_pos {s m : ℕ} (w : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (chartVariableWeight p) b ≤ w}.Finite := by
  refine ((Set.Finite.pi (t := fun _ : Fin s × Fin m => Set.Iic w) fun _ =>
      Set.finite_Iic w).preimage
    Finsupp.equivFunOnFinite.injective.injOn).subset ?_
  intro b hb
  simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Iic]
  intro v
  exact (Finsupp.le_weight _ (chart_weight_ne_zero p v) b).trans hb

theorem cumulative_count_series_eq {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    ∑' w : ℕ, x ^ w * count2 {b | Finsupp.weight (chartVariableWeight p) b ≤ w ∧ A b} =
        chartWeightSeries p x A * (1 - x)⁻¹ := by
  simp only [count2, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm, chartWeightSeries_eq_tsum, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun b => ?_
  by_cases hA : A b
  · rw [indicatorWeightTerm, if_pos hA, ← tsum_geometric_tail2]
    refine tsum_congr fun w => ?_
    by_cases h : Finsupp.weight (chartVariableWeight p) b ≤ w <;> simp [Set.indicator_apply, h, hA]
  · simp [indicatorWeightTerm, Set.indicator_apply, hA]

end ArithmeticCore.UniformSelection.AuxVar.ChartWeightCounting

end

end

section

noncomputable section
namespace ArithmeticCore.UniformSelection.AuxVar
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem witt_vanishing_of_le {n m : ℕ} {w : WittVector p S} (h : n ≤ m) (hw : WittAuxiliary.WittVanishing.Z m w) :
    WittAuxiliary.WittVanishing.Z n w :=
  fun l hl => hw l (lt_of_lt_of_le hl h)

def wittVanishingSubgroup (n : ℕ) : AddSubgroup (WittVector p S) where
  carrier := {w | WittAuxiliary.WittVanishing.Z n w}
  add_mem' hx hy := (WittAuxiliary.EquivariantBasisChanges.add_coeff_of_low_zero hx hy).1
  zero_mem' l _ := by simp
  neg_mem' {w} hw := by
    have e := WittVector.eq_iterate_verschiebung hw
    intro l hl
    show (-w).coeff l = 0
    rw [e, ← iterate_map_neg]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hl

variable (p S) in
def wittVanishingFiltration [CharP S p] : WittAuxiliary.Filtration2 (WittVector p S) where
  F x := wittVanishingSubgroup (-x).toNat
  one l hl := by simp at hl
  mul {x y a b} ha hb := witt_vanishing_of_le (by omega) (WittAuxiliary.WittVanishing.Z.mul ha hb)

theorem witt_vanishing_filtration_monotone [CharP S p] : Monotone (wittVanishingFiltration p S).F :=
  fun _ _ hxy _ hw => witt_vanishing_of_le (by omega) hw

theorem add_coeff_of_right_vanishing {n : ℕ} (x y : WittVector p S) (hy : WittAuxiliary.WittVanishing.Z n y) :
    (x + y).coeff n = x.coeff n + y.coeff n := by
  have selectionMatrix : ∀ (Q : ℕ → Prop) [DecidablePred Q] (v : WittVector p S) (l : ℕ),
      (WittVector.select Q v).coeff l = if Q l then v.coeff l else 0 := by
    intro Q _ v l; simp [WittVector.select]
  have e := WittVector.select_add_select_not (fun l => l < n) x
  have h2 : WittAuxiliary.WittVanishing.Z n (WittVector.select (fun l => ¬ l < n) x) := fun l hl => by
    rw [selectionMatrix, if_neg (not_not.2 hl)]
  have hs := WittAuxiliary.EquivariantBasisChanges.add_coeff_of_low_zero h2 hy
  have ex : x + y = WittVector.select (fun l => l < n) x +
      (WittVector.select (fun l => ¬ l < n) x + y) := by
    rw [← add_assoc, e]
  have hd : ∀ l, (WittVector.select (fun l => l < n) x).coeff l = 0 ∨
      (WittVector.select (fun l => ¬ l < n) x + y).coeff l = 0 := by
    intro l
    by_cases hl : l < n
    · exact Or.inr (hs.1 l hl)
    · left; rw [selectionMatrix, if_neg hl]
  rw [ex, WittVector.coeff_add_of_disjoint (h := hd), hs.2, selectionMatrix, selectionMatrix, if_neg (lt_irrefl n),
    if_pos (lt_irrefl n), zero_add]

theorem sum_vanishing_and_coeff {ι : Type} (s : Finset ι) (f : ι → WittVector p S) (n : ℕ)
    (h : ∀ i ∈ s, WittAuxiliary.WittVanishing.Z n (f i)) :
    WittAuxiliary.WittVanishing.Z n (∑ i ∈ s, f i) ∧ (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun l _ => by simp, by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hs := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    have ha := WittAuxiliary.EquivariantBasisChanges.add_coeff_of_low_zero (h i (Finset.mem_insert_self i s)) hs.1
    exact ⟨ha.1, by rw [ha.2, hs.2]⟩

theorem mul_coeff_of_right_vanishing [CharP S p] {n : ℕ} (z w : WittVector p S) (hw : WittAuxiliary.WittVanishing.Z n w) :
    (z * w).coeff n = z.coeff 0 ^ p ^ n * w.coeff n := by
  have e := WittVector.eq_iterate_verschiebung hw
  set u := w.shift n
  have hu : w.coeff n = u.coeff 0 := by
    rw [e]; simpa using WittVector.iterate_verschiebung_coeff u n 0
  have hm := WittVector.iterate_verschiebung_mul z u 0 n
  simp only [Function.iterate_zero, id_eq, zero_add] at hm
  have hc := WittVector.iterate_verschiebung_coeff
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[n] z * u) n 0
  rw [zero_add] at hc
  rw [hu, e, hm, hc, WittVector.mul_coeff_zero, WittVector.iterate_frobenius_coeff]

theorem eval_translate_coeff_zero {Λ σ : Type} [CommRing Λ] (c : Λ →+* WittVector p S)
    (a : σ → WittVector p S)
    (Q : MvPolynomial σ Λ) (j : ℕ) :
    (eval₂ c (fun i => WittAuxiliary.EquivariantBasisChanges.translateWitt j (a i)) Q).coeff 0 = (eval₂ c a Q).coeff 0 := by
  have h : WittVector.truncate (j + 1) (eval₂ c (fun i => WittAuxiliary.EquivariantBasisChanges.translateWitt j (a i)) Q) =
      WittVector.truncate (j + 1) (eval₂ c a Q) := by
    rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
    congr 1
    funext i
    exact WittAuxiliary.EquivariantBasisChanges.truncate_truncWitt j (a i)
  exact WittAuxiliary.truncate_eq_iff_coeff.1 h 0 (Nat.zero_le j)

theorem sub_translate_vanishing_and_coeff (a : WittVector p S) (j : ℕ) :
    WittAuxiliary.WittVanishing.Z (j + 1) (a - WittAuxiliary.EquivariantBasisChanges.translateWitt j a) ∧ (a - WittAuxiliary.EquivariantBasisChanges.translateWitt j a).coeff (j + 1) =
        a.coeff (j + 1) := by
  have selectionMatrix : ∀ (Q : ℕ → Prop) [DecidablePred Q] (v : WittVector p S) (l : ℕ),
      (WittVector.select Q v).coeff l = if Q l then v.coeff l else 0 := by
    intro Q _ v l; simp [WittVector.select]
  have hSelect : WittAuxiliary.EquivariantBasisChanges.translateWitt j a = WittVector.select (fun l => l ≤ j) a := by
    ext l
    rw [selectionMatrix]
    simp [WittAuxiliary.EquivariantBasisChanges.translateWitt]
  have e := WittVector.select_add_select_not (fun l => l ≤ j) a
  have hd : a - WittAuxiliary.EquivariantBasisChanges.translateWitt j a = WittVector.select (fun l => ¬ l ≤ j) a := by
    rw [hSelect]
    calc a - WittVector.select (fun l => l ≤ j) a
        = (WittVector.select (fun l => l ≤ j) a + WittVector.select (fun l => ¬ l ≤ j) a) -
            WittVector.select (fun l => l ≤ j) a := by rw [e]
      _ = WittVector.select (fun l => ¬ l ≤ j) a := add_sub_cancel_left _ _
  rw [hd]
  refine ⟨fun l hl => ?_, ?_⟩
  · rw [selectionMatrix, if_neg (by omega)]
  · rw [selectionMatrix, if_pos (by omega)]

end ArithmeticCore.UniformSelection.AuxVar

open MvPolynomial ArithmeticCore.UniformSelection.AuxVar in
theorem ArithmeticCore.UniformSelection.AuxVar.witt_coeff_formula_of_taylor_estimate : ∀ (p : ℕ) [Fact p.Prime],
    ArithmeticCore.UniformSelection.AuxVar.WittCoeffFormulaOfTaylorEstimate p := by
  intro p _
  unfold ArithmeticCore.UniformSelection.AuxVar.WittCoeffFormulaOfTaylorEstimate ArithmeticCore.UniformSelection.AuxVar.WittSuccessorCoeffFormula
  intro hT Λ S σ _ _ _ _ _ c a P j
  set t : σ → WittVector p S := fun i => WittAuxiliary.EquivariantBasisChanges.translateWitt j (a i) with ht
  set h : σ → WittVector p S := fun i => a i - t i with hh
  have hZ : ∀ i, WittAuxiliary.WittVanishing.Z (j + 1) (h i) := fun i => (sub_translate_vanishing_and_coeff (a i) j).1
  have hT' := (hT Λ (WittVector p S) σ c (wittVanishingFiltration p S) 0
      (j + 1) P.totalDegree t h P witt_vanishing_filtration_monotone
    (fun x l hl => by simp at hl) (fun i => ⟨fun l hl => by simp at hl,
      witt_vanishing_of_le (by simp) (hZ i)⟩) le_rfl).2
  have hTAdd : t + h = a := by funext i; simp [hh]
  rw [hTAdd] at hT'
  set R := eval₂ c a P - eval₂ c t P - ∑ i, eval₂ c t (pderiv i P) * h i with hR
  have hZR : WittAuxiliary.WittVanishing.Z (j + 2) R := witt_vanishing_of_le (by simp; omega) hT'
  have hTermsInZ : ∀ i ∈ (Finset.univ : Finset σ), WittAuxiliary.WittVanishing.Z (j + 1) (eval₂ c t (pderiv i P) * h i) :=
    fun i _ => witt_vanishing_of_le (by simp) (WittAuxiliary.WittVanishing.Z.mul (i := 0)
        (fun l hl => absurd hl (Nat.not_lt_zero l)) (hZ i))
  have hsum := sum_vanishing_and_coeff Finset.univ _ (j + 1) hTermsInZ
  have hY := WittAuxiliary.EquivariantBasisChanges.add_coeff_of_low_zero hsum.1 (witt_vanishing_of_le (by omega) hZR)
  have hTaylorExpand : eval₂ c a P = eval₂ c t P + ((∑ i, eval₂ c t (pderiv i P) * h i) + R) := by
    rw [hR]; ring
  rw [hTaylorExpand, add_coeff_of_right_vanishing _ _ hY.1, hY.2, hsum.2, hZR (j + 1) (by omega), add_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_coeff_of_right_vanishing _ _ (hZ i), ht, eval_translate_coeff_zero, (sub_translate_vanishing_and_coeff (a i) j).2]

end

end

section

noncomputable section

namespace ArithmeticCore.UniformSelection.AuxVar

open MvPolynomial WittAuxiliary

variable {Λ W σ : Type*} [CommRing Λ] [CommRing W] [Fintype σ] [DecidableEq σ]

def taylorRemainder (c : Λ →+* W) (a h : σ → W) : MvPolynomial σ Λ →+ W where
  toFun P := eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i
  map_zero' := by simp
  map_add' P Q := by
    simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]
    abel

theorem taylor_remainder_apply (c : Λ →+* W) (a h : σ → W) (P : MvPolynomial σ Λ) :
    taylorRemainder c a h P = eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i :=
  rfl

def HasFilteredTaylorBounds (c : Λ →+* W) (Ψ : Filtration2 W) (κ δ : ℕ) (a h : σ → W) (d : ℕ)
    (P : MvPolynomial σ Λ) :
    Prop :=
  eval₂ c a P ∈ Ψ.F (κ * d) ∧ (∀ k, eval₂ c a (pderiv k P) ∈ Ψ.F (κ * d - κ)) ∧
    taylorRemainder c a h P ∈ Ψ.F (κ * d - 2 * δ)

variable {c : Λ →+* W} {Ψ : Filtration2 W} {κ δ : ℕ} {a h : σ → W}

theorem HasFilteredTaylorBounds.add {d : ℕ} {P Q : MvPolynomial σ Λ}
    (hP : HasFilteredTaylorBounds c Ψ κ δ a h d P)
    (hQ : HasFilteredTaylorBounds c Ψ κ δ a h d Q) : HasFilteredTaylorBounds c Ψ κ δ a h d (P + Q) := by
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [eval₂_add]; exact add_mem hP.1 hQ.1
  · rw [map_add, eval₂_add]; exact add_mem (hP.2.1 k) (hQ.2.1 k)
  · rw [map_add]; exact add_mem hP.2.2 hQ.2.2

theorem HasFilteredTaylorBounds.topPath (d : ℕ) : HasFilteredTaylorBounds c Ψ κ δ a h d 0 := by
  refine ⟨?_, fun k => ?_, ?_⟩ <;> simp

theorem HasFilteredTaylorBounds.mono (hΨ : Monotone Ψ.F) {d e : ℕ} (hde : d ≤ e) {P : MvPolynomial σ Λ}
    (hP : HasFilteredTaylorBounds c Ψ κ δ a h d P) : HasFilteredTaylorBounds c Ψ κ δ a h e P := by
  have hle : (κ : ℤ) * d ≤ κ * e := mul_le_mul_of_nonneg_left (by exact_mod_cast hde)
      (by positivity)
  exact ⟨hΨ hle hP.1, fun k => hΨ (by linarith) (hP.2.1 k), hΨ (by linarith) hP.2.2⟩

theorem filtered_taylor_bounds_C (hc : ∀ x, c x ∈ Ψ.F 0) (r : Λ) :
    HasFilteredTaylorBounds c Ψ κ δ a h 0 (C r) := by
  refine ⟨?_, fun k => ?_, ?_⟩
  · simpa using hc r
  · simp
  · simp [taylor_remainder_apply]

theorem HasFilteredTaylorBounds.X_mul (hΨ : Monotone Ψ.F) (hDegAux : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ)))
    {d : ℕ} {Q : MvPolynomial σ Λ} (hQ : HasFilteredTaylorBounds c Ψ κ δ a h d Q) (i : σ) :
    HasFilteredTaylorBounds c Ψ κ δ a h (d + 1) (X i * Q) := by
  obtain ⟨hE, hD, hR⟩ := hQ
  have ha := (hDegAux i).1
  have hh : ∀ k, h k ∈ Ψ.F (-(δ : ℤ)) := fun k => (hDegAux k).2
  have hκ : (0 : ℤ) ≤ κ := Nat.cast_nonneg κ
  have hδ : (0 : ℤ) ≤ δ := Nat.cast_nonneg δ
  have up : ∀ {x : W} {m n : ℤ}, x ∈ Ψ.F m → m ≤ n → x ∈ Ψ.F n := fun hx hmn => hΨ hmn hx
  have hderiv : ∀ k, eval₂ c a (pderiv k (X i * Q)) =
      (if k = i then eval₂ c a Q else 0) + a i * eval₂ c a (pderiv k Q) := by
    intro k
    rw [Derivation.leibniz, eval₂_add, smul_eq_mul, smul_eq_mul, eval₂_mul, eval₂_mul, eval₂_X]
    by_cases hki : k = i
    · subst hki; simp [pderiv_X, add_comm]
    · simp [pderiv_X, Pi.single_apply, hki, Ne.symm hki, add_comm]
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [eval₂_mul, eval₂_X]
    exact up (Ψ.mul ha hE) (by push_cast; linarith)
  · rw [hderiv k]
    refine add_mem ?_ (up (Ψ.mul ha (hD k)) (by push_cast; linarith))
    split_ifs
    · exact up hE (by push_cast; linarith)
    · exact zero_mem _
  · have hsum : ∑ k, eval₂ c a (pderiv k (X i * Q)) * h k =
        eval₂ c a Q * h i + a i * ∑ k, eval₂ c a (pderiv k Q) * h k := by
      simp only [hderiv, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]
    have hMulXExpansion : taylorRemainder c a h (X i * Q) =
        (a i + h i) * taylorRemainder c a h Q + h i * ∑ k, eval₂ c a (pderiv k Q) * h k := by
      rw [taylor_remainder_apply, taylor_remainder_apply, hsum, eval₂_mul, eval₂_mul, eval₂_X,
          eval₂_X,
        Pi.add_apply]
      ring
    rw [hMulXExpansion]
    refine add_mem (up (Ψ.mul (add_mem ha (up (hh i) (by linarith))) hR)
        (by push_cast; linarith)) ?_
    exact up (Ψ.mul (hh i) (sum_mem fun k _ => Ψ.mul (hD k) (hh k))) (by push_cast; linarith)

theorem HasFilteredTaylorBounds.x_pow_mul (hΨ : Monotone Ψ.F)
    (hDegAux : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ)))
    {d : ℕ} {Q : MvPolynomial σ Λ} (hQ : HasFilteredTaylorBounds c Ψ κ δ a h d Q) (i : σ) (b : ℕ) :
    HasFilteredTaylorBounds c Ψ κ δ a h (d + b) (X i ^ b * Q) := by
  induction b with
  | zero => simpa using hQ
  | succ b ih =>
    rw [pow_succ', mul_assoc, ← add_assoc]
    exact ih.X_mul hΨ hDegAux i

theorem filtered_taylor_bounds_monomial (hΨ : Monotone Ψ.F) (hc : ∀ x, c x ∈ Ψ.F 0)
    (hDegAux : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ))) (m : σ →₀ ℕ) (r : Λ) :
    HasFilteredTaylorBounds c Ψ κ δ a h (m.sum fun _ e => e) (monomial m r) := by
  induction m using Finsupp.induction
  next =>
    rw [Finsupp.sum_zero_index, ← C_apply]
    exact filtered_taylor_bounds_C hc r
  next x b f _ _ ih =>
    rw [monomial_single_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, add_comm b]
    exact ih.x_pow_mul hΨ hDegAux x b

theorem filtered_taylor_estimate : FilteredTaylorEstimate := by
  intro Λ W σ _ _ _ _ c Ψ κ δ g a h P hΨ hc hDegAux hg
  have hP : HasFilteredTaylorBounds c Ψ κ δ a h g P := by
    rw [P.as_sum]
    refine Finset.sum_induction _ (HasFilteredTaylorBounds c Ψ κ δ a h g) (fun _ _ => HasFilteredTaylorBounds.add)
      (HasFilteredTaylorBounds.topPath g) fun m hm => ?_
    exact (filtered_taylor_bounds_monomial hΨ hc hDegAux m _).mono hΨ ((le_totalDegree hm).trans hg)
  obtain ⟨h1, -, h2⟩ := hP
  rw [taylor_remainder_apply] at h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

end ArithmeticCore.UniformSelection.AuxVar

end

end

section

noncomputable section
namespace ArithmeticCore.UniformSelection.AuxVar
open scoped ENNReal

theorem weight_series_eq (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞) :
    chartWeightSeries p (s := s) (m := m) x (fun _ => True) = ∏ v : Fin s × Fin m, (1 - x ^ chartVariableWeight p v)⁻¹ := by
  rw [← WittAuxiliary.tsum_prod_pow_eq_prod_inv]
  unfold chartWeightSeries
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin m) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  rw [if_pos trivial, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul]
  rw [← pow_mul, mul_comm]

theorem chart_weight_series_ne_zero_ne_top (p : ℕ) [Fact p.Prime] {s m : ℕ} {x : ℝ≥0∞} (hx : x < 1) :
    chartWeightSeries p (s := s) (m := m) x (fun _ => True) ≠ 0 ∧
      chartWeightSeries p (s := s) (m := m) x (fun _ => True) ≠ ⊤ := by
  rw [weight_series_eq]
  refine ⟨Finset.prod_ne_zero_iff.2 fun v _ =>
    ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top),
    ENNReal.prod_ne_top fun v _ => ENNReal.inv_ne_top.2 ?_⟩
  have hw : chartVariableWeight p v ≠ 0 :=
    mul_ne_zero (Nat.succ_ne_zero _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact (tsub_pos_of_lt (pow_lt_one₀ zero_le hx hw)).ne'

def halfRoot (N : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((N : ℝ)⁻¹)

theorem half_root_pow {N : ℕ} (hN : N ≠ 0) : halfRoot N ^ N = 2⁻¹ := by
  unfold halfRoot
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN),
    ENNReal.rpow_one]

theorem half_root_pos (N : ℕ) : 0 < halfRoot N :=
  ENNReal.rpow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) (ENNReal.inv_ne_top.2 two_ne_zero)

theorem half_root_lt_one {N : ℕ} (hN : N ≠ 0) : halfRoot N < 1 := by
  by_contra h
  have h1 : 1 ≤ halfRoot N ^ N := one_le_pow₀ (not_lt.1 h)
  rw [half_root_pow hN] at h1
  exact absurd h1 (by norm_num)

end ArithmeticCore.UniformSelection.AuxVar

theorem ArithmeticCore.UniformSelection.AuxVar.chart_weight_normalization : ∀ (p : ℕ) [Fact p.Prime], ArithmeticCore.UniformSelection.AuxVar.ChartWeightNormalization p := by
  intro p _ s l _
  have hN : p ^ 2 ^ l ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hx := ArithmeticCore.UniformSelection.AuxVar.half_root_lt_one hN
  exact ⟨_, ArithmeticCore.UniformSelection.AuxVar.half_root_pos _, hx, ArithmeticCore.UniformSelection.AuxVar.half_root_pow hN,
    ArithmeticCore.UniformSelection.AuxVar.chart_weight_series_ne_zero_ne_top p hx⟩

end

end
