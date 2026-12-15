/- Reading edition
Bounds filtration degrees of Witt variables and their pairwise differences, expands copied
polynomials as Taylor sums, and combines estimates to place products in a sum with
pair-vanishing subspaces.
-/

module
public import P.CoordinateModels.S.SevenSlotWeightBounds

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.WeightBounds
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

omit [Fact p.Prime] in
private theorem X_mem_filtration_of_le {σ : Type} (u : σ → ℤ) (v : σ) {x : ℤ} (h : u v ≤ x) :
    (X v : MvPolynomial σ K) ∈ (WittAuxiliary.weightFiltration2 K u).F x := by
  change ∀ a ∈ (X v : MvPolynomial σ K).support, Finsupp.weight u a ≤ x
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  simpa [ha, Finsupp.weight_apply, Finsupp.sum_single_index] using h

variable (p K m) in
def secondPairCoords : CoordinateFamily p (Fin 2) (CoordPolynomial K (sevenSlotDepth (m + 1))) := ![wittVariables p (sevenSlotDepth (m + 1)) K 2, wittVariables p (sevenSlotDepth (m + 1)) K 3]

variable (p K m) in
def etaOfScale : CoordinateFamily p (Fin 2) (CoordPolynomial K (sevenSlotDepth (m + 1))) :=
  ![wittVariables p (sevenSlotDepth (m + 1)) K 0 - wittVariables p (sevenSlotDepth (m + 1)) K 2, wittVariables p (sevenSlotDepth (m + 1)) K 1 - wittVariables p (sevenSlotDepth (m + 1)) K 3]

theorem has_witt_degree_bound_sub {S : Type} [CommRing S] {Φ : WittAuxiliary.Filtration2 S} {g : ℤ} {a b : WittVector p S} (ha : WittAuxiliary.HasWittDegreeBound Φ g m a)
    (hb : WittAuxiliary.HasWittDegreeBound Φ g m b) : WittAuxiliary.HasWittDegreeBound Φ g m (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg2

theorem wittVariable_degree_one_of_mem {T : Finset (Fin 7)} {l : Fin 7} (hl : l ≠ 6) (h : l ∈ T) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p _ K (m + 1) T) 1 m (wittVariables p (sevenSlotDepth (m + 1)) K l) := by
  intro j hj
  have hd : sevenSlotDepth (m + 1) l = m + 1 := ite_eq_right hl
  simp only [wittVariables, WittVector.coeff_mk, show j < sevenSlotDepth (m + 1) l by omega, ↓reduceDIte]
  exact X_mem_filtration_of_le _ _ (by simp [scaledCoordWeight, h, hd])

theorem wittVariable_degree_zero_of_not_mem {T : Finset (Fin 7)} {l : Fin 7} (h : l ∉ T) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p _ K (m + 1) T) 0 m (wittVariables p (sevenSlotDepth (m + 1)) K l) := by
  intro j _
  by_cases hj : j < sevenSlotDepth (m + 1) l
  · simp only [wittVariables, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact X_mem_filtration_of_le _ _ (by simp [scaledCoordWeight, h])
  · simp only [wittVariables, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact zero_mem _

theorem wittVariable_sub_const_degree_neg {y : CoordinateFamily p (Fin 7) K} {l : Fin 7} (hl : l ≠ 6) :
    WittAuxiliary.HasWittDegreeBound (vanishingFiltration _ K (m + 1) Finset.univ y) (-1) m
      (wittVariables p (sevenSlotDepth (m + 1)) K l - CoordinateFamily.map (C : K →+* CoordPolynomial K (sevenSlotDepth (m + 1))) y l) := by
  intro j hj
  have hd : sevenSlotDepth (m + 1) l = m + 1 := ite_eq_right hl
  set τ := (translateWitt (sevenSlotDepth (m + 1)) K y).toRingHom
  have hC : WittVector.map τ (CoordinateFamily.map (C : K →+* CoordPolynomial K (sevenSlotDepth (m + 1))) y l) = CoordinateFamily.map C y l := by
    refine WittVector.ext fun n => ?_
    simp only [CoordinateFamily.map, WittVector.map_coeff]; exact (translateWitt _ K y).commutes _
  have h1 : ∀ i ≤ m, (WittVector.map τ (wittVariables p _ K l)).coeff i =
      ((CoordinateFamily.map (C : K →+* CoordPolynomial K (sevenSlotDepth (m + 1))) y + wittVariables p (sevenSlotDepth (m + 1)) K) l).coeff i := fun i hi => by
      rw [WittVector.map_coeff]
      simp only [wittVariables, WittVector.coeff_mk, show i < sevenSlotDepth (m + 1) l by omega, ↓reduceDIte]
      exact ev_X _ _
  have hc : τ ((wittVariables p _ K l - CoordinateFamily.map C y l).coeff j) = (wittVariables p (sevenSlotDepth (m + 1)) K l).coeff j := by
    rw [← WittVector.map_coeff, map_sub, hC]
    refine WittAuxiliary.truncate_eq_iff_coeff.mp ?_ j hj
    rw [map_sub, WittAuxiliary.truncate_eq_iff_coeff.mpr h1, ← map_sub, Pi.add_apply, add_sub_cancel_left]
  refine AddSubgroup.mem_comap.mpr ?_
  change τ _ ∈ _
  rw [hc]
  simp only [wittVariables, WittVector.coeff_mk, show j < sevenSlotDepth (m + 1) l by omega, ↓reduceDIte]
  exact X_mem_filtration_of_le _ _ (by simp [scaledCoordWeight, hd])

theorem secondPair_degree_one (l : Fin 2) : WittAuxiliary.HasWittDegreeBound (weightFiltration p _ K (m + 1) Finset.univ) 1 m (secondPairCoords p K m l) := by
  fin_cases l
  exacts [wittVariable_degree_one_of_mem (l := 2) (by decide) (Finset.mem_univ _),
    wittVariable_degree_one_of_mem (l := 3) (by decide) (Finset.mem_univ _)]

theorem secondPair_degree_zero {T : Finset (Fin 7)} (h2 : 2 ∉ T) (h3 : 3 ∉ T) (l : Fin 2) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p _ K (m + 1) T) 0 m (secondPairCoords p K m l) := by
  fin_cases l
  exacts [wittVariable_degree_zero_of_not_mem (l := 2) h2, wittVariable_degree_zero_of_not_mem (l := 3) h3]

theorem pairDifference_degree_one (l : Fin 2) : WittAuxiliary.HasWittDegreeBound (weightFiltration p _ K (m + 1) Finset.univ) 1 m (etaOfScale p K m l) := by
  have h (a b : Fin 7) (ha : a ≠ 6) (hb : b ≠ 6) :=
    has_witt_degree_bound_sub (wittVariable_degree_one_of_mem (p := p) (K := K) (m := m) ha (Finset.mem_univ a))
      (WittAuxiliary.HasWittDegreeBound.mono (WittAuxiliary.weightFiltration_monotone _) (wittVariable_degree_one_of_mem hb (Finset.mem_univ b)) le_rfl)
  fin_cases l
  exacts [h 0 2 (by decide) (by decide), h 1 3 (by decide) (by decide)]

theorem pairDifference_degree_zero_tail (l : Fin 2) : WittAuxiliary.HasWittDegreeBound (weightFiltration p _ K (m + 1) {4, 5, 6}) 0 m (etaOfScale p K m l) := by
  fin_cases l
  exacts [has_witt_degree_bound_sub (wittVariable_degree_zero_of_not_mem (l := 0) (by decide)) (wittVariable_degree_zero_of_not_mem (l := 2) (by decide)),
    has_witt_degree_bound_sub (wittVariable_degree_zero_of_not_mem (l := 1) (by decide)) (wittVariable_degree_zero_of_not_mem (l := 3) (by decide))]

theorem pairDifference_translated_degree_neg {y : CoordinateFamily p (Fin 7) K} (h0 : y 2 = y 0) (h1 : y 3 = y 1) (l : Fin 2) :
    WittAuxiliary.HasWittDegreeBound (vanishingFiltration _ K (m + 1) Finset.univ y) (-1) m (etaOfScale p K m l) := by
  have h (a b : Fin 7) (ha : a ≠ 6) (hb : b ≠ 6) (hab : y b = y a) :
      WittAuxiliary.HasWittDegreeBound (vanishingFiltration _ K (m + 1) Finset.univ y) (-1) m (wittVariables p (sevenSlotDepth (m + 1)) K a - wittVariables p _ K b) := by
    have e : wittVariables p (sevenSlotDepth (m + 1)) K a - wittVariables p _ K b =
        (wittVariables p _ K a - CoordinateFamily.map C y a) - (wittVariables p _ K b - CoordinateFamily.map C y b) := by
      simp only [CoordinateFamily.map, hab]; ring
    rw [e]; exact has_witt_degree_bound_sub (wittVariable_sub_const_degree_neg ha) (wittVariable_sub_const_degree_neg hb)
  fin_cases l
  exacts [h 0 2 (by decide) (by decide) h0, h 1 3 (by decide) (by decide) h1]

theorem pairDifference_monomial_mem_vanishing (v : Fin 3) {θ : ℝ} {I : WittMultiIndex (constantDepth 2 (m + 1))} (hI : θ < indexWeight p 1 I) :
    ev K _ (etaOfScale p K m) (monomial I 1) ∈ pairSignatureVanishingSpace p K m v θ := by
  refine Submodule.mem_iInf _ |>.mpr fun z => ?_
  exact ev_monomial_mem_translatedAbove seven_slot_depth_le (pairDifference_translated_degree_neg (y := integerWittPoint p K (pairSignature v z)) rfl rfl) hI

theorem copyIndex_eq_taylor_sum (A : CoordPolynomial K (constantDepth 2 (m + 1))) :
    copyIndex p K m A = ∑ I ∈ (wittAdditionPullback p _ K A).support,
      ev K _ (secondPairCoords p K m) (D p K I A) * ev K _ (etaOfScale p K m) (monomial I 1) := by
  have e : (![wittVariables p (sevenSlotDepth (m + 1)) K 0, wittVariables p (sevenSlotDepth (m + 1)) K 1] : CoordinateFamily p (Fin 2) (CoordPolynomial K (sevenSlotDepth (m + 1)))) =
      secondPairCoords p K m + etaOfScale p K m := by
    funext l; fin_cases l <;> simp [secondPairCoords, etaOfScale]
  show ev K _ ![wittVariables p (sevenSlotDepth (m + 1)) K 0, wittVariables p (sevenSlotDepth (m + 1)) K 1] A = _
  rw [e]
  exact ev_add_taylor _ _ _ subset_rfl

theorem copyIndex_mul_mul_mem_sup (v : Fin 3) {γ μ θ N : ℝ} {𝒦 : Submodule K (CoordPolynomial K (sevenSlotDepth (m + 1)))} {P A : CoordPolynomial K (constantDepth 2 (m + 1))}
    (hP : P ∈ weightAtMost p _ K 1 μ) (hA : A ∈ weightAtMost p _ K 1 γ)
    (hK : ∀ R, R ∈ weightAtMost p _ K 1 (γ + θ) → R ∈ weightBelow p _ K (indicatorWeight2 {4, 5, 6}) θ →
      R ∈ weightAtMost p _ K (indicatorWeight2 {0, 1}) (4 * θ) → copyIndex p K m P * R ∈ 𝒦)
    (hN : μ + γ + θ ≤ N) {Q : CoordPolynomial K (sevenSlotDepth (m + 1))} (hQ : Q ∈ weightBelow p _ K 1 θ) :
    copyIndex p K m (P * A) * Q ∈ 𝒦 ⊔ (pairSignatureVanishingSpace p K m v (3 * θ) ⊓ truncatedSpace p _ K N) := by
  rw [map_mul, mul_assoc, copyIndex_eq_taylor_sum A, Finset.sum_mul, Finset.mul_sum]
  refine Submodule.sum_mem _ fun I _ => ?_
  set d := indexWeight p 1 I
  set E := ev K _ (secondPairCoords p K m) (D p K I A)
  set H := ev K _ (etaOfScale p K m) (monomial I 1)
  have hD := deriv_mem_weightedDegLe I hA
  have hE : E ∈ weightAtMost p _ K 1 (γ - d) := by
    simpa only [indicatorWeight_univ, Int.cast_one, one_mul] using ev_mem_degreeSubmodule seven_slot_depth_le zero_le_one secondPair_degree_one hD
  have hI1 : (monomial I 1 : CoordPolynomial K (constantDepth 2 (m + 1))) ∈ weightAtMost p _ K 1 d := mem_weightAtMost_iff.mpr fun a ha => by
    rw [Finset.mem_singleton.mp (support_monomial_subset ha)]
  have hH : H ∈ weightAtMost p _ K 1 d := by
    simpa only [indicatorWeight_univ, Int.cast_one, one_mul] using ev_mem_degreeSubmodule seven_slot_depth_le zero_le_one pairDifference_degree_one hI1
  by_cases hI : 3 * θ < d
  ·
    refine Submodule.mem_sup_right ⟨?_, ?_⟩
    · rw [show copyIndex p K m P * (E * H * Q) = H * (copyIndex p K m P * E * Q) by ring]
      exact pairVanishing_mul_mem (pairDifference_monomial_mem_vanishing v hI) _
    · exact weightBelow_anti_mono (fun _ => le_rfl) (by linarith)
        (mul_mem_weight_lt_of_le_lt (copyIndex_mem_weightAtMost hP) (mul_mem_weight_lt_of_le_lt (mul_mem_weightAtMost hE hH) hQ))
  ·
    refine Submodule.mem_sup_left (hK _ ?_ ?_ ?_)
    · exact relax_weight_bound (fun _ => le_rfl) (by linarith) (mem_weightAtMost_of_below (mul_mem_weight_lt_of_le_lt (mul_mem_weightAtMost hE hH) hQ))
    · have := mul_mem_weight_lt_of_le_lt (mul_mem_weightAtMost (ev_mem_degreeSubmodule seven_slot_depth_le le_rfl (secondPair_degree_zero (by decide) (by decide)) hD)
        (ev_mem_degreeSubmodule seven_slot_depth_le le_rfl pairDifference_degree_zero_tail hI1)) (weightBelow_anti_mono (indicatorWeight_le_one {4, 5, 6}) le_rfl hQ)
      exact weightBelow_anti_mono (fun _ => le_rfl) (by simp) this
    · have := mul_mem_weightAtMost (mul_mem_weightAtMost (ev_mem_degreeSubmodule (T := {0, 1}) seven_slot_depth_le le_rfl (secondPair_degree_zero (by decide) (by decide)) hD)
        (relax_weight_bound (indicatorWeight_le_one {0, 1}) le_rfl hH)) (mem_weightAtMost_of_below (weightBelow_anti_mono (indicatorWeight_le_one {0, 1}) le_rfl hQ))
      exact relax_weight_bound (fun _ => le_rfl) (by push_cast; linarith) this

end AuxiliaryTheory.CoordinateModels.WittPolynomials.WeightBounds
