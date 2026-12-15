/- Reading edition
Shows elements satisfying small relations have bounded algebraic size, the basis
logarithmic determinant is nonzero, and x·y⁻¹ ∈ O iff v(x) ≤ v(y), assembling these into a
separation result.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.D.DegreeBoundFromInvertedCoordinate
import P.Arithmetic.V.ValuativeTracePolynomiality
import P.Arithmetic.I.InvertingIndependentCoordinates
import P.GeometricBounds.D.DivisorialSectionBoundsAndSeparation

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone

open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm

namespace separation_from_bounded_witnesses

theorem alg_of_size_mono2 {ι L : Type} [CommRing L] {y : ι → L} {x : L} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hB, hz⟩ := hx
  exact ⟨H, hH, (polynomial_bound_properties2 (Option ι) PUnit g g' H H).1 h hB, hz⟩

theorem alg_of_size_of_small_relation {ι L : Type} [CommRing L] {y : ι → L} {x : L} {g : ℕ} (hg : 2 ≤ g)
    (H : MvPolynomial (Option ι) ℤ) (hH : H ≠ 0) (hB : Bounded2 2 H)
    (hz : aeval (fun o : Option ι => o.elim x y) H = 0) : AlgOfSize2 g y x :=
  ⟨H, hH, (polynomial_bound_properties2 (Option ι) PUnit 2 g H H).1 hg hB, hz⟩

theorem alg_of_size_coord_of_two_le2 {ι L : Type} [CommRing L] {y : ι → L} {g : ℕ} (hg : 2 ≤ g) (i : ι) :
    AlgOfSize2 g y (y i) := by
  refine alg_of_size_of_small_relation hg (X none - X (some i)) ?_ ?_ ?_
  · exact sub_ne_zero.2 ((MvPolynomial.X_injective (σ := Option ι) (R := ℤ)).ne (by simp))
  · rw [sub_eq_add_neg]
    have h1 := (polynomial_bound_properties2 (Option ι) PUnit 1 1 (X none) (X none)).2.2.1
    exact (polynomial_bound_properties2 (Option ι) PUnit 1 1 (X none) (-X (some i))).2.2.2.2.2.1 (h1 none)
      ((polynomial_bound_properties2 (Option ι) PUnit 1 1 (X (some i)) 0).2.2.2.2.1 (h1 (some i)))
  · simp

theorem alg_of_size_int_cast_of_nat_abs_le_two2 {ι L : Type} [CommRing L] {y : ι → L} {g : ℕ} (hg : 2 ≤ g) (c : ℤ)
    (hc : c.natAbs ≤ 2) : AlgOfSize2 g y (c : L) := by
  refine alg_of_size_of_small_relation hg (X none - C c) ?_ ?_ ?_
  · intro h
    have := congrArg (MvPolynomial.eval (fun _ : Option ι => (c + 1 : ℤ))) h
    simp at this
  · rw [sub_eq_add_neg]
    have h1 := (polynomial_bound_properties2 (Option ι) PUnit 1 1 (X none) (X none)).2.2.1
    exact (polynomial_bound_properties2 (Option ι) PUnit 1 1 (X none) (-C c)).2.2.2.2.2.1 (h1 none)
      ((polynomial_bound_properties2 (Option ι) PUnit 1 1 (C c) 0).2.2.2.2.1
        ((polynomial_bound_properties2 (Option ι) PUnit 1 1 (X none) 0).2.2.2.1 c (by simpa using hc)))
  · simp

abbrev toIndependentParameterField9 {n : ℕ} (X : DifferentialField n) : IndependentParameterField where
  K := X.K
  τ := Fin n
  y := X.τ
  indep := X.basis.1

theorem log_det_basis_ne_zero {n : ℕ} (X : DifferentialField n) : placeVolumeSum X.D X.τ ≠ 0 := by
  have hM : (Matrix.of fun a i => X.D a (X.τ i) / X.τ i) =
      Matrix.diagonal fun i => (X.τ i)⁻¹ := by
    ext a i
    rw [Matrix.of_apply, Matrix.diagonal_apply,
      show X.D a (X.τ i) = if a = i then 1 else 0 from X.dual a i]
    split_ifs with h
    · subst h; rw [one_div]
    · rw [zero_div]
  unfold placeVolumeSum
  rw [hM, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (X.basis.1.ne_zero i)

theorem mul_inv_mem_iff_valuation_le {K : Type} [Field K] (O : ValuationSubring K) {x y : K} (hy : y ≠ 0) :
    x * y⁻¹ ∈ O ↔ O.valuation x ≤ O.valuation y := by
  rw [← O.valuation_le_one_iff, map_mul, map_inv₀]
  have hWitness : O.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  constructor
  · intro h
    calc O.valuation x = O.valuation x * (O.valuation y)⁻¹ * O.valuation y := by
          rw [inv_mul_cancel_right₀ hWitness]
      _ ≤ 1 * O.valuation y := mul_le_mul_left h _
      _ = O.valuation y := one_mul _
  · intro h
    calc O.valuation x * (O.valuation y)⁻¹ ≤ O.valuation y * (O.valuation y)⁻¹ :=
          mul_le_mul_left h _
      _ = 1 := mul_inv_cancel₀ hWitness

variable {G : ℕ → ℕ}

theorem alg_of_size_log_det (hG : ArithmeticCore.V.Vojta.Good G) (hL : Size2.BoxEstimates G) {n s : ℕ} (X : DifferentialField n)
    (hn : n ≤ s) (u : Fin n → X.K) (hu : ∀ i, AlgOfSize2 (G s) X.τ (u i)) :
    AlgOfSize2 (G^[4] s) X.τ (placeVolumeSum X.D u) := by
  obtain ⟨hMAux8, hR, -, -, -, -, -, hD, -⟩ := hL
  have h2 : 2 ≤ G s := le_trans (Nat.le_add_left 2 s) (hG.add_two_le_growth s)
  have hn1 : n ≤ G s := hn.trans (hG.lowerTail s).le
  have hc : ∀ j i, AlgOfSize2 (G s) X.τ (X.D j (X.τ i)) := by
    intro j i
    rw [show X.D j (X.τ i) = if j = i then 1 else 0 from X.dual j i]
    split_ifs
    · simpa using alg_of_size_int_cast_of_nat_abs_le_two2 (y := X.τ) h2 1 (by norm_num)
    · simpa using alg_of_size_int_cast_of_nat_abs_le_two2 (y := X.τ) h2 0 (by norm_num)
  have hDerivative : ∀ j i, AlgOfSize2 (G (G s)) X.τ (X.D j (u i)) := fun j i =>
    hD (toIndependentParameterField9 X) (G s) (X.D j) (u i)
      ⟨by show Fintype.card (Fin n) ≤ _; simpa using hn1,
        by show Fintype.card (Fin n) ≤ _; simpa using hn1, fun l => hc j l⟩ (hu i)
  have hEntryBound : ∀ j i, AlgOfSize2 (G (G (G s))) X.τ (X.D j (u i) / u i) := fun j i => by
    have h1 := (hMAux8 (toIndependentParameterField9 X) (G s) (u i) (u i) (hu i) (hu i)).2.2.2.1
    have h2 := (hMAux8 (toIndependentParameterField9 X) (G (G s)) (X.D j (u i)) (u i)⁻¹ (hDerivative j i)
      (alg_of_size_mono2 (le_refl _) h1)).2.1
    rw [div_eq_mul_inv]
    exact h2
  have hn3 : n ≤ G (G (G s)) := hn.trans (hG.le_growth_iterate 3 s)
  exact (hR (toIndependentParameterField9 X) (G (G (G s))) (Fin n)).2 (Matrix.of fun a i => X.D a (u i) / u i)
    (by simpa using hn3) (fun a i => hEntryBound a i)

end separation_from_bounded_witnesses

theorem separation_from_bounded_witnesses : SeparationFromBoundedWitnesses := by
  classical
  have mono := @separation_from_bounded_witnesses.alg_of_size_mono2
  have mem_iff := @separation_from_bounded_witnesses.mul_inv_mem_iff_valuation_le
  intro G G' hGG' hL hC hB2 hBoundAux12 s n m N r X e t b homogeneous_eq_span_variable_pow he ht hm hb
  have hG : ArithmeticCore.V.Vojta.Good G := hGG'.1
  obtain ⟨hMAux8, hR, -⟩ := id hL
  have hn : n ≤ s := homogeneous_eq_span_variable_pow.2.1
  have h2 : 2 ≤ G s := le_trans (Nat.le_add_left 2 s) (hG.add_two_le_growth s)
  obtain ⟨valSub, -, ht₀, hNoLe⟩ : ∃ O, IsDivisorial2 n O ∧ ContainsRationalsAndCoordinates O t ∧ ∀ u, ¬ X.Le O m b u := by
    unfold DifferentialField.HasDivisorialBound at hb
    push_neg at hb
    exact hb
  obtain ⟨hfin, hcard⟩ := hC (separation_from_bounded_witnesses.toIndependentParameterField9 X) (G s)
    (by show Fintype.card (Fin n) ≤ _; simpa using hn.trans (hG.lowerTail s).le)
  obtain ⟨Frame2, hFApplied, hFrameSpec⟩ : ∃ Frame2 : Finset (Fin n → X.K),
      (∀ u, u ∈ Frame2 ↔ ∀ i, AlgOfSize2 (G s) X.τ (u i)) ∧ Frame2.card ≤ G^[3] s := by
    refine ⟨Fintype.piFinset fun _ => hfin.toFinset, fun u => ?_, ?_⟩
    · simp only [Fintype.mem_piFinset, Set.Finite.mem_toFinset]
      rfl
    · rw [Fintype.card_piFinset_const, ← Set.ncard_eq_toFinset_card _ hfin]
      exact hG.twice_pow_le (i := 2) hcard (hn.trans (hG.le_growth_iterate 2 s))
  have hTauLe5 : ∀ i, AlgOfSize2 (G s) X.τ (X.τ i) := fun i =>
    separation_from_bounded_witnesses.alg_of_size_coord_of_two_le2 h2 i
  have hTauMem8 : X.τ ∈ Frame2 := (hFApplied _).2 hTauLe5
  obtain ⟨u₀, hAux4, hmax⟩ := Frame2.exists_max_image (fun u => valSub.valuation (placeVolumeSum X.D u))
    ⟨_, hTauMem8⟩
  set J := placeVolumeSum X.D u₀ with hIndexJ
  have hJNonneg : J ≠ 0 := by
    intro h0
    have h1 := hmax _ hTauMem8
    rw [h0, map_zero] at h1
    exact separation_from_bounded_witnesses.log_det_basis_ne_zero X
      ((Valuation.zero_iff _).1 (le_antisymm h1 zero_le))
  have hJs : AlgOfSize2 (G^[4] s) X.τ J :=
    separation_from_bounded_witnesses.alg_of_size_log_det hG hL X hn u₀ ((hFApplied _).1 hAux4)
  have hls : AlgOfSize2 (G^[5] s) X.τ (J ^ m)⁻¹ := by
    have hXm : Bounded2 (G^[4] s) (MvPolynomial.X 0 ^ m : MvPolynomial (Fin 1) ℤ) := by
      have h1 :=
        (polynomial_bound_properties2 (Fin 1) PUnit 1 1 (MvPolynomial.X 0) (MvPolynomial.X 0)).2.2.2.2.2.2.2.1
        ((polynomial_bound_properties2 (Fin 1) PUnit 1 1 (MvPolynomial.X 0) (MvPolynomial.X 0)).2.2.1 0) m
      exact (polynomial_bound_properties2 (Fin 1) PUnit _ _ (MvPolynomial.X 0 ^ m) 0).1
        (by rw [mul_one]; exact hm.trans (hG.le_growth_iterate 4 s)) h1
    have h1 : Bounded2 (G^[4] s) (1 : MvPolynomial (Fin 1) ℤ) := by
      have := (polynomial_bound_properties2 (Fin 1) PUnit (G^[4] s) 0 0 0).2.2.2.1 1 (Nat.one_le_two_pow)
      simpa using this
    have := (hR (separation_from_bounded_witnesses.toIndependentParameterField9 X) (G^[4] s) (Fin 1)).1 (fun _ => J) (J ^ m)⁻¹
      (fun _ => hJs) ⟨1, MvPolynomial.X 0 ^ m, h1, hXm, by simp [pow_ne_zero _ hJNonneg],
        by simp [pow_ne_zero _ hJNonneg]⟩
    exact this
  let tt : Fin n → X.K := fun i => if X.τ i ∈ valSub then X.τ i else (X.τ i)⁻¹
  let wf : {u // u ∈ Frame2} ⊕ (Fin n ⊕ Fin r) → X.K :=
    Sum.elim (fun u => placeVolumeSum X.D u.1 * J⁻¹) (Sum.elim tt t)
  let eqv := Fintype.equivFin ({u // u ∈ Frame2} ⊕ (Fin n ⊕ Fin r))
  let w : Fin (Fintype.card ({u // u ∈ Frame2} ⊕ (Fin n ⊕ Fin r))) → X.K := wf ∘ eqv.symm
  have hwf : ∀ c, ∃ k, w k = wf c := fun c => ⟨eqv c, by simp [w]⟩
  have hcont : ContainsRationalsAndCoordinates valSub w := by
    refine ⟨ht₀.1, fun k => ?_⟩
    show wf (eqv.symm k) ∈ valSub
    rcases eqv.symm k with u | i | j
    · exact (mem_iff valSub hJNonneg).2 (hmax _ u.2)
    · show (if X.τ i ∈ valSub then X.τ i else (X.τ i)⁻¹) ∈ valSub
      split_ifs with h
      · exact h
      · exact (valSub.mem_or_inv_mem (X.τ i)).resolve_left h
    · exact ht₀.2 j
  have hgen : ∀ i, X.τ i ∈ gen w := by
    intro i
    obtain ⟨k, hk⟩ := hwf (Sum.inr (Sum.inl i))
    have ht' : tt i ∈ gen w := IntermediateField.subset_adjoin _ _ ⟨k, hk⟩
    by_cases h : X.τ i ∈ valSub
    · rwa [show tt i = X.τ i by simp only [tt, h, ↓reduceIte]] at ht'
    · rw [show tt i = (X.τ i)⁻¹ by simp only [tt, h, ↓reduceIte]] at ht'
      have := inv_mem ht'
      rwa [inv_inv] at this
  have hsize : X.StructuralData (G^[6] s) w := by
    refine ⟨?_, fun k => ?_⟩
    · rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin,
        Fintype.card_fin]
      have hnr : n + r ≤ G^[1] s := hG.val_add_le (i := 0) hn ht.1
      exact hG.up (hG.val_add_le (i := 3) hFrameSpec (hG.up hnr (by norm_num))) (by norm_num)
    · show AlgOfSize2 _ X.τ (wf (eqv.symm k))
      rcases eqv.symm k with u | i | j
      · have h1 := separation_from_bounded_witnesses.alg_of_size_log_det hG hL X hn u.1 ((hFApplied _).1 u.2)
        have h2' := (hMAux8 (separation_from_bounded_witnesses.toIndependentParameterField9 X) (G^[4] s) J J hJs hJs).2.2.2.1
        exact (hMAux8 (separation_from_bounded_witnesses.toIndependentParameterField9 X) (G^[5] s) _ _
          (mono (hG.iterate_growth_le_tower (by norm_num) le_rfl) h1) h2').2.1
      · have h2' := (hMAux8 (separation_from_bounded_witnesses.toIndependentParameterField9 X) (G s) _ _ (hTauLe5 i) (hTauLe5 i)).2.2.2.1
        show AlgOfSize2 _ X.τ (if X.τ i ∈ valSub then X.τ i else (X.τ i)⁻¹)
        split_ifs
        · exact mono (hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl) (hTauLe5 i)
        · exact mono (hG.iterate_growth_le_tower (i := 2) (by norm_num) le_rfl) h2'
      · exact mono (hG.le_growth_iterate 6 s) (ht.2 j)
  have hTauBound6 : HasBoundedFieldGenerators (G^[6] s) X.τ := by
    obtain ⟨k, hk, w', hw', hGenAux2⟩ := homogeneous_eq_span_variable_pow.2.2
    exact ⟨homogeneous_eq_span_variable_pow.1, hn.trans (hG.le_growth_iterate 6 s), k, hk.trans (hG.le_growth_iterate 6 s), w',
      fun l => mono (hG.le_growth_iterate 6 s) (hw' l), hGenAux2⟩
  have hbl : b * (J ^ m)⁻¹ ∉ valSub := fun h =>
    hNoLe u₀ ((mem_iff valSub (pow_ne_zero _ hJNonneg)).1 h |>.trans_eq (map_pow _ _ _))
  obtain ⟨O', hUpper, hcont', hCoeffAux15⟩ :=
    ((hB2 (G^[6] s) n X hTauBound6).2.2 _ w valSub hsize).1 hgen hcont _ hbl
  have h7 : G (G^[6] s) ≤ G' s := hGG'.le (i := 7) (le_of_eq rfl) (by norm_num)
  refine ⟨O', (J ^ m)⁻¹, ?_, mono (hGG'.le le_rfl (by norm_num)) hls, hCoeffAux15, ?_⟩
  · obtain ⟨z, hz, hzs, hind⟩ := hUpper
    exact ⟨z, hz, fun i => mono h7 (hzs i), hind⟩
  · rintro f ⟨hfe, hRankLogLe⟩
    have hct : ContainsRationalsAndCoordinates O' t := ⟨hcont'.1, fun j => by
      obtain ⟨k, hk⟩ := hwf (Sum.inr (Sum.inr j))
      have := hcont'.2 k
      rw [hk] at this
      exact this⟩
    obtain ⟨u, hu, hle⟩ := hBoundAux12 s n m N r X e t homogeneous_eq_span_variable_pow he ht hm f hfe hRankLogLe O' hct
    obtain ⟨k, hk⟩ := hwf (Sum.inl ⟨u, (hFApplied _).2 hu.2⟩)
    have hwAux7 := hcont'.2 k
    rw [hk] at hwAux7
    have hJPow := (mem_iff O' hJNonneg).1 hwAux7
    refine (mem_iff O' (pow_ne_zero _ hJNonneg)).2 ?_
    rw [map_pow]
    exact hle.trans (pow_le_pow_left' hJPow m)

end ArithmeticCore.MilnorWood2.Cone
