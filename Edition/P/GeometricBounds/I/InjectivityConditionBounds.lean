/- Reading edition
Bounds iterated exponentials and products of polynomial differences, and expresses
injectivity of mapped marked values as a nonvanishing product over chosen coordinates,
giving a bounded injectivity condition.
-/

import P.GeometricBounds.M.MarkedHeightReductionDependencies
import P.Vojta.B.BoundedIntegerPolynomialClosure

noncomputable section

open MvPolynomial ArithmeticCore.V.Vojta

namespace ArithmeticCore.MilnorWood2.StepBounds.Scheme2
open Genus2

private theorem ex_monotone4 : Monotone ex := fun a b h =>
  (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem le_ex (a : ℕ) : a ≤ ex a :=
  (Nat.le_add_right a 2).trans (Nat.le_self_pow (by omega) _)

private theorem le_iterate_ex (k a : ℕ) : a ≤ ex^[k] a := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (le_ex _)

private theorem iterate_ex_mono {k k' a a' : ℕ} (hk : k ≤ k') (ha : a ≤ a') : ex^[k] a ≤ ex^[k'] a' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Function.iterate_add_apply]
  exact (ex_monotone4.iterate k ha).trans (ex_monotone4.iterate k (le_iterate_ex d a'))

private theorem product_bound_le (g n : ℕ) :
    genusBound2 g * (4 * g + 1) ^ (n * n) ≤ markedPresentationBound g n ∧ genusBound2 g + n * n * 2 ≤ markedPresentationBound g n := by
  set m := genusBound2 (g + n) with hm
  have hg : genusBound2 g ≤ m := iterate_ex_mono (ex_monotone4.iterate 9 (Nat.le_add_right g n)) (Nat.le_add_right g n)
  have hn : g + n ≤ m := le_iterate_ex _ _
  set Z := ex m with hDataZ
  have hsq : (m + 2) ^ 2 ≤ Z := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 4 * m + 1 ≤ Z := by nlinarith
  have hmm : m * m ≤ Z := by nlinarith
  have hMLeZ : m ≤ Z := by nlinarith
  have hZPos : 1 ≤ Z := by omega
  have hSqLeEx : (Z + 2) ^ 2 ≤ ex Z := Nat.pow_le_pow_right (by omega) (by omega)
  have hIterEq : markedPresentationBound g n = ex (ex Z) := rfl
  have hExMono : ex Z ≤ ex (ex Z) := le_ex _
  refine ⟨?_, ?_⟩
  · rw [hIterEq]
    refine le_trans ?_ hExMono
    calc genusBound2 g * (4 * g + 1) ^ (n * n) ≤ Z * Z ^ Z := by
          apply Nat.mul_le_mul (hg.trans hMLeZ)
          calc (4 * g + 1) ^ (n * n) ≤ Z ^ (n * n) := Nat.pow_le_pow_left (by omega) _
            _ ≤ Z ^ Z := Nat.pow_le_pow_right hZPos (by nlinarith)
      _ = Z ^ (Z + 1) := by ring
      _ ≤ (Z + 2) ^ (Z + 2) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · rw [hIterEq]
    refine le_trans ?_ hExMono
    have : n * n ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
    nlinarith


section Bounds
variable {σ : Type}

private theorem bounded_mono217 {a b : ℕ} {P : MvPolynomial σ ℤ} (h : a ≤ b) (hP : Bounded2 a P) : Bounded2 b P :=
  (polynomial_bound_properties2 σ σ a b P P).1 h hP

private theorem bounded_zero (a : ℕ) : Bounded2 a (0 : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ a a 0 0).2.1

private theorem bounded_X_sub_X4 (i i' : σ) : Bounded2 2 (X i - X i' : MvPolynomial σ ℤ) := by
  have h := polynomial_bound_properties2 σ σ 1 1 (X i) (-X i')
  rw [sub_eq_add_neg]
  exact h.2.2.2.2.2.1 (h.2.2.1 i) ((polynomial_bound_properties2 σ σ 1 1 (X i') 0).2.2.2.2.1 (h.2.2.1 i'))

private theorem bounded_rename54 {τ : Type} {a : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 a P) (f : σ → τ) :
    Bounded2 a (rename f P) :=
  (polynomial_bound_properties2 σ τ a a P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem bounded_mul62 {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 a P) (hQ : Bounded2 b Q) :
    Bounded2 (a + b) (P * Q) :=
  (polynomial_bound_properties2 σ σ a b P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_prod23 {ι : Type} {a : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, Bounded2 a (f i)) : Bounded2 (s.card * a) (∏ i ∈ s, f i) :=
  ((polynomial_bound_properties2 σ ι a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).2

end Bounds

private theorem exists_choice_prod_ne_iff {L : Type} [Field L] {n k : ℕ} (x : Fin n → ℕ → L) :
    (∃ c : Fin n → Fin n → Fin (k + 1), ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 < q.2),
      (x q.1 ((c q.1 q.2).1 + 1) - x q.2 ((c q.1 q.2).1 + 1)) ≠ 0) ↔
      ∀ i i', i < i' → ∃ j : Fin (k + 1), x i (j.1 + 1) ≠ x i' (j.1 + 1) := by
  classical
  constructor
  · rintro ⟨c, hc⟩ i i' h
    exact ⟨c i i', sub_ne_zero.1 (Finset.prod_ne_zero_iff.1 hc (i, i') (by simp [h]))⟩
  · intro h
    refine ⟨fun i i' => if hi : i < i' then (h i i' hi).choose else 0, Finset.prod_ne_zero_iff.2 fun q hq => ?_⟩
    have hq' : q.1 < q.2 := (Finset.mem_filter.1 hq).2
    simp only [hq', ↓reduceDIte]
    exact sub_ne_zero.2 (h _ _ hq').choose_spec

private theorem injective_map_val_iff (field_arithmetic_inputs : StepBoundInputs) (pointEval2 : PointEvaluationProperties2) {R L : Type} [CommRing R] [Field L]
    {g n : ℕ} (D : PointedFiltration R g n) (hD : D.IsStandard) (ρ : R →+* L) :
    Function.Injective (D.map ρ).val ↔
      ∀ i i', i < i' → ∃ j : Fin (4 * g + 1), ρ (D.val i (j.1 + 1)) ≠ ρ (D.val i' (j.1 + 1)) := by
  constructor
  · intro hinj i i' hii'
    by_contra imported_bound_spec
    push Not at imported_bound_spec
    have hC : (D.toSaturatedFiltration.map ρ).IsStandard :=
      ((field_arithmetic_inputs.cells.order_zero_constant_coeff.hReduce R g D.toSaturatedFiltration hD.1).2.2.2.2.2.1 L ρ).1
    have hp : ∀ i, IsPoint2 (D.toSaturatedFiltration.map ρ) (ρ ∘ D.val i) := fun i =>
      (((pointEval2 R g D.toSaturatedFiltration hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 L ρ).1
    have heq := ((pointEval2 L g _ hC).2 _ (hp i)).2.2.1 (ρ ∘ D.val i') (hp i') fun j hj => by
      obtain ⟨h1, h2⟩ := Set.mem_Icc.1 hj
      have := imported_bound_spec ⟨j - 1, by omega⟩
      rw [show j - 1 + 1 = j by omega] at this
      exact this.symm
    exact hii'.ne (hinj heq.symm)
  · intro h i i' heq
    by_contra hNonzero
    rcases lt_or_gt_of_ne hNonzero with hlt | hlt
    · obtain ⟨j, hj⟩ := h i i' hlt
      exact hj (congrFun heq (j.1 + 1))
    · obtain ⟨j, hj⟩ := h i' i hlt
      exact hj (congrFun heq (j.1 + 1)).symm

private theorem exists_extend_iff {α β γ : Type} [Zero γ] (e : α ↪ β) (f : α → γ) (φ : γ → Prop) (h0 : ¬ φ 0) :
    (∃ b, φ (Function.extend e f 0 b)) ↔ ∃ a, φ (f a) := by
  classical
  constructor
  · rintro ⟨b, hb⟩
    by_cases h : ∃ a, e a = b
    · obtain ⟨a, rfl⟩ := h
      exact ⟨a, by rwa [e.injective.extend_apply] at hb⟩
    · rw [Function.extend_apply' _ _ _ h] at hb
      exact absurd hb h0
  · rintro ⟨a, ha⟩
    exact ⟨e a, by rwa [e.injective.extend_apply]⟩


theorem injectivity_bound_holds : MarkedDiscriminantReduction := by
  intro field_arithmetic_inputs pointEval2 g n N S co hg hS hInj hrange
  classical
  set B := Genus2.coordinateBox g
  let enumB2 : Fin B.card → ℕ × ℤ := fun k => (B.equivFin.symm k : ℕ × ℤ)
  have hEnum : Function.Injective enumB2 := Subtype.val_injective.comp B.equivFin.symm.injective
  have hRangeB : Set.range enumB2 = B := by
    ext p
    exact ⟨fun ⟨k, hk⟩ => hk ▸ (B.equivFin.symm k).2, fun hp => ⟨B.equivFin ⟨p, hp⟩, by simp [enumB2]⟩⟩
  obtain ⟨δ₀, hδ₀, hDiscr4⟩ := field_arithmetic_inputs.discr g B.card S enumB2 hg hS hEnum hRangeB
  have hmem : ∀ p ∈ coordinateBox g n, ∃ k, co k = p := fun p hp => by
    rw [← Finset.mem_coe, ← hrange] at hp
    exact hp
  have hMemLeft : ∀ k, (Sum.inl (enumB2 k) : PointedFiltrationCoord n) ∈ coordinateBox g n := fun k =>
    Finset.inl_mem_disjSum.2 (B.equivFin.symm k).2
  let idxLeft : Fin B.card → Fin N := fun k => (hmem _ (hMemLeft k)).choose
  have hIdxLeft : ∀ k, co (idxLeft k) = Sum.inl (enumB2 k) := fun k => (hmem _ (hMemLeft k)).choose_spec
  have hMemRight : ∀ (i : Fin n) (j : Fin (4 * g + 1)), (Sum.inr (i, j.1 + 1) : PointedFiltrationCoord n) ∈ coordinateBox g n := fun i j => by
    simp only [coordinateBox, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
    omega
  let idx₁ : Fin n → Fin (4 * g + 1) → Fin N := fun i j => (hmem _ (hMemRight i j)).choose
  have hCoIdx : ∀ i j, co (idx₁ i j) = Sum.inr (i, j.1 + 1) := fun i j => (hmem _ (hMemRight i j)).choose_spec
  let P : Finset (Fin n × Fin n) := Finset.univ.filter fun q => q.1 < q.2
  let polyFamily : Fin (genusBound2 g) × (Fin n → Fin n → Fin (4 * g + 1)) → MvPolynomial (Fin N) ℤ := fun t =>
    rename idxLeft (δ₀ t.1) * ∏ q ∈ P, (X (idx₁ q.1 (t.2 q.1 q.2)) - X (idx₁ q.2 (t.2 q.1 q.2)))
  obtain ⟨polyEnum, hsize⟩ := product_bound_le g n
  have hcard : Fintype.card (Fin (genusBound2 g) × (Fin n → Fin n → Fin (4 * g + 1))) ≤ markedPresentationBound g n := by
    simpa [Fintype.card_prod, Fintype.card_fun, ← pow_mul] using polyEnum
  let e := (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hcard)
  refine ⟨Function.extend e polyFamily 0, fun l => ?_, ?_⟩
  · by_cases h : ∃ t, e t = l
    · obtain ⟨t, rfl⟩ := h
      rw [e.injective.extend_apply]
      have hP : P.card ≤ n * n := (Finset.card_filter_le _ _).trans (by simp)
      exact bounded_mono217 (by omega) (bounded_mul62 (bounded_rename54 (hδ₀ t.1) idxLeft)
        (bounded_prod23 P _ fun q _ => bounded_X_sub_X4 _ _))
    · rw [Function.extend_apply' _ _ _ h]
      exact bounded_zero _
  · intro R _ D hunit hvalid hnormal hDisc L _ _ ρ
    have hIntegralIff : (∃ l, ρ (aeval (D.coordValue3 enumB2) (δ₀ l)) ≠ 0) ↔ IsIntegrallyClosed (D.toSaturatedFiltration.map ρ).ring :=
      hDiscr4 R D.toSaturatedFiltration hunit hvalid.1 hnormal hDisc L ρ
    have heval : ∀ t, ρ (aeval (D.coordinate9 ∘ co) (polyFamily t)) = ρ (aeval (D.coordValue3 enumB2) (δ₀ t.1)) *
        ∏ q ∈ P, (ρ (D.val q.1 ((t.2 q.1 q.2).1 + 1)) - ρ (D.val q.2 ((t.2 q.1 q.2).1 + 1))) := fun t => by
      have h₀ : (D.coordinate9 ∘ co) ∘ idxLeft = D.coordValue3 enumB2 := funext fun k => by
        simp [hIdxLeft, PointedFiltration.coordinate9, SaturatedFiltration.coordValue3]
      simp only [polyFamily, map_mul, map_prod, map_sub, aeval_rename, aeval_X, h₀, Function.comp_apply, hCoIdx]
      rfl
    show (∃ l, ρ (aeval (D.coordinate9 ∘ co) (Function.extend e polyFamily 0 l)) ≠ 0) ↔
      IsIntegrallyClosed (D.toSaturatedFiltration.map ρ).ring ∧ Function.Injective (D.map ρ).val
    refine (exists_extend_iff e polyFamily (fun P => ρ (aeval (D.coordinate9 ∘ co) P) ≠ 0) (by simp)).trans ?_
    rw [injective_map_val_iff field_arithmetic_inputs pointEval2 D hvalid ρ]
    refine Iff.trans ?_ (and_congr hIntegralIff (exists_choice_prod_ne_iff (k := 4 * g) fun i j => ρ (D.val i j)))
    simp only [heval, Prod.exists, mul_ne_zero_iff]
    exact ⟨fun ⟨l, c, h₁, h₂⟩ => ⟨⟨l, h₁⟩, c, h₂⟩, fun ⟨⟨l, h₁⟩, c, h₂⟩ => ⟨l, c, h₁, h₂⟩⟩

end ArithmeticCore.MilnorWood2.StepBounds.Scheme2
