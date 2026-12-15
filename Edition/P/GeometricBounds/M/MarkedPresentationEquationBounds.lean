/- Reading edition
Encodes marked presentations as integer polynomial equations in indexed coordinate
variables, proves size bounds for the polynomials via iterated exponential estimates, and
shows their solutions match presentations.
-/

import P.GeometricBounds.M.MarkedHeightReductionDependencies
import P.Vojta.B.BoundedIntegerPolynomialClosure

noncomputable section

open MvPolynomial ArithmeticCore.V.Vojta
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds.Scheme2
open Genus2

variable {g n N : ℕ} {co : Fin N → PointedFiltrationCoord n}

private def indexOfRange (hInjective43 : Function.Injective co) (q : PointedFiltrationCoord n) (hq : q ∈ Set.range co) : Fin N :=
  (Equiv.ofInjective co hInjective43).symm ⟨q, hq⟩

private theorem co_indexOfRange (hInjective43 : Function.Injective co) (q : PointedFiltrationCoord n) (hq : q ∈ Set.range co) :
    co (indexOfRange hInjective43 q hq) = q :=
  Equiv.apply_ofInjective_symm hInjective43 ⟨q, hq⟩

private def coordinateIndex3 (g : ℕ) (k : Fin (Genus2.coordinateBox g).card) : ℕ × ℤ := ((Genus2.coordinateBox g).equivFin.symm k).1

private theorem gapEnum_injective (g : ℕ) : Function.Injective (coordinateIndex3 g) :=
  Subtype.val_injective.comp (Genus2.coordinateBox g).equivFin.symm.injective

private theorem range_gapEnum (g : ℕ) : Set.range (coordinateIndex3 g) = Genus2.coordinateBox g := by
  ext q
  refine ⟨fun ⟨k, hk⟩ => hk ▸ ((Genus2.coordinateBox g).equivFin.symm k).2, fun hq => ⟨(Genus2.coordinateBox g).equivFin ⟨q, hq⟩, ?_⟩⟩
  simp [coordinateIndex3]

private theorem gap_mem_range (hrange : Set.range co = coordinateBox g n) (k : Fin (Genus2.coordinateBox g).card) :
    Sum.inl (coordinateIndex3 g k) ∈ Set.range co := by
  rw [hrange, coordinateBox, Finset.mem_coe, Finset.inl_mem_disjSum, ← Finset.mem_coe, ← range_gapEnum]
  exact ⟨k, rfl⟩

private def gapIndex (hInjective43 : Function.Injective co) (hrange : Set.range co = coordinateBox g n)
    (k : Fin (Genus2.coordinateBox g).card) : Fin N :=
  indexOfRange hInjective43 _ (gap_mem_range hrange k)

private def coeffOfCoordinates {A : Type} [CommRing A] (hInjective43 : Function.Injective co) (z : Fin N → A) (i : Fin n) (j : ℕ) : A :=
  if j = 0 then 1 else if h : (Sum.inr (i, j) : PointedFiltrationCoord n) ∈ Set.range co then z (indexOfRange hInjective43 _ h) else 0

private def coordVar4 {τ : Type} (hInjective43 : Function.Injective co) (v : Fin N → τ) (i : Fin n) (j : ℕ) :
    MvPolynomial τ ℤ :=
  if j = 0 then 1 else if h : (Sum.inr (i, j) : PointedFiltrationCoord n) ∈ Set.range co then X (v (indexOfRange hInjective43 _ h)) else 0

private theorem aeval_coordVar {τ A : Type} [CommRing A] (hInjective43 : Function.Injective co) (v : Fin N → τ) (x : τ → A)
    (i : Fin n) (j : ℕ) : aeval x (coordVar4 hInjective43 v i j) = coeffOfCoordinates hInjective43 (x ∘ v) i j := by
  unfold coordVar4 coeffOfCoordinates
  split_ifs <;> simp

private abbrev SlotIndex3 (g N : ℕ) : Type := Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)

private def variableEmbedding (hInjective43 : Function.Injective co) (hrange : Set.range co = coordinateBox g n) :
    Fin (Genus2.coordinateBox g).card ⊕ Fin (Genus2.coordinateBox g).card ⊕ Fin (2 * g + 3) → SlotIndex3 g N :=
  Sum.map (gapIndex hInjective43 hrange) (Sum.map (gapIndex hInjective43 hrange) id)

private def towerVarEmbedding (hInjective43 : Function.Injective co) (hrange : Set.range co = coordinateBox g n) :
    Fin (Genus2.coordinateBox g).card ⊕ Fin (2 * g) → SlotIndex3 g N :=
  Sum.elim (fun k => Sum.inl (gapIndex hInjective43 hrange k)) fun h => Sum.inr (Sum.inr (Fin.castAdd 3 h))

private def linearEquation (hInjective43 : Function.Injective co) (hrange : Set.range co = coordinateBox g n) (e : ℕ)
    (T : ℕ → ℕ → MvPolynomial (Fin (Genus2.coordinateBox g).card ⊕ Fin (2 * g)) ℤ) (i : Fin n) (l : ℕ) :
    MvPolynomial (SlotIndex3 g N) ℤ :=
  C ((small g ^ e : ℕ) : ℤ) * coordVar4 hInjective43 Sum.inl i l -
    ∑ j ∈ Finset.range (4 * g + 2), rename (towerVarEmbedding hInjective43 hrange) (T l j) * coordVar4 hInjective43 (Sum.inr ∘ Sum.inl) i j

private def eqns (hInjective43 : Function.Injective co) (hrange : Set.range co = coordinateBox g n) (S : Finset ℕ)
    (P₁ : Fin (genusBound2 g) → MvPolynomial (Fin (Genus2.coordinateBox g).card ⊕ Fin (Genus2.coordinateBox g).card ⊕ Fin (2 * g + 3)) ℤ)
    (e : ℕ) (T : ℕ → ℕ → MvPolynomial (Fin (Genus2.coordinateBox g).card ⊕ Fin (2 * g)) ℤ) :
    Fin (genusBound2 g) ⊕ (Fin n × Fin (4 * g + 2)) ⊕ (Fin n × Fin (4 * g + 2)) → MvPolynomial (SlotIndex3 g N) ℤ :=
  Sum.elim (fun i => rename (variableEmbedding hInjective43 hrange) (P₁ i)) (Sum.elim (fun a => linearEquation hInjective43 hrange e T a.1 a.2)
    fun a => if (a.2 : ℕ) ∈ S then coordVar4 hInjective43 (Sum.inr ∘ Sum.inl) a.1 a.2 else 0)

private theorem bounded_mono216 {σ : Type} {s t : ℕ} {p : MvPolynomial σ ℤ} (h : Bounded2 s p) (hst : s ≤ t) :
    Bounded2 t p :=
  (polynomial_bound_properties2 σ σ s t p p).1 hst h

private theorem lt_ex2 (x : ℕ) : x < ex x := by
  unfold ex
  calc x < x + 2 := by omega
    _ = (x + 2) ^ 1 := (pow_one _).symm
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem sq_le_ex (x : ℕ) : (x + 2) ^ 2 ≤ ex x :=
  Nat.pow_le_pow_right (by omega) (by omega)

private theorem ex_monotone4 : Monotone ex := fun a b h => by
  unfold ex
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem le_iterate_ex2 (k x : ℕ) : x ≤ ex^[k] x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (lt_ex2 _).le

private theorem iterate_ex_mono2 {k k' x x' : ℕ} (hk : k ≤ k') (hx : x ≤ x') : ex^[k] x ≤ ex^[k'] x' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Function.iterate_add_apply]
  exact ex_monotone4.iterate k (hx.trans (le_iterate_ex2 d x'))

private theorem iterationBound_monotone : Monotone genusBound2 := fun a b h => by
  unfold genusBound2
  exact iterate_ex_mono2 (iterate_ex_mono2 le_rfl h) h

private theorem equation_count_bound (g n : ℕ) :
    genusBound2 g + n * (4 * g + 2) + n * (4 * g + 2) ≤ markedPresentationBound g n ∧ genusBound2 g + (4 * g + 4) ≤ markedPresentationBound g n := by
  set H := genusBound2 (g + n)
  have h₁ : genusBound2 g ≤ H := iterationBound_monotone (by omega)
  have h₂ : g + n ≤ H := le_iterate_ex2 _ _
  have h₃ : (H + 2) ^ 2 ≤ ex H := sq_le_ex H
  have h₄ : (ex H + 2) ^ 2 ≤ ex (ex H) := sq_le_ex _
  have h₅ : ex (ex H) ≤ markedPresentationBound g n := by
    show ex (ex H) ≤ ex (ex (ex H))
    exact (lt_ex2 _).le
  have h₆ : (H + 2) ^ 4 ≤ ex (ex H) := by
    calc (H + 2) ^ 4 = ((H + 2) ^ 2) ^ 2 := by ring
      _ ≤ (ex H + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ ex (ex H) := h₄
  have hg : g ≤ H := by omega
  have hn : n ≤ H := by omega
  have h₇ : n * (4 * g + 2) ≤ H * (4 * H + 2) := Nat.mul_le_mul hn (by omega)
  constructor
  · nlinarith
  · nlinarith

private theorem bounded_zero {σ : Type} (s : ℕ) : Bounded2 s (0 : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ s s 0 0).2.1

private theorem bounded_X {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ 1 1 0 0).2.2.1 i

private theorem bounded_C {σ : Type} (s : ℕ) (m : ℤ) (hm : m.natAbs ≤ 2 ^ s) : Bounded2 s (C m : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ s s 0 0).2.2.2.1 m hm

private theorem bounded_neg2 {σ : Type} {s : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 s P) : Bounded2 s (-P) :=
  (polynomial_bound_properties2 σ σ s s P P).2.2.2.2.1 h

private theorem bounded_add2 {σ : Type} {s : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 s P) (hQ : Bounded2 s Q) :
    Bounded2 (s + 1) (P + Q) :=
  (polynomial_bound_properties2 σ σ s s P Q).2.2.2.2.2.1 hP hQ

private theorem bounded_mul61 {σ : Type} {s t : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 s P) (hQ : Bounded2 t Q) :
    Bounded2 (s + t) (P * Q) :=
  (polynomial_bound_properties2 σ σ s t P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_rename53 {σ τ : Type} {s : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 s P) (f : σ → τ) :
    Bounded2 s (rename f P) :=
  (polynomial_bound_properties2 σ τ s s P P).2.2.2.2.2.2.2.2.2.1 h f

private theorem bounded_sum26 {σ τ : Type} {s : ℕ} (t : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (h : ∀ i ∈ t, Bounded2 s (f i)) : Bounded2 (s + t.card) (∑ i ∈ t, f i) :=
  ((polynomial_bound_properties2 σ τ s s 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 t f h).1

private theorem bounded_coordVar {τ : Type} (hInjective43 : Function.Injective co) (v : Fin N → τ) (i : Fin n) (j : ℕ) :
    Bounded2 1 (coordVar4 hInjective43 v i j) := by
  unfold coordVar4
  split_ifs
  · simpa using bounded_C (σ := τ) 1 1 (by norm_num)
  · exact bounded_X _
  · exact bounded_zero 1

private theorem exists_padded_system {ι σ : Type} [Fintype ι] {m B : ℕ} (hm : Fintype.card ι ≤ m)
    (Q : ι → MvPolynomial σ ℤ) (hQ : ∀ a, Bounded2 B (Q a)) :
    ∃ P : Fin m → MvPolynomial σ ℤ, (∀ k, Bounded2 B (P k)) ∧
      ∀ {A : Type} [CommRing A] (x : σ → A), (∀ k, aeval x (P k) = 0) ↔ ∀ a, aeval x (Q a) = 0 := by
  classical
  obtain ⟨f⟩ : Nonempty (ι ↪ Fin m) := Function.Embedding.nonempty_of_card_le (by simpa using hm)
  refine ⟨Function.extend f Q 0, fun k => ?_, fun x => ⟨fun h a => ?_, fun h k => ?_⟩⟩
  · by_cases hk : ∃ a, f a = k
    · obtain ⟨a, rfl⟩ := hk
      rw [f.injective.extend_apply]
      exact hQ a
    · rw [Function.extend_apply' _ _ _ hk]
      exact bounded_zero B
  · have := h (f a)
    rwa [f.injective.extend_apply] at this
  · by_cases hk : ∃ a, f a = k
    · obtain ⟨a, rfl⟩ := hk
      rw [f.injective.extend_apply]
      exact h a
    · rw [Function.extend_apply' _ _ _ hk]
      simp

private theorem eqns_sized (hInjective43 : Function.Injective co) (hrange : Set.range co = coordinateBox g n) (S : Finset ℕ)
    (P₁ : Fin (genusBound2 g) → MvPolynomial (Fin (Genus2.coordinateBox g).card ⊕ Fin (Genus2.coordinateBox g).card ⊕ Fin (2 * g + 3)) ℤ)
    (hP₁ : ∀ i, Bounded2 (genusBound2 g) (P₁ i)) (e : ℕ)
    (T : ℕ → ℕ → MvPolynomial (Fin (Genus2.coordinateBox g).card ⊕ Fin (2 * g)) ℤ) (he : small g ^ e ≤ 2 ^ genusBound2 g)
    (hT : ∀ l j, Bounded2 (genusBound2 g) (T l j)) (a) : Bounded2 (genusBound2 g + (4 * g + 4)) (eqns hInjective43 hrange S P₁ e T a) := by
  rcases a with i | a | a
  · exact bounded_mono216 (bounded_rename53 (hP₁ i) _) (by omega)
  · have h₁ : Bounded2 (genusBound2 g + 1) (C ((small g ^ e : ℕ) : ℤ) * coordVar4 hInjective43 (Sum.inl : Fin N → SlotIndex3 g N) a.1 a.2) :=
      bounded_mul61 (bounded_C _ _ (by simpa using he)) (bounded_coordVar hInjective43 _ _ _)
    have h₂ := bounded_sum26 (Finset.range (4 * g + 2))
      (fun j => rename (towerVarEmbedding hInjective43 hrange) (T a.2 j) * coordVar4 hInjective43 (Sum.inr ∘ Sum.inl : Fin N → SlotIndex3 g N) a.1 j)
      fun j _ => bounded_mul61 (bounded_rename53 (hT _ _) _) (bounded_coordVar hInjective43 _ _ _)
    rw [Finset.card_range] at h₂
    have := bounded_add2 (bounded_mono216 h₁ (by omega : genusBound2 g + 1 ≤ genusBound2 g + 1 + (4 * g + 2))) (bounded_neg2 h₂)
    rw [← sub_eq_add_neg] at this
    exact bounded_mono216 this (by omega)
  · show Bounded2 _ (if (a.2 : ℕ) ∈ S then _ else _)
    split_ifs
    · exact bounded_mono216 (bounded_coordVar hInjective43 _ _ _) (by omega)
    · exact bounded_zero _

private theorem coordinate_map4 {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (D : PointedFiltration A g n) (q : PointedFiltrationCoord n) :
    (D.map ρ).coordinate9 q = ρ (D.coordinate9 q) := by
  rcases q with q | q <;> simp [PointedFiltration.coordinate9, PointedFiltration.map, SaturatedFiltration.map, SaturatedFiltration.c]

private theorem coord_mem_range (hrange : Set.range co = coordinateBox g n) (i : Fin n) {j : ℕ} (hjNe5 : j ≠ 0)
    (hj : j < 4 * g + 2) : (Sum.inr (i, j) : PointedFiltrationCoord n) ∈ Set.range co := by
  rw [hrange, coordinateBox, Finset.mem_coe, Finset.inr_mem_disjSum]
  simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
  omega

private theorem coordValue_eq_val (hInjective43 : Function.Injective co) (hrange : Set.range co = coordinateBox g n) {A : Type} [CommRing A]
    (D : PointedFiltration A g n) (i : Fin n) (hD : D.val i 0 = 1) {j : ℕ} (hj : j < 4 * g + 2) :
    coeffOfCoordinates hInjective43 (D.coordinate9 ∘ co) i j = D.val i j := by
  unfold coeffOfCoordinates
  split_ifs with h₀ h
  · rw [h₀, hD]
  · simp [co_indexOfRange, PointedFiltration.coordinate9]
  · exact absurd (coord_mem_range hrange i h₀ hj) h

private theorem value_eq_sum_range3 {A : Type} [CommRing A] (p : ℕ → A) (y : A⸨X⸩) (K : ℕ)
    (hy : ∀ j, K ≤ j → y.coeff (-(j : ℤ)) = 0) :
    nonpositiveCoeffPairing p y = ∑ j ∈ Finset.range K, y.coeff (-(j : ℤ)) * p j := by
  unfold nonpositiveCoeffPairing
  refine finsum_eq_sum_of_support_subset _ fun j hj => ?_
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hj (show y.coeff (-(j : ℤ)) * p j = 0 by rw [hy j (by omega), zero_mul])

private theorem coeff_shift_eq_zero_high {L R : Type} [CommRing L] [CommRing R] (ρ : L →+* R) (C : SaturatedFiltration L g)
    (hC : C.IsAdmissibleZeta) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (hΦ : IsLeadingScaledAuto 1 Φ) {l : ℕ} (hl : l < 4 * g + 2) (j : ℕ)
    (hj : 4 * g + 2 ≤ j) : (Φ ((C.map ρ).f l)).coeff (-(j : ℤ)) = 0 := by
  refine (hΦ (-(l : ℤ)) _ fun m hm => ?_).1 _ (by omega)
  have := hC l (m + l) (by omega)
  simp only [SaturatedFiltration.c, add_sub_cancel_right] at this
  simp [SaturatedFiltration.map, this]

private theorem eqns_zero_iff (hInjective43 : Function.Injective co) (hrange : Set.range co = coordinateBox g n) (S : Finset ℕ)
    (P₁ : Fin (genusBound2 g) → MvPolynomial (Fin (Genus2.coordinateBox g).card ⊕ Fin (Genus2.coordinateBox g).card ⊕ Fin (2 * g + 3)) ℤ)
    (e : ℕ) (T : ℕ → ℕ → MvPolynomial (Fin (Genus2.coordinateBox g).card ⊕ Fin (2 * g)) ℤ) {L R : Type} [CommRing L]
    [CommRing R] (ρ : L →+* R) (M : PointedFiltration L g n) (hM : ∀ i, M.val i 0 = 1) (z : Fin N → R) (b : Fin (2 * g) → R)
    (u : Fin 3 → R) :
    (∀ a, aeval (Sum.elim (ρ ∘ M.coordinate9 ∘ co) (Sum.elim z (Fin.append b u))) (eqns hInjective43 hrange S P₁ e T a) = 0) ↔
      (∀ k, aeval (Sum.elim (ρ ∘ M.toSaturatedFiltration.coordValue3 (coordinateIndex3 g))
        (Sum.elim (z ∘ gapIndex hInjective43 hrange) (Fin.append b u))) (P₁ k) = 0) ∧
      (∀ (i : Fin n) (l : Fin (4 * g + 2)), (small g : R) ^ e * ρ (M.val i l) =
        ∑ j ∈ Finset.range (4 * g + 2),
          aeval (Sum.elim (ρ ∘ M.toSaturatedFiltration.coordValue3 (coordinateIndex3 g)) b) (T l j) * coeffOfCoordinates hInjective43 z i j) ∧
      (∀ (i : Fin n) (j : Fin (4 * g + 2)), (j : ℕ) ∈ S → coeffOfCoordinates hInjective43 z i j = 0) := by
  have h₁ : Sum.elim (ρ ∘ M.coordinate9 ∘ co) (Sum.elim z (Fin.append b u)) ∘ variableEmbedding hInjective43 hrange =
      Sum.elim (ρ ∘ M.toSaturatedFiltration.coordValue3 (coordinateIndex3 g)) (Sum.elim (z ∘ gapIndex hInjective43 hrange) (Fin.append b u)) := by
    funext v
    rcases v with k | k | k <;> simp [variableEmbedding, gapIndex, co_indexOfRange, PointedFiltration.coordinate9, SaturatedFiltration.coordValue3]
  have h₂ : Sum.elim (ρ ∘ M.coordinate9 ∘ co) (Sum.elim z (Fin.append b u)) ∘ towerVarEmbedding hInjective43 hrange =
      Sum.elim (ρ ∘ M.toSaturatedFiltration.coordValue3 (coordinateIndex3 g)) b := by
    funext v
    rcases v with k | k <;> simp [towerVarEmbedding, gapIndex, co_indexOfRange, PointedFiltration.coordinate9, SaturatedFiltration.coordValue3]
  have h₃ : Sum.elim (ρ ∘ M.coordinate9 ∘ co) (Sum.elim z (Fin.append b u)) ∘ Sum.inl = (M.map ρ).coordinate9 ∘ co := by
    funext p
    simp [coordinate_map4]
  have h₄ : Sum.elim (ρ ∘ M.coordinate9 ∘ co) (Sum.elim z (Fin.append b u)) ∘ (Sum.inr ∘ Sum.inl) = z := by
    funext p
    simp
  simp only [Sum.forall, eqns, Sum.elim_inl, Sum.elim_inr, aeval_rename, h₁, Prod.forall, linearEquation, map_sub, map_mul,
    map_sum, aeval_C, aeval_coordVar, h₂, h₃, h₄, sub_eq_zero, apply_ite (aeval _), map_zero, ite_eq_right_iff]
  refine and_congr Iff.rfl (and_congr (forall_congr' fun i => forall_congr' fun l => ?_) Iff.rfl)
  rw [coordValue_eq_val hInjective43 hrange (M.map ρ) i (by simp [PointedFiltration.map, hM]) l.2]
  simp [PointedFiltration.map]

theorem marked_presentation_bound_holds : MarkedSectionEquationReduction := by
  intro hFieldInputs hModelMetric linear hStructure transfer g n N S₀ co hg hSZero hInjective43 hrange S hS
  obtain ⟨P₁, hFormSpec, hP₁⟩ :=
    hFieldInputs.form g _ S₀ (coordinateIndex3 g) hg hSZero (gapEnum_injective g) (range_gapEnum g) S hS
  obtain ⟨e, T, he, hTSpec, hT⟩ := transfer g _ S₀ (coordinateIndex3 g) hg hSZero (gapEnum_injective g) (range_gapEnum g)
  obtain ⟨P, hPb, hP⟩ := exists_padded_system (m := markedPresentationBound g n) (B := markedPresentationBound g n)
    (by have := (equation_count_bound g n).1; simp; omega) (eqns hInjective43 hrange S P₁ e T)
    fun a => bounded_mono216 (eqns_sized hInjective43 hrange S P₁ hFormSpec e T he hTSpec a) (equation_count_bound g n).2
  refine ⟨P, hPb, fun L R _ _ _ ρ M hM z b => ?_⟩
  have hFirstCol : ∀ i, M.val i 0 = 1 := fun i => (hM.2.2 i).1
  simp only [hP, eqns_zero_iff hInjective43 hrange S P₁ e T ρ M hFirstCol]
  obtain ⟨hiff, hsub⟩ := hP₁ L R ρ M.toSaturatedFiltration hM.1 (z ∘ gapIndex hInjective43 hrange) b
  have hunit : IsUnit ((small g : R) ^ e) := by
    have h₀ : (small g : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    simpa using ((isUnit_iff_ne_zero.mpr h₀).map ρ).pow e
  have hIsoCrit : ∀ Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩, IsLeadingScaledAuto 1 Φ →
      Φ ((M.toSaturatedFiltration.map ρ).subst_computed_inputs b) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 → ∀ (p : ℕ → R) (l : ℕ), l < 4 * g + 2 →
      ∑ j ∈ Finset.range (4 * g + 2), aeval (Sum.elim (ρ ∘ M.toSaturatedFiltration.coordValue3 (coordinateIndex3 g)) b) (T l j) * p j =
        (small g : R) ^ e * nonpositiveCoeffPairing p (Φ ((M.toSaturatedFiltration.map ρ).f l)) := by
    intro Φ hΦ hn p l hl
    rw [value_eq_sum_range3 p _ (4 * g + 2) (coeff_shift_eq_zero_high ρ M.toSaturatedFiltration hM.1.2.1 Φ hΦ hl), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hT L R ρ M.toSaturatedFiltration b Φ hM.1 hΦ hn l (by omega) j]
    ring
  refine ⟨⟨?_, ?_⟩, fun u hu u' hu' => hsub hu.1 hu'.1⟩
  · rintro ⟨D, ⟨hcs, hD2, Φ, ⟨hiso, hIsoSpec⟩, hn⟩, rfl⟩
    obtain ⟨u, hu⟩ := hiff.1 ⟨D.toSaturatedFiltration, hcs, by
      funext k
      simp [gapIndex, co_indexOfRange, PointedFiltration.coordinate9, SaturatedFiltration.coordValue3]⟩
    refine ⟨u, hu, fun i l => ?_, fun i j hj => ?_⟩
    · have hDFirst : D.val i 0 = 1 := (hD2.2 i).1
      rw [hIsoCrit Φ hiso.1 hn _ l l.2]
      congr 1
      have h₁ := hIsoSpec i l
      simp only [PointedFiltration.map, Function.comp_apply] at h₁
      rw [h₁, value_eq_sum_range3 _ _ (4 * g + 2) (coeff_shift_eq_zero_high ρ M.toSaturatedFiltration hM.1.2.1 Φ hiso.1 l.2),
        value_eq_sum_range3 _ _ (4 * g + 2) (coeff_shift_eq_zero_high ρ M.toSaturatedFiltration hM.1.2.1 Φ hiso.1 l.2)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [coordValue_eq_val hInjective43 hrange D i hDFirst (Finset.mem_range.1 hj)]
    · rw [coordValue_eq_val hInjective43 hrange D i (hD2.2 i).1 j.2]
      refine (hD2.2 i).2.1 j ?_
      rw [show D.order_nonpos_and_gap_encard_eq = S from hcs.1.2.2.1]
      exact hj
  · rintro ⟨u, hu, hV, hG⟩
    obtain ⟨D', hcs, hDSpec2⟩ := hiff.2 ⟨u, hu⟩
    have hStandard : D'.IsStandard := hcs.1.2.1
    have hWEqS : D'.order_nonpos_and_gap_encard_eq = S := hcs.1.2.2.1
    obtain ⟨Φ, hiso, hn⟩ := hcs.1.2.2.2
    have hStruct := ((hStructure L g n M hg hM.2).2.2.2.2.2.2 R ρ).1
    have hMapStd : (M.toSaturatedFiltration.map ρ).IsStandard := hStruct.1
    have hex := fun i => ((hModelMetric R g _ hMapStd).2 _ (hStruct.2 i)).2.2.2.2.2 D' 1 Φ hStandard hiso
    choose p' hp' using fun i => (hex i).1.exists
    refine ⟨⟨D', p'⟩, ⟨hcs, ⟨hStandard, fun i => (hp' i).1⟩, Φ, ⟨hiso, fun i j => (hp' i).2 j⟩, hn⟩, ?_⟩
    funext p
    obtain ⟨q, hq⟩ : ∃ q, co p = q := ⟨_, rfl⟩
    have hmem : q ∈ coordinateBox g n := by rw [← hq, ← Finset.mem_coe, ← hrange]; exact ⟨p, rfl⟩
    show PointedFiltration.coordinate9 _ (co p) = z p
    rw [hq]
    rcases q with q | ⟨i, j⟩
    · rw [coordinateBox, Finset.inl_mem_disjSum, ← Finset.mem_coe, ← range_gapEnum] at hmem
      obtain ⟨k, rfl⟩ := hmem
      have hk : gapIndex hInjective43 hrange k = p := hInjective43 ((co_indexOfRange hInjective43 _ _).trans hq.symm)
      have h₁ := congrFun hDSpec2 k
      simp only [SaturatedFiltration.coordValue3, Function.comp_apply, hk] at h₁
      simpa [PointedFiltration.coordinate9] using h₁
    · rw [coordinateBox, Finset.inr_mem_disjSum] at hmem
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and] at hmem
      have hz : coeffOfCoordinates hInjective43 z i j = z p := by
        unfold coeffOfCoordinates
        split_ifs with h₀ h₁
        · omega
        · exact congrArg z (hInjective43 ((co_indexOfRange hInjective43 _ _).trans hq.symm))
        · exact absurd ⟨p, hq⟩ h₁
      show p' i j = z p
      rw [← hz]
      refine (linear R g D' (p' i) hg hStandard).2 (M.toSaturatedFiltration.map ρ) 1 Φ (coeffOfCoordinates hInjective43 z i) hMapStd hiso
        (fun j hj => ⟨(hp' i).1.2.1 j hj, ?_⟩) (fun l hl => ?_) j (by omega)
      · rw [hWEqS] at hj
        have := (hS.2 j hj).2
        exact hG i ⟨j, by omega⟩ hj
      · apply hunit.mul_left_cancel
        rw [← (hp' i).2 l, ← hIsoCrit Φ hiso.1 hn _ l (by omega)]
        exact hV i ⟨l, by omega⟩

end ArithmeticCore.MilnorWood2.StepBounds.Scheme2
