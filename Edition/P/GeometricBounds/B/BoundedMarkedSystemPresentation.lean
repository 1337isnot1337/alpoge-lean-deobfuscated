/- Reading edition
Combines bounded form, discriminant and section equations with growth estimates and a dual
number calculation to construct a marked system presentation with trivial section tangent
kernels.
-/

import P.GeometricBounds.M.MarkedHeightReductionDependencies

noncomputable section

open MvPolynomial ArithmeticCore.V.Vojta
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds.Scheme2
open Cone Genus2

private theorem lt_ex (n : ℕ) : n < ex n := by
  have : n + 2 ≤ (n + 2) ^ (n + 2) := Nat.le_self_pow (by omega) _
  unfold ex; omega

private theorem ex_monotone : Monotone ex := fun a b h => by
  unfold ex
  calc (a + 2) ^ (a + 2) ≤ (b + 2) ^ (a + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem sq_add_two_le_ex (n : ℕ) : (n + 2) ^ 2 ≤ ex n := Nat.pow_le_pow_right (by omega) (by omega)

private theorem fourth_pow_add_two_le_ex {n : ℕ} (hn : 2 ≤ n) : (n + 2) ^ 4 ≤ ex n :=
  Nat.pow_le_pow_right (by omega) (by omega)

private theorem ex_iterate_mono_in_count (g : ℕ) : Monotone fun k => ex^[k] g :=
  monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']; exact (lt_ex _).le

private theorem le_iterate_ex (g k : ℕ) : k ≤ ex^[k] g := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => rw [Function.iterate_succ_apply']; exact Nat.succ_le_of_lt (ih.trans_lt (lt_ex _))

private theorem iterate_ex_le_iterate_growth {G : ℕ → ℕ} (hG : Good G) (k b : ℕ) : ex^[k] b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (ex_monotone ih).trans (hG.2 _)

private theorem growth_iterate_mono_in_count2 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : Monotone fun k => G^[k] b :=
  monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']; exact (lt_ex _).le.trans (hG.2 _)

private theorem iteration_count_mono : Monotone genusBound2 := fun a b h => by
  unfold genusBound2
  calc ex^[ex^[9] a] a ≤ ex^[ex^[9] a] b := ex_monotone.iterate _ h
    _ ≤ ex^[ex^[9] b] b := ex_iterate_mono_in_count b (ex_monotone.iterate 9 h)

private theorem ex_marked_bound_le_lift {G G' : ℕ → ℕ} (h : IteratedLift 1 G G') (g n : ℕ) : ex (markedPresentationBound g n) ≤ G' (g + n) := by
  set b := g + n
  have hIterAddLe : ex^[9] b + 4 ≤ ex^[10] b := by
    rw [show ex^[10] b = ex (ex^[9] b) from Function.iterate_succ_apply' ex 9 b]
    have := sq_add_two_le_ex (ex^[9] b)
    nlinarith
  have hT : ex^[9] b + 4 ≤ G^[99] b :=
    hIterAddLe.trans ((ex_iterate_mono_in_count b (by norm_num : 10 ≤ 99)).trans (iterate_ex_le_iterate_growth h.1 99 b))
  calc ex (markedPresentationBound g n) = ex^[4 + ex^[9] b] b := by
        rw [Function.iterate_add_apply]; rfl
    _ = ex^[ex^[9] b + 4] b := by rw [Nat.add_comm]
    _ ≤ G^[ex^[9] b + 4] b := iterate_ex_le_iterate_growth h.1 _ _
    _ ≤ G^[G^[99] b] b := growth_iterate_mono_in_count2 h.1 b hT
    _ ≤ G' b := h.2 b

private theorem count_le_ex_bound (g r : ℕ) (S₀ : Finset ℕ) (hGapSet : IsGapSet g S₀) (hr : r ≤ 2 ^ (2 * g)) :
    2 * (Genus2.coordinateBox g).card + (2 * g + 3) + r + genusBound2 g + small g + small g * (1 + ∑ i ∈ S₀, i) ≤
      ex (genusBound2 g) := by
  have hSelfPowLeEx : ∀ n, n ^ n ≤ ex n := fun n =>
    (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have ha : 4 * g + 4 ≤ ex g := by have := sq_add_two_le_ex g; nlinarith
  have h12 : ex g ≤ ex (ex g) := (lt_ex _).le
  have h23 : ex (ex g) ≤ ex (ex (ex g)) := (lt_ex _).le
  have hExThreeLeFour : ex (ex (ex g)) ≤ ex (ex (ex (ex g))) := (lt_ex _).le
  have h4 : ex (ex (ex (ex g))) ≤ genusBound2 g :=
    ex_iterate_mono_in_count g ((by norm_num : 4 ≤ 9).trans (le_iterate_ex g 9))
  have hcard : (Genus2.coordinateBox g).card = (4 * g + 2) * ((4 * g + 2) ^ 2 + 2 * g + 1) := by
    have h1 : ((4 * (g : ℤ) + 2) ^ 2 + 1 - -(2 * (g : ℤ))).toNat = (4 * g + 2) ^ 2 + 2 * g + 1 := by
      have : (4 * (g : ℤ) + 2) ^ 2 + 1 - -(2 * (g : ℤ)) = (((4 * g + 2) ^ 2 + 2 * g + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [this, Int.toNat_natCast]
    rw [Genus2.coordinateBox, Finset.card_product, Finset.card_range, Int.card_Icc, h1]
  have hN : 2 * (Genus2.coordinateBox g).card ≤ ex (ex g) := by
    rw [hcard]
    have h5 := fourth_pow_add_two_le_ex (n := ex g) (by omega)
    have hb : 4 * g + 2 ≤ ex g := by omega
    have hc : 2 * g + 1 ≤ ex g := by omega
    have hb2 : (4 * g + 2) ^ 2 ≤ ex g ^ 2 := Nat.pow_le_pow_left hb 2
    calc 2 * ((4 * g + 2) * ((4 * g + 2) ^ 2 + 2 * g + 1)) ≤ 2 * (ex g * (ex g ^ 2 + ex g)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul hb (by omega))
      _ ≤ (ex g + 2) ^ 4 := by nlinarith [Nat.zero_le (ex g ^ 4), Nat.zero_le (ex g ^ 3)]
      _ ≤ ex (ex g) := h5
  have hR : r ≤ ex (ex g) := by
    have e1 : 2 ^ (2 * g) ≤ (2 * g + 2) ^ (2 * g) := Nat.pow_le_pow_left (by omega) _
    have e2 : (2 * g + 2) ^ (2 * g) ≤ (2 * g + 2) ^ (2 * g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hExTwoGLeExEx : ex (2 * g) ≤ ex (ex g) := ex_monotone (by omega)
    have hExTwoGEq : ex (2 * g) = (2 * g + 2) ^ (2 * g + 2) := rfl
    omega
  have hW : small g ≤ ex (ex (ex g)) := by
    have h5 : (4 * g + 2) ^ 4 ≤ ex (ex g) :=
      (Nat.pow_le_pow_left (by omega) 4).trans (fourth_pow_add_two_le_ex (n := ex g) (by omega))
    calc small g ≤ ((4 * g + 2) ^ 4) ^ ((4 * g + 2) ^ 4) := Nat.factorial_le_pow _
      _ ≤ ex ((4 * g + 2) ^ 4) := hSelfPowLeEx _
      _ ≤ ex (ex (ex g)) := ex_monotone h5
  have hE : small g * (1 + ∑ i ∈ S₀, i) ≤ ex (ex (ex (ex g))) := by
    have hs : ∑ i ∈ S₀, i ≤ S₀.card * (2 * g) := by
      simpa using Finset.sum_le_card_nsmul S₀ id (2 * g) fun i hi => (hGapSet.2 i hi).2.le
    rw [hGapSet.1] at hs
    have h1 : 1 + ∑ i ∈ S₀, i ≤ ex (ex (ex g)) := by
      have := sq_add_two_le_ex (ex g)
      have : (4 * g + 4 + 2) ^ 2 ≤ (ex g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    calc small g * (1 + ∑ i ∈ S₀, i) ≤ ex (ex (ex g)) * ex (ex (ex g)) := Nat.mul_le_mul hW h1
      _ ≤ (ex (ex (ex g)) + 2) ^ 2 := by nlinarith
      _ ≤ ex (ex (ex (ex g))) := sq_add_two_le_ex _
  have hSixMulLeEx : 6 * genusBound2 g ≤ ex (genusBound2 g) := by have := sq_add_two_le_ex (genusBound2 g); nlinarith
  omega

private theorem card_marked_coordinate_box (g n : ℕ) :
    (coordinateBox g n).card = (Genus2.coordinateBox g).card + n * (4 * g + 1) := by
  simp [coordinateBox, Finset.card_disjSum, Finset.card_product]

private theorem dimension_le_growth {G G' : ℕ → ℕ} (h : IteratedLift 1 G G') (g n r : ℕ) (S₀ : Finset ℕ) (hg : 0 < g)
    (hGapSet : IsGapSet g S₀) (hr : r ≤ 2 ^ (2 * g)) :
    2 * (coordinateBox g n).card + (2 * g + 3) + r + markedPresentationBound g n + small g + small g * (1 + ∑ i ∈ S₀, i) ≤ G' (g + n) := by
  rw [card_marked_coordinate_box]
  have h₁ := count_le_ex_bound g r S₀ hGapSet hr
  have h₂ : ex (genusBound2 g) ≤ ex (genusBound2 (g + n)) := ex_monotone (iteration_count_mono (by omega))
  have h₃ : 2 * (n * (4 * g + 1)) ≤ ex (genusBound2 (g + n)) := by
    obtain ⟨b, hbEq4⟩ : ∃ b, b = g + n := ⟨_, rfl⟩
    rw [← hbEq4]
    have hb : (b + 2) ^ 3 ≤ ex b := Nat.pow_le_pow_right (by omega) (by omega)
    have hb' : ex b ≤ genusBound2 b := ex_iterate_mono_in_count b ((by norm_num : 1 ≤ 9).trans (le_iterate_ex b 9))
    have hn : n ≤ b := by omega
    have hg' : g ≤ b := by omega
    have hCubeBound : 2 * (b * (4 * b + 1)) ≤ (b + 2) ^ 3 := by
      rcases Nat.lt_or_ge b 2 with h2 | h2
      · have hb1 : b = 1 := by omega
        subst hb1
        norm_num
      · nlinarith [Nat.mul_le_mul_right (b * b) h2]
    have : 2 * (n * (4 * g + 1)) ≤ (b + 2) ^ 3 := by
      calc 2 * (n * (4 * g + 1)) ≤ 2 * (b * (4 * b + 1)) := by gcongr
        _ ≤ (b + 2) ^ 3 := hCubeBound
    exact this.trans (hb.trans (hb'.trans (lt_ex _).le))
  have h₄ : ex (genusBound2 (g + n)) ≤ markedPresentationBound g n := by
    show ex (genusBound2 (g + n)) ≤ ex (ex (ex (genusBound2 (g + n))))
    exact (lt_ex _).le.trans (lt_ex _).le
  have h₅ : 3 * markedPresentationBound g n ≤ ex (markedPresentationBound g n) := by have := sq_add_two_le_ex (markedPresentationBound g n); nlinarith
  have h₆ := ex_marked_bound_le_lift h g n
  omega

private theorem bounded_mono216 {σ : Type} {s t : ℕ} {p : MvPolynomial σ ℤ} (h : Bounded2 s p) (hst : s ≤ t) :
    Bounded2 t p :=
  ⟨h.1.trans hst, h.2.trans (Nat.pow_le_pow_right (by norm_num) hst)⟩

private theorem marked_map_id {R : Type} [CommRing R] {g n : ℕ} (M : PointedFiltration R g n) :
    M.map (RingHom.id R) = M := by
  obtain ⟨⟨filt, f⟩, val⟩ := M
  simp only [PointedFiltration.map, SaturatedFiltration.map, RingHom.coe_id, Function.id_comp, PointedFiltration.mk.injEq, SaturatedFiltration.mk.injEq, true_and,
    and_true]
  funext j
  ext l
  simp

private theorem aeval_dual_number_expansion {L σ : Type} [Field L] [Fintype σ] (x y : σ → L) (p : MvPolynomial σ ℤ) :
    aeval (fun k => algebraMap L (DualNumber L) (x k) + DualNumber.eps * algebraMap L (DualNumber L) (y k)) p =
      algebraMap L (DualNumber L) (aeval x p) +
        DualNumber.eps * algebraMap L (DualNumber L) (∑ k, y k * aeval x (pderiv k p)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
    ring
  | mul_X p i hp =>
    have hX : ∑ k, y k * aeval x (pderiv k (X i : MvPolynomial σ ℤ)) = y i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk
        simp [pderiv_X_of_ne (Ne.symm hk)]
      · simp
    have hs : ∑ k, y k * aeval x (pderiv k (p * X i)) =
        aeval x p * y i + x i * ∑ k, y k * aeval x (pderiv k p) := by
      rw [← hX, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, aeval_X]
      ring
    rw [map_mul, map_mul, aeval_X, aeval_X, hp, hs]
    simp only [map_add, map_mul]
    linear_combination (algebraMap L (DualNumber L) (∑ k, y k * aeval x (pderiv k p)) *
      algebraMap L (DualNumber L) (y i)) * DualNumber.eps_mul_eps (R := L)

private theorem dual_number_eps_coeff_eq {L : Type} [Field L] {a a' c c' : L}
    (h : algebraMap L (DualNumber L) a + DualNumber.eps * algebraMap L (DualNumber L) c =
      algebraMap L (DualNumber L) a' + DualNumber.eps * algebraMap L (DualNumber L) c') : c = c' := by
  have := congrArg TrivSqZeroExt.snd h
  simpa [TrivSqZeroExt.algebraMap_eq_inl] using this

variable {g n N q : ℕ} {S₀ S : Finset ℕ} {co : Fin N → PointedFiltrationCoord n}
  {P : Fin q → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ}

private def PresentsMarkedSections (g n : ℕ) (S₀ S : Finset ℕ) (co : Fin N → PointedFiltrationCoord n)
    (P : Fin q → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ) : Prop :=
  ∀ (L R : Type) [Field L] [CharZero L] [CommRing R] (ρ : L →+* R) (M : PointedFiltration L g n), M.IsForm2 S₀ →
    ∀ (z : Fin N → R) (b : Fin (2 * g) → R),
      ((∃ D, (M.map ρ).IsGlobalSection S b D ∧ D.coordinate9 ∘ co = z) ↔
        ∃ u : Fin 3 → R, ∀ i, aeval (Sum.elim (ρ ∘ M.coordinate9 ∘ co) (Sum.elim z (Fin.append b u))) (P i) = 0) ∧
      {u : Fin 3 → R | ∀ i, aeval (Sum.elim (ρ ∘ M.coordinate9 ∘ co) (Sum.elim z (Fin.append b u))) (P i) = 0}.Subsingleton

private theorem section_solution_iff_exists_section (hP : PresentsMarkedSections g n S₀ S co P) {L : Type} [Field L] [CharZero L]
    (M : PointedFiltration L g n) (hM : M.IsForm2 S₀) (z : Fin N → L) :
    (∃ w : Fin (2 * g + 3) → L, ∀ i, aeval (Sum.elim (M.coordinate9 ∘ co) (Sum.elim z w)) (P i) = 0) ↔
      ∃ b D, M.IsGlobalSection S b D ∧ D.coordinate9 ∘ co = z := by
  have hSectionIff : ∀ b : Fin (2 * g) → L, (∃ D, M.IsGlobalSection S b D ∧ D.coordinate9 ∘ co = z) ↔
      ∃ u : Fin 3 → L, ∀ i, aeval (Sum.elim (M.coordinate9 ∘ co) (Sum.elim z (Fin.append b u))) (P i) = 0 := fun b => by
    simpa only [marked_map_id, RingHom.coe_id, Function.id_comp] using (hP L L (RingHom.id L) M hM z b).1
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨fun h => w (Fin.castAdd 3 h), (hSectionIff _).2 ⟨fun j => w (Fin.natAdd (2 * g) j), ?_⟩⟩
    rwa [Fin.append_castAdd_natAdd]
  · rintro ⟨b, hb⟩
    obtain ⟨u, hu⟩ := (hSectionIff b).1 hb
    exact ⟨Fin.append b u, hu⟩

private theorem section_jacobian_kernel_trivial (hg : 0 < g) (hNormalizedBasis : Genus2.NormalizedBasisChangeProperties) (hRigidity4 : Genus2.DirectionalRigidity) (hML : MarkedBasisChangeProperties)
    (hP : PresentsMarkedSections g n S₀ S co P) {L : Type} [Field L] [CharZero L] (M : PointedFiltration L g n) (hM : M.IsForm2 S₀)
    (w : Fin N ⊕ Fin (2 * g + 3) → L) (hw : ∀ i, aeval (Sum.elim (M.coordinate9 ∘ co) w) (P i) = 0)
    (v : Fin N ⊕ Fin (2 * g + 3) → L)
    (hWitness : ∀ i, ∑ l, v l * aeval (Sum.elim (M.coordinate9 ∘ co) w) (pderiv (Sum.inr l) (P i)) = 0) : v = 0 := by
  classical
  set ρ : L →+* DualNumber L := algebraMap L (DualNumber L) with hρ
  let z : (Fin N ⊕ Fin (2 * g + 3) → L) → Fin N → DualNumber L :=
    fun t p => ρ (w (Sum.inl p)) + DualNumber.eps * ρ (t (Sum.inl p))
  let u : (Fin N ⊕ Fin (2 * g + 3) → L) → Fin (2 * g + 3) → DualNumber L :=
    fun t j => ρ (w (Sum.inr j)) + DualNumber.eps * ρ (t (Sum.inr j))
  have heq : ∀ t : Fin N ⊕ Fin (2 * g + 3) → L,
      (∀ i, ∑ l, t l * aeval (Sum.elim (M.coordinate9 ∘ co) w) (pderiv (Sum.inr l) (P i)) = 0) →
      ∀ i, aeval (Sum.elim (ρ ∘ M.coordinate9 ∘ co) (Sum.elim (z t) (u t))) (P i) = 0 := by
    intro t ht i
    have h := aeval_dual_number_expansion (Sum.elim (M.coordinate9 ∘ co) w) (Sum.elim 0 t) (P i)
    rw [Fintype.sum_sum_type] at h
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, ht i, hw i,
      map_zero, mul_zero, add_zero] at h
    have hElimEq : Sum.elim (ρ ∘ M.coordinate9 ∘ co) (Sum.elim (z t) (u t)) = fun k =>
        algebraMap L (DualNumber L) (Sum.elim (M.coordinate9 ∘ co) w k) +
          DualNumber.eps * algebraMap L (DualNumber L) (Sum.elim 0 t k) := by
      funext k
      rcases k with p | p | j <;> simp [z, u, ρ]
    rw [hElimEq]
    exact h
  have h₀ := heq 0 fun i => by simp
  have h₁ := heq v hWitness
  have hSmallUnit : IsUnit (small g : DualNumber L) := by
    have : (small g : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    simpa using this.isUnit.map ρ
  have hMLApplied := hML L g n M hg hM.2
  have hMapProp : (M.map ρ).IsStandard := (hMLApplied.2.2.2.2.2.2 (DualNumber L) ρ).1
  have hRootsImp : ∀ t, (∀ i, aeval (Sum.elim (ρ ∘ M.coordinate9 ∘ co) (Sum.elim (z t) (u t))) (P i) = 0) →
      ∃ D, (M.map ρ).IsGlobalSection S (fun h => u t (Fin.castAdd 3 h)) D ∧ D.coordinate9 ∘ co = z t := fun t ht =>
    (hP L _ ρ M hM (z t) _).1.2 ⟨fun j => u t (Fin.natAdd (2 * g) j), by rwa [Fin.append_castAdd_natAdd]⟩
  obtain ⟨D₀, hD0Spec, hz₀⟩ := hRootsImp 0 h₀
  obtain ⟨D₁, hD1Spec, hz₁⟩ := hRootsImp v h₁
  have hI : (Ideal.span {DualNumber.eps} : Ideal (DualNumber L)) ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, pow_two, DualNumber.eps_mul_eps, Ideal.span_singleton_eq_bot]
  have hb : (fun h => u v (Fin.castAdd 3 h)) = fun h => u 0 (Fin.castAdd 3 h) :=
    hRigidity4 (DualNumber L) g (M.map ρ).toSaturatedFiltration D₁.toSaturatedFiltration D₀.toSaturatedFiltration S _ _ _ hg hSmallUnit hMapProp.1 hI
      (fun h => Ideal.mem_span_singleton.2 (Dvd.intro (ρ (v (Sum.inr (Fin.castAdd 3 h))))
        (by simp only [u, Pi.zero_apply, map_zero, mul_zero, add_zero]; ring)))
      hD1Spec.1 hD0Spec.1
  have hFiltEq : D₁.toSaturatedFiltration = D₀.toSaturatedFiltration :=
    ((hNormalizedBasis (DualNumber L) g (M.map ρ).toSaturatedFiltration hg hSmallUnit hMapProp.1).1 S _ D₀.toSaturatedFiltration hD0Spec.1.1).2.1 D₁.toSaturatedFiltration
      (hb ▸ hD1Spec.1.1)
  have hValEq : D₁.val = D₀.val := by
    have hGlobalSection : (M.map ρ).IsGlobalSection S (fun h => u 0 (Fin.castAdd 3 h)) ⟨D₀.toSaturatedFiltration, D₁.val⟩ := by
      rw [← hFiltEq, ← hb]; exact hD1Spec
    exact ((hML (DualNumber L) g n (M.map ρ) hg hMapProp).2.2.2.2.2.1 hSmallUnit S _ D₀.toSaturatedFiltration hD0Spec.1).unique hGlobalSection hD0Spec
  have hD : D₁ = D₀ := by
    obtain ⟨C₁, v₁⟩ := D₁
    obtain ⟨C₀, v₀⟩ := D₀
    simp only at hFiltEq hValEq
    rw [hFiltEq, hValEq]
  have hz : z v = z 0 := by rw [← hz₁, ← hz₀, hD]
  have hw' : Fin.append (fun h => u 0 (Fin.castAdd 3 h)) (fun j => u v (Fin.natAdd (2 * g) j)) = u v := by
    rw [← hb, Fin.append_castAdd_natAdd]
  have hu : (fun j => u v (Fin.natAdd (2 * g) j)) = fun j => u 0 (Fin.natAdd (2 * g) j) :=
    (hP L _ ρ M hM (z 0) (fun h => u 0 (Fin.castAdd 3 h))).2
      (show ∀ i, _ by rw [hw', ← hz]; exact h₁) (show ∀ i, _ by rw [Fin.append_castAdd_natAdd]; exact h₀)
  funext k
  rcases k with p | j
  · exact dual_number_eps_coeff_eq (congrFun hz p)
  · induction j using Fin.addCases with
    | left h => exact dual_number_eps_coeff_eq (congrFun hb h)
    | right j => exact dual_number_eps_coeff_eq (congrFun hu j)

attribute [local irreducible] genusBound2 small markedPresentationBound

theorem bounded_marked_system_presentation : SystemBoundReduction := by
  intro hRootAux hML hPAux hNondeg hFormAux G G' hTorusMul g n S₀ hg hGapSet
  classical
  let co : Fin (coordinateBox g n).card → PointedFiltrationCoord n := fun p => ((coordinateBox g n).equivFin.symm p).1
  have hinj : Function.Injective co := fun p p' h => (coordinateBox g n).equivFin.symm.injective (Subtype.ext h)
  have hrange : Set.range co = coordinateBox g n := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩; exact ((coordinateBox g n).equivFin.symm p).2
    · intro hx; exact ⟨(coordinateBox g n).equivFin ⟨x, hx⟩, by simp [co]⟩
  let cells : Finset (Finset ℕ) := (Finset.range (2 * g)).powerset.filter (IsGapSet g)
  have hmem : ∀ S, S ∈ cells ↔ IsGapSet g S := fun S => by
    simp only [cells, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
    exact fun h i hi => Finset.mem_range.2 (h.2 i hi).2
  let cell : Fin cells.card → Finset ℕ := fun i => (cells.equivFin.symm i).1
  have hcell : ∀ i, IsGapSet g (cell i) := fun i => (hmem _).1 (cells.equivFin.symm i).2
  let base : Fin cells.card := cells.equivFin ⟨S₀, (hmem S₀).2 hGapSet⟩
  have hbase : cell base = S₀ := by simp [cell, base]
  have hCellInj : Function.Injective cell := fun i i' h => cells.equivFin.symm.injective (Subtype.ext h)
  have hCellRange : Set.range cell = {S | IsGapSet g S} := by
    ext S
    constructor
    · rintro ⟨i, rfl⟩; exact hcell i
    · intro hS; exact ⟨cells.equivFin ⟨S, (hmem S).2 hS⟩, by simp [cell]⟩
  have hr : cells.card ≤ 2 ^ (2 * g) := by
    simpa using Finset.card_filter_le (Finset.range (2 * g)).powerset (IsGapSet g)
  obtain ⟨E, hEProp, hE⟩ := hPAux g n _ S₀ co hg hGapSet hinj hrange
  choose δ hDeltaAux19 hδ using fun i => hNondeg g n _ (cell i) co hg (hcell i) hinj hrange
  choose P hPb hP using fun i => hFormAux g n _ S₀ co hg hGapSet hinj hrange (cell i) (hcell i)
  let Q : System := ⟨(coordinateBox g n).card, 2 * g + 3, cells.card, markedPresentationBound g n, fun p => (co p).lossWeight, small g,
    small g * (1 + ∑ i ∈ S₀, i), Finset.univ.filter fun p => co p ∈ scalingBox g n, base, E, P, δ⟩
  have hsize := dimension_le_growth hTorusMul g n cells.card S₀ hg hGapSet hr
  have hBoundLe : markedPresentationBound g n ≤ G' (g + n) := by omega
  refine ⟨Q, co, cell, ⟨⟨hrange, fun p => rfl, fun p => by simp [Q]⟩, ⟨rfl, rfl⟩, ⟨hbase, hCellInj, hCellRange⟩,
    hE, fun L _ _ M hM z => section_solution_iff_exists_section (hP z.1) M hM z.2,
    fun L _ _ M S b hM hb v hWitness =>
      section_jacobian_kernel_trivial hg hRootAux.cells.hSeriesAux2 hRootAux.cells.pullback_unique hML (hP S) M hM b hb v hWitness,
    fun R _ D S => hδ S R D⟩, ?_, fun i => ⟨bounded_mono216 (hEProp i) hBoundLe, fun S =>
      ⟨bounded_mono216 (hPb S i) hBoundLe, bounded_mono216 (hDeltaAux19 S i) hBoundLe⟩⟩⟩
  show 2 * (coordinateBox g n).card + (2 * g + 3) + cells.card + markedPresentationBound g n + small g + small g * (1 + ∑ i ∈ S₀, i) ≤
    G' (g + n)
  exact hsize

end ArithmeticCore.MilnorWood2.StepBounds.Scheme2
