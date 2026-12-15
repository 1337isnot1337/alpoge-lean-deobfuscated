/- Reading edition
Gathers growth function estimates, dual number derivative expansions and uniqueness
properties of polynomial systems, then combines form equations, discriminant polynomials
and basis change equations to assemble the cell decomposition statement.
-/

import P.GeometricBounds.C.CellDecompositionStepInterfaces
import P.GeometricBounds.L.LaurentFiltrationBaseChangeAndDescent

noncomputable section

open MvPolynomial ArithmeticCore.V.Vojta
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator
open LaurentFiltrations Cone

private theorem lt_ex (n : ℕ) : n < ex n := by
  have : n + 2 ≤ (n + 2) ^ (n + 2) := Nat.le_self_pow (by omega) _
  unfold ex; omega

private theorem ex_monotone2 : Monotone ex := fun a b h => by
  unfold ex
  calc (a + 2) ^ (a + 2) ≤ (b + 2) ^ (a + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem sq_le_ex2 (n : ℕ) : (n + 2) ^ 2 ≤ ex n := Nat.pow_le_pow_right (by omega) (by omega)

private theorem pow_four_le_ex {n : ℕ} (hn : 2 ≤ n) : (n + 2) ^ 4 ≤ ex n :=
  Nat.pow_le_pow_right (by omega) (by omega)

private theorem iterate_ex_monotone2 (g : ℕ) : Monotone fun k => ex^[k] g :=
  monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']; exact (lt_ex _).le

private theorem le_iterate_ex (g k : ℕ) : k ≤ ex^[k] g := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => rw [Function.iterate_succ_apply']; exact Nat.succ_le_of_lt (ih.trans_lt (lt_ex _))

private theorem iterate_ex_le_iterate_growth2 {G : ℕ → ℕ} (hG : Good G) (k b : ℕ) : ex^[k] b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (ex_monotone2 ih).trans (hG.2 _)

private theorem iterate_growth_monotone2 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : Monotone fun k => G^[k] b :=
  monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']; exact (lt_ex _).le.trans (hG.2 _)

private theorem ex_iteration_count_le_lift {G G' : ℕ → ℕ} (h : IteratedLift 1 G G') (g : ℕ) : ex (genusBound2 g) ≤ G' g := by
  have hIterNineLtTen : ex^[9] g + 1 ≤ ex^[10] g := by
    rw [Function.iterate_succ_apply']; exact lt_ex _
  have hT : ex^[9] g + 1 ≤ G^[99] g :=
    hIterNineLtTen.trans ((iterate_ex_monotone2 g (by norm_num : 10 ≤ 99)).trans (iterate_ex_le_iterate_growth2 h.1 99 g))
  calc ex (genusBound2 g) = ex^[ex^[9] g + 1] g := (Function.iterate_succ_apply' ex _ g).symm
    _ ≤ G^[ex^[9] g + 1] g := iterate_ex_le_iterate_growth2 h.1 _ _
    _ ≤ G^[G^[99] g] g := iterate_growth_monotone2 h.1 g hT
    _ ≤ G' g := h.2 g

private theorem count_le_ex_bound2 (g r : ℕ) (S₀ : Finset ℕ) (hAdmissible72 : IsGapSet g S₀) (hr : r ≤ 2 ^ (2 * g)) :
    2 * (coordinateBox g).card + (2 * g + 3) + r + genusBound2 g + small g + small g * (1 + ∑ i ∈ S₀, i) ≤ ex (genusBound2 g) := by
  have hSelfPowLeEx : ∀ n, n ^ n ≤ ex n := fun n =>
    (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have ha : 4 * g + 4 ≤ ex g := by have := sq_le_ex2 g; nlinarith
  have h12 : ex g ≤ ex (ex g) := (lt_ex _).le
  have h23 : ex (ex g) ≤ ex (ex (ex g)) := (lt_ex _).le
  have hExThreeLeFour : ex (ex (ex g)) ≤ ex (ex (ex (ex g))) := (lt_ex _).le
  have h4 : ex (ex (ex (ex g))) ≤ genusBound2 g :=
    iterate_ex_monotone2 g ((by norm_num : 4 ≤ 9).trans (le_iterate_ex g 9))
  have hcard : (coordinateBox g).card = (4 * g + 2) * ((4 * g + 2) ^ 2 + 2 * g + 1) := by
    have h1 : ((4 * (g : ℤ) + 2) ^ 2 + 1 - -(2 * (g : ℤ))).toNat = (4 * g + 2) ^ 2 + 2 * g + 1 := by
      have : (4 * (g : ℤ) + 2) ^ 2 + 1 - -(2 * (g : ℤ)) = (((4 * g + 2) ^ 2 + 2 * g + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [this, Int.toNat_natCast]
    rw [coordinateBox, Finset.card_product, Finset.card_range, Int.card_Icc, h1]
  have hN : 2 * (coordinateBox g).card ≤ ex (ex g) := by
    rw [hcard]
    have h5 := pow_four_le_ex (n := ex g) (by omega)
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
    have hExTwoGLeExEx : ex (2 * g) ≤ ex (ex g) := ex_monotone2 (by omega)
    have hExTwoGEq : ex (2 * g) = (2 * g + 2) ^ (2 * g + 2) := rfl
    omega
  have hW : small g ≤ ex (ex (ex g)) := by
    have h5 : (4 * g + 2) ^ 4 ≤ ex (ex g) :=
      (Nat.pow_le_pow_left (by omega) 4).trans (pow_four_le_ex (n := ex g) (by omega))
    calc small g ≤ ((4 * g + 2) ^ 4) ^ ((4 * g + 2) ^ 4) := Nat.factorial_le_pow _
      _ ≤ ex ((4 * g + 2) ^ 4) := hSelfPowLeEx _
      _ ≤ ex (ex (ex g)) := ex_monotone2 h5
  have hE : small g * (1 + ∑ i ∈ S₀, i) ≤ ex (ex (ex (ex g))) := by
    have hs : ∑ i ∈ S₀, i ≤ S₀.card * (2 * g) := by
      simpa using Finset.sum_le_card_nsmul S₀ id (2 * g) fun i hi => (hAdmissible72.2 i hi).2.le
    rw [hAdmissible72.1] at hs
    have h1 : 1 + ∑ i ∈ S₀, i ≤ ex (ex (ex g)) := by
      have := sq_le_ex2 (ex g)
      have : (4 * g + 4 + 2) ^ 2 ≤ (ex g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    calc small g * (1 + ∑ i ∈ S₀, i) ≤ ex (ex (ex g)) * ex (ex (ex g)) := Nat.mul_le_mul hW h1
      _ ≤ (ex (ex (ex g)) + 2) ^ 2 := by nlinarith
      _ ≤ ex (ex (ex (ex g))) := sq_le_ex2 _
  have hSixMulLeEx : 6 * genusBound2 g ≤ ex (genusBound2 g) := by have := sq_le_ex2 (genusBound2 g); nlinarith
  omega

private theorem bounded_mono219 {σ : Type} {s t : ℕ} {p : MvPolynomial σ ℤ} (h : Bounded2 s p) (hst : s ≤ t) :
    Bounded2 t p :=
  ⟨h.1.trans hst, h.2.trans (Nat.pow_le_pow_right (by norm_num) hst)⟩

private theorem map_id3 {R : Type} [CommRing R] {g : ℕ} (C : SaturatedFiltration R g) : C.map (RingHom.id R) = C := by
  cases C with
  | mk order_nonpos_and_gap_encard_eq f =>
    simp only [SaturatedFiltration.map, SaturatedFiltration.mk.injEq, true_and]
    funext j
    ext n
    simp

private theorem aeval_dualNumber2 {L σ : Type} [Field L] [Fintype σ] (x y : σ → L) (p : MvPolynomial σ ℤ) :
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

private theorem dualNumber_eps_coeff_inj {L : Type} [Field L] {a a' c c' : L}
    (h : algebraMap L (DualNumber L) a + DualNumber.eps * algebraMap L (DualNumber L) c =
      algebraMap L (DualNumber L) a' + DualNumber.eps * algebraMap L (DualNumber L) c') : c = c' := by
  have := congrArg TrivSqZeroExt.snd h
  simpa [TrivSqZeroExt.algebraMap_eq_inl] using this

variable {g N q : ℕ} {S₀ S : Finset ℕ} {co : Fin N → ℕ × ℤ}
  {P : Fin q → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ}

private def IsStepPresentation (g : ℕ) (S₀ S : Finset ℕ) (co : Fin N → ℕ × ℤ)
    (P : Fin q → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ) : Prop :=
  ∀ (L R : Type) [Field L] [CharZero L] [CommRing R] (ρ : L →+* R) (C : SaturatedFiltration L g), C.IsForm2 S₀ →
    ∀ (z : Fin N → R) (b : Fin (2 * g) → R),
      ((∃ D, (C.map ρ).IsGlobalSection S b D ∧ D.coordValue3 co = z) ↔
        ∃ u : Fin 3 → R, ∀ i, aeval (Sum.elim (ρ ∘ C.coordValue3 co) (Sum.elim z (Fin.append b u))) (P i) = 0) ∧
      {u : Fin 3 → R | ∀ i, aeval (Sum.elim (ρ ∘ C.coordValue3 co) (Sum.elim z (Fin.append b u))) (P i) = 0}.Subsingleton

private theorem exists_root_iff_exists_step (hP : IsStepPresentation g S₀ S co P) {L : Type} [Field L] [CharZero L] (C : SaturatedFiltration L g)
    (hC : C.IsForm2 S₀) (z : Fin N → L) :
    (∃ w : Fin (2 * g + 3) → L, ∀ i, aeval (Sum.elim (C.coordValue3 co) (Sum.elim z w)) (P i) = 0) ↔
      ∃ b D, C.IsGlobalSection S b D ∧ D.coordValue3 co = z := by
  have hSolutionIff : ∀ b : Fin (2 * g) → L, (∃ D, C.IsGlobalSection S b D ∧ D.coordValue3 co = z) ↔
      ∃ u : Fin 3 → L, ∀ i, aeval (Sum.elim (C.coordValue3 co) (Sum.elim z (Fin.append b u))) (P i) = 0 := fun b => by
    simpa only [map_id3, RingHom.coe_id, Function.id_comp] using (hP L L (RingHom.id L) C hC z b).1
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨fun h => w (Fin.castAdd 3 h), (hSolutionIff _).2 ⟨fun j => w (Fin.natAdd (2 * g) j), ?_⟩⟩
    rwa [Fin.append_castAdd_natAdd]
  · rintro ⟨b, hb⟩
    obtain ⟨u, hu⟩ := (hSolutionIff b).1 hb
    exact ⟨Fin.append b u, hu⟩

private theorem tangent_vector_eq_zero2 (hg : 0 < g) (basisChange : NormalizedBasisChangeProperties) (rigidity : DirectionalRigidity) (hP : IsStepPresentation g S₀ S co P)
    {L : Type} [Field L] [CharZero L] (C : SaturatedFiltration L g) (hC : C.IsForm2 S₀) (w : Fin N ⊕ Fin (2 * g + 3) → L)
    (hw : ∀ i, aeval (Sum.elim (C.coordValue3 co) w) (P i) = 0) (v : Fin N ⊕ Fin (2 * g + 3) → L)
    (hWitness : ∀ i, ∑ l, v l * aeval (Sum.elim (C.coordValue3 co) w) (pderiv (Sum.inr l) (P i)) = 0) : v = 0 := by
  classical
  set ρ : L →+* DualNumber L := algebraMap L (DualNumber L) with hρ
  let z : (Fin N ⊕ Fin (2 * g + 3) → L) → Fin N → DualNumber L :=
    fun t p => ρ (w (Sum.inl p)) + DualNumber.eps * ρ (t (Sum.inl p))
  let u : (Fin N ⊕ Fin (2 * g + 3) → L) → Fin (2 * g + 3) → DualNumber L :=
    fun t j => ρ (w (Sum.inr j)) + DualNumber.eps * ρ (t (Sum.inr j))
  have heq : ∀ t : Fin N ⊕ Fin (2 * g + 3) → L,
      (∀ i, ∑ l, t l * aeval (Sum.elim (C.coordValue3 co) w) (pderiv (Sum.inr l) (P i)) = 0) →
      ∀ i, aeval (Sum.elim (ρ ∘ C.coordValue3 co) (Sum.elim (z t) (u t))) (P i) = 0 := by
    intro t ht i
    have h := aeval_dualNumber2 (Sum.elim (C.coordValue3 co) w) (Sum.elim 0 t) (P i)
    rw [Fintype.sum_sum_type] at h
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, ht i, hw i,
      map_zero, mul_zero, add_zero] at h
    have hElimEq : Sum.elim (ρ ∘ C.coordValue3 co) (Sum.elim (z t) (u t)) = fun k =>
        algebraMap L (DualNumber L) (Sum.elim (C.coordValue3 co) w k) +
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
  have hMapBaseChange : (C.map ρ).IsStandard := BaseChange.isStandard_map2 ρ hC.1
  have hTangentRoots : ∀ t, (∀ i, aeval (Sum.elim (ρ ∘ C.coordValue3 co) (Sum.elim (z t) (u t))) (P i) = 0) →
      ∃ D, (C.map ρ).IsGlobalSection S (fun h => u t (Fin.castAdd 3 h)) D ∧ D.coordValue3 co = z t := fun t ht =>
    (hP L _ ρ C hC (z t) _).1.2 ⟨fun j => u t (Fin.natAdd (2 * g) j), by rwa [Fin.append_castAdd_natAdd]⟩
  obtain ⟨D₀, hD0Spec, hz₀⟩ := hTangentRoots 0 h₀
  obtain ⟨D₁, hD1Spec, hz₁⟩ := hTangentRoots v h₁
  have hI : (Ideal.span {DualNumber.eps} : Ideal (DualNumber L)) ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, pow_two, DualNumber.eps_mul_eps, Ideal.span_singleton_eq_bot]
  have hb : (fun h => u v (Fin.castAdd 3 h)) = fun h => u 0 (Fin.castAdd 3 h) :=
    rigidity (DualNumber L) g (C.map ρ) D₁ D₀ S _ _ _ hg hSmallUnit hMapBaseChange hI (fun h => Ideal.mem_span_singleton.2
      (Dvd.intro (ρ (v (Sum.inr (Fin.castAdd 3 h)))) (by simp only [u, Pi.zero_apply, map_zero, mul_zero, add_zero]; ring)))
      hD1Spec hD0Spec
  have hD : D₁ = D₀ := ((basisChange (DualNumber L) g (C.map ρ) hg hSmallUnit hMapBaseChange).1 S _ D₀ hD0Spec.1).2.1 D₁ (hb ▸ hD1Spec.1)
  have hz : z v = z 0 := by rw [← hz₁, ← hz₀, hD]
  have hw' : Fin.append (fun h => u 0 (Fin.castAdd 3 h)) (fun j => u v (Fin.natAdd (2 * g) j)) = u v := by
    rw [← hb, Fin.append_castAdd_natAdd]
  have hu : (fun j => u v (Fin.natAdd (2 * g) j)) = fun j => u 0 (Fin.natAdd (2 * g) j) :=
    (hP L _ ρ C hC (z 0) (fun h => u 0 (Fin.castAdd 3 h))).2
      (show ∀ i, _ by rw [hw', ← hz]; exact h₁) (show ∀ i, _ by rw [Fin.append_castAdd_natAdd]; exact h₀)
  funext k
  rcases k with p | j
  · exact dualNumber_eps_coeff_inj (congrFun hz p)
  · induction j using Fin.addCases with
    | left h => exact dualNumber_eps_coeff_inj (congrFun hb h)
    | right j => exact dualNumber_eps_coeff_inj (congrFun hu j)

attribute [local irreducible] genusBound2 small

theorem systemBoundReduction_holds : SystemBoundReduction2 := by
  intro hCellDecomp hPAux hNondeg hFormAux G G' hTorusMulJ g S₀ hg hAdmissible72
  classical
  let co : Fin (coordinateBox g).card → ℕ × ℤ := fun p => ((coordinateBox g).equivFin.symm p).1
  have hinj : Function.Injective co := fun p p' h => (coordinateBox g).equivFin.symm.injective (Subtype.ext h)
  have hrange : Set.range co = coordinateBox g := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩; exact ((coordinateBox g).equivFin.symm p).2
    · intro hx; exact ⟨(coordinateBox g).equivFin ⟨x, hx⟩, by simp [co]⟩
  let cells : Finset (Finset ℕ) := (Finset.range (2 * g)).powerset.filter (IsGapSet g)
  have hmem : ∀ S, S ∈ cells ↔ IsGapSet g S := fun S => by
    simp only [cells, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
    exact fun h i hi => Finset.mem_range.2 (h.2 i hi).2
  let cell : Fin cells.card → Finset ℕ := fun i => (cells.equivFin.symm i).1
  have hcell : ∀ i, IsGapSet g (cell i) := fun i => (hmem _).1 (cells.equivFin.symm i).2
  let base : Fin cells.card := cells.equivFin ⟨S₀, (hmem S₀).2 hAdmissible72⟩
  have hbase : cell base = S₀ := by simp [cell, base]
  have hCellInj : Function.Injective cell := fun i i' h => cells.equivFin.symm.injective (Subtype.ext h)
  have hCellRange : Set.range cell = {S | IsGapSet g S} := by
    ext S
    constructor
    · rintro ⟨i, rfl⟩; exact hcell i
    · intro hS; exact ⟨cells.equivFin ⟨S, (hmem S).2 hS⟩, by simp [cell]⟩
  have hr : cells.card ≤ 2 ^ (2 * g) := by
    simpa using Finset.card_filter_le (Finset.range (2 * g)).powerset (IsGapSet g)
  obtain ⟨E, hESpec, hE⟩ := hPAux g _ S₀ co hg hAdmissible72 hinj hrange
  choose δ hDeltaAux19 hδ using fun i => hNondeg g _ (cell i) co hg (hcell i) hinj hrange
  choose P hPb hP using fun i => hFormAux g _ S₀ co hg hAdmissible72 hinj hrange (cell i) (hcell i)
  let Q : System := ⟨(coordinateBox g).card, 2 * g + 3, cells.card, genusBound2 g, fun p => (co p).2, small g,
    small g * (1 + ∑ i ∈ S₀, i), Finset.univ.filter fun p => co p ∈ scalingBox g, base, E, P, δ⟩
  have hsize : genusBound2 g ≤ G' g := (lt_ex _).le.trans (ex_iteration_count_le_lift hTorusMulJ g)
  refine ⟨Q, co, cell, ⟨⟨hrange, fun p => rfl, fun p => by simp [Q]⟩, ⟨rfl, rfl⟩, ⟨hbase, hCellInj, hCellRange⟩,
    hE, fun L _ _ C hC z => exists_root_iff_exists_step (hP z.1) C hC z.2,
    fun L _ _ C S b hC hb v hWitness => tangent_vector_eq_zero2 hg hCellDecomp.hSeriesAux2 hCellDecomp.pullback_unique (hP S) C hC b hb v hWitness,
    fun R _ D S => hδ S R D⟩, ?_, fun i => ⟨bounded_mono219 (hESpec i) hsize, fun S =>
      ⟨bounded_mono219 (hPb S i) hsize, bounded_mono219 (hDeltaAux19 S i) hsize⟩⟩⟩
  have h₁ := count_le_ex_bound2 g cells.card S₀ hAdmissible72 hr
  have h₂ := ex_iteration_count_le_lift hTorusMulJ g
  show 2 * (coordinateBox g).card + (2 * g + 3) + cells.card + genusBound2 g + small g + small g * (1 + ∑ i ∈ S₀, i) ≤ G' g
  omega

end ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator
