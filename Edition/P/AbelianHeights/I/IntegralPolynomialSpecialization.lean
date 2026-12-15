/- Reading edition
Builds subrings of polynomials with valuation-integral coefficients and of close pairs,
shows evaluation preserves integrality and closeness, finds common unit denominators, and
combines lifting hypotheses to derive the specialization statement.
-/

module
public import P.AbelianHeights.S.SpecializationAndHenselStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual.IntegralSpecialization
open Polynomial IntermediateField
open scoped NNReal

section Integral
variable (s : FinitePlace5) (g : ℕ)

def integralCoeffPolys2 : Subring (MvPolynomial (Fin g) AlgebraicNumbers3) where
  carrier := {P | ∀ d, s.v (P.coeff d) ≤ 1}
  mul_mem' {P P'} hP hP' d := by
    rw [MvPolynomial.coeff_mul]
    exact Valuation.map_sum_le _ fun x _ => by
      rw [map_mul]; exact mul_le_one' (hP _) (hP' _)
  one_mem' d := by
    rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  add_mem' {P P'} hP hP' d := by
    rw [MvPolynomial.coeff_add]; exact Valuation.map_add_le _ (hP d) (hP' d)
  zero_mem' d := by simp
  neg_mem' {P} hP d := by simpa using hP d

def integralCoeffPolyPolys : Subring (MvPolynomial (Fin g) AlgebraicNumbers3)[X] where
  carrier := {N | ∀ k, N.coeff k ∈ integralCoeffPolys2 s g}
  mul_mem' {N N'} hN hN' k := by
    rw [coeff_mul]
    exact Subring.sum_mem _ fun x _ => Subring.mul_mem _ (hN _) (hN' _)
  one_mem' k := by
    rw [coeff_one]; split_ifs
    exacts [Subring.one_mem _, Subring.zero_mem _]
  add_mem' {N N'} hN hN' k := by
    rw [coeff_add]; exact Subring.add_mem _ (hN k) (hN' k)
  zero_mem' k := by simpa using Subring.zero_mem _
  neg_mem' {N} hN k := by simpa using Subring.neg_mem _ (hN k)

variable {s g}

theorem C_mem_integral_polys {P : MvPolynomial (Fin g) AlgebraicNumbers3} (hP : P ∈ integralCoeffPolys2 s g) : C P ∈ integralCoeffPolyPolys s g :=
  fun k => by rw [coeff_C]; split_ifs; exacts [hP, Subring.zero_mem _]

theorem X_mem_integral_polys : (X : (MvPolynomial (Fin g) AlgebraicNumbers3)[X]) ∈ integralCoeffPolyPolys s g :=
  fun k => by rw [coeff_X]; split_ifs; exacts [Subring.one_mem _, Subring.zero_mem _]

theorem derivative_mem_integral_polys {N : (MvPolynomial (Fin g) AlgebraicNumbers3)[X]} (hN : N ∈ integralCoeffPolyPolys s g) :
    derivative N ∈ integralCoeffPolyPolys s g := fun k => by
  rw [coeff_derivative]
  exact Subring.mul_mem _ (hN _) (Subring.add_mem _ (natCast_mem _ k) (Subring.one_mem _))

end Integral

def closePairSubring {L : Type*} [Field L] (w : Valuation L ℝ≥0) (ρ : ℝ≥0) : Subring (L × L) where
  carrier := {p | w p.1 ≤ 1 ∧ w p.2 ≤ 1 ∧ w (p.1 - p.2) ≤ ρ}
  mul_mem' {p p'} hp hp' := by
    obtain ⟨h1, h2, h3⟩ := hp
    obtain ⟨hFirst, h2', hThird14⟩ := hp'
    refine ⟨?_, ?_, ?_⟩
    · simpa using mul_le_one' h1 hFirst
    · simpa using mul_le_one' h2 h2'
    · have e : (p * p').1 - (p * p').2 = p.1 * (p'.1 - p'.2) + (p.1 - p.2) * p'.2 := by simp; ring
      rw [e]
      refine Valuation.map_add_le _ ?_ ?_ <;> rw [map_mul]
      · calc w p.1 * w (p'.1 - p'.2) ≤ 1 * ρ := mul_le_mul' h1 hThird14
          _ = ρ := one_mul ρ
      · calc w (p.1 - p.2) * w p'.2 ≤ ρ * 1 := mul_le_mul' h3 h2'
          _ = ρ := mul_one ρ
  one_mem' := by simp
  add_mem' {p p'} hp hp' := by
    obtain ⟨h1, h2, h3⟩ := hp
    obtain ⟨hFirst, h2', hThird14⟩ := hp'
    refine ⟨Valuation.map_add_le _ h1 hFirst, Valuation.map_add_le _ h2 h2', ?_⟩
    have e : (p + p').1 - (p + p').2 = (p.1 - p.2) + (p'.1 - p'.2) := by simp; ring
    rw [e]; exact Valuation.map_add_le _ h3 hThird14
  zero_mem' := by simp
  neg_mem' {p} hp := by
    obtain ⟨h1, h2, h3⟩ := hp
    refine ⟨by simpa using h1, by simpa using h2, ?_⟩
    have e : (-p).1 - (-p).2 = -(p.1 - p.2) := by simp; ring
    rw [e, Valuation.map_neg]; exact h3

theorem mem_closePairSubring_iff {L : Type*} [Field L] (w : Valuation L ℝ≥0) (ρ : ℝ≥0) {p : L × L} :
    p ∈ closePairSubring w ρ ↔ w p.1 ≤ 1 ∧ w p.2 ≤ 1 ∧ w (p.1 - p.2) ≤ ρ := Iff.rfl

theorem eval_close_of_close (s : FinitePlace5) {g : ℕ} {L : Type*} [Field L] (w : Valuation L ℝ≥0) (ρ : ℝ≥0) (ι : AlgebraicNumbers3 →+* L)
    (hι : ∀ a, w (ι a) = s.v a) (X : Fin g → L) (t : Fin g → AlgebraicNumbers3) (hX : ∀ i, w (X i) ≤ 1)
    (ht : ∀ i, s.v (t i) ≤ 1) (hDist23 : ∀ i, w (X i - ι (t i)) ≤ ρ) (z : L) (e : AlgebraicNumbers3) (hz : w z ≤ 1)
    (he : s.v e ≤ 1) (hDist24 : w (z - ι e) ≤ ρ) {N : (MvPolynomial (Fin g) AlgebraicNumbers3)[X]} (hN : N ∈ integralCoeffPolyPolys s g) :
    w (N.eval₂ (MvPolynomial.eval₂Hom ι X) z) ≤ 1 ∧ s.v ((N.map (MvPolynomial.eval t)).eval e) ≤ 1 ∧
      w (N.eval₂ (MvPolynomial.eval₂Hom ι X) z - ι ((N.map (MvPolynomial.eval t)).eval e)) ≤ ρ := by
  set Φ : MvPolynomial (Fin g) AlgebraicNumbers3 →+* L × L := MvPolynomial.eval₂Hom (ι.prod ι) fun i => (X i, ι (t i))
  have hmem : N.eval₂ Φ (z, ι e) ∈ closePairSubring w ρ := by
    rw [eval₂_eq_sum_range]
    refine Subring.sum_mem _ fun k _ => Subring.mul_mem _ ?_
      (Subring.pow_mem _ ((mem_closePairSubring_iff w ρ).2 ⟨hz, by simpa [hι] using he, hDist24⟩) _)
    refine MvPolynomial.eval₂_mem (fun d _ => ?_) (fun i => (mem_closePairSubring_iff w ρ).2 ⟨hX i, by simpa [hι] using ht i, hDist23 i⟩)
    exact (mem_closePairSubring_iff w ρ).2 ⟨by simpa [hι] using hN k d, by simpa [hι] using hN k d, by simp⟩
  have h1 : (N.eval₂ Φ (z, ι e)).1 = N.eval₂ (MvPolynomial.eval₂Hom ι X) z := by
    have hc : (RingHom.fst L L).comp Φ = MvPolynomial.eval₂Hom ι X :=
      MvPolynomial.ringHom_ext (fun a => by simp [Φ]) (fun i => by simp [Φ])
    have := Polynomial.hom_eval₂ N Φ (RingHom.fst L L) (z, ι e)
    rw [hc] at this; simpa using this
  have h2 : (N.eval₂ Φ (z, ι e)).2 = ι ((N.map (MvPolynomial.eval t)).eval e) := by
    have hc : (RingHom.snd L L).comp Φ = ι.comp (MvPolynomial.eval t) :=
      MvPolynomial.ringHom_ext (fun a => by simp [Φ]) (fun i => by simp [Φ])
    have := Polynomial.hom_eval₂ N Φ (RingHom.snd L L) (z, ι e)
    rw [hc] at this
    rw [eval_map, Polynomial.hom_eval₂]; simpa using this
  obtain ⟨m1, hMemLeft, hMemRight⟩ := (mem_closePairSubring_iff w ρ).1 hmem
  rw [h1, h2, hι] at *
  exact ⟨m1, hMemLeft, hMemRight⟩

theorem valuation_le_one_of_monic_root3 {L : Type*} [Field L] (w : Valuation L ℝ≥0) {p : L[X]} (hp : p.Monic)
    (hc : ∀ i, w (p.coeff i) ≤ 1) {x : L} (hx : p.eval x = 0) : w x ≤ 1 := by
  by_contra h
  push_neg at h
  have hx0 : x ≠ 0 := by rintro rfl; simp at h
  have hlt : w (∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i) < w (x ^ p.natDegree) := by
    refine Valuation.map_sum_lt _ (by simp [hx0]) fun i hi => ?_
    rw [map_mul, map_pow, map_pow]
    calc w (p.coeff i) * w x ^ i ≤ 1 * w x ^ i := mul_le_mul_of_nonneg_right (hc i) (by positivity)
      _ = w x ^ i := one_mul _
      _ < w x ^ p.natDegree := pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  have heval : p.eval x = x ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul, add_comm]
  have := Valuation.map_add_eq_of_lt_left w hlt
  rw [← heval, hx, map_zero] at this
  exact pow_ne_zero _ ((w.ne_zero_iff).2 hx0) (by rw [map_pow] at this; exact this.symm)

section Clear
variable {s : FinitePlace5} {g : ℕ} {E : Type*} [Field E] [Algebra AlgebraicNumbers3 E] (u : Valuation E ℝ≥0) (T : Fin g → E)

def hasIntegralUnitFractions (s : FinitePlace5) : Prop := ∀ x, u x ≤ 1 → ∃ A B : MvPolynomial (Fin g) AlgebraicNumbers3,
  (∀ d, s.v (A.coeff d) ≤ 1 ∧ s.v (B.coeff d) ≤ 1) ∧ u (MvPolynomial.aeval T B) = 1 ∧
    x * MvPolynomial.aeval T B = MvPolynomial.aeval T A

variable {u T}

theorem exists_unit_common_denominator2 (hTower10 : hasIntegralUnitFractions u T s) (p : E[X]) (hp : ∀ i, u (p.coeff i) ≤ 1) :
    ∃ D ∈ integralCoeffPolys2 s g, u (MvPolynomial.aeval T D) = 1 ∧ ∃ N ∈ integralCoeffPolyPolys s g,
      N.map (MvPolynomial.aeval T).toRingHom = C (MvPolynomial.aeval T D) * p := by
  classical
  suffices h : ∀ I : Finset ℕ, ∃ D ∈ integralCoeffPolys2 s g, u (MvPolynomial.aeval T D) = 1 ∧ ∃ N ∈ integralCoeffPolyPolys s g,
      N.map (MvPolynomial.aeval T).toRingHom = C (MvPolynomial.aeval T D) * ∑ i ∈ I, monomial i (p.coeff i) by
    obtain ⟨D, hD, hu, N, hN, h⟩ := h p.support
    exact ⟨D, hD, hu, N, hN, by rw [h, ← p.as_sum_support]⟩
  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨1, Subring.one_mem _, by simp, 0, Subring.zero_mem _, by simp⟩
  | insert i I hi ih =>
    obtain ⟨D, hD, hu, N, hN, h⟩ := ih
    obtain ⟨A, B, hAB, hB, hx⟩ := hTower10 _ (hp i)
    refine ⟨D * B, Subring.mul_mem _ hD fun d => (hAB d).2, by rw [map_mul, map_mul, hu, hB, one_mul],
      C B * N + C (D * A) * X ^ i, ?_, ?_⟩
    · exact Subring.add_mem _ (Subring.mul_mem _ (C_mem_integral_polys fun d => (hAB d).2) hN)
        (Subring.mul_mem _ (C_mem_integral_polys (Subring.mul_mem _ hD fun d => (hAB d).1))
          (Subring.pow_mem _ X_mem_integral_polys _))
    · rw [Finset.sum_insert hi, ← C_mul_X_pow_eq_monomial]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, h]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, ← hx, C_mul]
      ring

theorem exists_common_unit_denominator (hTower10 : hasIntegralUnitFractions u T s) (Ps : Finset E[X])
    (hPs : ∀ p ∈ Ps, ∀ i, u (p.coeff i) ≤ 1) :
    ∃ D ∈ integralCoeffPolys2 s g, u (MvPolynomial.aeval T D) = 1 ∧ ∀ p ∈ Ps, ∃ N ∈ integralCoeffPolyPolys s g,
      N.map (MvPolynomial.aeval T).toRingHom = C (MvPolynomial.aeval T D) * p := by
  classical
  induction Ps using Finset.induction_on with
  | empty => exact ⟨1, Subring.one_mem _, by simp, by simp⟩
  | insert p Ps hp ih =>
    obtain ⟨D, hD, hu, h⟩ := ih fun q hq => hPs q (Finset.mem_insert_of_mem hq)
    obtain ⟨D', hD', hu', N', hN', h'⟩ := exists_unit_common_denominator2 hTower10 p (hPs p (Finset.mem_insert_self _ _))
    refine ⟨D * D', Subring.mul_mem _ hD hD', by rw [map_mul, map_mul, hu, hu', one_mul], fun q hq => ?_⟩
    rcases Finset.mem_insert.1 hq with rfl | hq
    · refine ⟨C D * N', Subring.mul_mem _ (C_mem_integral_polys hD) hN', ?_⟩
      rw [Polynomial.map_mul, h', map_C]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, C_mul]; ring
    · obtain ⟨N, hN, hEq⟩ := h q hq
      refine ⟨C D' * N, Subring.mul_mem _ (C_mem_integral_polys hD') hN, ?_⟩
      rw [Polynomial.map_mul, hEq, map_C]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, C_mul]; ring

end Clear

theorem adjoin_range_subtype_eq_top2 {F : Type*} [Field F] [Algebra AlgebraicNumbers3 F] {g : ℕ} (T : Fin g → F) :
    adjoin AlgebraicNumbers3 (Set.range fun i => (⟨T i, subset_adjoin AlgebraicNumbers3 _ ⟨i, rfl⟩⟩ : adjoin AlgebraicNumbers3 (Set.range T))) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  have hle : adjoin AlgebraicNumbers3 (Set.range T) ≤ (adjoin AlgebraicNumbers3 (Set.range fun i =>
      (⟨T i, subset_adjoin AlgebraicNumbers3 _ ⟨i, rfl⟩⟩ : adjoin AlgebraicNumbers3 (Set.range T)))).map (adjoin AlgebraicNumbers3 (Set.range T)).val := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨_, subset_adjoin AlgebraicNumbers3 _ ⟨i, rfl⟩, rfl⟩
  obtain ⟨m, hm, hValEq⟩ := hle x.2
  rwa [show m = x from Subtype.ext hValEq] at hm

set_option maxHeartbeats 1000000 in
theorem integral_specialization_of_lifts (hP : integralPointSpecializes) (hR : henselRootApproximation) : localLiftAuxStep := by
  intro _ hComp hGE hCP hG hESpec hEF F _ _ s v g T S c hch hS hc0 hc1
  classical
  obtain ⟨y, hy⟩ := hch.etale
  set K := adjoin AlgebraicNumbers3 (Set.range T) with hK
  set gens : Fin g → K := fun i => ⟨T i, subset_adjoin AlgebraicNumbers3 _ ⟨i, rfl⟩⟩ with hGensDef
  have hGensAdjoin : adjoin AlgebraicNumbers3 (Set.range gens) = ⊤ := adjoin_range_subtype_eq_top2 T
  have hAevalMap : ∀ P : MvPolynomial (Fin g) AlgebraicNumbers3, algebraMap K F (MvPolynomial.aeval gens P) = MvPolynomial.aeval T P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, ← IsScalarTower.algebraMap_apply]
    | add P P' h h' => simp only [map_add, h, h']
    | mul_X P i h => simp only [map_mul, h, MvPolynomial.aeval_X]; rfl
  have hinj : Function.Injective (MvPolynomial.aeval (R := AlgebraicNumbers3) gens) := by
    have h' : AlgebraicIndependent AlgebraicNumbers3 (IsScalarTower.toAlgHom AlgebraicNumbers3 K F ∘ gens) := hch.frame.basis.1
    exact algebraicIndependent_iff_injective_aeval.1 (h'.of_comp _)
  set u := v.comap (algebraMap K F) with hu
  have hGensCompat : IsGaussValuation s.v u gens := fun P => by
    rw [hu, Valuation.comap_apply, hAevalMap]; exact hch.auxiliaryValue2 P
  obtain ⟨hValCondition2, hTower10⟩ := hG AlgebraicNumbers3 K g gens s s.v u (hCP s).1 hGensAdjoin hGensCompat
  obtain ⟨-, hrep⟩ := hESpec K F s v y hValCondition2 hy
  choose! a b hab using fun r (hr : r ∈ S) => hrep r (hS r hr)
  set q := minpoly K y with hq
  set Ps : Finset K[X] := insert q (S.image a ∪ S.image b) with hPsDef
  have hQMemPs : q ∈ Ps := Finset.mem_insert_self _ _
  have hAMemPs : ∀ r ∈ S, a r ∈ Ps := fun r hr =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr))
  have hBMemPs : ∀ r ∈ S, b r ∈ Ps := fun r hr =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr))
  have hPs : ∀ p ∈ Ps, ∀ i, u (p.coeff i) ≤ 1 := by
    intro p hp i
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact hy.2.2.1 i
    · rcases Finset.mem_union.1 hp with hp | hp <;> obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hp
      exacts [((hab r hr).1 i).1, ((hab r hr).1 i).2]
  obtain ⟨D, hD, hDMem, hN⟩ := exists_common_unit_denominator (s := s) hTower10 Ps hPs
  choose! N hBound86 hMapN using hN
  set d := MvPolynomial.aeval gens D with hd
  have hValD : v (algebraMap K F d) = 1 := hDMem
  have hEvalAux : ∀ M : (MvPolynomial (Fin g) AlgebraicNumbers3)[X], M.eval₂ (MvPolynomial.aeval T).toRingHom y =
      aeval y (M.map (MvPolynomial.aeval gens).toRingHom) := fun M => by
    rw [aeval_def, eval₂_map, show (algebraMap K F).comp (MvPolynomial.aeval gens).toRingHom =
      (MvPolynomial.aeval T).toRingHom from RingHom.ext fun P => hAevalMap P]
  set Q := N q with hQDef
  set G := derivative Q * (∏ r ∈ S, N (b r)) * C D with hGEq2
  have hQMap : Q.map (MvPolynomial.aeval gens).toRingHom = C d * q := hMapN q hQMemPs
  have hlc : Q.leadingCoeff = D := hinj (by
    have := congrArg leadingCoeff hQMap
    rwa [leadingCoeff_map_of_injective (f := (MvPolynomial.aeval gens).toRingHom) hinj, leadingCoeff_mul,
      leadingCoeff_C, (minpoly.monic hy.1).leadingCoeff, mul_one] at this)
  have hvy : v y ≤ 1 := valuation_le_one_of_monic_root3 v ((minpoly.monic hy.1).map _)
    (fun i => by rw [coeff_map]; exact hy.2.2.1 i) (by rw [eval_map, ← aeval_def, minpoly.aeval])
  have hGMem : G ∈ integralCoeffPolyPolys s g := Subring.mul_mem _ (Subring.mul_mem _
    (derivative_mem_integral_polys (hBound86 q hQMemPs)) (Subring.prod_mem _ fun r hr => hBound86 _ (hBMemPs r hr)))
    (C_mem_integral_polys hD)
  have hQEvalZero : Q.eval₂ (MvPolynomial.aeval T).toRingHom y = 0 := by
    rw [hEvalAux, hQMap, map_mul, aeval_C, minpoly.aeval, mul_zero]
  have hValLeadingCoeff : v (MvPolynomial.aeval T Q.leadingCoeff) = 1 := by rw [hlc, ← hAevalMap]; exact hValD
  have hb : ∀ r ∈ S, v (aeval y ((N (b r)).map (MvPolynomial.aeval gens).toRingHom)) = 1 := fun r hr => by
    rw [hMapN _ (hBMemPs r hr), map_mul, aeval_C, map_mul, hValD, one_mul]; exact (hab r hr).2.1
  have hValGEval : v (G.eval₂ (MvPolynomial.aeval T).toRingHom y) = 1 := by
    rw [hEvalAux]
    have e1 : G.map (MvPolynomial.aeval gens).toRingHom = C d * derivative q *
        (∏ r ∈ S, (N (b r)).map (MvPolynomial.aeval gens).toRingHom) * C d := by
      rw [hGEq2, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_prod, map_C, ← derivative_map, hQMap,
        derivative_C_mul]; rfl
    rw [e1, map_mul, map_mul, map_mul, aeval_C, map_prod, map_mul, map_mul, map_mul, map_prod, hValD,
      Finset.prod_eq_one hb, hy.2.2.2, mul_one, mul_one, mul_one]
    all_goals (try rw [aeval_C]); all_goals (try exact hValD)
  obtain ⟨t, η, ht, hη, hQLe, hDNe, hGAux⟩ := hP F s v g T y Q G hch.place.const hch.frame.mem hvy
    (fun k d => hBound86 q hQMemPs k d) (fun k d => hGMem k d) hQEvalZero hValLeadingCoeff hValGEval
  rw [hlc] at hDNe
  set shiftedGens : Fin g → K := fun i => (gens i - algebraMap AlgebraicNumbers3 K (t i)) / algebraMap AlgebraicNumbers3 K c with hCoordDef
  have hcNe : algebraMap AlgebraicNumbers3 K c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have hGensAffine : ∀ i, gens i = algebraMap AlgebraicNumbers3 K c * shiftedGens i + algebraMap AlgebraicNumbers3 K (t i) := fun i => by
    simp only [hCoordDef]; rw [mul_comm, div_mul_cancel₀ _ hcNe, sub_add_cancel]
  have hAdjoinTop10 : adjoin AlgebraicNumbers3 (Set.range shiftedGens) = ⊤ := by
    rw [eq_top_iff, ← hGensAdjoin, adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [hGensAffine i]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin _ _ ⟨i, rfl⟩))
      (IntermediateField.algebraMap_mem _ _)
  have hAlgIndep6 : AlgebraicIndependent AlgebraicNumbers3 shiftedGens := by
    rw [algebraicIndependent_iff_injective_aeval]
    let σ : MvPolynomial (Fin g) AlgebraicNumbers3 →ₐ[AlgebraicNumbers3] MvPolynomial (Fin g) AlgebraicNumbers3 :=
      MvPolynomial.aeval fun i => MvPolynomial.C c⁻¹ * (MvPolynomial.X i - MvPolynomial.C (t i))
    let τ : MvPolynomial (Fin g) AlgebraicNumbers3 →ₐ[AlgebraicNumbers3] MvPolynomial (Fin g) AlgebraicNumbers3 :=
      MvPolynomial.aeval fun i => MvPolynomial.C c * MvPolynomial.X i + MvPolynomial.C (t i)
    have hLeftInv : ∀ x, τ (σ x) = x := fun x => by
      have : τ.comp σ = AlgHom.id AlgebraicNumbers3 _ := MvPolynomial.algHom_ext fun i => by
        simp only [σ, τ, AlgHom.comp_apply, MvPolynomial.aeval_X, map_mul, map_sub, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, add_sub_cancel_right, ← mul_assoc, ← MvPolynomial.C_mul,
          inv_mul_cancel₀ hc0, MvPolynomial.C_1, one_mul, AlgHom.id_apply]
      exact congrArg (· x) this
    have hcomp : MvPolynomial.aeval shiftedGens = (MvPolynomial.aeval gens).comp σ := MvPolynomial.algHom_ext fun i => by
      simp [σ, hCoordDef, div_eq_inv_mul]
    rw [hcomp, AlgHom.coe_comp]
    exact hinj.comp (Function.LeftInverse.injective hLeftInv)
  obtain ⟨w0, hw0⟩ := hGE AlgebraicNumbers3 K g shiftedGens s.v hAlgIndep6 hAdjoinTop10
  obtain ⟨hBaseValCondition, -⟩ := hG AlgebraicNumbers3 K g shiftedGens s s.v w0 (hCP s).1 hAdjoinTop10 hw0
  have hFrame14 : IsBoundedDifferentialFrame w0 shiftedGens := hEF.2 K s w0 g shiftedGens hAdjoinTop10 hw0
  obtain ⟨w, hw⟩ := hComp K (AlgebraicClosure K) w0
  set ι : AlgebraicNumbers3 →+* AlgebraicClosure K := (algebraMap K (AlgebraicClosure K)).comp (algebraMap AlgebraicNumbers3 K) with hComp32
  have hι : ∀ x, w (ι x) = s.v x := fun x => by rw [hComp32, RingHom.comp_apply, hw, hBaseValCondition.const]
  set liftedGens : Fin g → AlgebraicClosure K := fun i => algebraMap K (AlgebraicClosure K) (gens i) with hMapX3
  have hCompEq : (algebraMap K (AlgebraicClosure K)).comp (MvPolynomial.aeval gens).toRingHom =
      MvPolynomial.eval₂Hom ι liftedGens :=
    MvPolynomial.ringHom_ext (fun x => by simp [hComp32]) (fun i => by simp [hMapX3])
  have hGenBounds : ∀ i, w (liftedGens i) ≤ 1 ∧ w (liftedGens i - ι (t i)) ≤ s.v c := fun i => by
    have h1 : w (liftedGens i - ι (t i)) ≤ s.v c := by
      have e : liftedGens i - ι (t i) = algebraMap K (AlgebraicClosure K) (algebraMap AlgebraicNumbers3 K c * shiftedGens i) := by
        show algebraMap K _ (gens i) - algebraMap K _ (algebraMap AlgebraicNumbers3 K (t i)) = _
        rw [← map_sub, hGensAffine i, add_sub_cancel_right]
      rw [e, hw, map_mul, hBaseValCondition.const]
      calc s.v c * w0 (shiftedGens i) ≤ s.v c * 1 := mul_le_mul_of_nonneg_left (hFrame14.mem i) (by positivity)
        _ = s.v c := mul_one _
    refine ⟨?_, h1⟩
    have e : liftedGens i = (liftedGens i - ι (t i)) + ι (t i) := by ring
    rw [e]; exact Valuation.map_add_le _ (h1.trans hc1.le) (by rw [hι]; exact ht i)
  have hcong : ∀ {M : (MvPolynomial (Fin g) AlgebraicNumbers3)[X]}, M ∈ integralCoeffPolyPolys s g → ∀ z : AlgebraicClosure K,
      w z ≤ 1 → w (z - ι η) ≤ s.v c → w (M.eval₂ (MvPolynomial.eval₂Hom ι liftedGens) z) ≤ 1 ∧
        s.v ((M.map (MvPolynomial.eval t)).eval η) ≤ 1 ∧
        w (M.eval₂ (MvPolynomial.eval₂Hom ι liftedGens) z - ι ((M.map (MvPolynomial.eval t)).eval η)) ≤ s.v c :=
    fun hM z hz hDist24 => eval_close_of_close s w (s.v c) ι hι liftedGens t (fun i => (hGenBounds i).1) ht (fun i => (hGenBounds i).2) z η hz
      hη hDist24 hM
  have hEtaLe : w (ι η) ≤ 1 := by rw [hι]; exact hη
  have hPolyMemAux := fun {M : (MvPolynomial (Fin g) AlgebraicNumbers3)[X]} (hM : M ∈ integralCoeffPolyPolys s g) =>
    hcong hM (ι η) hEtaLe (by simp)
  have hEvalComm : ∀ p ∈ Ps, ∀ z, (N p).eval₂ (MvPolynomial.eval₂Hom ι liftedGens) z =
      algebraMap K (AlgebraicClosure K) d * (p.map (algebraMap K (AlgebraicClosure K))).eval z := fun p hp z => by
    rw [← eval_map, ← hCompEq, ← Polynomial.map_map, hMapN p hp, Polynomial.map_mul, map_C, eval_mul, eval_C]
  have hDerivEval3 : ∀ z, (derivative Q).eval₂ (MvPolynomial.eval₂Hom ι liftedGens) z =
      algebraMap K (AlgebraicClosure K) d * (derivative (q.map (algebraMap K (AlgebraicClosure K)))).eval z :=
    fun z => by
      rw [← eval_map, ← derivative_map, ← hCompEq, ← Polynomial.map_map, hQMap, Polynomial.map_mul, map_C,
        derivative_C_mul, eval_mul, eval_C]
  have hEvalD : MvPolynomial.eval₂Hom ι liftedGens D = algebraMap K (AlgebraicClosure K) d := by rw [← hCompEq]; rfl
  have hunit : ∀ x x' : ℝ≥0, x ≤ 1 → x' ≤ 1 → x * x' = 1 → x = 1 ∧ x' = 1 := fun x x' hx hx' h =>
    ⟨le_antisymm hx (by calc 1 = x * x' := h.symm
        _ ≤ x := mul_le_of_le_one_right (by positivity) hx'),
      le_antisymm hx' (by calc 1 = x * x' := h.symm
        _ ≤ x' := mul_le_of_le_one_left (by positivity) hx)⟩
  have hDerivValProd : s.v (((derivative Q).map (MvPolynomial.eval t)).eval η) *
      (∏ r ∈ S, s.v (((N (b r)).map (MvPolynomial.eval t)).eval η)) * s.v (MvPolynomial.eval t D) = 1 := by
    rw [← hGAux, hGEq2, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_prod, map_C, eval_mul, eval_mul,
      eval_prod, eval_C, map_mul, map_mul, map_prod]
  have hProdLe : ∏ r ∈ S, s.v (((N (b r)).map (MvPolynomial.eval t)).eval η) ≤ 1 :=
    Finset.prod_le_one' fun r hr => (hPolyMemAux (hBound86 _ (hBMemPs r hr))).2.1
  obtain ⟨h12, -⟩ := hunit _ _ (mul_le_one' (hPolyMemAux (derivative_mem_integral_polys (hBound86 q hQMemPs))).2.1 hProdLe)
    hDNe.le hDerivValProd
  obtain ⟨hUnitP, hP1⟩ := hunit _ _ (hPolyMemAux (derivative_mem_integral_polys (hBound86 q hQMemPs))).2.1 hProdLe h12
  have hbt : ∀ r ∈ S, s.v (((N (b r)).map (MvPolynomial.eval t)).eval η) = 1 := fun r hr => by
    rw [← Finset.mul_prod_erase S _ hr] at hP1
    exact (hunit _ _ (hPolyMemAux (hBound86 _ (hBMemPs r hr))).2.1
      (Finset.prod_le_one' fun r' hr' => (hPolyMemAux (hBound86 _ (hBMemPs r' (Finset.mem_of_mem_erase hr')))).2.1) hP1).1
  have hValD2 : w (algebraMap K (AlgebraicClosure K) d) = 1 := by
    have h := (hPolyMemAux (C_mem_integral_polys hD)).2.2
    rw [eval₂_C, map_C, eval_C, hEvalD] at h
    have := Valuation.map_eq_of_sub_lt w (h.trans_lt (by rw [hι, hDNe]; exact hc1))
    rwa [hι, hDNe] at this
  have hEvalValLe : w ((q.map (algebraMap K (AlgebraicClosure K))).eval (ι η)) ≤ s.v c := by
    have h := (hPolyMemAux (hBound86 q hQMemPs)).2.2
    rw [hEvalComm q hQMemPs, hQLe, map_zero, sub_zero, map_mul, hValD2, one_mul] at h
    exact h
  have hDerivValOne : w ((q.map (algebraMap K (AlgebraicClosure K))).derivative.eval (ι η)) = 1 := by
    have h := (hPolyMemAux (derivative_mem_integral_polys (hBound86 q hQMemPs))).2.2
    rw [hDerivEval3] at h
    have := Valuation.map_eq_of_sub_lt w (h.trans_lt (by rw [hι, hUnitP]; exact hc1))
    rwa [map_mul, hValD2, one_mul, hι, hUnitP] at this
  have hCoeffAux10 : ∀ i, w0 (q.coeff i) ≤ 1 := fun i => by
    have h1 := (hPolyMemAux (C_mem_integral_polys (hBound86 q hQMemPs i))).1
    rw [eval₂_C] at h1
    have e : MvPolynomial.eval₂Hom ι liftedGens (Q.coeff i) =
        algebraMap K (AlgebraicClosure K) d * algebraMap K (AlgebraicClosure K) (q.coeff i) := by
      have hc := congrArg (·.coeff i) hQMap
      simp only [coeff_map, coeff_C_mul] at hc
      rw [← map_mul, ← hc, ← hCompEq]; rfl
    rwa [e, map_mul, hValD2, one_mul, hw] at h1
  obtain ⟨z, hzRoot, hzVal, hz'⟩ := hR (AlgebraicClosure K) w (q.map (algebraMap K (AlgebraicClosure K))) (ι η)
    (s.v c) ((minpoly.monic hy.1).map _) (fun i => by rw [coeff_map, hw]; exact hCoeffAux10 i) hEtaLe hEvalValLe hc1 hDerivValOne
  have hzw : w z ≤ 1 := by
    have e : z = ι η - (ι η - z) := by ring
    rw [e]; exact Valuation.map_sub_le _ hEtaLe (hzVal.trans hc1.le)
  have hDist24 : w (z - ι η) ≤ s.v c := by rw [Valuation.map_sub_swap]; exact hzVal
  have hZMemAroots : z ∈ (minpoly K y).aroots (AlgebraicClosure K) := by
    rw [mem_aroots]
    exact ⟨minpoly.ne_zero hy.1, by rw [aeval_def, ← eval_map]; exact hzRoot⟩
  set ψ := (algHomAdjoinIntegralEquiv K hy.1).symm ⟨z, hZMemAroots⟩ with hψ
  set φ : F →ₐ[K] AlgebraicClosure K :=
    ψ.comp ((equivOfEq hy.2.1.symm).toAlgHom.comp topEquiv.symm.toAlgHom) with hPhiEq4
  have hPhiY : φ y = z := by
    have e0 : topEquiv.symm y = (⟨y, trivial⟩ : (⊤ : IntermediateField K F)) := by
      apply topEquiv.injective; rw [AlgEquiv.apply_symm_apply]; rfl
    have e : (equivOfEq hy.2.1.symm) (topEquiv.symm y) = AdjoinSimple.gen K y := by rw [e0]; rfl
    have := algHomAdjoinIntegralEquiv_symm_apply_gen K hy.1 ⟨z, hZMemAroots⟩
    rw [← e] at this
    exact this
  have hPhiCommutes : ∀ x : K, φ (algebraMap K F x) = algebraMap K (AlgebraicClosure K) x := φ.commutes
  have hPhiBase : ∀ x : AlgebraicNumbers3, φ (algebraMap AlgebraicNumbers3 F x) = ι x := fun x => by
    rw [IsScalarTower.algebraMap_apply AlgebraicNumbers3 K F, hPhiCommutes]; rfl
  have hPhiAeval : ∀ p : K[X], φ (aeval y p) = (p.map (algebraMap K (AlgebraicClosure K))).eval z := fun p => by
    rw [← Polynomial.aeval_algHom_apply, hPhiY, aeval_def, eval_map]
  set v' := w.comap (φ : F →+* AlgebraicClosure K) with hv'
  have hValDef2 : ∀ x, v' x = w (φ x) := fun x => rfl
  have hComap : v'.comap (algebraMap K F) = w0 := Valuation.ext fun x => by
    rw [Valuation.comap_apply, hValDef2, hPhiCommutes, hw]
  have hSpec : IsUnramifiedPrimitiveElement K v' y := ⟨hy.1, hy.2.1, fun i => by rw [hValDef2, hPhiCommutes, hw]; exact hCoeffAux10 i, by
    rw [hValDef2, hPhiAeval, ← derivative_map]; exact hz'⟩
  have hComapCondition2 : IsLocallyDiscreteExtension s (v'.comap (algebraMap K F)) := hComap ▸ hBaseValCondition
  obtain ⟨hExtensionSpec3, -⟩ := hESpec K F s v' y hComapCondition2 hSpec
  have hframe := hEF.1 K F s v' y g shiftedGens hComapCondition2 hSpec (hComap ▸ hFrame14)
  refine ⟨v', t, hExtensionSpec3, ?_, ?_⟩
  · convert hframe using 1
    funext i
    simp only [Function.comp_apply, hCoordDef, map_div₀, map_sub, ← IsScalarTower.algebraMap_apply]
    rfl
  · intro r hr
    obtain ⟨-, -, hBound⟩ := hab r hr
    obtain ⟨hUpper, hAux, hComparison⟩ := hcong (hBound86 _ (hAMemPs r hr)) z hzw hDist24
    obtain ⟨hb1, -, hBound2⟩ := hcong (hBound86 _ (hBMemPs r hr)) z hzw hDist24
    rw [hEvalComm _ (hAMemPs r hr)] at hUpper hComparison
    rw [hEvalComm _ (hBMemPs r hr)] at hBound2
    set α := ((N (a r)).map (MvPolynomial.eval t)).eval η with hα
    set β := ((N (b r)).map (MvPolynomial.eval t)).eval η with hBetaDef
    have hβ : s.v β = 1 := hbt r hr
    set aVal := algebraMap K (AlgebraicClosure K) d * ((a r).map (algebraMap K (AlgebraicClosure K))).eval z
      with hEtale
    set bVal := algebraMap K (AlgebraicClosure K) d * ((b r).map (algebraMap K (AlgebraicClosure K))).eval z
      with hEstimateAux
    have hValOne10 : w bVal = 1 := by
      have := Valuation.map_eq_of_sub_lt w (hBound2.trans_lt (by rw [hι, hβ]; exact hc1))
      rwa [hι, hβ] at this
    have hrel : φ r * bVal = aVal := by
      have h := congrArg φ hBound
      rw [map_mul, hPhiAeval, hPhiAeval] at h
      rw [hEtale, hEstimateAux, ← h]; ring
    have hR1 : w (φ r) ≤ 1 := by
      have h := congrArg w hrel
      rw [map_mul, hValOne10, mul_one] at h
      rw [h]; exact hUpper
    have hIotaNe : ι β ≠ 0 := by
      intro h; have h' := hι β; rw [h, map_zero, hβ] at h'; exact zero_ne_one h'
    refine ⟨α / β, by rw [map_div₀, hβ, div_one]; exact hAux, ?_⟩
    rw [hValDef2, map_sub, hPhiBase, map_div₀]
    have e : φ r - ι α / ι β = (φ r * (ι β - bVal) + (aVal - ι α)) / ι β := by
      rw [eq_div_iff hIotaNe, sub_mul, div_mul_cancel₀ _ hIotaNe]
      linear_combination hrel
    rw [e, map_div₀, hι β, hβ, div_one]
    refine Valuation.map_add_le _ ?_ hComparison
    rw [map_mul]
    calc w (φ r) * w (ι β - bVal) ≤ 1 * s.v c :=
          mul_le_mul' hR1 (by rw [Valuation.map_sub_swap]; exact hBound2)
      _ = s.v c := one_mul _

end ArithmeticCore.AbelianHeights2.Dual.IntegralSpecialization
