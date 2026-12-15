/- Reading edition
Gives a Leibniz-type formula for derivatives of monomial quotients by a coordinate power,
plus bounded-polynomial closure lemmas, used to bound generic frame relations at large
levels.
-/

module
public import P.AbelianHeights.Z.ZilberPinkPipelineStatements
public import P.AbelianHeights.T.ThetaConeScaledDerivationConstruction
public import P.AbelianHeights.T.ThetaRootOfUnityFrameBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization

open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 ArithmeticCore.VarietyChartAndMorphismExistence ArithmeticCore.HeightUnderFieldExtension ArithmeticCore.AbelianHeights2 Fintype
open scoped Nat

variable {g M : ℕ}

section Bounds

variable {σ : Type}

private theorem bounded_mono234 {a b : ℕ} {P : MvPolynomial σ ℤ} (hab : a ≤ b) (h : Bounded2 a P) : Bounded2 b P :=
  (polynomial_bound_properties2 σ σ a b P P).1 hab h

private theorem bounded_C_nat_mul {a : ℕ} (m : ℕ) {P : MvPolynomial σ ℤ} (hP : Bounded2 a P) :
    Bounded2 (m + a) (C (m : ℤ) * P) :=
  (polynomial_bound_properties2 σ σ m a (C (m : ℤ)) P).2.2.2.2.2.2.1
    ((polynomial_bound_properties2 σ σ m m 0 0).2.2.2.1 m (by simpa using (Nat.lt_two_pow_self).le)) hP

private theorem bounded_sum_ite {ι : Type} [Fintype ι] {a : ℕ} (p : ι → Prop) [DecidablePred p]
    (f : ι → MvPolynomial σ ℤ) (h : ∀ i, Bounded2 a (f i)) :
    Bounded2 (a + Fintype.card ι) (∑ i, if p i then f i else 0) := by
  refine ((polynomial_bound_properties2 σ ι a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _ fun i _ => ?_).1
  split_ifs
  · exact h i
  · exact (polynomial_bound_properties2 σ σ a a 0 0).2.1

end Bounds

private theorem sum_fiber_mul_weight {X L A B R : Type} [Fintype X] [Fintype L] [DecidableEq L] [CommRing A]
    [CommRing B] [CommRing R] (ringHomAB : A →+* B) (ringHomBR : B →+* R) (pr : X → L) (f : X → A) (w : L → R) :
    ∑ p, ringHomBR (ringHomAB (∑ x, if pr x = p then f x else 0)) * w p = ∑ x, ringHomBR (ringHomAB (f x)) * w (pr x) := by
  simp only [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [apply_ite ringHomAB, apply_ite ringHomBR, map_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

theorem derivation_monomial_quotient_formula {B K ι : Type} [CommRing B] [Field K] [Algebra B K] (D : Derivation B K K)
    (y : ι → K) {c : ι} (hc : y c ≠ 0) : ∀ (n : ℕ) (β : Fin n → ι),
    y c ^ (n + 2) * D (indexedProduct y β / y c ^ n) =
      ∑ i, indexedProduct y (Function.update β i c) * (y c * D (y (β i)) - y (β i) * D (y c))
  | 0, β => by simp [indexedProduct]
  | n + 1, β => by
    have ih := derivation_monomial_quotient_formula D y hc n (Fin.tail β)
    have hm : indexedProduct y β = y (β 0) * indexedProduct y (Fin.tail β) := by
      rw [indexedProduct, Fin.prod_univ_succ]
      rfl
    have e : indexedProduct y β / y c ^ (n + 1) = y (β 0) / y c * (indexedProduct y (Fin.tail β) / y c ^ n) := by
      rw [hm]
      field_simp
      ring
    have key : y c ^ (n + 1 + 2) * (y (β 0) / y c * D (indexedProduct y (Fin.tail β) / y c ^ n) +
        indexedProduct y (Fin.tail β) / y c ^ n * D (y (β 0) / y c)) =
        y (β 0) * (y c ^ (n + 2) * D (indexedProduct y (Fin.tail β) / y c ^ n)) +
        indexedProduct y (Fin.tail β) * y c * (y c ^ 2 * D (y (β 0) / y c)) := by
      field_simp
      ring
    have h0 : indexedProduct y (Function.update β 0 c) = y c * indexedProduct y (Fin.tail β) := by
      rw [indexedProduct, Fin.prod_univ_succ, Function.update_self, ← Fin.tail_update_zero β c]
      rfl
    have hs : ∀ i : Fin n, indexedProduct y (Function.update β i.succ c) =
        y (β 0) * indexedProduct y (Function.update (Fin.tail β) i c) := by
      intro i
      rw [indexedProduct, Fin.prod_univ_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm, ← Fin.tail_update_succ]
      rfl
    have hsum : ∑ i, y (β 0) * (indexedProduct y (Function.update (Fin.tail β) i c) *
        (y c * D (y (Fin.tail β i)) - y (Fin.tail β i) * D (y c))) =
        ∑ i : Fin n, indexedProduct y (Function.update β i.succ c) * (y c * D (y (β i.succ)) - y (β i.succ) * D (y c)) :=
      Finset.sum_congr rfl fun i _ => by
        rw [hs]
        simp only [Fin.tail]
        ring
    rw [e, Derivation.leibniz, smul_eq_mul, smul_eq_mul, key, ih, sq_mul_deriv_div D (y (β 0)) hc, Fin.sum_univ_succ,
      h0, Finset.mul_sum, hsum]
    ring

theorem generic_frame_relations_bounded_large_level {G : ℕ → ℕ} (hG : Good G) (hA : IsAdmissibleGrowth G) {s : ℕ} {T : ThetaConeRealization g M}
    (hL : IsAdmissibleLevel g M) (hs : BoundedConeDatum T s) {N : ℕ} (hNormNe9 : 0 < N) (hN : (G^[10] s)! ∣ N) (k : Fin T.r)
    (P : ChartDerivationData (T.CharacterLocalization N k) (ThetaCharacteristic g M) g (fiberTheta (g := g) M))
    (hDeriv23 : ∀ j f, P.deriv j f = fiberFieldDerivation j f) (hPc : P.coordinates2 = scaledThetaGradientEntry M)
    (hVolume3 : P.volume = scaledBaseCoordinateSquare g T.c) (c₀ : ThetaCharacteristic g M) (n : ℕ) (hn : n ≤ G^[21] s)
    (E : Fin g → ThetaCharacteristic g M) (j : Fin g) (β : Fin n → ThetaCharacteristic g M) :
    ∃ (C : (Fin (n + 2) → ThetaCharacteristic g M) → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) (e m : ℕ),
      (∀ γ, Bounded2 (G^[30] s) (C γ)) ∧ e ≤ G^[30] s ∧ 0 < m ∧ m ∣ (G^[10] s)! ∧
      algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.exists_shift_large_norm_denominator m k) ^ e *
        (fiberTheta M c₀ ^ (n + 2) * P.field E j (indexedProduct (fiberTheta (g := g) M) β / fiberTheta M c₀ ^ n)) =
        ∑ γ, algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (C γ)) * indexedProduct (fiberTheta (g := g) M) γ := by
  classical
  choose Q hQb hQ using fun a => generic_frame_relations_bounded hG hA hL hs k P hDeriv23 hPc hVolume3 E j a c₀
  set m : ℕ := 2 ^ g * ((G^[2] s)!) ^ 2 with hm
  set word : Fin n × (ThetaCharacteristic g M × ThetaCharacteristic g M) → Fin (n + 2) → ThetaCharacteristic g M :=
    fun x => Fin.append (Function.update β x.1 c₀) ![x.2.1, x.2.2] with hGenerated2
  have hgs : g ≤ s := by have := hs.level; omega
  have hFactLe : (G^[2] s)! ≤ G^[3] s := Good.factorial_le_growth hG le_rfl
  have hmLe : m ≤ G^[5] s := by
    have h2g : 2 ^ g ≤ G^[4] s := (pow_le_pow_right₀ (by norm_num) hgs).trans
      ((Good.two_pow_le_growth hG (i := 0) le_rfl).trans (Good.iterate_growth_le_tower hG (by norm_num) le_rfl))
    have hFactSqLe : ((G^[2] s)!) ^ 2 ≤ G^[4] s := by rw [sq]; exact Good.val_prod_le_add hG hFactLe hFactLe
    exact Good.val_prod_le_add hG h2g hFactSqLe
  have hmPos : 0 < m := by positivity
  refine ⟨fun γ => ∑ x, if word x = γ then C (m : ℤ) * Q (β x.1) x.2 else 0, 2, m, fun γ => ?_, ?_, hmPos,
    Nat.dvd_factorial hmPos (hmLe.trans (Good.iterate_growth_le_tower hG (by norm_num) le_rfl)), ?_⟩
  · have hcard : Fintype.card (Fin n × (ThetaCharacteristic g M × ThetaCharacteristic g M)) ≤ G^[22] s := by
      rw [Fintype.card_prod (Fin n), Fintype.card_prod (ThetaCharacteristic g M) (ThetaCharacteristic g M), Fintype.card_fin]
      have hcc := hs.card_characteristics_le
      have h1 : card (ThetaCharacteristic g M) * card (ThetaCharacteristic g M) ≤ G^[21] s :=
        (Nat.mul_le_mul hcc hcc).trans ((Good.val_prod_le_add hG (i := 0) le_rfl le_rfl).trans
          (Good.iterate_growth_le_tower hG (by norm_num) le_rfl))
      exact Good.val_prod_le_add hG hn h1
    have hCoeffBounded : ∀ x : Fin n × (ThetaCharacteristic g M × ThetaCharacteristic g M),
        Bounded2 (G^[8] s) (C (m : ℤ) * Q (β x.1) x.2) := fun x =>
      bounded_mono234 (Good.val_add_le hG (hmLe.trans (Good.iterate_growth_le_tower hG (by norm_num) le_rfl)) le_rfl)
        (bounded_C_nat_mul m (hQb (β x.1) x.2))
    exact bounded_mono234 ((Good.val_add_le hG (Good.iterate_growth_le_tower hG (show 8 ≤ 22 by norm_num) le_rfl) hcard).trans
      (Good.iterate_growth_le_tower hG (by norm_num) le_rfl)) (bounded_sum_ite _ _ hCoeffBounded)
  · exact (show 2 ≤ 1000 by norm_num).trans ((Good.thousand_le_iterate hG s).trans (Good.iterate_growth_le_tower hG (by norm_num) le_rfl))
  · have hWordEval : ∀ x, indexedProduct (fiberTheta (g := g) M) (word x) =
        indexedProduct (fiberTheta (g := g) M) (Function.update β x.1 c₀) *
          (fiberTheta M x.2.1 * fiberTheta M x.2.2) := by
      intro x
      rw [hGenerated2]
      simp [indexedProduct, Fin.prod_univ_add, Fin.prod_univ_two]
    rw [ThetaConeRealization.scaledCharacter_algebraMap, derivation_monomial_quotient_formula (P.field E j) (fiberTheta M)
      (fiber_theta_ne_zero M c₀) n β, sum_fiber_mul_weight (Ideal.Quotient.mk T.cone.I)
      (algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g)) word, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc _ = (m : ThetaFiberFractionField g) * indexedProduct (fiberTheta (g := g) M) (Function.update β i c₀) *
          ((m : ThetaFiberFractionField g) * algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (T.ch k)) ^ 2 *
            (fiberTheta M c₀ * P.field E j (fiberTheta M (β i)) -
              fiberTheta M (β i) * P.field E j (fiberTheta M c₀))) := by ring
      _ = _ := by
        rw [hQ (β i), Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hWordEval]
        simp only [map_mul, map_natCast]
        ring

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
