/- Reading edition
Relates the chosen eighth-power root of unity to exp(2πi/M) inside the theta function
field, and proves size bounds for integer polynomials built from generic frame relations
of a cone datum.
-/

module
public import P.AbelianHeights.T.ThetaQuarticRiemannIdentities
public import P.AbelianHeights.C.CharacterRelationsThroughThetaConstants

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization

open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 ArithmeticCore.VarietyChartAndMorphismExistence ArithmeticCore.HeightUnderFieldExtension ArithmeticCore.AbelianHeights2 Fintype Complex
open scoped Nat

variable {g M : ℕ}

private theorem root_pow_eight_mul_eq_exp {M : ℕ} (hM : 0 < M) : thetaRootOfUnity M ^ (8 * M) = exp (2 * Real.pi * I / M) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [thetaRootOfUnity, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private theorem exp_root_pow_mod {M : ℕ} (hM : 0 < M) (n : ℕ) :
    exp (2 * Real.pi * I / M) ^ n = exp (2 * Real.pi * I / M) ^ (n % M) := by
  refine pow_eq_pow_mod n ?_
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [← Complex.exp_nat_mul, show (M : ℂ) * (2 * Real.pi * I / M) = 2 * Real.pi * I by field_simp]
  exact Complex.exp_two_pi_mul_I

private theorem algebraMap_cone_root_eq (T : ThetaConeRealization g M) :
    algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass T.root) =
      algebraMap ℂ (ThetaFiberFractionField g) (thetaRootOfUnity M) := by
  rw [ThetaConeRealization.coordinateToFiber_class, T.hRhoRoot,
    show algebraMap ℂ (FunctionField3 g) (thetaRootOfUnity M) =
      algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (algebraMap ℂ (SiegelChartAlgebra g) (thetaRootOfUnity M)) from rfl,
    fraction_map_algebra_map, AlgHom.commutes]

theorem ThetaConeRealization.algebraMap_exp_pow_eq_root_pow (T : ThetaConeRealization g M) (hM : 0 < M) (n : ℕ) :
    algebraMap ℂ (ThetaFiberFractionField g) (exp (2 * Real.pi * I / M) ^ n) =
      algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (T.root ^ (8 * M * (n % M)))) := by
  rw [exp_root_pow_mod hM, ← root_pow_eight_mul_eq_exp hM, ← pow_mul]
  simp only [map_pow, algebraMap_cone_root_eq]

theorem ThetaConeRealization.algebraMap_frame_det_eq_c_mul (T : ThetaConeRealization g M) (E : Fin g → ThetaCharacteristic g M) :
    algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (T.D E)) = T.c * baseToFiberField g (scaledGradientDet M E) := by
  rw [ThetaConeRealization.coordinateToFiber_class, T.hD4, lift_natCast_mul]

theorem generic_frame_coord_relation (T : ThetaConeRealization g M) {N : ℕ} {k : Fin T.r}
    (P : ChartDerivationData (T.CharacterLocalization N k) (ThetaCharacteristic g M) g (fiberTheta (g := g) M))
    (hPc : P.coordinates2 = scaledThetaGradientEntry M) (hVolume3 : P.volume = scaledBaseCoordinateSquare g T.c) (E : Fin g → ThetaCharacteristic g M)
    (j : Fin g) (e : ThetaCharacteristic g M) :
    ∑ l, P.scaledCofactor E j l * scaledThetaGradientEntry M e l =
      algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (T.D (Function.update E j e))) := by
  have h := P.sum_cofactor_coord_eq_minor E j e
  rw [hPc] at h
  rw [h, P.rootSpec, hVolume3, hPc, jacobian_det_eq_c_mul, ThetaConeRealization.algebraMap_frame_det_eq_c_mul]

theorem generic_frame_det_relation (T : ThetaConeRealization g M) {N : ℕ} {k : Fin T.r}
    (P : ChartDerivationData (T.CharacterLocalization N k) (ThetaCharacteristic g M) g (fiberTheta (g := g) M))
    (hDeriv23 : ∀ j f, P.deriv j f = fiberFieldDerivation j f) (E : Fin g → ThetaCharacteristic g M) (j : Fin g)
    (a b : ThetaCharacteristic g M) :
    fiberTheta M b * P.field E j (fiberTheta M a) - fiberTheta M a * P.field E j (fiberTheta M b) =
      ∑ l, P.scaledCofactor E j l * (fiberTheta M b * fiberFieldDerivation l (fiberTheta M a) -
        fiberTheta M a * fiberFieldDerivation l (fiberTheta M b)) := by
  simp [ChartDerivationData.field, Finset.mul_sum, ← Finset.sum_sub_distrib, hDeriv23]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem generic_frame_theta_relation_even (T : ThetaConeRealization g M) (hM : 0 < M) (h2 : 2 ∣ M) {N : ℕ} {k : Fin T.r}
    (P : ChartDerivationData (T.CharacterLocalization N k) (ThetaCharacteristic g M) g (fiberTheta (g := g) M))
    (hDeriv23 : ∀ j f, P.deriv j f = fiberFieldDerivation j f) (hPc : P.coordinates2 = scaledThetaGradientEntry M)
    (hVolume3 : P.volume = scaledBaseCoordinateSquare g T.c) (E : Fin g → ThetaCharacteristic g M) (j : Fin g) {a b c d : ThetaCharacteristic g M}
    (h : evenCharacteristicSum a b c d) :
    ∃ (q : HalfCharacteristicIndex g → CharacteristicQuadruple g M) (n : HalfCharacteristicIndex g → ℕ),
      (2 : ThetaFiberFractionField g) ^ g * baseToFiberField g (thetaGenerator M c) * baseToFiberField g (thetaGenerator M d) *
          (fiberTheta M b * P.field E j (fiberTheta M a) -
            fiberTheta M a * P.field E j (fiberTheta M b)) =
        ∑ p, algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (T.root ^ (8 * M * (n p % M)) *
          X (Sum.inl (T.thetaEquiv.symm (q p).2.2.1)) * T.D (Function.update E j (q p).2.2.2))) *
            fiberTheta M (q p).1 * fiberTheta M (q p).2.1 := by
  obtain ⟨q, n, hw⟩ := theta_wronskian_identity_function_field hM h2 h
  refine ⟨q, n, ?_⟩
  rw [generic_frame_det_relation T P hDeriv23, Finset.mul_sum]
  simp_rw [show ∀ l, (2 : ThetaFiberFractionField g) ^ g * baseToFiberField g (thetaGenerator M c) * baseToFiberField g (thetaGenerator M d) *
      (P.scaledCofactor E j l * (fiberTheta M b * fiberFieldDerivation l (fiberTheta M a) -
        fiberTheta M a * fiberFieldDerivation l (fiberTheta M b))) =
      P.scaledCofactor E j l * ((2 : ThetaFiberFractionField g) ^ g * baseToFiberField g (thetaGenerator M c) * baseToFiberField g (thetaGenerator M d) *
        (fiberTheta M b * fiberFieldDerivation l (fiberTheta M a) -
          fiberTheta M a * fiberFieldDerivation l (fiberTheta M b))) from fun l => by ring, hw,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hs := generic_frame_coord_relation T P hPc hVolume3 E j (q p).2.2.2
  simp only [map_mul, ThetaConeRealization.algebraMap_theta_variable, ← ThetaConeRealization.algebraMap_exp_pow_eq_root_pow T hM, ← hs,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

section Bounds

variable {σ : Type}

private theorem bounded_mono195 {a b : ℕ} {P : MvPolynomial σ ℤ} (hab : a ≤ b) (h : Bounded2 a P) : Bounded2 b P :=
  (polynomial_bound_properties2 σ σ a b P P).1 hab h

private theorem bounded_mul7 {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 a P) (hQ : Bounded2 b Q) :
    Bounded2 (a + b) (P * Q) :=
  (polynomial_bound_properties2 σ σ a b P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_pow4 {a : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 a P) (e : ℕ) : Bounded2 (e * a) (P ^ e) :=
  (polynomial_bound_properties2 σ σ a a P P).2.2.2.2.2.2.2.1 hP e

private theorem bounded_X3 (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ 1 1 (X i) (X i)).2.2.1 i

private theorem bounded_natCast4 (m : ℕ) : Bounded2 m (C (m : ℤ) : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ m m 0 0).2.2.2.1 m (by simpa using (Nat.lt_two_pow_self).le)

private theorem bounded_fintype_sum2 {ι : Type} [Fintype ι] {a : ℕ} (f : ι → MvPolynomial σ ℤ) (h : ∀ i, Bounded2 a (f i)) :
    Bounded2 (a + Fintype.card ι) (∑ i, f i) :=
  ((polynomial_bound_properties2 σ ι a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ f fun i _ => h i).1

private theorem bounded_ite {a : ℕ} (p : Prop) [Decidable p] {P : MvPolynomial σ ℤ} (h : Bounded2 a P) :
    Bounded2 a (if p then P else 0) := by
  split_ifs
  · exact h
  · exact (polynomial_bound_properties2 σ σ a a P P).2.1

end Bounds

theorem BoundedConeDatum.card_characteristics_le {T : ThetaConeRealization g M} {s : ℕ} (hs : BoundedConeDatum T s) :
    card (ThetaCharacteristic g M) ≤ s := by
  obtain ⟨τ, _, y, hy, hSized⟩ := hs.sized
  have h := hSized.2.1
  have hc : card (ThetaCharacteristic g M) = card T.cone.θ := (Fintype.card_congr T.thetaEquiv).symm
  simp only [Fintype.card_sum] at h
  omega

private theorem sum_filter_fiber_mul_weight {X L A B R : Type} [Fintype X] [Fintype L] [DecidableEq L] [CommRing A]
    [CommRing B] [CommRing R] (ringHomAB : A →+* B) (ringHomBR : B →+* R) (c : X → Prop) [DecidablePred c] (pr : X → L)
    (f : X → A) (w : L → R) :
    ∑ p, ringHomBR (ringHomAB (∑ x, if c x ∧ pr x = p then f x else 0)) * w p =
      ∑ x, if c x then ringHomBR (ringHomAB (f x)) * w (pr x) else 0 := by
  simp only [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hc : c x
  · simp only [hc, true_and, apply_ite ringHomAB, apply_ite ringHomBR, map_zero, ite_mul, zero_mul, ↓reduceIte]
    rw [Finset.sum_ite_eq]
    simp
  · simp [hc]

open scoped Classical in
theorem generic_frame_relations_bounded {G : ℕ → ℕ} (hG : Good G) (hA : IsAdmissibleGrowth G) {s : ℕ} {T : ThetaConeRealization g M}
    (hL : IsAdmissibleLevel g M) (hs : BoundedConeDatum T s) {N : ℕ} (k : Fin T.r)
    (P : ChartDerivationData (T.CharacterLocalization N k) (ThetaCharacteristic g M) g (fiberTheta (g := g) M))
    (hDeriv23 : ∀ j f, P.deriv j f = fiberFieldDerivation j f) (hPc : P.coordinates2 = scaledThetaGradientEntry M)
    (hVolume3 : P.volume = scaledBaseCoordinateSquare g T.c) (E : Fin g → ThetaCharacteristic g M) (j : Fin g) (a b : ThetaCharacteristic g M) :
    ∃ Q : ThetaCharacteristic g M × ThetaCharacteristic g M → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ,
      (∀ p, Bounded2 (G^[7] s) (Q p)) ∧
      ((2 ^ g * ((G^[2] s)!) ^ 2 : ℕ) : ThetaFiberFractionField g) *
          algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (T.ch k)) ^ 2 *
          (fiberTheta M b * P.field E j (fiberTheta M a) -
            fiberTheta M a * P.field E j (fiberTheta M b)) =
        ∑ p, algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (Q p)) * fiberTheta M p.1 *
          fiberTheta M p.2 := by
  classical
  have hM : 0 < M := hL.2.1
  have h2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hL.2.2.1
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h2
  obtain ⟨r₂, hr₂⟩ : ∃ r : ThetaCharacteristic g M, ∀ i, (r.1 i : ℕ) = ((a.1 i : ℕ) + b.1 i + a.1 i) % 2 ∧
      (r.2 i : ℕ) = ((a.2 i : ℕ) + b.2 i + a.2 i) % 2 :=
    ⟨(fun i => ⟨_, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) hM2⟩,
      fun i => ⟨_, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) hM2⟩), fun i => ⟨rfl, rfl⟩⟩
  have hEven : ∀ c d, sameCharacteristicParity c a → sameCharacteristicParity d r₂ → evenCharacteristicSum a b c d := by
    intro c d hc hd i
    obtain ⟨h1, hcSpec⟩ := hc i
    obtain ⟨h3, hdSpec⟩ := hd i
    obtain ⟨h4, hrSpec⟩ := hr₂ i
    constructor <;> rw [Nat.even_iff] <;> omega
  have hPhase : ∀ c d, ∃ (q : HalfCharacteristicIndex g → CharacteristicQuadruple g M) (n : HalfCharacteristicIndex g → ℕ),
      sameCharacteristicParity c a → sameCharacteristicParity d r₂ →
      (2 : ThetaFiberFractionField g) ^ g * baseToFiberField g (thetaGenerator M c) * baseToFiberField g (thetaGenerator M d) *
          (fiberTheta M b * P.field E j (fiberTheta M a) -
            fiberTheta M a * P.field E j (fiberTheta M b)) =
        ∑ p, algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (T.root ^ (8 * M * (n p % M)) *
          X (Sum.inl (T.thetaEquiv.symm (q p).2.2.1)) * T.D (Function.update E j (q p).2.2.2))) *
            fiberTheta M (q p).1 * fiberTheta M (q p).2.1 := by
    intro c d
    by_cases hcd : sameCharacteristicParity c a ∧ sameCharacteristicParity d r₂
    · obtain ⟨q, n, h⟩ := generic_frame_theta_relation_even T hM h2 P hDeriv23 hPc hVolume3 E j (hEven c d hcd.1 hcd.2)
      exact ⟨q, n, fun _ _ => h⟩
    · exact ⟨fun _ => (a, a, a, a), fun _ => 0, fun h1 h3 => absurd ⟨h1, h3⟩ hcd⟩
  choose q n hq using hPhase
  obtain ⟨N₁, U₁, hN₁, hUSpec10, hU₁, hch₁⟩ := exists_scaled_char_combination hG hA hs k a
  obtain ⟨N₂, U₂, hN₂, hUTwo, hU₂, hch₂⟩ := exists_scaled_char_combination hG hA hs k r₂
  obtain ⟨K₁, hK₁⟩ : N₁ ∣ (G^[2] s)! := Nat.dvd_factorial hN₁ hUSpec10
  obtain ⟨K₂, hK₂⟩ : N₂ ∣ (G^[2] s)! := Nat.dvd_factorial hN₂ hUTwo
  set term : ThetaCharacteristic g M × ThetaCharacteristic g M × HalfCharacteristicIndex g → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ :=
    fun x => C ((K₁ * K₂ : ℕ) : ℤ) * U₁ x.1 * U₂ x.2.1 * (T.root ^ (8 * M * (n x.1 x.2.1 x.2.2 % M)) *
      X (Sum.inl (T.thetaEquiv.symm (q x.1 x.2.1 x.2.2).2.2.1)) * T.D (Function.update E j (q x.1 x.2.1 x.2.2).2.2.2))
    with hValLe7
  refine ⟨fun p => ∑ x, if (sameCharacteristicParity x.1 a ∧ sameCharacteristicParity x.2.1 r₂) ∧
    ((q x.1 x.2.1 x.2.2).1, (q x.1 x.2.1 x.2.2).2.1) = p then term x else 0, fun p => ?_, ?_⟩
  · have hMs : M ≤ s := by have := hs.level; omega
    have hgs : g ≤ s := by have := hs.level; omega
    have hcc := hs.card_characteristics_le
    have h5 : ∀ i, i ≤ 5 → G^[i] s ≤ G^[5] s := fun i hi => Good.iterate_growth_le_tower hG hi le_rfl
    have hThousand : 1000 ≤ G^[2] s := Good.thousand_le_iterate hG s
    have hFactLe : (G^[2] s)! ≤ G^[3] s := Good.factorial_le_growth hG le_rfl
    have hK : K₁ * K₂ ≤ G^[5] s := by
      have hKOneLe : K₁ ≤ (G^[2] s)! := hK₁ ▸ Nat.le_mul_of_pos_left K₁ hN₁
      have hKTwoLe : K₂ ≤ (G^[2] s)! := hK₂ ▸ Nat.le_mul_of_pos_left K₂ hN₂
      exact (Nat.mul_le_mul hKOneLe hKTwoLe).trans ((Good.val_prod_le_add hG hFactLe hFactLe).trans (h5 4 (by norm_num)))
    have hCubeLe : 8 * s * s * s ≤ G^[5] s := by
      have a1 : 8 * s ≤ G^[3] s := Good.val_prod_le_add hG (by omega) (Good.le_growth_iterate hG 2 s)
      have a2 : 8 * s * s ≤ G^[4] s := Good.val_prod_le_add hG a1 (Good.le_growth_iterate hG 3 s)
      exact Good.val_prod_le_add hG a2 (Good.le_growth_iterate hG 4 s)
    have hsLe : s ≤ G^[5] s := Good.le_growth_iterate hG 5 s
    have hV : 6 * G^[5] s ≤ G^[6] s := by
      have hSixLe : 6 ≤ G^[5] s := by have := h5 2 (by norm_num); omega
      exact (Nat.mul_le_mul_right _ hSixLe).trans (Good.val_prod_le_add hG le_rfl le_rfl)
    have hTermBounded : ∀ x, Bounded2 (G^[6] s) (term x) := by
      intro x
      have he : 8 * M * (n x.1 x.2.1 x.2.2 % M) * s ≤ G^[5] s := by
        have hModLe : n x.1 x.2.1 x.2.2 % M ≤ s := (Nat.mod_lt _ hM).le.trans hMs
        refine le_trans ?_ hCubeLe
        gcongr
      have hb := bounded_mul7 (bounded_mul7 (bounded_mul7 (bounded_natCast4 (σ := T.cone.θ ⊕ T.cone.η) (K₁ * K₂))
        (hU₁ x.1)) (hU₂ x.2.1)) (bounded_mul7 (bounded_mul7 (bounded_pow4 hs.forms2.2.2.2
          (8 * M * (n x.1 x.2.1 x.2.2 % M))) (bounded_X3 (Sum.inl (T.thetaEquiv.symm (q x.1 x.2.1 x.2.2).2.2.1))))
          (hs.forms2.2.1 (Function.update E j (q x.1 x.2.1 x.2.2).2.2.2)))
      refine bounded_mono195 ?_ hb
      have := h5 2 (by norm_num)
      omega
    have hcard : Fintype.card (ThetaCharacteristic g M × ThetaCharacteristic g M × HalfCharacteristicIndex g) ≤ G^[6] s := by
      have hCard : card (HalfCharacteristicIndex g) = 2 * (2 ^ g * 2 ^ g) := by simp [HalfCharacteristicIndex]
      rw [Fintype.card_prod (ThetaCharacteristic g M), Fintype.card_prod (ThetaCharacteristic g M) (HalfCharacteristicIndex g), hCard]
      have hTwoPow : 2 ^ g ≤ G^[1] s := (pow_le_pow_right₀ (by norm_num) hgs).trans (Good.two_pow_le_growth hG le_rfl)
      have hSqLe : 2 ^ g * 2 ^ g ≤ G^[2] s := Good.val_prod_le_add hG hTwoPow hTwoPow
      have hTwiceLe : 2 * (2 ^ g * 2 ^ g) ≤ G^[3] s := Good.val_prod_le_add hG (by omega) hSqLe
      have hCardMulLe : card (ThetaCharacteristic g M) * (2 * (2 ^ g * 2 ^ g)) ≤ G^[4] s :=
        Good.val_prod_le_add hG (hcc.trans (Good.le_growth_iterate hG 3 s)) hTwiceLe
      have hCardSqLe : card (ThetaCharacteristic g M) * (card (ThetaCharacteristic g M) * (2 * (2 ^ g * 2 ^ g))) ≤ G^[5] s :=
        Good.val_prod_le_add hG (hcc.trans (Good.le_growth_iterate hG 4 s)) hCardMulLe
      exact hCardSqLe.trans (Good.iterate_growth_le_tower hG (show 5 ≤ 6 by norm_num) le_rfl)
    exact bounded_mono195 (Good.val_add_le hG le_rfl hcard) (bounded_fintype_sum2 _ fun x => bounded_ite _ (hTermBounded x))
  · have hF : ((2 ^ g * ((G^[2] s)!) ^ 2 : ℕ) : ThetaFiberFractionField g) = ((K₁ * K₂ : ℕ) : ThetaFiberFractionField g) * N₁ * N₂ * 2 ^ g := by
      have h : ((G^[2] s)!) ^ 2 = N₁ * K₁ * (N₂ * K₂) := by rw [sq, ← hK₁, ← hK₂]
      rw [h]
      push_cast
      ring
    have hcd : ∀ c d, ((K₁ * K₂ : ℕ) : ThetaFiberFractionField g) *
        (algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (U₁ c)) *
          (if sameCharacteristicParity c a then baseToFiberField g (thetaGenerator M c) else 0)) *
        (algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (U₂ d)) *
          (if sameCharacteristicParity d r₂ then baseToFiberField g (thetaGenerator M d) else 0)) *
        ((2 : ThetaFiberFractionField g) ^ g * (fiberTheta M b * P.field E j (fiberTheta M a) -
            fiberTheta M a * P.field E j (fiberTheta M b))) =
        ∑ i, if sameCharacteristicParity c a ∧ sameCharacteristicParity d r₂ then
          algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (term (c, d, i))) *
            fiberTheta M (q c d i).1 * fiberTheta M (q c d i).2.1 else 0 := by
      intro c d
      by_cases hc : sameCharacteristicParity c a
      · by_cases hd : sameCharacteristicParity d r₂
        · simp only [hc, hd, and_self, ↓reduceIte]
          have h := hq c d hc hd
          calc _ = ((K₁ * K₂ : ℕ) : ThetaFiberFractionField g) *
                algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (U₁ c)) *
                algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (U₂ d)) *
                ((2 : ThetaFiberFractionField g) ^ g * baseToFiberField g (thetaGenerator M c) * baseToFiberField g (thetaGenerator M d) *
                  (fiberTheta M b * P.field E j (fiberTheta M a) -
                    fiberTheta M a * P.field E j (fiberTheta M b))) := by ring
            _ = _ := by
              rw [h, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [hValLe7, map_mul, map_natCast]
              ring
        · simp [hd]
      · simp [hc]
    calc _ = ((K₁ * K₂ : ℕ) : ThetaFiberFractionField g) *
          ((N₁ : ThetaFiberFractionField g) * algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (T.ch k))) *
          ((N₂ : ThetaFiberFractionField g) * algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (T.ch k))) *
          ((2 : ThetaFiberFractionField g) ^ g * (fiberTheta M b * P.field E j (fiberTheta M a) -
            fiberTheta M a * P.field E j (fiberTheta M b))) := by
          rw [hF]
          ring
      _ = ∑ c, ∑ d, ∑ i, if sameCharacteristicParity c a ∧ sameCharacteristicParity d r₂ then
          algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (term (c, d, i))) *
            fiberTheta M (q c d i).1 * fiberTheta M (q c d i).2.1 else 0 := by
          rw [hch₁, hch₂, mul_assoc ((K₁ * K₂ : ℕ) : ThetaFiberFractionField g), Finset.sum_mul_sum, Finset.mul_sum,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← hcd c d]
          ring
      _ = _ := by
          have hl := sum_filter_fiber_mul_weight (Ideal.Quotient.mk T.cone.I) (algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g))
            (fun x : ThetaCharacteristic g M × ThetaCharacteristic g M × HalfCharacteristicIndex g =>
              sameCharacteristicParity x.1 a ∧ sameCharacteristicParity x.2.1 r₂)
            (fun x => ((q x.1 x.2.1 x.2.2).1, (q x.1 x.2.1 x.2.2).2.1)) term
            (fun p => fiberTheta M p.1 * fiberTheta M p.2)
          beta_reduce at hl
          simp only [mul_assoc] at hl ⊢
          rw [hl, Fintype.sum_prod_type]
          simp only [Fintype.sum_prod_type]

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
