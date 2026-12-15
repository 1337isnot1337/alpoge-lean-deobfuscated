/- Reading edition
Collects order lemmas, shows elements of order one are nonconstant, and uses Galois-stable
algebraic root sets to produce a frame and branch points satisfying the section pair
conditions.
-/

import P.SurfaceInequalities.V.VolumeArgumentStepInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 TangentFrame Polynomial
open SmoothCurveData (embeddingMass IsBaseChange2 IsBoundedPlanePresentation coefficientHeightSum3)
open scoped Classical

namespace section_pair_exists_holds

section Laws

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

omit [IsCurveFunctionField k F] in
theorem valuation_order_zero (P : Place5 k F) : P.order3 0 = 0 := by
  have h : P.idealOrder2 0 = 0 := by
    unfold Place5.idealOrder2
    apply Nat.sSup_of_not_bddAbove
    rintro ⟨B, hB⟩
    have : B + 1 ∈ {n : ℕ | ∃ h : (0 : F) ∈ P.R,
        (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} :=
      ⟨P.R.zero_mem, Ideal.zero_mem _⟩
    have := hB this
    omega
  simp [Place5.order3, P.R.zero_mem, h]

omit [IsCurveFunctionField k F] in
theorem bounded_mono232 {P : Place5 k F} {m n : ℤ} {a : F} (h : P.OrderAtLeast3 n a) (hmn : m ≤ n) : P.OrderAtLeast3 m a :=
  h.imp_right fun h => hmn.trans h

theorem bounded_neg7 (L : FunctionFieldInputs) {P : Place5 k F} {n : ℤ} {a : F} (h : P.OrderAtLeast3 n a) : P.OrderAtLeast3 n (-a) := by
  by_cases ha : a = 0
  · left; simp [ha]
  rcases h with h | h
  · exact absurd h ha
  right
  have e : -a = algebraMap k F (-1) * a := by simp
  rw [e, L.existence3 k F P _ _ (by simp) ha, L.valZero k F P (-1) (by norm_num)]
  simpa using h

theorem bounded_sub8 (L : FunctionFieldInputs) {P : Place5 k F} {n : ℤ} {a b : F} (ha : P.OrderAtLeast3 n a) (hb : P.OrderAtLeast3 n b) :
    P.OrderAtLeast3 n (a - b) := by
  rw [sub_eq_add_neg]; exact L.dualSpan k F P n a (-b) ha (bounded_neg7 L hb)

theorem ordGe_zero_algebraMap (L : FunctionFieldInputs) (P : Place5 k F) (c : k) : P.OrderAtLeast3 0 (algebraMap k F c) := by
  by_cases hc : c = 0
  · left; simp [hc]
  · right; rw [L.valZero k F P c hc]

theorem val_eq_measure (L : FunctionFieldInputs) {P : Place5 k F} {a : F} {c : k}
    (h : P.OrderAtLeast3 1 (a - algebraMap k F c)) : P.val a = c := by
  have h0 : P.OrderAtLeast3 0 a := by
    have := L.dualSpan k F P 0 _ _ (bounded_mono232 h (by norm_num)) (ordGe_zero_algebraMap L P c)
    simpa using this
  have h2 := bounded_sub8 L h (L.valMul k F P a h0)
  by_contra hNonzero
  have hd : P.val a - c ≠ 0 := sub_ne_zero.mpr hNonzero
  have e : (a - algebraMap k F c) - (a - algebraMap k F (P.val a)) =
      algebraMap k F (P.val a - c) := by
    rw [map_sub]; ring
  rw [e] at h2
  rcases h2 with h2 | h2
  · exact hd ((algebraMap k F).injective (by simpa using h2))
  · rw [L.valZero k F P _ hd] at h2; norm_num at h2

theorem valuation_order_inv (L : FunctionFieldInputs) (P : Place5 k F) {a : F} (ha : a ≠ 0) : P.order3 a⁻¹ = -P.order3 a := by
  have h := L.existence3 k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha] at h
  have h1 : P.order3 (1 : F) = 0 := by simpa using L.valZero k F P 1 one_ne_zero
  omega

theorem derivation_ne_zero_of_nonconstant (L : FunctionFieldInputs) (Φ : Frame k F) {t : F} (ht : ∀ c : k, t ≠ algebraMap k F c) :
    Φ.D t ≠ 0 := by
  obtain ⟨D', hD'⟩ := L.valMul2 k F t ht
  intro h0
  have e := L.valInv k F D' Φ.D t hD'
  rw [h0, zero_smul] at e
  have h := Φ.hD
  rw [e] at h
  simp at h

theorem ne_const_of_order_one3 (L : FunctionFieldInputs) {P : Place5 k F} {t : F} (ht : P.order3 t = 1) :
    ∀ c : k, t ≠ algebraMap k F c := by
  rintro c rfl
  by_cases hc : c = 0
  · subst hc; simp [valuation_order_zero] at ht
  · rw [L.valZero k F P c hc] at ht; norm_num at ht

theorem positive_order_coeff_one_eq_zero (L : FunctionFieldInputs) (P : Place5 k F) {t : F} (ht : P.order3 t = 1) {i : ℤ} (hi : 1 ≤ i) :
    P.laurentCoeff t i 1 = 0 := by
  have h := (L.latticeSpec k F P t 1 0 0 (i + 1) (fun j => if j = 0 then 1 else 0) ht (Or.inl rfl)
    (by omega) ?_).2 i (by simp [Finset.mem_Ico]; omega)
  · simpa [show i ≠ 0 by omega] using h
  · simp [apply_ite (algebraMap k F), ite_mul, Finset.sum_ite_eq']
    omega

end Laws


section Key

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem canonical_coeff_ne_zero_of_ramification (L : FunctionFieldInputs) (Φ : Frame k F) (P : Place5 k F) (c : k) {e : ℤ} (he : 2 ≤ e)
    (hw : P.order3 (Φ.x - algebraMap k F c) = e) : Φ.K P ≠ 0 := by
  have : CharZero k := (inferInstance : IsCurveFunctionField k F).charZero3
  set w := Φ.x - algebraMap k F c with hwDef
  have hDOne : Φ.D w = 1 := by simp [hwDef, Φ.hD]
  have hw0 : w ≠ 0 := by intro h; rw [h] at hDOne; simp at hDOne
  obtain ⟨t, ht⟩ := L.valNeZero k F P
  rw [L.valSub2 k F Φ P t ht, neg_ne_zero]
  intro ht2
  have hDeg := derivation_ne_zero_of_nonconstant L Φ (ne_const_of_order_one3 L ht)
  have c1 := (L.latticeWitness k F P t (Φ.D t) ht hDeg).2
  rw [ht2] at c1
  have c2 := (L.latticeWitness k F P t w ht hw0).2
  rw [hw] at c2
  have hE := (L.latticeFrame k F P t (Φ.D.restrictScalars ℤ) 0 ht (by intro c; simp)).2 w (e - 1)
  simp only [Derivation.restrictScalars_apply] at hE
  rw [hDOne, ht2, hw, positive_order_coeff_one_eq_zero L P ht (by omega), show e - 1 + 1 - e = 0 by ring, Finset.Icc_self,
    Finset.sum_singleton, show e - 1 - 0 + 1 = e by ring] at hE
  have heNe : ((e : ℤ) : k) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
  simp only [Derivation.zero_apply, zero_add] at hE
  exact mul_ne_zero (mul_ne_zero c1 heNe) c2 hE.symm

end Key

theorem exists_int_cast_not_mem (T : Finset Qbar) : ∃ m : ℤ, (m : Qbar) ∉ T := by
  have hinf : (Set.range (fun m : ℤ => (m : Qbar))).Infinite :=
    Set.infinite_range_of_injective Int.cast_injective
  obtain ⟨a, ⟨m, rfl⟩, ha⟩ := hinf.exists_notMem_finset T
  exact ⟨m, ha⟩

theorem mem_minpoly_aroots_to_finset (β : Qbar) : β ∈ ((minpoly ℚ β).aroots Qbar).toFinset := by
  have hi : IsIntegral ℚ β := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) β).isIntegral
  rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
  exact ⟨(minpoly.monic hi).ne_zero, minpoly.aeval ℚ β⟩

theorem ne_zero_of_mem_minpoly_aroots {β a : Qbar} (hβ : β ≠ 0) (ha : a ∈ ((minpoly ℚ β).aroots Qbar).toFinset) :
    a ≠ 0 := by
  have hi : IsIntegral ℚ β := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) β).isIntegral
  rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at ha
  rintro rfl
  have h0 := minpoly.coeff_zero_ne_zero hi hβ
  apply h0
  have := Polynomial.coeff_zero_eq_aeval_zero' (A := Qbar) (minpoly ℚ β)
  rw [ha.2] at this
  exact (algebraMap ℚ Qbar).injective (by simpa using this)

theorem aut_mem_minpoly_aroots_to_finset {β a : Qbar} (F : Type) [Field F] [Algebra F Qbar] (γ : Qbar ≃ₐ[F] Qbar)
    (ha : a ∈ ((minpoly ℚ β).aroots Qbar).toFinset) :
    γ a ∈ ((minpoly ℚ β).aroots Qbar).toFinset := by
  rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at ha ⊢
  refine ⟨ha.1, ?_⟩
  have := Polynomial.aeval_algHom_apply (γ.toRingEquiv.toRingHom.toRatAlgHom) a (minpoly ℚ β)
  rw [ha.2, map_zero] at this
  simpa using this

end section_pair_exists_holds

theorem section_pair_exists_holds : SectionPairExistsStep := by
  intro L _ F K _ _ _ _ _ _ n C
  obtain ⟨z, hzNonConst, hzρ⟩ : ∃ z : K, (∀ c : Qbar, z ≠ algebraMap Qbar K c) ∧ ∀ γ, C.ρ γ z = z := by
    by_contra hcon
    have hzBot : ∀ i, C.z i ∈ (⊥ : IntermediateField Qbar K) := by
      intro i
      by_contra hi
      exact hcon ⟨C.z i, fun c hc => hi (hc ▸ IntermediateField.algebraMap_mem _ c),
        fun γ => C.fix γ i⟩
    have htop : (⊤ : IntermediateField Qbar K) ≤ ⊥ := by
      rw [← C.coeff_bounds2.1]
      exact IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hzBot i)
    obtain ⟨x, hx, _⟩ := (inferInstance : IsCurveFunctionField Qbar K).exists_transcendental5
    have hm : x ∈ (⊥ : IntermediateField Qbar K) := htop IntermediateField.mem_top
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hm
    rw [← hc] at hx
    exact hx (isAlgebraic_algebraMap c)
  obtain ⟨frameDeriv, hD0⟩ := L.valMul2 Qbar K z hzNonConst
  let frame : Frame Qbar K := ⟨z, frameDeriv, hD0⟩
  obtain ⟨lam, hLamAvoid⟩ := section_pair_exists_holds.exists_int_cast_not_mem (frame.K.support.image fun P => P.val z)
  obtain ⟨w, hwDef⟩ : ∃ w : K, w = z - algebraMap Qbar K (lam : Qbar) := ⟨_, rfl⟩
  have hw0 : w ≠ 0 := fun h => hzNonConst lam (sub_eq_zero.mp (hwDef ▸ h))
  have hValInv : ∀ P : Place5 Qbar K, P.OrderAtLeast3 (-1) w⁻¹ := by
    intro P
    right
    rw [section_pair_exists_holds.valuation_order_inv L P hw0]
    by_contra h
    have h2 : 2 ≤ P.order3 w := by omega
    have hK := section_pair_exists_holds.canonical_coeff_ne_zero_of_ramification L frame P (lam : Qbar) h2 (by rw [hwDef])
    apply hLamAvoid
    refine Finset.mem_image.mpr
      ⟨P, Finsupp.mem_support_iff.mpr hK, section_pair_exists_holds.val_eq_measure L (Or.inr ?_)⟩
    rw [← hwDef]; omega
  have hInvNonconstant : ∀ c : Qbar, w⁻¹ ≠ algebraMap Qbar K c := by
    intro c hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hw0 (inv_eq_zero.mp (by simpa using hc))
    apply hzNonConst (c⁻¹ + lam)
    have e : w = algebraMap Qbar K c⁻¹ := by rw [map_inv₀, ← hc, inv_inv]
    rw [map_add, ← e, hwDef]; ring
  obtain ⟨D1, hD1⟩ := L.valMul2 Qbar K w⁻¹ hInvNonconstant
  let invFrame : Frame Qbar K := ⟨w⁻¹, D1, hD1⟩
  let T := invFrame.K.support.image fun P => P.val w⁻¹
  obtain ⟨mu, hMuAvoid⟩ := section_pair_exists_holds.exists_int_cast_not_mem (T.image Neg.neg)
  let x : K := algebraMap Qbar K (mu : Qbar) + w⁻¹
  have hDx : D1 x = 1 := by simp [x, hD1]
  let X : Frame Qbar K := ⟨x, D1, hDx⟩
  let B := T.image fun t => (mu : Qbar) + t
  let S : Finset Qbar := B.biUnion (fun β => ((minpoly ℚ β).aroots Qbar).toFinset) ∪ {1, 2}
  have hS0 : ∀ a ∈ S, a ≠ 0 := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨β, hβ, haMemImage⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hβ
      refine section_pair_exists_holds.ne_zero_of_mem_minpoly_aroots ?_ haMemImage
      intro h0
      exact hMuAvoid (Finset.mem_image.mpr ⟨t, ht, by linear_combination -h0⟩)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> norm_num
  have hStable : ∀ γ : Qbar ≃ₐ[F] Qbar, ∀ a ∈ S, γ a ∈ S := by
    intro γ a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨β, hβ, haMemImage⟩ := Finset.mem_biUnion.mp ha
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨β, hβ, section_pair_exists_holds.aut_mem_minpoly_aroots_to_finset F γ haMemImage⟩)
    · apply Finset.mem_union_right
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with rfl | rfl
      · left; exact map_one γ
      · right; exact map_ofNat γ 2
  have hS2 : 2 ≤ S.card := by
    have e : ({1, 2} : Finset Qbar).card = 2 := Finset.card_pair (by norm_num)
    rw [← e]; exact Finset.card_le_card Finset.subset_union_right
  let b : Fin S.card → Qbar := fun i => (S.equivFin.symm i : Qbar)
  have hbInjective2 : Function.Injective b := Subtype.val_injective.comp S.equivFin.symm.injective
  have hbMem : ∀ i, b i ∈ S := fun i => (S.equivFin.symm i).2
  have hbSurj : ∀ a ∈ S, ∃ i, b i = a := fun a ha => ⟨S.equivFin ⟨a, ha⟩, by simp [b]⟩
  refine ⟨X, S.card, indexWeight X + S.card, b,
    ⟨⟨hbInjective2, hS2, ?_, ?_⟩, ⟨hbInjective2, fun i => hS0 _ (hbMem i), ?_⟩, ?_, le_refl _⟩⟩
  · intro y hy hyNe
    refine hbSurj _ ?_
    have h1 : y.OrderAtLeast3 0 w⁻¹ := by
      have := section_pair_exists_holds.bounded_sub8 L hy (section_pair_exists_holds.ordGe_zero_algebraMap L y (mu : Qbar))
      simpa [X, x] using this
    have hValX : y.val X.x = (mu : Qbar) + y.val w⁻¹ := by
      apply section_pair_exists_holds.val_eq_measure L
      have := L.valMul Qbar K y w⁻¹ h1
      convert this using 1
      simp only [X, x, map_add]; ring
    have hyT : y.val w⁻¹ ∈ T := Finset.mem_image.mpr ⟨y, Finsupp.mem_support_iff.mpr hyNe, rfl⟩
    rw [hValX]
    exact Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨_, Finset.mem_image.mpr ⟨_, hyT, rfl⟩, section_pair_exists_holds.mem_minpoly_aroots_to_finset _⟩)
  · intro y
    exact L.dualSpan Qbar K y (-1) _ _
      (section_pair_exists_holds.bounded_mono232 (section_pair_exists_holds.ordGe_zero_algebraMap L y _) (by norm_num)) (hValInv y)
  · intro γ i
    obtain ⟨j, hj⟩ := hbSurj _ (hStable γ _ (hbMem i))
    exact ⟨j, hj.symm⟩
  · intro γ _
    show C.ρ γ x = x
    simp [x, hwDef, map_add, map_sub, map_inv₀, hzρ]

end ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty
