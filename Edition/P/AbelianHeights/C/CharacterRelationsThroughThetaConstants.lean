/- Reading edition
Proves each character polynomial, scaled by a bounded positive integer, equals a
combination of theta constants with bounded integer polynomial coefficients restricted to
selected characteristics.
-/

module
public import P.AbelianHeights.Z.ZilberPinkPipelineStatements
public import P.AbelianHeights.T.ThetaConeScaledDerivationConstruction
public import P.Vojta.B.BoundedIntegerPolynomialClosure
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization

open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 Fintype
open scoped Nat

variable {g M : ℕ}

theorem ThetaConeRealization.aeval_inl_eq_algebraMap (T : ThetaConeRealization g M) (F : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    aeval (fun l => indeterminateValues2 T (Sum.inl l)) F = algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass F) := by
  rw [ThetaConeRealization.coordinateToFiber_class]
  have h : (aeval (fun l => indeterminateValues2 T (Sum.inl l)) : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] ThetaFiberFractionField g).toRingHom =
      (baseFractionToFiberField g).comp T.ρ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · have h1 := eq_intCast ((aeval (fun l => indeterminateValues2 T (Sum.inl l)) :
        MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] ThetaFiberFractionField g).toRingHom.comp C) r
      have h2 := eq_intCast (((baseFractionToFiberField g).comp T.ρ).comp C) r
      simp only [RingHom.comp_apply] at h1 h2
      rw [h1, h2]
    · simp [indeterminateValues2]
      rfl
  exact RingHom.congr_fun h F

theorem ThetaConeRealization.algebraMap_theta_variable (T : ThetaConeRealization g M) (c : ThetaCharacteristic g M) :
    algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (X (Sum.inl (T.thetaEquiv.symm c)))) =
      baseToFiberField g (thetaGenerator M c) := by
  rw [ThetaConeRealization.coordinateToFiber_class, T.hRhoX2, Equiv.apply_symm_apply, fraction_map_algebra_map]

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (hab : a ≤ b)
    (h : AlgOfSize2 a y x) : AlgOfSize2 b y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, (polynomial_bound_properties2 (Option τ) (Option τ) a b H H).1 hab hb, hz⟩

private theorem alg_of_size_zero {τ K : Type} [CommRing K] (y : τ → K) {b : ℕ} (hb : 1 ≤ b) : AlgOfSize2 b y 0 :=
  ⟨X none, X_ne_zero _, (polynomial_bound_properties2 (Option τ) (Option τ) 1 b (X none) (X none)).1 hb
    ((polynomial_bound_properties2 (Option τ) (Option τ) 1 b (X none) (X none)).2.2.1 none), by simp⟩

open scoped Classical in
theorem exists_scaled_char_combination {G : ℕ → ℕ} (hG : Good G) (hA : IsAdmissibleGrowth G) {s : ℕ} {T : ThetaConeRealization g M}
    (hs : BoundedConeDatum T s) (k : Fin T.r) (r : ThetaCharacteristic g M) :
    ∃ (N' : ℕ) (U : ThetaCharacteristic g M → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ), 0 < N' ∧ N' ≤ G^[2] s ∧
      (∀ c, Bounded2 (G^[2] s) (U c)) ∧
      (N' : ThetaFiberFractionField g) * algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (T.ch k)) =
        ∑ c, algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (U c)) *
          (if sameCharacteristicParity c r then baseToFiberField g (thetaGenerator M c) else 0) := by
  classical
  obtain ⟨τ, _, y, hy, hSize⟩ := hs.sized
  have hs1 : s ≤ G s := (Good.lowerTail hG s).le
  have hGsPos : 1 ≤ G s := by have := Good.add_two_le_growth hG s; omega
  set w : (T.cone.θ ⊕ T.cone.η) → ThetaFiberFractionField g := fun l => indeterminateValues2 T (Sum.inl l) with hwInv
  have hCardLe : card (T.cone.θ ⊕ T.cone.η) ≤ s := by
    have h := hSize.2.1
    simp only [Fintype.card_sum] at h ⊢
    omega
  have hCardFrame : card (ThetaCharacteristic g M) ≤ s := by
    have h := hSize.2.1
    have hc : card (ThetaCharacteristic g M) = card T.cone.θ := (Fintype.card_congr T.thetaEquiv).symm
    simp only [Fintype.card_sum] at h
    omega
  have hθ : ∀ c, baseToFiberField g (thetaGenerator M c) = w (Sum.inl (T.thetaEquiv.symm c)) := fun c => by
    rw [← ThetaConeRealization.algebraMap_theta_variable T c, ← ThetaConeRealization.aeval_inl_eq_algebraMap, aeval_X]
  have hw : (IndependentParameterField.mk (ThetaFiberFractionField g) τ y hy).StructuralData (G s) w :=
    ⟨hSize.1.trans hs1, hCardLe.trans hs1, fun l => alg_of_size_mono2 hs1 (hSize.2.2 (Sum.inl l))⟩
  set v : ThetaCharacteristic g M × Unit → ThetaFiberFractionField g :=
    fun p => if sameCharacteristicParity p.1 r then baseToFiberField g (thetaGenerator M p.1) else 0 with hvDef2
  have hYSpec : (IndependentParameterField.mk (ThetaFiberFractionField g) τ y hy).StructuralData (G s) v := by
    refine ⟨hSize.1.trans hs1, by rw [Fintype.card_prod, Fintype.card_unit, mul_one]; omega, fun p => ?_⟩
    rw [hvDef2]
    dsimp only
    split_ifs
    · rw [hθ]
      exact alg_of_size_mono2 hs1 (hSize.2.2 (Sum.inl _))
    · exact alg_of_size_zero _ hGsPos
  set x : Unit → ThetaFiberFractionField g := fun _ => algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (T.ch k))
    with hxDef3
  have hx : (IndependentParameterField.mk (ThetaFiberFractionField g) τ y hy).StructuralData (G s) x := by
    refine ⟨hSize.1.trans hs1, by simp only [Fintype.card_unit]; exact hGsPos, fun _ => ?_⟩
    refine (hA.1.1.2.1 (IndependentParameterField.mk (ThetaFiberFractionField g) τ y hy) s (T.cone.θ ⊕ T.cone.η)).1 w _
      (fun l => hSize.2.2 (Sum.inl l)) ⟨T.ch k, 1, hs.forms2.2.2.1 k, ?_, by simp, ?_⟩
    · exact (polynomial_bound_properties2 (T.cone.θ ⊕ T.cone.η) (T.cone.θ ⊕ T.cone.η) s s 1 1).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
    · rw [map_one, one_mul, hwInv, ThetaConeRealization.aeval_inl_eq_algebraMap]
  set t₀ : ThetaCharacteristic g 2 := (fun j => ⟨(r.1 j : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩,
    fun j => ⟨(r.2 j : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩) with ht₀
  have hSigma : ∀ σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M, IsParityLift σ → sameCharacteristicParity (σ t₀) r :=
    fun σ hσ j => ⟨(hσ t₀ j).1, (hσ t₀ j).2⟩
  obtain ⟨hSigmaAux, hSum, hρ⟩ := T.hChExpansion k
  set R : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ThetaFiberFractionField g :=
    fun σ => ∏ t ∈ Finset.univ.erase t₀, baseToFiberField g (thetaGenerator M (σ t)) with hRDef2
  set weightedSum : ThetaCharacteristic g M → ThetaFiberFractionField g :=
    fun c => ∑ σ, if σ t₀ = c then (hSigmaAux σ : ThetaFiberFractionField g) * R σ else 0 with hRewrite21
  have hMemAdjoin : ∀ c, baseToFiberField g (thetaGenerator M c) ∈ rationalAdjoin w := fun c => by
    rw [hθ]
    exact Algebra.subset_adjoin (Set.mem_range_self _)
  have hmem : ∀ c, weightedSum c ∈ rationalAdjoin w := fun c => by
    refine Subalgebra.sum_mem _ fun σ _ => ?_
    split_ifs
    · exact Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (Subalgebra.prod_mem _ fun t _ => hMemAdjoin _)
    · exact Subalgebra.zero_mem _
  have hxExpand : x () = ∑ c, weightedSum c * v (c, ()) := by
    have h1 : x () = ∑ σ, (hSigmaAux σ : ThetaFiberFractionField g) * ∏ t, baseToFiberField g (thetaGenerator M (σ t)) := by
      rw [hxDef3]
      dsimp only
      rw [ThetaConeRealization.coordinateToFiber_class]
      refine ((congrArg (baseFractionToFiberField g) hρ).trans
        (lift_intCombination hSigmaAux fun σ => (selectedThetaProduct M σ).1)).trans ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [map_mul, map_intCast, selectedThetaProduct]
      simp [map_prod]
    rw [h1, hRewrite21]
    dsimp only
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases h0 : hSigmaAux σ = 0
    · simp [h0]
    · rw [hvDef2]
      dsimp only
      simp only [hSigma σ (hSum σ h0), ↓reduceIte]
      rw [hRDef2]
      dsimp only
      rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ t₀)]
  obtain ⟨N', a, hpos, hle, hNEq, heq⟩ := hA.2.2.2.1 (IndependentParameterField.mk (ThetaFiberFractionField g) τ y hy) (G s)
    (T.cone.θ ⊕ T.cone.η) (ThetaCharacteristic g M) Unit w v x hw hYSpec hx (by omega)
    ⟨fun c => ⟨weightedSum c, hmem c⟩, fun _ => hxExpand⟩
  refine ⟨N', a, hpos, hle, hNEq, ?_⟩
  have h := heq ()
  rw [hxDef3] at h
  dsimp only at h
  rw [h]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hwInv, ThetaConeRealization.aeval_inl_eq_algebraMap]

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
