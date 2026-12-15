/- Reading edition
Proves that chart algebras attached to a bounded cone datum become smooth after inverting
a sufficiently divisible integer, using transport of smoothness along compatible ring
isomorphisms.
-/

module
public import P.AbelianHeights.Z.ZilberPinkPipelineStatements
public import P.AbelianHeights.T.ThetaConeScaledDerivationConstruction
import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization

open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 ArithmeticCore.VarietyChartAndMorphismExistence ArithmeticCore.HeightUnderFieldExtension ArithmeticCore.AbelianHeights2 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem smooth_of_ringEquiv_compat {A₁ A₂ B₁ B₂ : Type} [CommRing A₁] [CommRing A₂] [CommRing B₁] [CommRing B₂]
    [Algebra A₁ B₁] [Algebra A₂ B₂] (e : A₁ ≃+* A₂) (f : B₁ ≃+* B₂)
    (hf : ∀ a, f (algebraMap A₁ B₁ a) = algebraMap A₂ B₂ (e a)) [Algebra.Smooth A₁ B₁] :
    Algebra.Smooth A₂ B₂ := by
  let _ : Algebra A₂ A₁ := e.symm.toRingHom.toAlgebra
  let _ : Algebra A₂ B₁ := ((algebraMap A₁ B₁).comp e.symm.toRingHom).toAlgebra
  have : IsScalarTower A₂ A₁ B₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e' : A₂ ≃ₐ[A₂] A₁ := AlgEquiv.ofRingEquiv (f := e.symm) fun _ => rfl
  have : Algebra.Smooth A₂ A₁ :=
    { formallySmooth := Algebra.FormallySmooth.of_equiv e'
      finitePresentation := Algebra.FinitePresentation.equiv e' }
  have : Algebra.Smooth A₂ B₁ := Algebra.Smooth.comp A₂ A₁ B₁
  exact Algebra.Smooth.of_equiv (AlgEquiv.ofRingEquiv (f := f) fun a => by
    change f (algebraMap A₁ B₁ (e.symm a)) = _
    rw [hf, RingEquiv.apply_symm_apply])

private theorem smooth_adjoin_of_same_image {K A₁ A₂ : Type} [Field K] [CommRing A₁] [CommRing A₂] [Algebra A₁ K]
    [Algebra A₂ K] (h₁ : Function.Injective (algebraMap A₁ K)) (h₂ : Function.Injective (algebraMap A₂ K))
    (hr : ∀ x : K, (∃ a, algebraMap A₁ K a = x) ↔ ∃ b, algebraMap A₂ K b = x) (S : Set K)
    (hs : Algebra.Smooth A₁ (Algebra.adjoin A₁ S)) : Algebra.Smooth A₂ (Algebra.adjoin A₂ S) := by
  choose toB hLeftInv2 using fun a : A₁ => (hr (algebraMap A₁ K a)).1 ⟨a, rfl⟩
  choose toA hRightInv using fun b : A₂ => (hr (algebraMap A₂ K b)).2 ⟨b, rfl⟩
  let e : A₁ ≃+* A₂ :=
    { toFun := toB
      invFun := toA
      left_inv := fun a => h₁ (by rw [hRightInv, hLeftInv2])
      right_inv := fun b => h₂ (by rw [hLeftInv2, hRightInv])
      map_mul' := fun a b => h₂ (by rw [hLeftInv2, map_mul, map_mul, hLeftInv2, hLeftInv2])
      map_add' := fun a b => h₂ (by rw [hLeftInv2, map_add, map_add, hLeftInv2, hLeftInv2]) }
  have hR : Set.range (algebraMap A₁ K) = Set.range (algebraMap A₂ K) := Set.ext fun y => hr y
  have hS : ∀ x : K, x ∈ Algebra.adjoin A₁ S ↔ x ∈ Algebra.adjoin A₂ S := fun x => by
    rw [Algebra.mem_adjoin_iff, Algebra.mem_adjoin_iff, hR]
  let f : Algebra.adjoin A₁ S ≃+* Algebra.adjoin A₂ S :=
    { toFun := fun x => ⟨x, (hS x).1 x.2⟩
      invFun := fun x => ⟨x, (hS x).2 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact smooth_of_ringEquiv_compat e f fun a => Subtype.ext (hLeftInv2 a).symm

private theorem aeval_mem_closure_range {σ K : Type} [CommRing K] (v : σ → K) (F : MvPolynomial σ ℤ) :
    aeval v F ∈ Subring.closure (Set.range v) := by
  induction F using MvPolynomial.induction_on with
  | C n => rw [aeval_C, algebraMap_int_eq, eq_intCast]; exact intCast_mem _ n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (Subring.subset_closure ⟨i, rfl⟩)

private theorem fractionMap_rho_eq_aeval (T : ThetaConeRealization g M) (F : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    baseFractionToFiberField g (T.ρ F) = aeval (fun l => baseFractionToFiberField g (T.ρ (X l))) F := by
  have h : (baseFractionToFiberField g).comp T.ρ =
      (aeval fun l => baseFractionToFiberField g (T.ρ (X l)) : MvPolynomial _ ℤ →ₐ[ℤ] ThetaFiberFractionField g).toRingHom :=
    MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (((baseFractionToFiberField g).comp T.ρ).comp C)
      ((aeval fun l => baseFractionToFiberField g (T.ρ (X l)) : MvPolynomial _ ℤ →ₐ[ℤ] ThetaFiberFractionField g).toRingHom.comp C)) n)
      (fun l => (aeval_X (fun l => baseFractionToFiberField g (T.ρ (X l))) l).symm)
  exact RingHom.congr_fun h F

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (h : a ≤ b)
    (hx : AlgOfSize2 a y x) : AlgOfSize2 b y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (polynomial_bound_properties2 _ (Option τ) a b H H).1 h hb, he⟩

theorem chart_smooth_after_factorial_scaling {G : ℕ → ℕ} (hG : Good G) (hA : IsAdmissibleGrowth G) {s : ℕ} {T : ThetaConeRealization g M} (hL : IsAdmissibleLevel g M)
    (hs : BoundedConeDatum T s) {N : ℕ} (hNormNe9 : 0 < N) (hN : (G^[10] s)! ∣ N) (k : Fin T.r) :
    isChartwiseSmooth (T.CharacterLocalization N k) (fiberTheta (g := g) M) := by
  classical
  obtain ⟨-, hM, h4, -, ht, -⟩ := hL
  have h2 : 2 ∣ M := (by norm_num : (2 : ℕ) ∣ 4).trans h4
  obtain ⟨⟨hEstimates, -⟩, -, hConstruction⟩ := hA
  have hIndepSections : Size2.QuotientClosure G := hEstimates.2.1
  have hSA : SmoothnessAfterInverting G := hConstruction.2.2.2.1
  have hAddTwoLe : ∀ b, b + 2 ≤ G b := fun b => (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)
  have hIdLe : id ≤ G := fun b => (Nat.le_add_right b 2).trans (hAddTwoLe b)
  have hIterMono : Monotone fun n => G^[n] s := fun i j hij => Function.monotone_iterate_of_id_le hIdLe hij s
  have hs1 : 1 ≤ s := by have := hs.level; omega
  have hLeIterTen : G s ≤ G^[10] s := hIterMono (by norm_num : 1 ≤ 10)
  have hTwiceLeIterTen : G (G s) ≤ G^[10] s := hIterMono (by norm_num : 2 ≤ 10)
  have hfac : (s + 2)! ∣ N := (Nat.factorial_dvd_factorial ((hAddTwoLe s).trans hLeIterTen)).trans hN
  have hTwoN0Dvd : 2 * T.N₀ ∣ N := by
    have h1 : s ! * 2 ∣ (s + 2)! := Nat.factorial_mul_factorial_dvd_factorial_add s 2
    have h3 : T.N₀ * 2 ∣ s ! * 2 := mul_dvd_mul_right hs.baseLe3.2.2.2.2 2
    rw [mul_comm]
    exact h3.trans (h1.trans hfac)
  have hFactDvd : (G (G s))! ∣ N := (Nat.factorial_dvd_factorial hTwiceLeIterTen).trans hN
  obtain ⟨τ, _, y, hy, hGraded⟩ := hs.sized
  let E : IndependentParameterField := IndependentParameterField.mk (ThetaFiberFractionField g) τ y hy
  have hGraded4 : E.StructuralData s (indeterminateValues2 T) := hGraded
  have hN' : (N : ThetaFiberFractionField g) ≠ 0 := Nat.cast_ne_zero.2 hNormNe9.ne'
  have hRhoChNeZero : baseFractionToFiberField g (T.ρ (T.ch k)) ≠ 0 := T.character_image_ne_zero k
  have hAlgebraMapClass : algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (T.ch k)) = baseFractionToFiberField g (T.ρ (T.ch k)) :=
    rfl
  have hTSpec := fractionMap_rho_eq_aeval T
  have hx : ∀ l, AlgOfSize2 s E.y (baseFractionToFiberField g (T.ρ (X l))) := fun l => hGraded4.2.2 (.inl l)
  have hB1 : Bounded2 s (1 : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) := by
    simpa using (polynomial_bound_properties2 _ (T.cone.θ ⊕ T.cone.η) s s 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  have hBX : ∀ (σ : Type) (i : σ), Bounded2 s (X i : MvPolynomial σ ℤ) := fun σ i =>
    (polynomial_bound_properties2 σ σ 1 s (X i) 0).1 hs1 ((polynomial_bound_properties2 σ σ 1 s 0 0).2.2.1 i)
  let w : Option (T.cone.θ ⊕ T.cone.η) → ThetaFiberFractionField g :=
    fun o => o.elim (baseFractionToFiberField g (T.ρ (T.ch k)))⁻¹ fun l => baseFractionToFiberField g (T.ρ (X l))
  have hwAlg : ∀ o, AlgOfSize2 (G s) E.y (w o) := by
    rintro (_ | l)
    · refine (hIndepSections E s (T.cone.θ ⊕ T.cone.η)).1 _ _ hx ⟨1, T.ch k, hB1, hs.forms2.2.2.1 k, ?_, ?_⟩
      · rw [← hTSpec]; exact hRhoChNeZero
      · rw [← hTSpec, map_one]; exact mul_inv_cancel₀ hRhoChNeZero
    · exact alg_of_size_mono2 (hIdLe s) (hx l)
  have hwGraded : E.StructuralData (G s) w := by
    refine ⟨hGraded4.1.trans (hIdLe s), ?_, hwAlg⟩
    have hc := hGraded4.2.1
    have := hAddTwoLe s
    simp only [Fintype.card_option, Fintype.card_sum] at hc ⊢
    omega
  have hI : ∀ t : ThetaFiberFractionField g, t ∈ adjoinInverse (ThetaFiberFractionField g) (T.exists_shift_large_norm_denominator N k) ↔ t ∈ adjoinWithInverse N w := by
    intro t
    constructor
    · intro ht
      induction ht using Algebra.adjoin_induction with
      | mem u hu =>
        rw [Set.mem_singleton_iff] at hu
        subst hu
        rw [T.scaledCharacter_algebraMap, mul_inv]
        exact mul_mem (Subring.subset_closure (Set.mem_insert _ _))
          (Subring.subset_closure (Set.mem_insert_of_mem _ ⟨none, rfl⟩))
      | algebraMap r =>
        obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective r
        change baseFractionToFiberField g (T.ρ F) ∈ _
        rw [hTSpec]
        refine Subring.closure_mono ?_ (aeval_mem_closure_range _ F)
        rintro u ⟨l, rfl⟩
        exact Set.mem_insert_of_mem _ ⟨some l, rfl⟩
      | add u v _ _ hu hWitness => exact add_mem hu hWitness
      | mul u v _ _ hu hWitness => exact mul_mem hu hWitness
    · intro ht
      refine (Subring.closure_le (t := (adjoinInverse (ThetaFiberFractionField g) (T.exists_shift_large_norm_denominator N k)).toSubring)).2 ?_ ht
      rintro u (rfl | ⟨o, rfl⟩)
      · have e : (N : ThetaFiberFractionField g)⁻¹ = algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (T.ch k)) *
            (algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.exists_shift_large_norm_denominator N k))⁻¹ := by
          rw [T.scaledCharacter_algebraMap, hAlgebraMapClass]
          field_simp
        change (N : ThetaFiberFractionField g)⁻¹ ∈ adjoinInverse (ThetaFiberFractionField g) (T.exists_shift_large_norm_denominator N k)
        rw [e]
        exact mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)
      · rcases o with _ | l
        · have e : (baseFractionToFiberField g (T.ρ (T.ch k)))⁻¹ = (N : ThetaFiberFractionField g) *
              (algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.exists_shift_large_norm_denominator N k))⁻¹ := by
            rw [T.scaledCharacter_algebraMap, hAlgebraMapClass]
            field_simp
          change (baseFractionToFiberField g (T.ρ (T.ch k)))⁻¹ ∈ adjoinInverse (ThetaFiberFractionField g) (T.exists_shift_large_norm_denominator N k)
          rw [e]
          exact mul_mem (natCast_mem _ N) (Algebra.subset_adjoin rfl)
        · exact Subalgebra.algebraMap_mem _ (T.cone.coordinateClass (X l))
  have hsub : ∀ t, t ∈ adjoinWithInverse N w → t ∈ rationalAdjoin w := fun t ht => by
    refine (Subring.closure_le (t := (rationalAdjoin w).toSubring)).2 ?_ ht
    rintro u (rfl | ⟨o, rfl⟩)
    · have e : (N : ThetaFiberFractionField g)⁻¹ = algebraMap ℚ (ThetaFiberFractionField g) (N : ℚ)⁻¹ := by simp
      change (N : ThetaFiberFractionField g)⁻¹ ∈ rationalAdjoin w
      rw [e]
      exact Subalgebra.algebraMap_mem _ _
    · exact Algebra.subset_adjoin ⟨o, rfl⟩
  have hMemIff : ∀ t : ThetaFiberFractionField g, t ∈ rationalization (T.CharacterLocalization N k) (ThetaFiberFractionField g) ↔ t ∈ rationalAdjoin w := by
    intro t
    constructor
    · intro ht
      obtain ⟨n, b, hn, hb⟩ := (mem_rationalization_iff _ _).1 ht
      have hb' : (b : ThetaFiberFractionField g) ∈ rationalAdjoin w := hsub _ ((hI _).1 b.2)
      have hn' : (n : ThetaFiberFractionField g) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      have e : t = algebraMap ℚ (ThetaFiberFractionField g) (n : ℚ)⁻¹ * (b : ThetaFiberFractionField g) := by
        rw [map_inv₀, map_natCast]
        change t = (n : ThetaFiberFractionField g)⁻¹ * algebraMap (T.CharacterLocalization N k) (ThetaFiberFractionField g) b
        rw [← hb]
        field_simp
      rw [e]
      exact mul_mem (Subalgebra.algebraMap_mem _ _) hb'
    · intro ht
      induction ht using Algebra.adjoin_induction with
      | mem u hu =>
        obtain ⟨o, rfl⟩ := hu
        exact Subalgebra.algebraMap_mem (rationalization (T.CharacterLocalization N k) (ThetaFiberFractionField g))
          (⟨w o, (hI _).2 (Subring.subset_closure (Set.mem_insert_of_mem _ ⟨o, rfl⟩))⟩ : T.CharacterLocalization N k)
      | algebraMap q =>
        refine (mem_rationalization_iff _ _).2 ⟨q.den, (q.num : T.CharacterLocalization N k), q.den_pos, ?_⟩
        rw [map_intCast, eq_ratCast, Rat.cast_def]
        have hd : (q.den : ThetaFiberFractionField g) ≠ 0 := Nat.cast_ne_zero.2 q.den_pos.ne'
        field_simp
      | add u v _ _ hu hWitness => exact add_mem hu hWitness
      | mul u v _ _ hu hWitness => exact mul_mem hu hWitness
  obtain ⟨witness⟩ := T.rational_coefficient_data_nonempty hNormNe9 hTwoN0Dvd k
  obtain ⟨P, hP, -⟩ := witness.exists_theta_derivation_frame hM h2
  intro c
  have hc0 : fiberTheta (g := g) M c ≠ 0 := fiber_theta_ne_zero M c
  let z : ThetaCharacteristic g M → ThetaFiberFractionField g := fun a => fiberTheta (g := g) M a / fiberTheta M c
  have hzGraded : E.StructuralData (G s) z := by
    refine ⟨hGraded4.1.trans (hIdLe s), ?_, fun a => ?_⟩
    · have hc := hGraded4.2.1
      have := hAddTwoLe s
      simp only [Fintype.card_sum] at hc
      omega
    · refine (hIndepSections E s (ThetaCharacteristic g M)).1 (fiberTheta M) _ (fun a => hGraded4.2.2 (.inr a))
        ⟨X a, X c, hBX _ a, hBX _ c, ?_, ?_⟩
      · rw [aeval_X]; exact hc0
      · rw [aeval_X, aeval_X]
        change fiberTheta M c * (fiberTheta M a / fiberTheta M c) = _
        field_simp
  have hQ := (T.chart_smooth hM h2 ht hNormNe9 hTwoN0Dvd k P hP).1 c
  have hQ' : Algebra.Smooth (rationalAdjoin w) (Algebra.adjoin (rationalAdjoin w) (Set.range z)) :=
    smooth_adjoin_of_same_image Subtype.val_injective Subtype.val_injective
      (fun u => ⟨fun ⟨a, ha⟩ => ⟨⟨u, (hMemIff u).1 (ha ▸ a.2)⟩, rfl⟩,
        fun ⟨a, ha⟩ => ⟨⟨u, (hMemIff u).2 (ha ▸ a.2)⟩, rfl⟩⟩) (Set.range z) hQ
  have hSmoothRes := hSA E (G s) _ _ w z hwGraded hzGraded hQ'.formallySmooth N hNormNe9.ne' hFactDvd
  exact smooth_adjoin_of_same_image Subtype.val_injective Subtype.val_injective
    (fun u => ⟨fun ⟨a, ha⟩ => ⟨⟨u, (hI u).2 (ha ▸ a.2)⟩, rfl⟩,
      fun ⟨a, ha⟩ => ⟨⟨u, (hI u).1 (ha ▸ a.2)⟩, rfl⟩⟩) (Set.range z) hSmoothRes

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
