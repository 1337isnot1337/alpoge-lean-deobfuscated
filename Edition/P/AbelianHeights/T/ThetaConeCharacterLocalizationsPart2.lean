/- Reading edition
Realizes a weighted cone coordinate ring inside the fiber function field, localizes at
scaled characters, and proves these charts are formally smooth with derivation frames and
homogeneity under a doubling automorphism.
-/

module
public import P.AbelianHeights.H.HomogeneousFractionsAndThetaConesPart2
public import P.AbelianHeights.T.ThetaFiberFieldAndCoefficientData
public import P.AbelianHeights.G.GradedMonomialFunctionalsOverLocalizations
public import P.Arithmetic.R.RationalizationInsideAField

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial ArithmeticCore.HeightUnderFieldExtension ArithmeticCore.VarietyChartAndMorphismExistence TensorProduct

section ExtensionBounds

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K]

instance (h : B) : CommRing (adjoinInverse K h) := Subalgebra.toCommRing _
instance (h : B) : Algebra B (adjoinInverse K h) := Subalgebra.algebra _
instance (h : B) : Algebra (adjoinInverse K h) K := Subalgebra.toAlgebra _
instance [CharZero K] : CommRing (rationalization B K) := Subalgebra.toCommRing _
instance [CharZero K] : Algebra B (rationalization B K) := Subalgebra.algebra _
instance [CharZero K] : Algebra (rationalization B K) K := Subalgebra.toAlgebra _
instance (y : ι → K) (c : ι) : CommRing (chart2 B y c) := Subalgebra.toCommRing _
instance (y : ι → K) (c : ι) : Algebra B (chart2 B y c) := Subalgebra.algebra _

variable (B) in
def isChartwiseSmooth (y : ι → K) : Prop := ∀ c, Algebra.Smooth B (chart2 B y c)

end ExtensionBounds

variable {g M : ℕ}



def fractionToFiberField (g : ℕ) : FunctionField3 g →+* ThetaFiberFractionField g := baseFractionToFiberField g

theorem fractionToFiberField_algebraMap (F : SiegelChartAlgebra g) :
    fractionToFiberField g (algebraMap (SiegelChartAlgebra g) (FunctionField3 g) F) = baseToFiberField g F := by
  change baseFractionToFiberField g (algebraMap (SiegelChartAlgebra g) (FractionRing (SiegelChartAlgebra g)) F) = _
  rw [baseFractionToFiberField, IsFractionRing.lift_algebraMap]
  rfl

theorem fractionToFiberField_const (z : ℂ) :
    fractionToFiberField g (algebraMap ℂ (FunctionField3 g) z) = algebraMap ℂ (ThetaFiberFractionField g) z := by
  change fractionToFiberField g (algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (algebraMap ℂ (SiegelChartAlgebra g) z)) = _
  rw [fractionToFiberField_algebraMap, AlgHom.commutes]

def derivationTransfer {O B B' : Type} [CommRing O] [CommRing B] [CommRing B'] [Algebra O B] [Algebra O B']
    (e : B ≃ₐ[O] B') (D : Derivation O B B) : Derivation O B' B' where
  toFun b := e (D (e.symm b))
  map_add' a b := by simp
  map_smul' r b := by simp
  map_one_eq_zero' := by simp
  leibniz' a b := by
    change e (D (e.symm (a * b))) = a * e (D (e.symm b)) + b * e (D (e.symm a))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

def detControlledTransfer {O B B' σ : Type} [CommRing O] [CommRing B] [CommRing B'] [Algebra O B] [Algebra O B']
    [Fintype σ] [DecidableEq σ] {f : σ → B} {W : B} (e : B ≃ₐ[O] B') (F : SlotRelation.JacobianCoordinates O f W)
    {f' : σ → B'} {W' : B'} (hf : ∀ i, e (f i) = f' i) (hW : e W = W') : SlotRelation.JacobianCoordinates O f' W' := by
  letI : Algebra B B' := e.toRingHom.toAlgebra
  haveI : IsScalarTower O B B' := IsScalarTower.of_algebraMap_eq fun o => (e.commutes o).symm
  refine
    { part := fun i => derivationTransfer e (F.part i)
      formCompDer := fun i j => ?_
      expand := fun b => ?_ }
  · change e (F.part i (e.symm (f' j))) = _
    rw [← hf j, AlgEquiv.symm_apply_apply, F.formCompDer]
    split_ifs <;> simp [hW]
  · have h := congrArg (KaehlerDifferential.map O O B B') (F.expand (e.symm b))
    rw [LinearMap.map_smul, KaehlerDifferential.map_D, map_sum] at h
    simp only [LinearMap.map_smul, KaehlerDifferential.map_D] at h
    have hb : algebraMap B B' (e.symm b) = b := e.apply_symm_apply b
    rw [hb] at h
    rw [← hW]
    refine (algebraMap_smul B' W _).trans (h.trans (Finset.sum_congr rfl fun i _ => ?_))
    rw [← hf i, ← algebraMap_smul B' (F.part i (e.symm b))]
    rfl

theorem eigencomponents_eq_zero_of_sum {K : Type} [Field K] [CharZero K] (σ : K →+* K) (S : Finset ℕ) :
    ∀ v : ℕ → K, (∀ m ∈ S, σ (v m) = 2 ^ m * v m) → ∑ m ∈ S, v m = 0 → ∀ m ∈ S, v m = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    intro v hV hs
    rw [Finset.sum_insert ha] at hs
    have hS : ∑ m ∈ S, v m = -v a := by linear_combination hs
    have hu := ih (fun m => ((2 : K) ^ m - 2 ^ a) * v m) (fun m hm => by
        rw [map_mul, hV m (Finset.mem_insert_of_mem hm)]
        simp only [map_sub, map_pow, map_ofNat]
        ring) (by
        have h1 : σ (∑ m ∈ S, v m) = ∑ m ∈ S, 2 ^ m * v m := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun m hm => hV m (Finset.mem_insert_of_mem hm)
        have h2 : σ (v a) = 2 ^ a * v a := hV a (Finset.mem_insert_self a S)
        simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← h1, hS, map_neg, h2]
        ring)
    have hS0 : ∀ m ∈ S, v m = 0 := fun m hm => by
      have hMNeA : m ≠ a := fun h => ha (h ▸ hm)
      have h2 : (2 : K) ^ m - 2 ^ a ≠ 0 := by
        rw [sub_ne_zero]
        intro h
        exact hMNeA (Nat.pow_right_injective le_rfl (by exact_mod_cast h))
      exact (mul_eq_zero.1 (hu m hm)).resolve_left h2
    have hva : v a = 0 := by
      rw [Finset.sum_eq_zero hS0] at hS
      linear_combination hS
    intro m hm
    rcases Finset.mem_insert.1 hm with rfl | hm
    · exact hva
    · exact hS0 m hm

theorem span_top_transfer_algEquiv {R A A' ι : Type} [CommRing R] [CommRing A] [CommRing A'] [Algebra R A]
    [Algebra R A'] (e : A ≃ₐ[R] A') (v : ι → R)
    (h : Ideal.span (Set.range fun i => algebraMap R A (v i)) = ⊤) :
    Ideal.span (Set.range fun i => algebraMap R A' (v i)) = ⊤ := by
  have h' := congrArg (Ideal.map e) h
  rw [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at h'
  simpa [Function.comp_def, AlgEquiv.commutes] using h'

def ThetaCoefficientRingData.rationalizeData {c : ℕ} {B : Type} [CommRing B] [Algebra B (ThetaFiberFractionField g)] (b : ThetaCoefficientRingData g M c B) :
    ThetaCoefficientRingData g M c (rationalization B (ThetaFiberFractionField g)) where
  injective := Subtype.val_injective
  mem_range x := by
    obtain ⟨n, y, hn, hy⟩ := (mem_rationalization_iff B (ThetaFiberFractionField g)).1 x.2
    obtain ⟨z, hz⟩ := b.mem_range y
    refine ⟨z / (n : FractionRing (SiegelChartAlgebra g)), ?_⟩
    have hn' : (n : ThetaFiberFractionField g) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [map_div₀, map_natCast, hz, ← hy]
    change _ = x.1
    field_simp
  isIntegral2 := by
    have h := b.isIntegral2.map (algebraMap B (rationalization B (ThetaFiberFractionField g)))
    rwa [map_ofNat] at h
  root := algebraMap B _ b.root
  mapRoot := b.mapRoot
  null a := algebraMap B _ (b.null a)
  mapNull a := b.mapNull a
  minor E := algebraMap B _ (b.minor E)
  rootSpec E := b.rootSpec E
  minorsSpanTop := by
    rw [show Set.range (fun E => algebraMap B (rationalization B (ThetaFiberFractionField g)) (b.minor E)) =
      algebraMap B _ '' Set.range b.minor from Set.range_comp _ _, ← Ideal.map_span, b.minorsSpanTop, Ideal.map_top]
  nullSpanTop s := by
    rw [show (fun a => algebraMap B (rationalization B (ThetaFiberFractionField g)) (b.null a)) '' {a | sameCharacteristicParity a s} =
      algebraMap B _ '' (b.null '' {a | sameCharacteristicParity a s}) from Set.image_comp _ _ _, ← Ideal.map_span,
      b.nullSpanTop s, Ideal.map_top]

namespace ThetaConeRealization

variable (T : ThetaConeRealization g M)

def coordinateToFiber2 : T.cone.CoordinateRing3 →+* ThetaFiberFractionField g :=
  Ideal.Quotient.lift T.cone.I ((baseFractionToFiberField g).comp T.ρ) fun G hG => by
    rw [← T.hRhoDef4, RingHom.mem_ker] at hG
    exact (congrArg (baseFractionToFiberField g) hG).trans (map_zero _)

instance : Algebra T.cone.CoordinateRing3 (ThetaFiberFractionField g) := T.coordinateToFiber2.toAlgebra

theorem coordinateToFiber_class (G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass G) = baseFractionToFiberField g (T.ρ G) := rfl

theorem coordinate_subalgebra_map_injective : Function.Injective (algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hx' : baseFractionToFiberField g (T.ρ G) = 0 := hx
  have hG : T.ρ G = 0 := (map_eq_zero_iff _ (baseFractionToFiberField g).injective).1 hx'
  exact Ideal.Quotient.eq_zero_iff_mem.2 (T.hRhoDef4 ▸ RingHom.mem_ker.2 hG)

theorem coordinateClass_algebraMap_eq (G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass G) = fractionToFiberField g (T.ρ G) := rfl

theorem fractionToFiber_rho_eq (G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    fractionToFiberField g (T.ρ G) = algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass G) := rfl

theorem character_image_ne_zero (k : Fin T.r) :
    algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (T.ch k)) ≠ 0 :=
  (map_ne_zero_iff _ T.coordinate_subalgebra_map_injective).2 fun h => T.hChNonzero k (Ideal.Quotient.eq_zero_iff_mem.1 h)

def exists_shift_large_norm_denominator (N : ℕ) (k : Fin T.r) : T.cone.CoordinateRing3 := T.cone.coordinateClass (C (N : ℤ) * T.ch k)

theorem scaledCharacter_algebraMap (N : ℕ) (k : Fin T.r) :
    algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.exists_shift_large_norm_denominator N k) =
      (N : ThetaFiberFractionField g) * algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (T.ch k)) := by
  rw [exists_shift_large_norm_denominator, show T.cone.coordinateClass (C (N : ℤ) * T.ch k) = T.cone.coordinateClass (C (N : ℤ)) * T.cone.coordinateClass (T.ch k)
    from map_mul _ _ _, map_mul]
  congr 1
  have h := eq_intCast ((algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g)).comp
    ((Ideal.Quotient.mk T.cone.I).comp (C : ℤ →+* MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ))) (N : ℤ)
  rw [RingHom.comp_apply, RingHom.comp_apply, Int.cast_natCast] at h
  exact h

theorem scaledCharacter_ne_zero {N : ℕ} (hN : 0 < N) (k : Fin T.r) : T.exists_shift_large_norm_denominator N k ≠ 0 := by
  intro h
  have h' := congrArg (algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g)) h
  rw [scaledCharacter_algebraMap, map_zero] at h'
  exact mul_ne_zero (Nat.cast_ne_zero.2 hN.ne') (T.character_image_ne_zero k) h'

abbrev CharacterLocalization (N : ℕ) (k : Fin T.r) : Type := adjoinInverse (ThetaFiberFractionField g) (T.exists_shift_large_norm_denominator N k)

abbrev RationalCharacterLocalization (N : ℕ) (k : Fin T.r) : Type := rationalization (T.CharacterLocalization N k) (ThetaFiberFractionField g)

theorem characterLocalization_isAway {N : ℕ} (hN : 0 < N) (k : Fin T.r) :
    IsLocalization.Away (T.exists_shift_large_norm_denominator N k) (T.CharacterLocalization N k) :=
  isLocalization_away T.coordinate_subalgebra_map_injective (T.scaledCharacter_ne_zero hN k)

def overlapEquivLocalization {N : ℕ} (hN : 0 < N) (k : Fin T.r) :
    T.cone.LocalizedCoordinateRing3 (C (N : ℤ) * T.ch k) ≃ₐ[T.cone.CoordinateRing3] T.CharacterLocalization N k :=
  haveI : IsLocalization.Away (T.cone.coordinateClass (C (N : ℤ) * T.ch k)) (T.CharacterLocalization N k) :=
    T.characterLocalization_isAway hN k
  IsLocalization.algEquiv (Submonoid.powers (T.cone.coordinateClass (C (N : ℤ) * T.ch k))) _ _

theorem characterLocalization_algebraMap_comp (N : ℕ) (k : Fin T.r) (x : T.cone.CoordinateRing3) :
    algebraMap (T.CharacterLocalization N k) (ThetaFiberFractionField g) (algebraMap T.cone.CoordinateRing3 (T.CharacterLocalization N k) x) =
      algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) x := rfl

theorem characterLocalization_injective (N : ℕ) (k : Fin T.r) :
    Function.Injective (algebraMap (T.CharacterLocalization N k) (ThetaFiberFractionField g)) := Subtype.val_injective

theorem character_isUnit {N : ℕ} (hN : 0 < N) (k : Fin T.r) :
    IsUnit (algebraMap T.cone.CoordinateRing3 (T.CharacterLocalization N k) (T.cone.coordinateClass (T.ch k))) := by
  have : IsLocalization.Away (T.cone.coordinateClass (C (N : ℤ) * T.ch k)) (T.CharacterLocalization N k) :=
    T.characterLocalization_isAway hN k
  have h := IsLocalization.Away.algebraMap_isUnit (S := T.CharacterLocalization N k) (T.cone.coordinateClass (C (N : ℤ) * T.ch k))
  rw [show T.cone.coordinateClass (C (N : ℤ) * T.ch k) = T.cone.coordinateClass (C (N : ℤ)) * T.cone.coordinateClass (T.ch k)
    from map_mul _ _ _, map_mul] at h
  exact isUnit_of_mul_isUnit_right h

theorem characterLocalization_mem_range {N : ℕ} (k : Fin T.r) (b : T.CharacterLocalization N k) :
    algebraMap (T.CharacterLocalization N k) (ThetaFiberFractionField g) b ∈ (baseFractionToFiberField g).range := by
  obtain ⟨x, hx⟩ := b
  change x ∈ (baseFractionToFiberField g).range
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨(T.ρ (C (N : ℤ) * T.ch k))⁻¹, map_inv₀ _ _⟩
  | algebraMap r =>
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨T.ρ G, rfl⟩
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem exists_coefficient_data {N : ℕ} (hN : 0 < N) (h : 2 * T.N₀ ∣ N) (k : Fin T.r) :
    ∃ B : ThetaCoefficientRingData g M T.c (T.CharacterLocalization N k),
      (∀ E, B.minor E = algebraMap _ _ (T.cone.coordinateClass (T.D E))) ∧
      ∀ a, B.null a = algebraMap _ _ (T.cone.coordinateClass (X (.inl (T.thetaEquiv.symm a)))) := by
  have hN₀ : T.N₀ ∣ N := (dvd_mul_left T.N₀ 2).trans h
  obtain ⟨m, hm⟩ := (dvd_mul_right 2 T.N₀).trans h
  have := T.characterLocalization_isAway hN k
  let null : ThetaCharacteristic g M → T.CharacterLocalization N k :=
    fun a => algebraMap _ _ (T.cone.coordinateClass (X (.inl (T.thetaEquiv.symm a))))
  have hMapNull : ∀ a, algebraMap (T.CharacterLocalization N k) (ThetaFiberFractionField g) (null a) = baseToFiberField g (thetaGenerator M a) := by
    intro a
    rw [characterLocalization_algebraMap_comp, coordinateClass_algebraMap_eq, T.hRhoX2, Equiv.apply_symm_apply, fractionToFiberField_algebraMap]
  refine ⟨{
    injective := T.characterLocalization_injective N k
    mem_range := T.characterLocalization_mem_range k
    isIntegral2 := ?_
    root := algebraMap _ _ (T.cone.coordinateClass T.root)
    mapRoot := ?_
    null := null
    mapNull := hMapNull
    minor := fun E => algebraMap _ _ (T.cone.coordinateClass (T.D E))
    rootSpec := ?_
    minorsSpanTop := span_top_transfer_algEquiv (T.overlapEquivLocalization hN k) _ (T.spanDivisors N hN₀ k)
    nullSpanTop := ?_ }, fun E => rfl, fun a => rfl⟩
  · have hu := IsLocalization.Away.algebraMap_isUnit (S := T.CharacterLocalization N k) (T.exists_shift_large_norm_denominator N k)
    have h2 : T.exists_shift_large_norm_denominator N k = 2 * T.cone.coordinateClass (C (m : ℤ) * T.ch k) := by
      rw [exists_shift_large_norm_denominator, hm, ← map_ofNat (Ideal.Quotient.mk T.cone.I) 2, ← map_mul]
      congr 1
      rw [← mul_assoc, ← map_ofNat (C : ℤ →+* MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) 2, ← map_mul]
      push_cast
      rfl
    have h3 := congrArg (algebraMap T.cone.CoordinateRing3 (T.CharacterLocalization N k)) h2
    rw [map_mul, map_ofNat] at h3
    rw [h3] at hu
    exact isUnit_of_mul_isUnit_left hu
  · rw [characterLocalization_algebraMap_comp, coordinateClass_algebraMap_eq, T.hRhoRoot, fractionToFiberField_const]
  · intro E
    rw [characterLocalization_algebraMap_comp, coordinateClass_algebraMap_eq, T.hD4, map_mul, map_natCast, fractionToFiberField_algebraMap]
  · intro s
    obtain ⟨n, hn, hρ⟩ := T.hChExpansion k
    have hch : algebraMap T.cone.CoordinateRing3 (T.CharacterLocalization N k) (T.cone.coordinateClass (T.ch k)) =
        ∑ σ, (n σ : T.CharacterLocalization N k) * ∏ t, null (σ t) := by
      apply T.characterLocalization_injective N k
      rw [characterLocalization_algebraMap_comp, coordinateClass_algebraMap_eq, hρ, map_sum, map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [map_mul, map_mul, map_intCast, map_intCast, map_prod, fractionToFiberField_algebraMap, selectedThetaProduct]
      simp only [hMapNull, SubmonoidClass.coe_finsetProd, map_prod]
    refine Ideal.eq_top_of_isUnit_mem _ ?_ (T.character_isUnit hN k)
    rw [hch]
    refine Ideal.sum_mem _ fun σ _ => ?_
    by_cases hσ : n σ = 0
    · simp [hσ]
    have hSigmaSpec := hn σ hσ
    let t : ThetaCharacteristic g 2 :=
      (fun j => ⟨(s.1 j : ℕ) % 2, Nat.mod_lt _ two_pos⟩, fun j => ⟨(s.2 j : ℕ) % 2, Nat.mod_lt _ two_pos⟩)
    have hst : sameCharacteristicParity (σ t) s := fun j => ⟨(hSigmaSpec t j).1, (hSigmaSpec t j).2⟩
    refine Ideal.mul_mem_left _ _ (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ t)) ?_)
    exact Ideal.subset_span ⟨σ t, hst, rfl⟩

theorem rational_coefficient_data_nonempty {N : ℕ} (hN : 0 < N) (h : 2 * T.N₀ ∣ N) (k : Fin T.r) :
    Nonempty (ThetaCoefficientRingData g M T.c (T.RationalCharacterLocalization N k)) :=
  ⟨(T.exists_coefficient_data hN h k).choose.rationalizeData⟩

theorem mem_rationalization_iff_mul_pow {N : ℕ} (hN : 0 < N) (k : Fin T.r) {x : ThetaFiberFractionField g} :
    x ∈ rationalization (T.CharacterLocalization N k) (ThetaFiberFractionField g) ↔ ∃ (m : ℕ) (F : SiegelChartAlgebra g), F ∈ thetaJacobianAlgebra g M ∧
      x * baseFractionToFiberField g (T.ρ (T.ch k)) ^ m = baseToFiberField g F := by
  have := T.characterLocalization_isAway hN k
  have hch := T.character_image_ne_zero k
  have hN' : (N : ThetaFiberFractionField g) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  change _ ↔ ∃ (m : ℕ) (F : SiegelChartAlgebra g), F ∈ thetaJacobianAlgebra g M ∧
    x * algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (T.ch k)) ^ m = baseToFiberField g F
  constructor
  · intro hx
    obtain ⟨n, b, hn, hb⟩ := (mem_rationalization_iff _ _).1 hx
    obtain ⟨j, r, hr⟩ := IsLocalization.Away.surj (T.exists_shift_large_norm_denominator N k) b
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hr' := congrArg (algebraMap (T.CharacterLocalization N k) (ThetaFiberFractionField g)) hr
    rw [map_mul, map_pow, characterLocalization_algebraMap_comp, characterLocalization_algebraMap_comp, scaledCharacter_algebraMap] at hr'
    obtain ⟨m', F, hF, hFEq⟩ := T.reduceExists G k
    have hMappedBound := congrArg (fractionToFiberField g) hFEq
    rw [map_mul, map_pow, fractionToFiberField_algebraMap, fractionToFiber_rho_eq, fractionToFiber_rho_eq] at hMappedBound
    have hn' : (n : ThetaFiberFractionField g) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    refine ⟨j + m', ((n : ℚ) * N ^ j)⁻¹ • F, Subalgebra.smul_mem _ hF _, ?_⟩
    rw [map_rat_smul, Rat.smul_def]
    push_cast
    field_simp
    linear_combination (↑N * algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (T.ch k))) ^ j *
      algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (T.ch k)) ^ m' * hb +
      algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (T.ch k)) ^ m' * hr' + hMappedBound
  · rintro ⟨m, F, hF, hx⟩
    obtain ⟨n, G, hn, hG⟩ := T.hPolynomialLift F hF
    have hG' : algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass G) = n * baseToFiberField g F := by
      rw [coordinateClass_algebraMap_eq, hG, map_mul, map_natCast, fractionToFiberField_algebraMap]
    have hn' : (n : ThetaFiberFractionField g) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    let invGenerator : T.CharacterLocalization N k :=
      ⟨(algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.exists_shift_large_norm_denominator N k))⁻¹, Algebra.subset_adjoin rfl⟩
    have hmem : (n : ThetaFiberFractionField g)⁻¹ * algebraMap (T.CharacterLocalization N k) (ThetaFiberFractionField g)
        (algebraMap _ _ (T.cone.coordinateClass G) * ((N : T.CharacterLocalization N k) * invGenerator) ^ m) ∈
          rationalization (T.CharacterLocalization N k) (ThetaFiberFractionField g) :=
      mul_mem (Algebra.subset_adjoin ⟨n, rfl⟩) (Subalgebra.algebraMap_mem _ _)
    convert hmem using 1
    have hd : algebraMap (T.CharacterLocalization N k) (ThetaFiberFractionField g) invGenerator =
        ((N : ThetaFiberFractionField g) * algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (T.ch k)))⁻¹ := by
      change (algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.exists_shift_large_norm_denominator N k))⁻¹ = _
      rw [scaledCharacter_algebraMap]
    rw [map_mul, map_pow, map_mul, map_natCast, hd, characterLocalization_algebraMap_comp, hG']
    have hMulInvEq : (N : ThetaFiberFractionField g) * ((N : ThetaFiberFractionField g) *
        algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (T.ch k)))⁻¹ =
        (algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (T.ch k)))⁻¹ := by
      field_simp
    rw [hMulInvEq, ← hx, inv_pow]
    field_simp

theorem weightGenerators_span_top {N : ℕ} (hN : 0 < N) (h : T.N₀ ∣ N) (k : Fin T.r) :
    Ideal.span (Set.range fun f => algebraMap _ (T.CharacterLocalization N k) (T.cone.coordinateClass (T.cone.W f))) = ⊤ :=
  span_top_transfer_algEquiv (T.overlapEquivLocalization hN k) _ (T.spanTop N h k)

theorem characterLocalization_formallySmooth {N : ℕ} (hN : 0 < N) (h : T.N₀ ∣ N) (k : Fin T.r) :
    Algebra.FormallySmooth ℤ (T.CharacterLocalization N k) :=
  haveI := T.smooth N h k
  Algebra.FormallySmooth.of_equiv ((T.overlapEquivLocalization hN k).restrictScalars ℤ)

theorem exists_detControlled_frame {N : ℕ} (hN : 0 < N) (h : T.N₀ ∣ N) (k : Fin T.r) {f : T.cone.Φ}
    (hf : T.cone.W f ∉ T.cone.I) : Nonempty (SlotRelation.JacobianCoordinates ℤ
      (fun s => algebraMap _ (T.CharacterLocalization N k) (T.cone.coordinateClass (X (.inl (T.thetaEquiv.symm (T.frameEquiv f s))))))
      (algebraMap _ (T.CharacterLocalization N k) (T.cone.coordinateClass (T.cone.W f)))) :=
  ⟨detControlledTransfer ((T.overlapEquivLocalization hN k).restrictScalars ℤ) (T.polynomialJacobianCoords N h k f hf)
    (fun _ => (T.overlapEquivLocalization hN k).commutes _) ((T.overlapEquivLocalization hN k).commutes _)⟩

theorem scaling_weighted_homogeneous {σ : ThetaFiberFractionField g →+* ThetaFiberFractionField g}
    (hσ : ∀ (d : ℕ) (F : SiegelChartAlgebra g), isHomogeneousInScale d F → σ (baseToFiberField g F) = 2 ^ d * baseToFiberField g F)
    {d : ℕ} {G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ} (hG : G.IsWeightedHomogeneous T.cone.lossWeight d) :
    σ (algebraMap _ (ThetaFiberFractionField g) (T.cone.coordinateClass G)) = 2 ^ d * algebraMap _ (ThetaFiberFractionField g) (T.cone.coordinateClass G) := by
  obtain ⟨e, P, Q, hQ, hP, hQf, hPQ⟩ := T.hHomogeneousLift G d hG
  have h1 := congrArg (fractionToFiberField g) hPQ
  rw [map_mul, fractionToFiberField_algebraMap, fractionToFiberField_algebraMap] at h1
  have hQ' : baseToFiberField g Q ≠ 0 := fun h0 => hQ (base_to_fiber_field_injective (h0.trans (map_zero _).symm))
  have h2 := congrArg σ h1
  rw [map_mul, hσ _ _ hQf, hσ _ _ hP] at h2
  rw [coordinateClass_algebraMap_eq]
  have h3 : (σ (fractionToFiberField g (T.ρ G)) - 2 ^ d * fractionToFiberField g (T.ρ G)) * (2 ^ e * baseToFiberField g Q) = 0 := by
    rw [pow_add] at h2
    linear_combination h2 - 2 ^ d * 2 ^ e * h1
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact sub_eq_zero.1 h4
  · exact absurd h4 (mul_ne_zero (pow_ne_zero _ two_ne_zero) hQ')

theorem exists_homogeneous_rep_of_eigen {σ : ThetaFiberFractionField g →+* ThetaFiberFractionField g}
    (hσ : ∀ (d : ℕ) (F : SiegelChartAlgebra g), isHomogeneousInScale d F → σ (baseToFiberField g F) = 2 ^ d * baseToFiberField g F)
    {d : ℕ} {r : T.cone.CoordinateRing3}
    (hr : σ (algebraMap _ (ThetaFiberFractionField g) r) = 2 ^ d * algebraMap _ (ThetaFiberFractionField g) r) :
    ∃ G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ, G.IsWeightedHomogeneous T.cone.lossWeight d ∧ T.cone.coordinateClass G = r := by
  obtain ⟨G₀, rfl⟩ := Ideal.Quotient.mk_surjective r
  set D := max (weightedTotalDegree T.cone.lossWeight G₀) d
  have hsum : G₀ = ∑ m ∈ Finset.range (D + 1), weightedHomogeneousComponent T.cone.lossWeight m G₀ := by
    conv_lhs => rw [← sum_weightedHomogeneousComponent T.cone.lossWeight G₀]
    refine finsum_eq_sum_of_support_subset _ fun m hm => ?_
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h'
    exact hm (weightedHomogeneousComponent_eq_zero _ _ (by omega))
  refine ⟨weightedHomogeneousComponent T.cone.lossWeight d G₀,
    weightedHomogeneousComponent_isWeightedHomogeneous _ _, T.coordinate_subalgebra_map_injective ?_⟩
  let y : ℕ → ThetaFiberFractionField g := fun m =>
    algebraMap _ _ (T.cone.coordinateClass (weightedHomogeneousComponent T.cone.lossWeight m G₀))
  have hy : ∀ m, σ (y m) = 2 ^ m * y m := fun m =>
    T.scaling_weighted_homogeneous hσ (weightedHomogeneousComponent_isWeightedHomogeneous _ _)
  have hx : algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (Ideal.Quotient.mk T.cone.I G₀) =
      ∑ m ∈ Finset.range (D + 1), y m := by
    conv_lhs => rw [hsum]
    simp only [y, map_sum]
  have hDMemRange : d ∈ Finset.range (D + 1) := Finset.mem_range.2 (by omega)
  have h0 := eigencomponents_eq_zero_of_sum σ (Finset.range (D + 1))
    (fun m => y m - if m = d then algebraMap _ _ (Ideal.Quotient.mk T.cone.I G₀) else 0)
    (fun m _ => by
      split_ifs with hMLe18
      · subst hMLe18
        rw [map_sub, hy, hr]
        ring
      · simpa using hy m)
    (by simp [Finset.sum_sub_distrib, hDMemRange, ← hx])
    d hDMemRange
  simpa [sub_eq_zero] using h0

end ThetaConeRealization

end ArithmeticCore.AbelianHeights2
