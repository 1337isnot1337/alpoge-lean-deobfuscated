/- Reading edition
Identifies the coordinate quotient ring as an algebra over a cyclotomic integer ring and
proves its specialization at a primitive root of unity in ℂ yields a prime ideal.
-/

module
public import P.AbelianHeights.C.ChartDataToConeDatum
public import P.AbelianHeights.N.NormalThetaGeometricIntegrality

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.NormalThetaPresentation

open MvPolynomial
open scoped TensorProduct

variable {g M : ℕ} (P : NormalThetaPresentation g M)

private def quotientEval2 : P.differenceQuotient →ₐ[ℤ] FunctionField3 g :=
  Ideal.Quotient.liftₐ P.relationIdeal2 (aeval P.generator4) fun G hG => (P.mem_relation_ideal_iff G).1 hG

private theorem quotient_eval_mk (G : MvPolynomial P.PresentationVariable2 ℤ) :
    P.quotientEval2 (Ideal.Quotient.mk P.relationIdeal2 G) = aeval P.generator4 G := rfl

private theorem quotient_eval_injective : Function.Injective P.quotientEval2 :=
  (injective_iff_map_eq_zero _).2 fun x hx => by
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((P.mem_relation_ideal_iff G).2 hx)

private instance instCharZeroComplementFractionField : CharZero (FunctionField3 g) := algebraRat.charZero _

private instance instCharZeroCoordinateRing : CharZero P.differenceQuotient :=
  charZero_of_injective_algebraMap (R := ℤ) fun a b h => by
    have := congrArg P.quotientEval2 h
    rwa [AlgHom.commutes, AlgHom.commutes, algebraMap_int_eq, eq_intCast, eq_intCast, Int.cast_inj] at this

private abbrev zeta : P.differenceQuotient := Ideal.Quotient.mk P.relationIdeal2 (X (Sum.inr P.root))

private theorem map_zeta : P.quotientEval2 P.zeta = algebraMap ℂ (FunctionField3 g) (thetaRootOfUnity M) := by
  rw [quotient_eval_mk, aeval_X, generator4, Sum.elim_inr, P.genRootEq]

private theorem map_zeta_is_primitive_root (hM : M ≠ 0) :
    IsPrimitiveRoot (P.quotientEval2 P.zeta) (8 * M ^ 2) := by
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) (by positivity)
  push_cast at h
  rw [map_zeta, thetaRootOfUnity]
  exact h.map_of_injective (algebraMap ℂ (FunctionField3 g)).injective

private theorem zeta_is_integral (hM : M ≠ 0) : IsIntegral ℤ P.zeta :=
  (isIntegral_algHom_iff P.quotientEval2 P.quotient_eval_injective).1
    ((P.map_zeta_is_primitive_root hM).isIntegral (by positivity))

private theorem minpoly_zeta (hM : M ≠ 0) : minpoly ℤ P.zeta = Polynomial.cyclotomic (8 * M ^ 2) ℤ := by
  rw [← minpoly.algHom_eq P.quotientEval2 P.quotient_eval_injective]
  exact (Polynomial.cyclotomic_eq_minpoly (P.map_zeta_is_primitive_root hM) (by positivity)).symm

private abbrev adjoinedZeta : P.rootSubalgebra := ⟨P.zeta, Algebra.self_mem_adjoin_singleton ℤ _⟩

private def cyclotomicPowerBasis (hM : M ≠ 0) : PowerBasis ℤ P.rootSubalgebra := Algebra.adjoin.powerBasis' (P.zeta_is_integral hM)

private theorem power_basis_gen_eq_adjoined_zeta (hM : M ≠ 0) : (P.cyclotomicPowerBasis hM).gen = P.adjoinedZeta := by
  rw [cyclotomicPowerBasis, Algebra.adjoin.powerBasis'_gen]

private theorem minpoly_power_basis_gen (hM : M ≠ 0) :
    minpoly ℤ (P.cyclotomicPowerBasis hM).gen = Polynomial.cyclotomic (8 * M ^ 2) ℤ := by
  rw [cyclotomicPowerBasis, ← Algebra.adjoin.powerBasis'_minpoly_gen, P.minpoly_zeta hM]

private def cyclotomicRootLift (hM : M ≠ 0) {k : Type} [CommRing k] (ω : k)
    (hω : Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0) : P.rootSubalgebra →ₐ[ℤ] k :=
  (P.cyclotomicPowerBasis hM).lift ω (by rw [P.minpoly_power_basis_gen hM]; exact hω)

private theorem cyclotomic_lift_adjoined_zeta (hM : M ≠ 0) {k : Type} [CommRing k] (ω : k)
    (hω : Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0) : P.cyclotomicRootLift hM ω hω P.adjoinedZeta = ω := by
  rw [← P.power_basis_gen_eq_adjoined_zeta hM, cyclotomicRootLift, PowerBasis.lift_gen]

private theorem cyclotomic_ring_hom_ext {S : Type*} [Ring S] {f₁ f₂ : P.rootSubalgebra →+* S}
    (h : f₁ P.adjoinedZeta = f₂ P.adjoinedZeta) : f₁ = f₂ := by
  ext ⟨x, hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact h
  | algebraMap r =>
    change f₁ (algebraMap ℤ P.rootSubalgebra r) = f₂ (algebraMap ℤ P.rootSubalgebra r)
    rw [eq_intCast, map_intCast, map_intCast]
  | add x y hx hy ihx ihy =>
    change f₁ (⟨x, hx⟩ + ⟨y, hy⟩) = f₂ (⟨x, hx⟩ + ⟨y, hy⟩)
    rw [map_add, map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    change f₁ (⟨x, hx⟩ * ⟨y, hy⟩) = f₂ (⟨x, hx⟩ * ⟨y, hy⟩)
    rw [map_mul, map_mul, ihx, ihy]

section BadPrimes

variable {k : Type} [Field k] [Algebra P.rootSubalgebra k]

private def quotientToSpecializedQuotient (ω : k) : P.differenceQuotient →+* MvPolynomial P.PresentationVariable2 k ⧸ CyclotomicSpecialization.specializedIdeal P k ω :=
  Ideal.Quotient.lift P.relationIdeal2 ((Ideal.Quotient.mk _).comp (MvPolynomial.map (Int.castRingHom k)))
    fun _ hG => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hG))

private theorem coordinate_to_fiber_commutes (ω : k) (hω : algebraMap P.rootSubalgebra k P.adjoinedZeta = ω) (d : P.rootSubalgebra) :
    P.quotientToSpecializedQuotient ω (algebraMap P.rootSubalgebra P.differenceQuotient d) = algebraMap P.rootSubalgebra _ d := by
  have h := P.cyclotomic_ring_hom_ext (f₁ := (P.quotientToSpecializedQuotient ω).comp (algebraMap P.rootSubalgebra P.differenceQuotient))
    (f₂ := algebraMap P.rootSubalgebra (MvPolynomial P.PresentationVariable2 k ⧸ CyclotomicSpecialization.specializedIdeal P k ω)) ?_
  · exact RingHom.congr_fun h d
  · change Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root))) = _
    rw [IsScalarTower.algebraMap_apply P.rootSubalgebra k, hω, ← Ideal.Quotient.mk_algebraMap,
      MvPolynomial.algebraMap_eq]
    exact Ideal.Quotient.eq.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))

private def tensorToSpecializedQuotient (ω : k) (hω : algebraMap P.rootSubalgebra k P.adjoinedZeta = ω) :
    k ⊗[P.rootSubalgebra] P.differenceQuotient →ₐ[k] MvPolynomial P.PresentationVariable2 k ⧸ CyclotomicSpecialization.specializedIdeal P k ω :=
  Algebra.TensorProduct.lift (Algebra.ofId k _)
    { P.quotientToSpecializedQuotient ω with commutes' := P.coordinate_to_fiber_commutes ω hω } fun _ _ => Commute.all _ _

private abbrev tensorCoordinate (i : P.PresentationVariable2) : k ⊗[P.rootSubalgebra] P.differenceQuotient := (1 : k) ⊗ₜ Ideal.Quotient.mk P.relationIdeal2 (X i)

private theorem aeval_tensor_coordinate_map (G : MvPolynomial P.PresentationVariable2 ℤ) :
    aeval (P.tensorCoordinate (k := k)) (MvPolynomial.map (Int.castRingHom k) G) =
      (1 : k) ⊗ₜ Ideal.Quotient.mk P.relationIdeal2 G := by
  set f := (aeval (P.tensorCoordinate (k := k))).toRingHom.comp (MvPolynomial.map (Int.castRingHom k))
  set f' := (Algebra.TensorProduct.includeRight (R := P.rootSubalgebra) (A := k)).toRingHom.comp
    (Ideal.Quotient.mk P.relationIdeal2)
  have h : f = f' :=
    MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n)
      fun i => by simp [f, f']
  exact RingHom.congr_fun h G

private theorem specialized_ideal_le_ker (ω : k) (hω : algebraMap P.rootSubalgebra k P.adjoinedZeta = ω) :
    CyclotomicSpecialization.specializedIdeal P k ω ≤ RingHom.ker (aeval (P.tensorCoordinate (k := k))) := by
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro G hG
    rw [Ideal.mem_comap, RingHom.mem_ker, P.aeval_tensor_coordinate_map,
      Ideal.Quotient.eq_zero_iff_mem.2 hG, TensorProduct.tmul_zero]
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub,
      P.aeval_tensor_coordinate_map, aeval_C, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, sub_eq_zero]
    have h1 : Ideal.Quotient.mk P.relationIdeal2 (X (Sum.inr P.root)) = algebraMap P.rootSubalgebra P.differenceQuotient P.adjoinedZeta := rfl
    refine (congrArg (fun x => (1 : k) ⊗ₜ[P.rootSubalgebra] x) h1).trans ?_
    rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul, hω]

private def specializedQuotientToTensor (ω : k) (hω : algebraMap P.rootSubalgebra k P.adjoinedZeta = ω) :
    MvPolynomial P.PresentationVariable2 k ⧸ CyclotomicSpecialization.specializedIdeal P k ω →ₐ[k] k ⊗[P.rootSubalgebra] P.differenceQuotient :=
  Ideal.Quotient.liftₐ _ (aeval (P.tensorCoordinate (k := k))) fun _ hG => P.specialized_ideal_le_ker ω hω hG

private theorem fiber_to_tensor_mk (ω : k) (hω : algebraMap P.rootSubalgebra k P.adjoinedZeta = ω)
    (F : MvPolynomial P.PresentationVariable2 k) :
    P.specializedQuotientToTensor ω hω (Ideal.Quotient.mk _ F) = aeval (P.tensorCoordinate (k := k)) F := rfl

private theorem tensor_to_fiber_tmul_mk (ω : k) (hω : algebraMap P.rootSubalgebra k P.adjoinedZeta = ω) (a : k)
    (G : MvPolynomial P.PresentationVariable2 ℤ) : P.tensorToSpecializedQuotient ω hω (a ⊗ₜ Ideal.Quotient.mk P.relationIdeal2 G) =
      algebraMap k _ a * Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G) :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

private def tensorEquivSpecializedQuotient (ω : k) (hω : algebraMap P.rootSubalgebra k P.adjoinedZeta = ω) :
    k ⊗[P.rootSubalgebra] P.differenceQuotient ≃ₐ[k] MvPolynomial P.PresentationVariable2 k ⧸ CyclotomicSpecialization.specializedIdeal P k ω :=
  AlgEquiv.ofAlgHom (P.tensorToSpecializedQuotient ω hω) (P.specializedQuotientToTensor ω hω)
    (Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun i => by
      have h := P.tensor_to_fiber_tmul_mk ω hω 1 (X i)
      simp only [map_one, one_mul, map_X] at h
      simp [fiber_to_tensor_mk, h]))
    (Algebra.TensorProduct.ext' fun a b => by
      obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective b
      simp [tensor_to_fiber_tmul_mk, fiber_to_tensor_mk, P.aeval_tensor_coordinate_map, Algebra.TensorProduct.tmul_mul_tmul])

end BadPrimes

end ArithmeticCore.AbelianHeights2.NormalThetaPresentation

namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 Fintype
open scoped TensorProduct

variable {g M : ℕ}

theorem specialized_ideal_is_prime (hGood : IsAdmissibleLevel g M) (P : NormalThetaPresentation g M) (ω : ℂ)
    (hω : Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0) : (specializedIdeal P ℂ ω).IsPrime := by
  have hM : M ≠ 0 := hGood.2.1.ne'
  have hGM : thetaJacobianIndependenceTransfer g M := hGood.2.2.2.2.2.2.1
  let : Algebra P.rootSubalgebra ℂ := (P.cyclotomicRootLift hM ω hω).toRingHom.toAlgebra
  have hAlgebraMapEq : algebraMap P.rootSubalgebra ℂ P.adjoinedZeta = ω := P.cyclotomic_lift_adjoined_zeta hM ω hω
  have hT : IsDomain (ℂ ⊗[P.rootSubalgebra] P.differenceQuotient) := P.isDomain_complex_tensorProduct hGM (algebraMap P.rootSubalgebra ℂ)
  have : IsDomain (MvPolynomial P.PresentationVariable2 ℂ ⧸ specializedIdeal P ℂ ω) :=
    MulEquiv.isDomain _ (P.tensorEquivSpecializedQuotient ω hAlgebraMapEq).toRingEquiv.symm.toMulEquiv
  exact (Ideal.Quotient.isDomain_iff_prime _).1 this

theorem div_mem_adjoin_of_scaled_mem {P : NormalThetaPresentation g M} {σ₀ : ThetaCharacteristic g 2 → ThetaCharacteristic g M}
    {n₂ : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ} (hPlaneModel : IsRegularPair P σ₀ n₂) (G₁ G₂ : MvPolynomial P.PresentationVariable2 ℤ)
    (h₁ : aeval P.generator4 G₁ = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (selectedThetaProduct M σ₀).1)
    (h₂ : aeval P.generator4 G₂ = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (thetaProductLinearCombination M n₂)) :
    ∀ x ∈ rationalAdjoin fun l => baseFractionToFiberField g (P.generator4 l),
      aeval (fun l => baseFractionToFiberField g (P.generator4 l)) G₂ * x / aeval (fun l => baseFractionToFiberField g (P.generator4 l)) G₁ ∈
        rationalAdjoin (fun l => baseFractionToFiberField g (P.generator4 l)) →
      x / aeval (fun l => baseFractionToFiberField g (P.generator4 l)) G₁ ∈ rationalAdjoin fun l => baseFractionToFiberField g (P.generator4 l) := by
  let φ : FunctionField3 g →+* ThetaFiberFractionField g := baseFractionToFiberField g
  let f : FunctionField3 g →ₐ[ℚ] ThetaFiberFractionField g := { toRingHom := φ, commutes' := φ.map_rat_algebraMap }
  have hfi : Function.Injective f := φ.injective
  have hAevalCompat : ∀ G : MvPolynomial P.PresentationVariable2 ℤ,
      aeval (fun l => baseFractionToFiberField g (P.generator4 l)) G = f (aeval P.generator4 G) := fun G => by
    change _ = (f.restrictScalars ℤ) _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have hAdjoinMap : rationalAdjoin (fun l => baseFractionToFiberField g (P.generator4 l)) = P.ring.map f := by
    rw [NormalThetaPresentation.ring, AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  obtain ⟨-, -, -, -, hreg⟩ := hPlaneModel
  intro x hx hSignEq
  rw [hAevalCompat, hAevalCompat] at hSignEq
  rw [hAevalCompat]
  rw [hAdjoinMap] at hx hSignEq ⊢
  by_cases h0 : f (aeval P.generator4 G₁) = 0
  · rw [h0, div_zero]
    exact zero_mem _
  obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hx
  obtain ⟨b, hb, hbx⟩ := Subalgebra.mem_map.1 hSignEq
  have hab : aeval P.generator4 G₂ * a = aeval P.generator4 G₁ * b := by
    apply hfi
    rw [map_mul, map_mul, hbx, mul_div_cancel₀ _ h0]
  let x₁ : P.ring := ⟨_, P.aeval_mem_ring2 G₁⟩
  let x₂ : P.ring := ⟨_, P.aeval_mem_ring2 G₂⟩
  have hq : Ideal.Quotient.mk (Ideal.span {x₁}) ⟨a, ha⟩ = 0 := by
    refine hreg x₁ x₂ h₁ h₂ ?_
    beta_reduce
    rw [smul_zero, smul_eq_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨⟨b, hb⟩, Subtype.ext hab⟩
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hq)
  have ha' : a = aeval P.generator4 G₁ * z := congrArg Subtype.val hz
  rw [ha', map_mul, mul_div_cancel_left₀ _ h0]
  exact Subalgebra.mem_map.2 ⟨z, z.2, rfl⟩

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
