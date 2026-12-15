/- Reading edition
Identifies cyclotomic base changes with polynomial quotient fibers and uses weight
projections and generic regularity to study regular sequences after specialization.
-/

module
public import P.AbelianHeights.N.NormalThetaGeometricIntegralityPart2
public import P.AbelianHeights.G.GenericRegularityStatements
public import P.AbelianHeights.H.HomogeneousFractionsAndThetaConesPart2
public import P.AdditionalResults.R.RelativeGeometricIntegralitySpreading
public import P.AdditionalResults.G.GenericRegularityBaseChange
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial
open scoped TensorProduct Pointwise

variable {g M : ℕ}

namespace NormalThetaPresentation

variable (P : NormalThetaPresentation g M)

private theorem relation_ideal_is_prime : P.relationIdeal2.IsPrime := RingHom.ker_isPrime _

attribute [local instance] relation_ideal_is_prime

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

private theorem dvd_nonzero_int_of_ne_zero (hM : M ≠ 0) {f : P.rootSubalgebra} (hf : f ≠ 0) :
    ∃ n : ℤ, n ≠ 0 ∧ f ∣ (n : P.rootSubalgebra) := by
  have := (P.cyclotomicPowerBasis hM).finite
  have hI : IsIntegral ℤ f := Algebra.IsIntegral.isIntegral f
  obtain ⟨n, hn, hnNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ideal.under_ne_bot_of_integral_mem hf (Ideal.mem_span_singleton_self f) hI)
  exact ⟨n, hnNe, by simpa using Ideal.mem_span_singleton.1 (Ideal.mem_comap.1 hn)⟩

private theorem int_cast_ne_zero_of_not_dvd_nat_abs {k : Type} [Field k] {p : ℕ} [CharP k p] {n : ℤ} (h : ¬p ∣ n.natAbs) :
    (n : k) ≠ 0 := by
  rw [Ne, CharP.intCast_eq_zero_iff k p, Int.natCast_dvd]
  exact h

private theorem isUnit_map_of_dvd_nonzero_int {k : Type} [Field k] [Algebra P.rootSubalgebra k] {f : P.rootSubalgebra} {n : ℤ}
    (hfDvd : f ∣ (n : P.rootSubalgebra)) (hn : (n : k) ≠ 0) : IsUnit (algebraMap P.rootSubalgebra k f) := by
  have h := map_dvd (algebraMap P.rootSubalgebra k) hfDvd
  rw [map_intCast] at h
  exact isUnit_of_dvd_unit h (Ne.isUnit hn)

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

private def specializedRelationIdeal (k : Type) [Field k] (ω : k) : Ideal (MvPolynomial P.PresentationVariable2 k) :=
  P.relationIdeal2.map (MvPolynomial.map (Int.castRingHom k)) ⊔
    Ideal.span {MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - MvPolynomial.C ω}

section BadPrimes

variable {k : Type} [Field k] [Algebra P.rootSubalgebra k]

private def coordinateToFiber (ω : k) : P.differenceQuotient →+* MvPolynomial P.PresentationVariable2 k ⧸ P.specializedRelationIdeal k ω :=
  Ideal.Quotient.lift P.relationIdeal2 ((Ideal.Quotient.mk _).comp (MvPolynomial.map (Int.castRingHom k)))
    fun _ hG => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hG))

private theorem coordinate_to_fiber_commutes (ω : k) (hω : algebraMap P.rootSubalgebra k P.adjoinedZeta = ω) (d : P.rootSubalgebra) :
    P.coordinateToFiber ω (algebraMap P.rootSubalgebra P.differenceQuotient d) = algebraMap P.rootSubalgebra _ d := by
  have h := P.cyclotomic_ring_hom_ext (f₁ := (P.coordinateToFiber ω).comp (algebraMap P.rootSubalgebra P.differenceQuotient))
    (f₂ := algebraMap P.rootSubalgebra (MvPolynomial P.PresentationVariable2 k ⧸ P.specializedRelationIdeal k ω)) ?_
  · exact RingHom.congr_fun h d
  · change Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root))) = _
    rw [IsScalarTower.algebraMap_apply P.rootSubalgebra k, hω, ← Ideal.Quotient.mk_algebraMap,
      MvPolynomial.algebraMap_eq]
    exact Ideal.Quotient.eq.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))

private def tensorToFiber (ω : k) (hω : algebraMap P.rootSubalgebra k P.adjoinedZeta = ω) :
    k ⊗[P.rootSubalgebra] P.differenceQuotient →ₐ[k] MvPolynomial P.PresentationVariable2 k ⧸ P.specializedRelationIdeal k ω :=
  Algebra.TensorProduct.lift (Algebra.ofId k _)
    { P.coordinateToFiber ω with commutes' := P.coordinate_to_fiber_commutes ω hω } fun _ _ => Commute.all _ _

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

private theorem fiber_ideal_le_tensor_eval_ker (ω : k) (hω : algebraMap P.rootSubalgebra k P.adjoinedZeta = ω) :
    P.specializedRelationIdeal k ω ≤ RingHom.ker (aeval (P.tensorCoordinate (k := k))) := by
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

private def fiberToTensor (ω : k) (hω : algebraMap P.rootSubalgebra k P.adjoinedZeta = ω) :
    MvPolynomial P.PresentationVariable2 k ⧸ P.specializedRelationIdeal k ω →ₐ[k] k ⊗[P.rootSubalgebra] P.differenceQuotient :=
  Ideal.Quotient.liftₐ _ (aeval (P.tensorCoordinate (k := k))) fun _ hG => P.fiber_ideal_le_tensor_eval_ker ω hω hG

private theorem fiber_to_tensor_mk (ω : k) (hω : algebraMap P.rootSubalgebra k P.adjoinedZeta = ω) (F : MvPolynomial P.PresentationVariable2 k) :
    P.fiberToTensor ω hω (Ideal.Quotient.mk _ F) = aeval (P.tensorCoordinate (k := k)) F := rfl

private theorem tensor_to_fiber_tmul_mk (ω : k) (hω : algebraMap P.rootSubalgebra k P.adjoinedZeta = ω) (a : k)
    (G : MvPolynomial P.PresentationVariable2 ℤ) : P.tensorToFiber ω hω (a ⊗ₜ Ideal.Quotient.mk P.relationIdeal2 G) =
      algebraMap k _ a * Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G) :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

private def tensorFiberEquiv (ω : k) (hω : algebraMap P.rootSubalgebra k P.adjoinedZeta = ω) :
    k ⊗[P.rootSubalgebra] P.differenceQuotient ≃ₐ[k] MvPolynomial P.PresentationVariable2 k ⧸ P.specializedRelationIdeal k ω :=
  AlgEquiv.ofAlgHom (P.tensorToFiber ω hω) (P.fiberToTensor ω hω)
    (Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun i => by
      have h := P.tensor_to_fiber_tmul_mk ω hω 1 (X i)
      simp only [map_one, one_mul, map_X] at h
      simp [fiber_to_tensor_mk, h]))
    (Algebra.TensorProduct.ext' fun a b => by
      obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective b
      simp [tensor_to_fiber_tmul_mk, fiber_to_tensor_mk, P.aeval_tensor_coordinate_map, Algebra.TensorProduct.tmul_mul_tmul])

private theorem tensor_fiber_equiv_one_tmul_mk (ω : k) (hω : algebraMap P.rootSubalgebra k P.adjoinedZeta = ω) (G : MvPolynomial P.PresentationVariable2 ℤ) :
    P.tensorFiberEquiv ω hω ((1 : k) ⊗ₜ Ideal.Quotient.mk P.relationIdeal2 G) =
      Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G) := by
  simp [tensorFiberEquiv, tensor_to_fiber_tmul_mk]

end BadPrimes

private theorem aeval_eq_weight_zero_component {σ R : Type*} [CommRing R] (w : σ → ℕ) (F : MvPolynomial σ R) :
    aeval (fun i => if w i = 0 then X i else 0) F = weightedHomogeneousComponent w 0 F := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [aeval_monomial, weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w u c rfl)]
    have hsum : Finsupp.weight w u = ∑ i ∈ u.support, u i * w i := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      rfl
    split_ifs with h
    · rw [monomial_eq, algebraMap_eq]
      congr 1
      refine Finsupp.prod_congr fun i hi => ?_
      have hProdZero : u i * w i = 0 := (Finset.sum_eq_zero_iff.1 (hsum ▸ h.symm)) i hi
      simp [(mul_eq_zero.1 hProdZero).resolve_left (Finsupp.mem_support_iff.1 hi)]
    · obtain ⟨i, hi, hw⟩ : ∃ i ∈ u.support, u i * w i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact h (hsum ▸ (Finset.sum_eq_zero hcon).symm)
      rw [Finsupp.prod, Finset.prod_eq_zero hi (by
        simp [right_ne_zero_of_mul hw, zero_pow (Finsupp.mem_support_iff.1 hi)]), mul_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq]

private theorem generator_is_homogeneous_fraction (s : P.PresentationVariable2) : IsHomogeneousFraction (P.lossWeight s) (P.generator4 s) := by
  cases s with
  | inl a => exact homogeneous_fraction_of_algebra_map (scaled_theta_constant_homogeneous M a)
  | inr y => exact P.weightSpec y

private def weightZeroProjection (R : Type) [CommRing R] : MvPolynomial P.PresentationVariable2 R →ₐ[R] MvPolynomial P.PresentationVariable2 R :=
  aeval fun i => if P.lossWeight i = 0 then X i else 0

private theorem weight_zero_projection_mem_ideal {G : MvPolynomial P.PresentationVariable2 ℤ} (hG : G ∈ P.relationIdeal2) : P.weightZeroProjection ℤ G ∈ P.relationIdeal2 := by
  rw [weightZeroProjection, aeval_eq_weight_zero_component, P.mem_relation_ideal_iff]
  exact aeval_weighted_component_eq_zero P.generator_is_homogeneous_fraction ((P.mem_relation_ideal_iff G).1 hG) 0

private theorem weight_zero_projection_eq_zero {G : MvPolynomial P.PresentationVariable2 ℤ} {d : ℕ} (hd : 0 < d)
    (hG : G.IsWeightedHomogeneous P.lossWeight d) : P.weightZeroProjection ℤ G = 0 := by
  classical
  rw [weightZeroProjection, aeval_eq_weight_zero_component, weightedHomogeneousComponent_of_mem hG]
  simp [hd.ne]

private theorem weight_zero_projection_map (k : Type) [CommRing k] (G : MvPolynomial P.PresentationVariable2 ℤ) :
    P.weightZeroProjection k (MvPolynomial.map (Int.castRingHom k) G) =
      MvPolynomial.map (Int.castRingHom k) (P.weightZeroProjection ℤ G) := by
  set f := (P.weightZeroProjection k).toRingHom.comp (MvPolynomial.map (Int.castRingHom k))
  set f' := (MvPolynomial.map (Int.castRingHom k)).comp (P.weightZeroProjection ℤ).toRingHom
  have h : f = f' :=
    MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n)
      fun i => by
        simp only [f, f', weightZeroProjection, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_X, aeval_X]
        split_ifs <;> simp
  exact RingHom.congr_fun h G

private theorem positive_weight_not_dvd_nonzero_int {G : MvPolynomial P.PresentationVariable2 ℤ} {d : ℕ} (hd : 0 < d)
    (hG : G.IsWeightedHomogeneous P.lossWeight d) {n : ℤ} (hn : n ≠ 0) :
    ¬Ideal.Quotient.mk P.relationIdeal2 G ∣ (n : P.differenceQuotient) := by
  rintro ⟨c, hc⟩
  let π := Ideal.quotientMap P.relationIdeal2 (P.weightZeroProjection ℤ).toRingHom fun _ h => P.weight_zero_projection_mem_ideal h
  have h := congrArg π hc
  simp only [π, map_intCast, map_mul, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    P.weight_zero_projection_eq_zero hd hG, map_zero, zero_mul] at h
  exact hn (Int.cast_eq_zero.1 h)

private theorem fiber_ideal_le_comap_projection {k : Type} [Field k] (ω : k) :
    P.specializedRelationIdeal k ω ≤ (P.specializedRelationIdeal k ω).comap (P.weightZeroProjection k) := by
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro G hG
    rw [Ideal.mem_comap, Ideal.mem_comap, P.weight_zero_projection_map]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (P.weight_zero_projection_mem_ideal hG))
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    have h : P.weightZeroProjection k (MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - C ω) =
        MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - C ω := by
      simp [weightZeroProjection, lossWeight, P.genEq]
    rw [h]
    exact Ideal.mem_sup_right (Ideal.subset_span rfl)

private theorem positive_weight_pair_span_ne_top {k : Type} [Field k] (ω : k) [Nontrivial (MvPolynomial P.PresentationVariable2 k ⧸ P.specializedRelationIdeal k ω)]
    {G₁ G₂ : MvPolynomial P.PresentationVariable2 ℤ} (hpos : ∃ d₁ d₂, 0 < d₁ ∧ 0 < d₂ ∧ G₁.IsWeightedHomogeneous P.lossWeight d₁ ∧
      G₂.IsWeightedHomogeneous P.lossWeight d₂) :
    Ideal.span {Ideal.Quotient.mk (P.specializedRelationIdeal k ω) (MvPolynomial.map (Int.castRingHom k) G₁),
      Ideal.Quotient.mk (P.specializedRelationIdeal k ω) (MvPolynomial.map (Int.castRingHom k) G₂)} ≠ ⊤ := by
  obtain ⟨d₁, d₂, h₁, h₂, hG₁, hG₂⟩ := hpos
  let π := Ideal.quotientMap (P.specializedRelationIdeal k ω) (P.weightZeroProjection k).toRingHom (P.fiber_ideal_le_comap_projection ω)
  have hWeightedHom : ∀ (G : MvPolynomial P.PresentationVariable2 ℤ) (d : ℕ), 0 < d → G.IsWeightedHomogeneous P.lossWeight d →
      π (Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G)) = 0 := fun G d hd hG => by
    simp only [π, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, P.weight_zero_projection_map,
      P.weight_zero_projection_eq_zero hd hG, map_zero]
  have hle : Ideal.span {Ideal.Quotient.mk (P.specializedRelationIdeal k ω) (MvPolynomial.map (Int.castRingHom k) G₁),
      Ideal.Quotient.mk (P.specializedRelationIdeal k ω) (MvPolynomial.map (Int.castRingHom k) G₂)} ≤ RingHom.ker π :=
    Ideal.span_le.2 <| by rintro x (rfl | rfl) <;> [exact hWeightedHom G₁ d₁ h₁ hG₁; exact hWeightedHom G₂ d₂ h₂ hG₂]
  intro htop
  have h1 : (1 : MvPolynomial P.PresentationVariable2 k ⧸ P.specializedRelationIdeal k ω) ∈ RingHom.ker π := hle (htop ▸ Submodule.mem_top)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

private def coordinateToPresentationRing : P.differenceQuotient →+* P.ring :=
  (P.quotientEval2 : P.differenceQuotient →+* FunctionField3 g).codRestrict P.ring fun x => by
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact P.aeval_mem_ring2 G

private theorem coordinate_to_ring_injective : Function.Injective P.coordinateToPresentationRing := fun _ _ h =>
  P.quotient_eval_injective (congrArg Subtype.val h)

theorem exists_integer_clear_denominators2 {z : FunctionField3 g} (hz : z ∈ P.ring) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ G : MvPolynomial P.PresentationVariable2 ℤ, (n : FunctionField3 g) * z = aeval P.generator4 G := by
  rw [ring] at hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, one_ne_zero, X i, by simp⟩
  | algebraMap q =>
    refine ⟨q.den, by exact_mod_cast q.den_nz, C q.num, ?_⟩
    rw [aeval_C, algebraMap_int_eq, eq_intCast, eq_ratCast, Rat.cast_def]
    push_cast
    field_simp
  | add x y _ _ ihx ihy =>
    obtain ⟨n₁, hn₁, G₁, h₁⟩ := ihx
    obtain ⟨n₂, hn₂, G₂, h₂⟩ := ihy
    refine ⟨n₁ * n₂, mul_ne_zero hn₁ hn₂, C n₂ * G₁ + C n₁ * G₂, ?_⟩
    simp only [map_add, map_mul, map_intCast, eq_intCast]
    rw [← h₁, ← h₂]
    push_cast
    ring
  | mul x y _ _ ihx ihy =>
    obtain ⟨n₁, hn₁, G₁, h₁⟩ := ihx
    obtain ⟨n₂, hn₂, G₂, h₂⟩ := ihy
    refine ⟨n₁ * n₂, mul_ne_zero hn₁ hn₂, G₁ * G₂, ?_⟩
    rw [map_mul, ← h₁, ← h₂]
    push_cast
    ring

private theorem exists_generic_fiber_ring_equiv (hM : M ≠ 0) (K : Type) [Field K] [Algebra P.rootSubalgebra K]
    [IsFractionRing P.rootSubalgebra K] :
    ∃ e : K ⊗[P.rootSubalgebra] P.differenceQuotient ≃+* P.ring, ∀ a : P.differenceQuotient, e ((1 : K) ⊗ₜ a) = P.coordinateToPresentationRing a := by
  let : Algebra P.differenceQuotient P.ring := P.coordinateToPresentationRing.toAlgebra
  let S := Algebra.algebraMapSubmonoid P.differenceQuotient (nonZeroDivisors P.rootSubalgebra)
  have hloc : IsLocalization S P.ring := by
    refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
    · rintro ⟨_, d, hd, rfl⟩
      obtain ⟨n, hn, c, hc⟩ := P.dvd_nonzero_int_of_ne_zero hM (nonZeroDivisors.ne_zero hd)
      have hmul : algebraMap P.differenceQuotient P.ring (algebraMap P.rootSubalgebra P.differenceQuotient d) *
          algebraMap P.differenceQuotient P.ring (algebraMap P.rootSubalgebra P.differenceQuotient c) = (n : P.ring) := by
        rw [← map_mul, ← map_mul, ← hc, map_intCast, map_intCast]
      have hu : IsUnit (n : P.ring) := by
        rw [← map_intCast (algebraMap ℚ P.ring)]
        exact (Ne.isUnit (Int.cast_ne_zero.2 hn)).map _
      exact isUnit_of_mul_isUnit_left (hmul ▸ hu)
    · intro z
      obtain ⟨n, hn, G, hG⟩ := P.exists_integer_clear_denominators2 z.2
      have hnNe2 : (n : P.rootSubalgebra) ≠ 0 := fun h => hn (by
        have h' := congrArg (algebraMap P.rootSubalgebra P.differenceQuotient) h
        rw [map_intCast, map_zero] at h'
        exact_mod_cast h')
      refine ⟨⟨Ideal.Quotient.mk _ G, ⟨_, (n : P.rootSubalgebra), mem_nonZeroDivisors_of_ne_zero hnNe2, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      change (z : FunctionField3 g) * P.quotientEval2 (algebraMap P.rootSubalgebra P.differenceQuotient (n : P.rootSubalgebra)) =
        P.quotientEval2 (Ideal.Quotient.mk _ G)
      rw [map_intCast, map_intCast, mul_comm, hG]
      rfl
    · intro x y h
      exact ⟨1, by rw [P.coordinate_to_ring_injective h]⟩
  let : Algebra P.differenceQuotient (K ⊗[P.rootSubalgebra] P.differenceQuotient) := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization S (K ⊗[P.rootSubalgebra] P.differenceQuotient) := IsLocalization.tensorRight K (nonZeroDivisors P.rootSubalgebra)
  let e := IsLocalization.algEquiv S (K ⊗[P.rootSubalgebra] P.differenceQuotient) P.ring
  refine ⟨e.toRingEquiv, fun a => ?_⟩
  have h := e.commutes a
  rw [Algebra.TensorProduct.right_algebraMap_apply] at h
  exact h

private theorem regular_pair_of_smul_regular {R : Type*} [CommRing R] {x y : R} (hx : IsSMulRegular R x)
    (hy : IsSMulRegular (R ⧸ Ideal.span {x}) y) (hxy : Ideal.span {x, y} ≠ ⊤) :
    RingTheory.Sequence.IsRegular R [x, y] where
  toIsWeaklyRegular := by
    have hSmulTop : x • (⊤ : Submodule R R) = Ideal.span {x} := by
      rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    exact ⟨hx, ((Submodule.quotEquivOfEq _ _ hSmulTop).isSMulRegular_congr y).2 hy⟩
  top_ne_smul h := by
    apply hxy
    rw [Ideal.ofList_cons, Ideal.ofList_singleton, Ideal.smul_eq_mul, Ideal.mul_top] at h
    rw [Ideal.span_insert]
    exact h.symm

private theorem smul_regular_ring_equiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) {r : R}
    (h : IsSMulRegular R r) : IsSMulRegular S (e r) := fun x y hxy => by
  have h' : r • e.symm x = r • e.symm y := by
    simp only [smul_eq_mul] at hxy ⊢
    rw [← e.symm_apply_apply r, ← map_mul, ← map_mul, hxy]
  exact e.symm.injective (h h')

private theorem smul_regular_quotient_ring_equiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (I : Ideal R)
    {r : R} (h : IsSMulRegular (R ⧸ I) r) : IsSMulRegular (S ⧸ I.map e) (e r) := by
  let q := Ideal.quotientEquiv I (I.map e) e rfl
  have key : ∀ z, e r • q z = q (r • z) := fun z => by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    simp only [q, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul]
    rfl
  intro x y hxy
  obtain ⟨x, rfl⟩ := q.surjective x
  obtain ⟨y, rfl⟩ := q.surjective y
  change e r • q x = e r • q y at hxy
  rw [key, key] at hxy
  rw [h (q.injective hxy)]

private theorem map_span_singleton_ring_equiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (r : R) :
    (Ideal.span {r}).map e = Ideal.span {e r} := by
  rw [Ideal.map_span, Set.image_singleton]

private theorem smul_regular_of_ne_zero {R : Type*} [CommRing R] [IsDomain R] {x : R} (hx : x ≠ 0) :
    IsSMulRegular R x := fun _ _ h => mul_left_cancel₀ hx h

private theorem complex_base_change_is_domain (hModuleInput : thetaJacobianIndependenceTransfer g M) [inst : Algebra P.rootSubalgebra ℂ] :
    IsDomain (ℂ ⊗[P.rootSubalgebra] P.differenceQuotient) := by
  have h := P.isDomain_complex_tensorProduct hModuleInput (algebraMap P.rootSubalgebra ℂ)
  rwa [show (algebraMap P.rootSubalgebra ℂ).toAlgebra = inst from Algebra.algebra_ext _ _ fun _ => rfl] at h

private theorem regular_mod_principal_after_base_change (hM : M ≠ 0) (hGenericPair2 : Growth4.GenericRegularPair) (K : Type) [Field K]
    [Algebra P.rootSubalgebra K] [IsFractionRing P.rootSubalgebra K] {G₁ G₂ : MvPolynomial P.PresentationVariable2 ℤ}
    (hG₁ : G₁ ∉ P.relationIdeal2)
    (hreg : ∀ x₁ x₂ : P.ring, (x₁ : FunctionField3 g) = aeval P.generator4 G₁ → (x₂ : FunctionField3 g) = aeval P.generator4 G₂ →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂))
    {d₁ : ℕ} (hd₁ : 0 < d₁) (hLeft11 : G₁.IsWeightedHomogeneous P.lossWeight d₁) :
    ∃ f : P.rootSubalgebra, f ≠ 0 ∧ ∀ (F : Type) [CommRing F] [Algebra P.rootSubalgebra F],
      IsUnit (algebraMap P.rootSubalgebra F f) →
        IsSMulRegular (F ⊗[P.rootSubalgebra] P.differenceQuotient) ((1 : F) ⊗ₜ[P.rootSubalgebra] Ideal.Quotient.mk P.relationIdeal2 G₁) ∧
        IsSMulRegular (F ⊗[P.rootSubalgebra] P.differenceQuotient) ((1 : F) ⊗ₜ[P.rootSubalgebra] Ideal.Quotient.mk P.relationIdeal2 G₂) ∧
        IsSMulRegular ((F ⊗[P.rootSubalgebra] P.differenceQuotient) ⧸
            Ideal.span {(1 : F) ⊗ₜ[P.rootSubalgebra] Ideal.Quotient.mk P.relationIdeal2 G₁})
          ((1 : F) ⊗ₜ[P.rootSubalgebra] Ideal.Quotient.mk P.relationIdeal2 G₂) := by
  have := (P.cyclotomicPowerBasis hM).finite
  have : Algebra.FiniteType P.rootSubalgebra P.differenceQuotient := Algebra.FiniteType.of_restrictScalars_finiteType ℤ _ _
  have : IsNoetherianRing P.rootSubalgebra := Algebra.FiniteType.isNoetherianRing ℤ _
  obtain ⟨E, hE⟩ := P.exists_generic_fiber_ring_equiv hM K
  have hSymmTensor : ∀ a, E.symm (P.coordinateToPresentationRing a) = (1 : K) ⊗ₜ a := fun a =>
    E.symm_apply_eq.2 (hE a).symm
  have hRegular := hreg (P.coordinateToPresentationRing (Ideal.Quotient.mk _ G₁)) (P.coordinateToPresentationRing (Ideal.Quotient.mk _ G₂)) rfl rfl
  have hx₁ : P.coordinateToPresentationRing (Ideal.Quotient.mk _ G₁) ≠ 0 := fun h =>
    hG₁ (Ideal.Quotient.eq_zero_iff_mem.1 (P.coordinate_to_ring_injective (h.trans (map_zero _).symm)))
  have hx₂ : P.coordinateToPresentationRing (Ideal.Quotient.mk _ G₂) ≠ 0 := by
    intro h
    rw [h] at hRegular
    have hOneZero : (1 : P.ring ⧸ Ideal.span {P.coordinateToPresentationRing (Ideal.Quotient.mk _ G₁)}) = 0 :=
      hRegular (a₁ := 1) (a₂ := 0) (by simp)
    rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hOneZero
    obtain ⟨v, hvSpec⟩ := hOneZero
    obtain ⟨n, hn, H, hH⟩ := P.exists_integer_clear_denominators2 v.2
    refine P.positive_weight_not_dvd_nonzero_int hd₁ hLeft11 hn ⟨Ideal.Quotient.mk _ H, P.quotient_eval_injective ?_⟩
    have hv' := congrArg (fun w : P.ring => (n : FunctionField3 g) * (w : FunctionField3 g)) hvSpec
    simp only [Subalgebra.coe_one, mul_one, Subalgebra.coe_mul] at hv'
    rw [map_intCast, map_mul, hv', P.quotient_eval_mk H, ← hH]
    change (n : FunctionField3 g) * (P.quotientEval2 (Ideal.Quotient.mk _ G₁) * v) =
      P.quotientEval2 (Ideal.Quotient.mk _ G₁) * ((n : FunctionField3 g) * v)
    ring
  have r₁ := smul_regular_ring_equiv E.symm (smul_regular_of_ne_zero hx₁)
  have r₂ := smul_regular_ring_equiv E.symm (smul_regular_of_ne_zero hx₂)
  have r₃ := smul_regular_quotient_ring_equiv E.symm _ hRegular
  rw [map_span_singleton_ring_equiv, hSymmTensor] at r₃
  rw [hSymmTensor] at r₁ r₂ r₃
  exact hGenericPair2 P.rootSubalgebra K P.differenceQuotient _ _ r₁ r₂ r₃

end NormalThetaPresentation

theorem NormalThetaPresentation.exists_good_reduction (hGenericPair2 : Growth4.GenericRegularPair) (hModuleInput : thetaJacobianIndependenceTransfer g M)
    (P : NormalThetaPresentation g M) (s : Finset (MvPolynomial P.PresentationVariable2 ℤ)) (hs : ∀ G ∈ s, G ∉ P.relationIdeal2)
    (G₁ G₂ : MvPolynomial P.PresentationVariable2 ℤ) (hG₁ : G₁ ∉ P.relationIdeal2)
    (hreg : ∀ x₁ x₂ : P.ring, (x₁ : FunctionField3 g) = aeval P.generator4 G₁ → (x₂ : FunctionField3 g) = aeval P.generator4 G₂ →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂))
    (hpos : ∃ d₁ d₂, 0 < d₁ ∧ 0 < d₂ ∧ G₁.IsWeightedHomogeneous P.lossWeight d₁ ∧
      G₂.IsWeightedHomogeneous P.lossWeight d₂) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : ℕ, p.Prime → ¬p ∣ N →
      ((Polynomial.cyclotomic (8 * M ^ 2) ℤ).map (Int.castRingHom (ZMod p))).Separable ∧
      ∀ (k : Type) [Field k] [CharP k p] (ω : k), Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 →
        let J : Ideal (MvPolynomial P.PresentationVariable2 k) := P.relationIdeal2.map (MvPolynomial.map (Int.castRingHom k)) ⊔
          Ideal.span {MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - MvPolynomial.C ω}
        J.IsPrime ∧ (∀ G ∈ s, MvPolynomial.map (Int.castRingHom k) G ∉ J) ∧
          RingTheory.Sequence.IsRegular (MvPolynomial P.PresentationVariable2 k ⧸ J)
            [Ideal.Quotient.mk J (MvPolynomial.map (Int.castRingHom k) G₁),
              Ideal.Quotient.mk J (MvPolynomial.map (Int.castRingHom k) G₂)] := by
  classical
  rcases eq_or_ne M 0 with rfl | hM
  · refine ⟨1, one_pos, fun p _ _ => ⟨?_, fun k _ _ ω hω => ?_⟩⟩
    · simp
    · simp at hω
  have := P.relation_ideal_is_prime
  have := (P.cyclotomicPowerBasis hM).finite
  have : Algebra.FiniteType P.rootSubalgebra P.differenceQuotient := Algebra.FiniteType.of_restrictScalars_finiteType ℤ _ _
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  obtain ⟨a₀, ha₀, hdom⟩ := CotangentLifting.exists_domain_specialization_relative.{0, 0, 0, 0, 0} ℤ P.rootSubalgebra P.differenceQuotient ℂ
    fun {_} _ => P.complex_base_change_is_domain hModuleInput
  have hs' : ∀ G ∈ s, ∃ n : ℤ, n ≠ 0 ∧ ∀ (k : Type) [Field k] [Algebra P.rootSubalgebra k], (n : k) ≠ 0 →
      (1 : k) ⊗ₜ[P.rootSubalgebra] Ideal.Quotient.mk P.relationIdeal2 G ∈ nonZeroDivisors (k ⊗[P.rootSubalgebra] P.differenceQuotient) := by
    intro G hG
    have hnz : Ideal.Quotient.mk P.relationIdeal2 G ∈ nonZeroDivisors P.differenceQuotient :=
      mem_nonZeroDivisors_of_ne_zero fun h => hs G hG (Ideal.Quotient.eq_zero_iff_mem.1 h)
    obtain ⟨f, hf, H⟩ := CotangentLifting.exists_nonzero_divisor_base_change (A := P.rootSubalgebra) hnz
    obtain ⟨n, hn, hfDvd⟩ := P.dvd_nonzero_int_of_ne_zero hM hf
    exact ⟨n, hn, fun k _ _ hk => H k (P.isUnit_map_of_dvd_nonzero_int hfDvd hk)⟩
  choose! denomOf hGProp FinitenessEstimates using hs'
  obtain ⟨d₁, d₂, hd₁, hd₂, hLeft11, hPosRight⟩ := hpos
  obtain ⟨f, hf, hfSpec⟩ := P.regular_mod_principal_after_base_change hM hGenericPair2 (FractionRing P.rootSubalgebra) hG₁ hreg hd₁ hLeft11
  obtain ⟨binaryEquiv, hSecondCoord, hPairInput2⟩ := P.dvd_nonzero_int_of_ne_zero hM hf
  refine ⟨8 * M ^ 2 * a₀.natAbs * (∏ G ∈ s, (denomOf G).natAbs) * binaryEquiv.natAbs, ?_, fun p hp hpNotDvd => ?_⟩
  · refine Nat.pos_of_ne_zero ?_
    simp only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, pow_eq_zero_iff', hM, false_and, Int.natAbs_eq_zero,
      ha₀, hSecondCoord, Finset.prod_eq_zero_iff, false_or, or_false, not_exists, not_and]
    exact fun G hG => hGProp G hG
  have hp0 : ¬p ∣ 8 * M ^ 2 := fun h => hpNotDvd (((h.mul_right _).mul_right _).mul_right _)
  have hpa : ¬p ∣ a₀.natAbs := fun h => hpNotDvd (((h.mul_left _).mul_right _).mul_right _)
  have hNotDvdG : ∀ G ∈ s, ¬p ∣ (denomOf G).natAbs := fun G hG h =>
    hpNotDvd (((h.trans (Finset.dvd_prod_of_mem (fun G => (denomOf G).natAbs) hG)).mul_left _).mul_right _)
  have hpf : ¬p ∣ binaryEquiv.natAbs := fun h => hpNotDvd (h.mul_left _)
  refine ⟨?_, fun k _ _ ω hω => ?_⟩
  · have := Fact.mk hp
    have : NeZero ((8 * M ^ 2 : ℕ) : ZMod p) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
    rw [Polynomial.map_cyclotomic_int]
    exact Polynomial.separable_cyclotomic _ _
  intro J
  let : Algebra P.rootSubalgebra k := (P.cyclotomicRootLift hM ω hω).toRingHom.toAlgebra
  have hAlgebraMapEq : algebraMap P.rootSubalgebra k P.adjoinedZeta = ω := P.cyclotomic_lift_adjoined_zeta hM ω hω
  let e := (P.tensorFiberEquiv ω hAlgebraMapEq).toRingEquiv
  have he : ∀ G, e ((1 : k) ⊗ₜ Ideal.Quotient.mk P.relationIdeal2 G) =
      Ideal.Quotient.mk J (MvPolynomial.map (Int.castRingHom k) G) := P.tensor_fiber_equiv_one_tmul_mk ω hAlgebraMapEq
  have hT : IsDomain (k ⊗[P.rootSubalgebra] P.differenceQuotient) := hdom k (by
    rw [eq_intCast, map_intCast]
    exact NormalThetaPresentation.int_cast_ne_zero_of_not_dvd_nat_abs hpa)
  have : Nontrivial (k ⊗[P.rootSubalgebra] P.differenceQuotient) := hT.toNontrivial
  have : IsDomain (MvPolynomial P.PresentationVariable2 k ⧸ P.specializedRelationIdeal k ω) := MulEquiv.isDomain _ e.symm.toMulEquiv
  refine ⟨(Ideal.Quotient.isDomain_iff_prime (P.specializedRelationIdeal k ω)).1 this, fun G hG hmem => ?_, ?_⟩
  · have h0 : e ((1 : k) ⊗ₜ Ideal.Quotient.mk P.relationIdeal2 G) = 0 := by
      rw [he]
      exact Ideal.Quotient.eq_zero_iff_mem.2 hmem
    exact nonZeroDivisors.ne_zero (FinitenessEstimates G hG k (NormalThetaPresentation.int_cast_ne_zero_of_not_dvd_nat_abs (hNotDvdG G hG)))
      (e.injective (h0.trans (map_zero e).symm))
  · obtain ⟨s₁, -, s₃⟩ := hfSpec k (P.isUnit_map_of_dvd_nonzero_int hPairInput2 (NormalThetaPresentation.int_cast_ne_zero_of_not_dvd_nat_abs hpf))
    refine regular_pair_of_smul_regular ?_ ?_ (P.positive_weight_pair_span_ne_top ω ⟨d₁, d₂, hd₁, hd₂, hLeft11, hPosRight⟩)
    · rw [← he]
      exact smul_regular_ring_equiv e s₁
    · have h := smul_regular_quotient_ring_equiv e _ s₃
      rwa [map_span_singleton_ring_equiv, he, he] at h

end ArithmeticCore.AbelianHeights2
