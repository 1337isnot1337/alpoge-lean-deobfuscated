/- Reading edition
Studies the primitive element of an imported model over a rational polynomial ring,
identifying its minimal polynomial, building a power basis of the generated field, and
showing the order it generates is primewise saturated.
-/

module
public import P.Arithmetic.A.AlgebraStructureOnModelGeneratedField

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12
open MvPolynomial ArithmeticCore.V.Vojta

namespace ModelDiscriminant

theorem exists_int_multiple_mvPolynomial {σ : Type} (p : MvPolynomial σ ℚ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ q : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) q = (N : MvPolynomial σ ℚ) * p := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    refine ⟨a.den, a.den_nz, monomial s a.num, ?_⟩
    have h : algebraMap ℤ ℚ a.num = (a.den : ℚ) * a := by
      rw [eq_intCast, mul_comm]; exact (Rat.mul_den_eq_num a).symm
    rw [map_monomial, h, ← C_mul_monomial, ← map_natCast (C : ℚ →+* MvPolynomial σ ℚ)]
  | add p q hp hq =>
    obtain ⟨N₁, hN₁, q₁, h₁⟩ := hp
    obtain ⟨N₂, hN₂, q₂, h₂⟩ := hq
    refine ⟨N₁ * N₂, mul_ne_zero hN₁ hN₂, (N₂ : MvPolynomial σ ℤ) * q₁ + (N₁ : MvPolynomial σ ℤ) * q₂, ?_⟩
    rw [map_add, map_mul, map_mul, h₁, h₂, map_natCast, map_natCast, Nat.cast_mul]
    ring

theorem exists_int_multiple_polynomial {σ : Type} (p : Polynomial (MvPolynomial σ ℚ)) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ q : Polynomial (MvPolynomial σ ℤ), q.map (map (algebraMap ℤ ℚ)) = (N : _) * p := by
  induction p using Polynomial.induction_on' with
  | monomial n a =>
    obtain ⟨N, hN, q, hq⟩ := exists_int_multiple_mvPolynomial a
    refine ⟨N, hN, Polynomial.monomial n q, ?_⟩
    rw [Polynomial.map_monomial, hq, ← Polynomial.C_mul_monomial, ← map_natCast Polynomial.C]
  | add p q hp hq =>
    obtain ⟨N₁, hN₁, q₁, h₁⟩ := hp
    obtain ⟨N₂, hN₂, q₂, h₂⟩ := hq
    refine ⟨N₁ * N₂, mul_ne_zero hN₁ hN₂, (N₂ : Polynomial (MvPolynomial σ ℤ)) * q₁ + (N₁ : _) * q₂, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, h₁, h₂, Polynomial.map_natCast,
      Polynomial.map_natCast, Nat.cast_mul]
    ring

end ModelDiscriminant

open ModelDiscriminant

variable {E : IndependentParameterField} {ι : Type} {w : ι → E.K} {g : ℕ}

namespace ImportedModel
variable (M : ImportedModel g w)

attribute [local instance] polyAlgebra5 fracAlgebra

def minimalRat : Polynomial (MvPolynomial (Fin M.dim) ℚ) := M.minimal.map (map (algebraMap ℤ ℚ))

theorem minimalRat_monic : M.minimalRat.Monic := M.minimal_monic.map _

theorem natDegree_minimalRat : M.minimalRat.natDegree = M.minimal.natDegree :=
  M.minimal_monic.natDegree_map _

theorem coe_aeval_map_eq_eval2 (q : Polynomial (MvPolynomial (Fin M.dim) ℤ)) (x : gen w) :
    ((Polynomial.aeval x (q.map (map (algebraMap ℤ ℚ))) : gen w) : E.K) =
      q.eval₂ (aeval (R := ℤ) M.baseValues2).toRingHom (x : E.K) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have h := Polynomial.hom_eval₂ q ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)).comp
    (map (algebraMap ℤ ℚ))) (gen w).val.toRingHom x
  have hc : (gen w).val.toRingHom.comp ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)).comp
      (map (algebraMap ℤ ℚ))) = (aeval (R := ℤ) M.baseValues2).toRingHom := RingHom.ext fun p => by
    show ((algebraMap _ (gen w) (map (algebraMap ℤ ℚ) p) : gen w) : E.K) = _
    rw [coe_algebra_map_eq_aeval, aeval_map_algebraMap]
    rfl
  rw [hc] at h
  exact h

theorem aeval_prim_eq_zero_iff_dvd (q : Polynomial (MvPolynomial (Fin M.dim) ℤ)) :
    Polynomial.aeval M.primElem (q.map (map (algebraMap ℤ ℚ))) = 0 ↔ M.minimal ∣ q := by
  rw [← M.minimal_dvd, eval_mem_ker_iff]
  change _ ↔ Polynomial.eval₂ _ M.primValue q = 0
  rw [← prim_elem_coe, ← coe_aeval_map_eq_eval2]
  exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.val_injective h⟩

theorem aeval_minimalRat_eq_zero : Polynomial.aeval M.primElem M.minimalRat = 0 := (M.aeval_prim_eq_zero_iff_dvd _).mpr dvd_rfl

theorem isIntegral_prim : IsIntegral (MvPolynomial (Fin M.dim) ℚ) M.primElem :=
  ⟨M.minimalRat, M.minimalRat_monic, M.aeval_minimalRat_eq_zero⟩

theorem minpoly_prim_eq_minimalRat : minpoly (MvPolynomial (Fin M.dim) ℚ) M.primElem = M.minimalRat := by
  refine Polynomial.eq_of_monic_of_associated (minpoly.monic M.isIntegral_prim) M.minimalRat_monic
    (associated_of_dvd_dvd (minpoly.isIntegrallyClosed_dvd M.isIntegral_prim M.aeval_minimalRat_eq_zero) ?_)
  obtain ⟨N, hN, q, hq⟩ := exists_int_multiple_polynomial (minpoly (MvPolynomial (Fin M.dim) ℚ) M.primElem)
  have hAevalZero : Polynomial.aeval M.primElem (q.map (map (algebraMap ℤ ℚ))) = 0 := by
    rw [hq, map_mul, minpoly.aeval, mul_zero]
  obtain ⟨r, hr⟩ := (M.aeval_prim_eq_zero_iff_dvd q).mp hAevalZero
  have hunit : IsUnit ((N : Polynomial (MvPolynomial (Fin M.dim) ℚ))) := by
    have h := ((isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hN : (N : ℚ) ≠ 0)).map
      (MvPolynomial.C : ℚ →+* MvPolynomial (Fin M.dim) ℚ)).map
      (Polynomial.C : MvPolynomial (Fin M.dim) ℚ →+* Polynomial (MvPolynomial (Fin M.dim) ℚ))
    simpa only [map_natCast] using h
  obtain ⟨u, hu⟩ := hunit
  refine ⟨↑u⁻¹ * r.map (map (algebraMap ℤ ℚ)), ?_⟩
  rw [← mul_assoc, mul_comm M.minimalRat, mul_assoc, minimalRat, ← Polynomial.map_mul, ← hr, hq, ← mul_assoc,
    ← hu, Units.inv_mul, one_mul]

theorem aeval_base_eq (p : MvPolynomial (Fin M.dim) ℤ) :
    aeval w (aeval (R := ℤ) M.base p) = aeval (R := ℤ) M.baseValues2 p := by
  rw [← AlgHom.comp_apply, comp_aeval]; rfl

theorem aeval_eval2_eq (q : Polynomial (MvPolynomial (Fin M.dim) ℤ)) (u : MvPolynomial ι ℤ) :
    aeval w (q.eval₂ (aeval (R := ℤ) M.base).toRingHom u) =
      q.eval₂ (aeval (R := ℤ) M.baseValues2).toRingHom (aeval w u) := by
  have h1 : (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] E.K).toRingHom.comp (aeval (R := ℤ) M.base).toRingHom =
      (aeval (R := ℤ) M.baseValues2).toRingHom := RingHom.ext M.aeval_base_eq
  have h2 := Polynomial.hom_eval₂ q (aeval (R := ℤ) M.base).toRingHom
    (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] E.K).toRingHom u
  rw [h1] at h2
  exact h2

theorem den_mul_coord_eq_aeval_num (l : ι) :
    algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w) (map (algebraMap ℤ ℚ) M.den) * genElem w l =
      Polynomial.aeval M.primElem ((M.num l).map (map (algebraMap ℤ ℚ))) := by
  apply Subtype.val_injective
  have h := M.den_mul l
  rw [differenceChartEquations, RingHom.mem_ker, map_sub, map_mul, aeval_X] at h
  change aeval w (aeval (R := ℤ) M.base M.den) * w l -
    aeval w ((M.num l).eval₂ (aeval (R := ℤ) M.base).toRingHom M.prim) = 0 at h
  rw [aeval_base_eq, aeval_eval2_eq, sub_eq_zero] at h
  rw [IntermediateField.coe_mul, coe_algebra_map_eq_aeval, aeval_map_algebraMap, coe_aeval_map_eq_eval2, prim_elem_coe]
  exact h

theorem adjoin_prim_eq_top : Algebra.adjoin (FractionRing (MvPolynomial (Fin M.dim) ℚ)) {M.primElem} = ⊤ := by
  have hint : IsIntegral (FractionRing (MvPolynomial (Fin M.dim) ℚ)) M.primElem := M.isIntegral_prim.tower_top
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, eq_top_iff]
  intro x _
  let S := IntermediateField.adjoin (FractionRing (MvPolynomial (Fin M.dim) ℚ)) {M.primElem}
  let T : IntermediateField ℚ (gen w) := S.toSubfield.toIntermediateField fun q => by
    rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q
  have hAevalMem : ∀ p : Polynomial (MvPolynomial (Fin M.dim) ℚ), Polynomial.aeval M.primElem p ∈ T := fun p => by
    show _ ∈ S
    rw [← Polynomial.aeval_map_algebraMap (FractionRing (MvPolynomial (Fin M.dim) ℚ))]
    exact IntermediateField.algebra_adjoin_le_adjoin _ _ (Polynomial.aeval_mem_adjoin_singleton _ _)
  have hw : ∀ l, genElem w l ∈ T := fun l => by
    have hd : algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w) (map (algebraMap ℤ ℚ) M.den) ≠ 0 := by
      rw [Ne, ← map_zero (algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)), M.poly_algebraMap_injective.eq_iff,
        ← map_zero (map (algebraMap ℤ ℚ) : MvPolynomial (Fin M.dim) ℤ →+* _),
        (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int).eq_iff]
      exact M.den_ne_zero
    have hm : genElem w l = Polynomial.aeval M.primElem ((M.num l).map (map (algebraMap ℤ ℚ))) /
        algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w) (map (algebraMap ℤ ℚ) M.den) := by
      rw [eq_div_iff hd, mul_comm, M.den_mul_coord_eq_aeval_num]
    rw [hm]
    refine div_mem (hAevalMem _) ?_
    show _ ∈ S
    rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ))
      (gen w)]
    exact IntermediateField.algebraMap_mem _ _
  have hle : gen w ≤ T.map (gen w).val :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨l, rfl⟩; exact ⟨genElem w l, hw l, rfl⟩)
  obtain ⟨y, hy, hyx⟩ := hle x.2
  have : y = x := Subtype.val_injective hyx
  show x ∈ S
  exact this ▸ hy

def powerBasis3 : PowerBasis (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) :=
  PowerBasis.ofAdjoinEqTop M.isIntegral_prim.tower_top M.adjoin_prim_eq_top

theorem powerBasis_gen2 : M.powerBasis3.gen = M.primElem := PowerBasis.ofAdjoinEqTop_gen _ _

instance instFiniteDimensionalFractionRingGen : FiniteDimensional (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) :=
  M.powerBasis3.finite

theorem powerBasis_dim2 : M.powerBasis3.dim = M.minimal.natDegree := by
  rw [← PowerBasis.natDegree_minpoly, powerBasis_gen2,
    minpoly.isIntegrallyClosed_eq_field_fractions' _ M.isIntegral_prim, minpoly_prim_eq_minimalRat,
    Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _), natDegree_minimalRat]

def order : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w) := Algebra.adjoin _ {M.primElem}

theorem order_eq_span_powerBasis : Subalgebra.toSubmodule M.order =
    Submodule.span (MvPolynomial (Fin M.dim) ℚ) (Set.range M.powerBasis3.basis) := by
  apply le_antisymm
  · intro x hx
    rw [Subalgebra.mem_toSubmodule, order, Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨p, rfl⟩ := hx
    have hpos : 0 < M.minimalRat.natDegree := by
      rw [← M.minpoly_prim_eq_minimalRat]; exact minpoly.natDegree_pos M.isIntegral_prim
    have hne1 : M.minimalRat ≠ 1 := fun h => by rw [h, Polynomial.natDegree_one] at hpos; exact lt_irrefl _ hpos
    have hlt := Polynomial.natDegree_modByMonic_lt p M.minimalRat_monic hne1
    rw [natDegree_minimalRat, ← powerBasis_dim2] at hlt
    show Polynomial.aeval M.primElem p ∈ _
    rw [← Polynomial.aeval_modByMonic_eq_self_of_root M.aeval_minimalRat_eq_zero, Polynomial.aeval_eq_sum_range' hlt]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨i, Finset.mem_range.mp hi⟩, ?_⟩)
    rw [PowerBasis.coe_basis, powerBasis_gen2]
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [PowerBasis.coe_basis, powerBasis_gen2]
    exact Subalgebra.pow_mem M.order (Algebra.subset_adjoin (Set.mem_singleton _)) (i : ℕ)

theorem linear_independent_basis_over_polynomials : LinearIndependent (MvPolynomial (Fin M.dim) ℚ) M.powerBasis3.basis :=
  M.powerBasis3.basis.linearIndependent.restrict_scalars (fun a b h => IsFractionRing.injective
    (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ))
      (by simpa only [Algebra.algebraMap_eq_smul_one] using h))

end ImportedModel

namespace ModelDiscriminant

theorem exists_of_local_prime_membership {A F : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] [Field F]
    [Algebra A F] [IsFractionRing A F] (c : F)
    (h : ∀ π : A, Prime π → ∃ a : A, ¬π ∣ a ∧ ∃ r, algebraMap A F r = algebraMap A F a * c) :
    ∃ r, algebraMap A F r = c := by
  obtain ⟨u, v, huv, rfl⟩ := IsFractionRing.exists_reduced_fraction A c
  by_cases hWitness : IsUnit (v : A)
  · obtain ⟨t, ht⟩ := hWitness
    refine ⟨u * ↑t⁻¹, (IsLocalization.mk'_eq_iff_eq_mul.mpr ?_).symm⟩
    rw [← map_mul, mul_assoc, ← ht, Units.inv_mul, mul_one]
  · exfalso
    obtain ⟨π, hπ, hPiDvd⟩ := WfDvdMonoid.exists_irreducible_factor hWitness (nonZeroDivisors.coe_ne_zero v)
    have hπ' := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ
    obtain ⟨a, ha, r, hr⟩ := h π hπ'
    have hrv : r * v = a * u := IsFractionRing.injective A F (by
      rw [map_mul, map_mul, hr, mul_assoc, IsLocalization.mk'_spec])
    have hdvd : π ∣ a * u := hrv ▸ dvd_mul_of_dvd_right hPiDvd r
    rcases hπ'.dvd_or_dvd hdvd with h1 | h1
    · exact ha h1
    · exact hπ'.not_isUnit (huv h1 hPiDvd)

end ModelDiscriminant

namespace ImportedModel
variable (M : ImportedModel g w)
attribute [local instance] polyAlgebra5 fracAlgebra

theorem order_primewise_saturated : ProofSteps (Subalgebra.toSubmodule M.order) := by
  intro x hx
  have hc : ∀ i, ∃ r, algebraMap (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ)) r =
      M.powerBasis3.basis.repr x i := fun i => by
    refine exists_of_local_prime_membership _ fun π hπ => ?_
    obtain ⟨a, ha, hax⟩ := hx π hπ
    refine ⟨a, ha, ?_⟩
    rw [order_eq_span_powerBasis, Submodule.mem_span_range_iff_exists_fun] at hax
    obtain ⟨c, hc⟩ := hax
    refine ⟨c i, ?_⟩
    have h1 := congrArg (fun y => M.powerBasis3.basis.repr y i) hc
    simp only [← algebraMap_smul (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (c _), ← algebraMap_smul
      (FractionRing (MvPolynomial (Fin M.dim) ℚ)) a, map_smul, Module.Basis.repr_sum_self] at h1
    simpa [Algebra.smul_def] using h1
  choose r hr using hc
  rw [← M.powerBasis3.basis.sum_repr x, order_eq_span_powerBasis]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← hr i, algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end ImportedModel
end ArithmeticCore.Specialization12
