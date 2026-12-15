/- Reading edition
Expresses the discriminant of the power basis of a primitive element as a signed resultant
of its minimal polynomial and derivative, shows it is nonzero, and that it multiplies
integral elements into the order.
-/

module
public import P.Arithmetic.P.PrimitiveElementOrderOfImportedModel

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12
open MvPolynomial ArithmeticCore.V.Vojta

namespace ModelDiscriminant

theorem prod_embeddings_eq_prod_roots {F L E : Type} [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E]
    [IsAlgClosed E] [FiniteDimensional F L] [Algebra.IsSeparable F L] (pb : PowerBasis F L) (h : E → E) :
    ∏ σ : L →ₐ[F] E, h (σ pb.gen) = (((minpoly F pb.gen).aroots E).map h).prod := by
  classical
  have hNodup : ((minpoly F pb.gen).aroots E).Nodup :=
    Polynomial.nodup_roots (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable F pb.gen))
  have hProdRoots : (((minpoly F pb.gen).aroots E).map h).prod = ∏ y ∈ ((minpoly F pb.gen).aroots E).toFinset, h y := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hNodup.dedup]
  rw [hProdRoots, Finset.prod_subtype ((minpoly F pb.gen).aroots E).toFinset (p := fun y => y ∈ (minpoly F pb.gen).aroots E)
      (fun y => Multiset.mem_toFinset) h]
  exact Fintype.prod_equiv pb.liftEquiv' _ _ fun σ => rfl

theorem norm_aeval_derivative_eq_resultant {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [Algebra.IsSeparable F L] (pb : PowerBasis F L) :
    Algebra.norm F (Polynomial.aeval pb.gen (minpoly F pb.gen).derivative) =
      (minpoly F pb.gen).resultant (minpoly F pb.gen).derivative pb.dim (pb.dim - 1) := by
  let E := AlgebraicClosure F
  apply (algebraMap F E).injective
  have hMonicMap := (minpoly.monic pb.isIntegral_gen).map (algebraMap F E)
  have hDegree : ((minpoly F pb.gen).map (algebraMap F E)).natDegree = pb.dim := by
    rw [(minpoly.monic pb.isIntegral_gen).natDegree_map, pb.natDegree_minpoly]
  have hDerivDeg : ((minpoly F pb.gen).map (algebraMap F E)).derivative.natDegree ≤ pb.dim - 1 := by
    rw [← hDegree]; exact Polynomial.natDegree_derivative_le _
  rw [Algebra.norm_eq_prod_embeddings F E, ← Polynomial.resultant_map_map, ← Polynomial.derivative_map, ← hDegree,
    Polynomial.resultant_eq_prod_eval _ _ _ (hDegree ▸ hDerivDeg) (IsAlgClosed.splits _), hMonicMap.leadingCoeff, one_pow,
    one_mul, ← prod_embeddings_eq_prod_roots pb]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [← Polynomial.aeval_algHom_apply, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]

end ModelDiscriminant

open ModelDiscriminant

variable {E : IndependentParameterField} {ι : Type} {w : ι → E.K} {g : ℕ}

namespace ImportedModel
variable (M : ImportedModel g w)

attribute [local instance] polyAlgebra5 fracAlgebra

def minimalResultant : MvPolynomial (Fin M.dim) ℤ :=
  M.minimal.resultant (Polynomial.derivative M.minimal) M.minimal.natDegree (M.minimal.natDegree - 1)

theorem minpoly_gen_eq_map_minimal : minpoly (FractionRing (MvPolynomial (Fin M.dim) ℚ)) M.powerBasis3.gen =
    M.minimal.map ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ))).comp
      (map (algebraMap ℤ ℚ))) := by
  rw [powerBasis_gen2, minpoly.isIntegrallyClosed_eq_field_fractions' _ M.isIntegral_prim, minpoly_prim_eq_minimalRat,
    minimalRat, Polynomial.map_map]

theorem discr_power_basis_eq_signed_resultant : Algebra.discr (FractionRing (MvPolynomial (Fin M.dim) ℚ)) M.powerBasis3.basis =
    (-1) ^ (Module.finrank (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) *
      (Module.finrank (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) - 1) / 2) *
      algebraMap (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ))
        (map (algebraMap ℤ ℚ) M.minimalResultant) := by
  rw [Algebra.discr_powerBasis_eq_norm, norm_aeval_derivative_eq_resultant, minpoly_gen_eq_map_minimal,
    Polynomial.derivative_map, Polynomial.resultant_map_map, powerBasis_dim2]
  rfl

theorem minimal_resultant_ne_zero : M.minimalResultant ≠ 0 := by
  intro h
  have h1 := Algebra.discr_not_zero_of_basis (FractionRing (MvPolynomial (Fin M.dim) ℚ)) M.powerBasis3.basis
  rw [discr_power_basis_eq_signed_resultant, h, map_zero, map_zero, mul_zero] at h1
  exact h1 rfl

theorem discr_smul_mem_order {x : gen w} (hx : IsIntegral (MvPolynomial (Fin M.dim) ℚ) x) :
    map (algebraMap ℤ ℚ) M.minimalResultant • x ∈ M.order := by
  have h := Algebra.discr_mul_isIntegral_mem_adjoin (FractionRing (MvPolynomial (Fin M.dim) ℚ))
    (R := MvPolynomial (Fin M.dim) ℚ) (B := M.powerBasis3) (by rw [powerBasis_gen2]; exact M.isIntegral_prim) hx
  rw [powerBasis_gen2] at h
  set e := Module.finrank (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) *
    (Module.finrank (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) - 1) / 2
  have key : map (algebraMap ℤ ℚ) M.minimalResultant • x = ((-1) ^ e : MvPolynomial (Fin M.dim) ℚ) •
      (Algebra.discr (FractionRing (MvPolynomial (Fin M.dim) ℚ)) M.powerBasis3.basis • x) := by
    rw [discr_power_basis_eq_signed_resultant]
    simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply (MvPolynomial (Fin M.dim) ℚ)
      (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w), map_mul, map_pow, map_neg, map_one]
    have h2 : ((-1 : gen w) ^ e) * ((-1) ^ e) = 1 := by rw [← mul_pow]; simp
    rw [← mul_assoc, ← mul_assoc, h2, one_mul]
  rw [key]
  exact Subalgebra.smul_mem _ h _

end ImportedModel
end ArithmeticCore.Specialization12
