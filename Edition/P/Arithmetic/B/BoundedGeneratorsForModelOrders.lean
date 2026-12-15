/- Reading edition
Defines when an order is spanned by boundedly many graded elements, shows this persists
under radical multiplier enlargement, bounds the discriminant degree, and compares
integrality over base and coordinate subalgebras.
-/

module
public import P.Arithmetic.S.SizeBoundsForModelGenerators

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12
open MvPolynomial ArithmeticCore.V.Vojta ModelDiscriminant

variable {E : IndependentParameterField} {ι : Type} {w : ι → E.K} {g : ℕ}

namespace ImportedModel
variable (M : ImportedModel g w)

attribute [local instance] polyAlgebra5 fracAlgebra

def hasBoundedGenerators (m : ℕ) (O : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w)) : Prop :=
  ∃ z : Fin m → gen w, Subalgebra.toSubmodule O = Submodule.span (MvPolynomial (Fin M.dim) ℚ) (Set.range z) ∧
    M.baseParameterField.StructuralData m fun i => (z i : E.K)

theorem hasBoundedGenerators_multiplier (G : ℕ → ℕ) (growth9 : BoundedRadicalMultiplierGenerators G) {m : ℕ} (hm : Bounded2 m M.minimalResultant)
    {O O' : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w)} (hO : M.hasBoundedGenerators m O) (hOrderLe3 : M.order ≤ O)
    (hOEq3 : (O' : Set (gen w)) = multiplierSet (principalRadical O (map (algebraMap ℤ ℚ) M.minimalResultant))) :
    M.hasBoundedGenerators (G m) O' := by
  obtain ⟨z, hz, hzSpan⟩ := hO
  let subringImage : Subring E.K := O.toSubring.map (gen w).val.toRingHom
  have hCoeImage : (subringImage : Set E.K) = Subtype.val '' (O : Set (gen w)) := Subring.coe_map _ _
  have hCoeSpan : (subringImage : Set E.K) = Submodule.span (rationalAdjoin M.baseValues2) (Set.range fun i => (z i : E.K)) := by
    rw [hCoeImage, M.span_coe_eq_image z, ← hz]
    rfl
  have hint : ∀ x ∈ gen (Sum.elim M.baseValues2 fun i => (z i : E.K)), IsIntegral (rationalAdjoin M.baseValues2) x →
      aeval (R := ℤ) M.baseValues2 M.minimalResultant * x ∈ subringImage := by
    intro x hx hxi
    have hle : gen (Sum.elim M.baseValues2 fun i => (z i : E.K)) ≤ gen w := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨k | i, rfl⟩
      · rw [Sum.elim_inl, ← base_elem_coe]; exact (M.baseValuesInGen k).2
      · exact (z i).2
    let xl : gen w := ⟨x, hle hx⟩
    have hmem : map (algebraMap ℤ ℚ) M.minimalResultant • xl ∈ O := hOrderLe3 (M.discr_smul_mem_order (M.is_integral_of_coe (x := xl) hxi))
    rw [← SetLike.mem_coe, hCoeImage]
    refine ⟨_, hmem, ?_⟩
    rw [Algebra.smul_def, IntermediateField.coe_mul, coe_algebra_map_eq_aeval, aeval_map_algebraMap]
  obtain ⟨z₁, hz1Mem, hz'⟩ := growth9 M.baseParameterField m (fun i => (z i : E.K)) M.minimalResultant subringImage hzSpan hm M.minimal_resultant_ne_zero hCoeSpan hint
  let z' : Fin (G m) → E.K := z₁
  have hSpanEq : (Submodule.span (rationalAdjoin M.baseValues2) (Set.range z') : Set E.K) = Subtype.val '' (O' : Set (gen w)) := by
    rw [hOEq3, ← M.multipliers_of_root_closure O M.minimalResultant M.minimal_resultant_ne_zero]
    exact hz'
  have hex : ∀ i, ∃ y ∈ O', (y : E.K) = z' i := fun i => by
    have : z' i ∈ Submodule.span (rationalAdjoin M.baseValues2) (Set.range z') := Submodule.subset_span (Set.mem_range_self i)
    rw [← SetLike.mem_coe, hSpanEq] at this
    exact this
  choose zLift hz4 hSmall18 using hex
  have hFunEq : (fun i => (zLift i : E.K)) = z' := funext hSmall18
  refine ⟨zLift, ?_, hFunEq ▸ (hz1Mem : M.baseParameterField.StructuralData (G m) z')⟩
  apply SetLike.coe_injective
  apply Set.image_injective.mpr Subtype.val_injective
  rw [Subalgebra.coe_toSubmodule, ← hSpanEq, ← M.span_coe_eq_image zLift, hFunEq]

theorem hasBoundedGenerators_order (G : ℕ → ℕ) (hR : Size2.QuotientClosure G) {m : ℕ} (hdim : M.dim ≤ m)
    (hDegLe47 : M.minimal.natDegree ≤ m) (hsize : G (2 * g + 1) ≤ m) : M.hasBoundedGenerators m M.order := by
  have hpos : 0 < M.powerBasis3.dim := M.powerBasis3.dim_pos
  have hDimLeM : M.powerBasis3.dim ≤ m := M.powerBasis_dim2 ▸ hDegLe47
  have hDimLeG : M.powerBasis3.dim ≤ g := M.powerBasis_dim2 ▸ M.size.2.2.2.2.2.1.1
  let z : Fin m → gen w := fun i => M.powerBasis3.basis ⟨i % M.powerBasis3.dim, Nat.mod_lt _ hpos⟩
  refine ⟨z, ?_, ?_, ?_, fun i => ?_⟩
  · rw [order_eq_span_powerBasis]
    congr 1
    apply Set.Subset.antisymm
    · rintro _ ⟨j, rfl⟩
      exact ⟨⟨j, by omega⟩, by simp only [z, Nat.mod_eq_of_lt j.2]⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, rfl⟩
  · show Fintype.card (Fin M.dim) ≤ m
    rw [Fintype.card_fin]; exact hdim
  · show Fintype.card (Fin m) ≤ m
    rw [Fintype.card_fin]
  · have hcoe : (z i : E.K) = M.primValue ^ (i % M.powerBasis3.dim) := by
      simp only [z, PowerBasis.coe_basis, powerBasis_gen2, IntermediateField.coe_pow, prim_elem_coe]
    have hi : i % M.powerBasis3.dim ≤ 2 * g + 1 := by
      have := Nat.mod_lt (i : ℕ) hpos; omega
    have h := alg_of_size_mono hsize (M.alg_of_size_prim_pow G hR hi)
    rw [← hcoe] at h
    exact h

theorem totalDegree_discriminant_le2 : (map (algebraMap ℤ ℚ) M.minimalResultant).totalDegree ≤ 8 * g ^ 2 :=
  (Finset.sup_mono (support_map_subset _ _)).trans M.bounded_discriminant.1

theorem rationalAdjoin_base_le : rationalAdjoin M.baseValues2 ≤ rationalAdjoin w := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨k, rfl⟩
  show M.baseValues2 k ∈ Algebra.adjoin ℚ (Set.range w)
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨map (algebraMap ℤ ℚ) (M.base k), by
    show aeval w (map (algebraMap ℤ ℚ) (M.base k)) = M.baseValues2 k
    rw [aeval_map_algebraMap]; rfl⟩

theorem isIntegral_of_base_isIntegral {x : E.K} (hx : IsIntegral (rationalAdjoin M.baseValues2) x) :
    IsIntegral (rationalAdjoin w) x := by
  simpa using IsIntegral.map_of_comp_eq (Subalgebra.inclusion M.rationalAdjoin_base_le).toRingHom (RingHom.id E.K)
    (RingHom.ext fun _ => rfl) hx

theorem isIntegral_coord (l : ι) : IsIntegral (rationalAdjoin M.baseValues2) (w l) := by
  have h1 : IsIntegral (rationalAdjoin M.baseValues2) ((M.lead : E.K) * w l) := by
    refine ⟨(M.eqn l).map ((M.baseAevalEquiv : MvPolynomial (Fin M.dim) ℚ →+* rationalAdjoin M.baseValues2).comp
      (map (algebraMap ℤ ℚ))), (M.monic2 l).map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hc : (algebraMap (rationalAdjoin M.baseValues2) E.K).comp ((M.baseAevalEquiv : MvPolynomial (Fin M.dim) ℚ →+*
        rationalAdjoin M.baseValues2).comp (map (algebraMap ℤ ℚ))) = (aeval (R := ℤ) M.baseValues2).toRingHom :=
      RingHom.ext fun p => by
        show ((M.baseAevalEquiv (map (algebraMap ℤ ℚ) p) : rationalAdjoin M.baseValues2) : E.K) = aeval M.baseValues2 p
        rw [rat_func_equiv_apply, aeval_map_algebraMap]
    rw [hc]
    have := (M.eval_mem_ker_iff (M.eqn l) _).mp (M.eqnEval l)
    simpa [nsmul_eq_mul] using this
  have h3 := (isIntegral_algebraMap (R := rationalAdjoin M.baseValues2) (A := E.K)
    (x := algebraMap ℚ (rationalAdjoin M.baseValues2) ((M.lead : ℚ)⁻¹))).mul h1
  have hLeadNeZero : (M.lead : E.K) ≠ 0 := by exact_mod_cast M.lead_pos.ne'
  have heq : algebraMap (rationalAdjoin M.baseValues2) E.K (algebraMap ℚ (rationalAdjoin M.baseValues2) ((M.lead : ℚ)⁻¹)) *
      ((M.lead : E.K) * w l) = w l := by
    rw [← IsScalarTower.algebraMap_apply, map_inv₀, map_natCast, ← mul_assoc, inv_mul_cancel₀ hLeadNeZero, one_mul]
  rwa [heq] at h3

theorem isIntegral_base_of_coords {x : E.K} (hx : IsIntegral (rationalAdjoin w) x) :
    IsIntegral (rationalAdjoin M.baseValues2) x := by
  let T : Subalgebra (rationalAdjoin M.baseValues2) E.K := Algebra.adjoin (rationalAdjoin M.baseValues2) (Set.range w)
  have : Algebra.IsIntegral (rationalAdjoin M.baseValues2) T :=
    Algebra.IsIntegral.adjoin (by rintro _ ⟨l, rfl⟩; exact M.isIntegral_coord l)
  have hle : ∀ a ∈ rationalAdjoin w, a ∈ T := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | algebraMap q =>
      rw [IsScalarTower.algebraMap_apply ℚ (rationalAdjoin M.baseValues2) E.K]
      exact T.algebraMap_mem _
    | add x y _ _ hx hy => exact T.add_mem hx hy
    | mul x y _ _ hx hy => exact T.mul_mem hx hy
  let φ : rationalAdjoin w →+* T :=
    { toFun := fun a => ⟨a, hle a a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  have hxIntegral : IsIntegral T x := IsIntegral.map_of_comp_eq φ (RingHom.id E.K) (RingHom.ext fun _ => rfl) hx
  exact isIntegral_trans x hxIntegral

end ImportedModel
end ArithmeticCore.Specialization12
