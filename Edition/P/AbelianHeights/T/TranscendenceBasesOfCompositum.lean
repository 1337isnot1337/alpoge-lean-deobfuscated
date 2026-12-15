/- Reading edition
Proves monomials in algebraically independent elements are linearly independent and uses
basis images to show transcendence bases of two disjoint fields concatenate to one for
their compositum.
-/

module
public import P.AbelianHeights.C.CompositumIndependenceStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open Dual
open scoped NNReal

namespace BoundedDifferentials

theorem linear_independent_monomials {R A ι : Type} [CommRing R] [CommRing A] [Algebra R A] {z : ι → A}
    (hz : AlgebraicIndependent R z) :
    LinearIndependent R fun d : ι →₀ ℕ => ∏ i ∈ d.support, z i ^ d i := by
  have h := (MvPolynomial.basisMonomials ι R).linearIndependent.map' (MvPolynomial.aeval z).toLinearMap
    (LinearMap.ker_eq_bot.2 hz)
  convert h using 1
  funext d
  simp [MvPolynomial.aeval_monomial, Finsupp.prod]

variable {F Ω : Type} [Field F] [Algebra AlgebraicNumbers3 F] [Field Ω] [Algebra AlgebraicNumbers3 Ω]

theorem algebraic_independent_comp_of_linear_indep (f : F →ₐ[AlgebraicNumbers3] Ω) (L' : IntermediateField AlgebraicNumbers3 Ω)
    (hf : ∀ (n : ℕ) (x : Fin n → F), LinearIndependent AlgebraicNumbers3 x → LinearIndependent L' (f ∘ x))
    (A : Subalgebra AlgebraicNumbers3 Ω) (hA : ∀ a ∈ A, a ∈ L') {ι : Type} {z : ι → F}
    (hz : AlgebraicIndependent AlgebraicNumbers3 z) : AlgebraicIndependent A (f ∘ z) := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  have hmono := linear_independent_monomials hz
  have hL : LinearIndependent L' (f ∘ fun d : ι →₀ ℕ => ∏ i ∈ d.support, z i ^ d i) := by
    rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    have := hf s.card ((fun d : ι →₀ ℕ => ∏ i ∈ d.support, z i ^ d i) ∘ Subtype.val ∘ s.equivFin.symm)
      (hmono.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective))
    exact (linearIndependent_equiv s.equivFin.symm).1 this
  rw [linearIndependent_iff'] at hL
  have hsum : ∑ d ∈ p.support, (⟨(p.coeff d : Ω), hA _ (p.coeff d).2⟩ : L') •
      (f ∘ fun d : ι →₀ ℕ => ∏ i ∈ d.support, z i ^ d i) d = 0 := by
    rw [← hp, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [Algebra.smul_def, map_prod, map_pow]
  refine MvPolynomial.ext _ _ fun d => ?_
  rw [MvPolynomial.coeff_zero]
  by_cases hd : d ∈ p.support
  · have h0 := congrArg Subtype.val (hL p.support _ hsum d hd)
    exact Subtype.ext h0
  · exact MvPolynomial.notMem_support_iff.1 hd

theorem is_integral_map_of_finite_adjoin {g : ℕ} (a : F →ₐ[AlgebraicNumbers3] Ω) (T : Fin g → F) (K0 : IntermediateField AlgebraicNumbers3 Ω)
    (hT : ∀ k, a (T k) ∈ K0) [FiniteDimensional (IntermediateField.adjoin AlgebraicNumbers3 (Set.range T)) F] (m : F) :
    IsIntegral K0 (a m) := by
  have hM : ∀ y ∈ IntermediateField.adjoin AlgebraicNumbers3 (Set.range T), a y ∈ K0 := by
    have hle : IntermediateField.adjoin AlgebraicNumbers3 (Set.range T) ≤ K0.comap a := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨k, rfl⟩
      exact hT k
    exact fun y hy => hle hy
  let ρ : IntermediateField.adjoin AlgebraicNumbers3 (Set.range T) →+* K0 :=
    { toFun := fun y => ⟨a (y : F), hM y y.2⟩
      map_one' := Subtype.ext (map_one a)
      map_mul' := fun y y' => Subtype.ext (map_mul a (y : F) y')
      map_zero' := Subtype.ext (map_zero a)
      map_add' := fun y y' => Subtype.ext (map_add a (y : F) y') }
  exact IsIntegral.map_of_comp_eq ρ (a : F →+* Ω) (RingHom.ext fun y => rfl) (IsIntegral.of_finite _ m)

theorem mem_of_basis_images_mem {g : ℕ} {ι : Type} [Fintype ι] (a : F →ₐ[AlgebraicNumbers3] Ω) (T : Fin g → F)
    (K0 : IntermediateField AlgebraicNumbers3 Ω) (hT : ∀ k, a (T k) ∈ K0)
    (β : Module.Basis ι (IntermediateField.adjoin AlgebraicNumbers3 (Set.range T)) F) (X : IntermediateField K0 Ω)
    (hX : ∀ k, a (β k) ∈ X) (m : F) : a m ∈ X := by
  have hle : IntermediateField.adjoin AlgebraicNumbers3 (Set.range T) ≤ K0.comap a := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨k, rfl⟩
    exact hT k
  rw [← β.sum_repr m, map_sum]
  refine sum_mem fun k _ => ?_
  rw [Algebra.smul_def, map_mul]
  exact mul_mem (IntermediateField.algebraMap_mem X ⟨_, hle (β.repr m k).2⟩) (hX k)

public theorem append_algIndep_of_compositum : AppendIndependentCompositum := by
  intro F E Ω _ _ _ _ _ _ a b g g' T T' hIndep hT hT'
  classical
  obtain ⟨_, hind, htop⟩ := hIndep
  have hb : AlgebraicIndependent AlgebraicNumbers3 (b ∘ T') := hT'.1.map' (b : E →+* Ω).injective
  have hL : ∀ (n : ℕ) (x : Fin n → F), LinearIndependent AlgebraicNumbers3 x → LinearIndependent b.fieldRange (a ∘ x) := by
    intro n x hx
    letI : Algebra E Ω := (b : E →+* Ω).toAlgebra
    have hq : (algebraMap AlgebraicNumbers3 F).toAlgebra = ‹Algebra AlgebraicNumbers3 F› := Algebra.algebra_ext _ _ fun _ => rfl
    have h := hind n x (by rw [hq]; exact hx)
    rw [Fintype.linearIndependent_iff] at h ⊢
    intro l hl i
    choose e he using fun j => AlgHom.mem_fieldRange.1 (l j).2
    have h0 := h e (by
      simp only [Function.comp_apply, Algebra.smul_def, RingHom.algebraMap_toAlgebra] at hl ⊢
      simpa [he] using hl)
    exact Subtype.ext (by simp [← he i, h0 i])
  have ha : AlgebraicIndependent (Algebra.adjoin AlgebraicNumbers3 (Set.range (b ∘ T'))) (a ∘ T) :=
    algebraic_independent_comp_of_linear_indep a b.fieldRange hL _
      (fun y hy => Algebra.adjoin_le (S := b.fieldRange.toSubalgebra)
        (by rintro _ ⟨i, rfl⟩; exact AlgHom.mem_fieldRange.2 ⟨T' i, rfl⟩) hy) hT.1
  have happ : Fin.append (a ∘ T) (b ∘ T') = Sum.elim (a ∘ T) (b ∘ T') ∘ finSumFinEquiv.symm := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  have hAppendIndep : AlgebraicIndependent AlgebraicNumbers3 (Fin.append (a ∘ T) (b ∘ T')) := by
    rw [happ]
    exact (hb.sumElim ha).comp _ finSumFinEquiv.symm.injective
  refine ⟨hAppendIndep, ?_⟩
  set K0 := IntermediateField.adjoin AlgebraicNumbers3 (Set.range (Fin.append (a ∘ T) (b ∘ T')))
  have hAMem : ∀ k, a (T k) ∈ K0 := fun k =>
    IntermediateField.subset_adjoin _ _ ⟨Fin.castAdd g' k, by simp⟩
  have hBMem : ∀ k, b (T' k) ∈ K0 := fun k =>
    IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd g k, by simp⟩
  haveI := hT.2
  haveI := hT'.2
  let basisF := Module.finBasis (IntermediateField.adjoin AlgebraicNumbers3 (Set.range T)) F
  let basisE := Module.finBasis (IntermediateField.adjoin AlgebraicNumbers3 (Set.range T')) E
  let S : Set Ω := Set.range (fun k => a (basisF k)) ∪ Set.range (fun k => b (basisE k))
  haveI : Finite S := ((Set.finite_range _).union (Set.finite_range _)).to_subtype
  have hint : ∀ z ∈ S, IsIntegral K0 z := by
    rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact is_integral_map_of_finite_adjoin a T K0 hAMem _
    · exact is_integral_map_of_finite_adjoin b T' K0 hBMem _
  set X := IntermediateField.adjoin K0 S
  haveI hX : FiniteDimensional K0 X := IntermediateField.finiteDimensional_adjoin hint
  have hXTop : X = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hle : Subfield.closure (Set.range (b : E →+* Ω) ∪ Set.range (a : F →+* Ω)) ≤
        (X.restrictScalars AlgebraicNumbers3).toSubfield := by
      rw [Subfield.closure_le]
      rintro _ (⟨m, rfl⟩ | ⟨m, rfl⟩)
      · exact (IntermediateField.mem_restrictScalars AlgebraicNumbers3).2 (mem_of_basis_images_mem b T' K0 hBMem basisE X
          (fun k => IntermediateField.subset_adjoin K0 S (Or.inr ⟨k, rfl⟩)) m)
      · exact (IntermediateField.mem_restrictScalars AlgebraicNumbers3).2 (mem_of_basis_images_mem a T K0 hAMem basisF X
          (fun k => IntermediateField.subset_adjoin K0 S (Or.inl ⟨k, rfl⟩)) m)
    have hz : z ∈ Subfield.closure (Set.range (b : E →+* Ω) ∪ Set.range (a : F →+* Ω)) := by
      rw [htop]
      exact Subfield.mem_top z
    exact (IntermediateField.mem_restrictScalars AlgebraicNumbers3).1 (hle hz)
  rw [hXTop] at hX
  exact (IntermediateField.topEquiv (F := K0) (E := Ω)).toLinearEquiv.finiteDimensional

end BoundedDifferentials
end ArithmeticCore.AbelianHeights2.Semistable2
