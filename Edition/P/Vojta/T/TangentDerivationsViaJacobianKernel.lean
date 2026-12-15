/- Reading edition
Differentiates the defining equations and uses Jacobian nonsingularity to force vanishing
on dependent coordinates, yielding a transcendence basis and tangent derivations.
-/

module
public import P.Vojta.E.EffectiveFieldReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Field
open MvPolynomial Module

namespace TangentBasisOfDualDerivations

theorem derivation_aeval_eq_sum_pderiv17 {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]
    (D : Derivation ℚ K K) (x : ι → K) (p : MvPolynomial ι ℤ) :
    D (aeval x p) = ∑ l, aeval x (pderiv l p) * D (x l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, map_add, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, Pi.single_apply]
    simp [mul_comm, mul_left_comm]

theorem sum_derivation_mul_aeval_pderiv_eq_zero {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
    [CharZero K] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → K} (hρ : ∀ i, aeval x (ρ i) = 0)
    (D : Derivation ℚ K K) (i : ν) : ∑ l, D (x l) * aeval x (pderiv l (ρ i)) = 0 := by
  have h := derivation_aeval_eq_sum_pderiv17 D x (ρ i)
  rw [hρ i, map_zero] at h
  simpa only [mul_comm] using h.symm

theorem deriv_inr_eq_zero_of_inl_eq_zero {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
    [CharZero K] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → K} (hρ : ∀ i, aeval x (ρ i) = 0)
    (hDetNe72 : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0) (D : Derivation ℚ K K)
    (hD : ∀ t, D (x (.inl t)) = 0) (j : ν) : D (x (.inr j)) = 0 := by
  have hWitness : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).mulVec (fun j => D (x (.inr j))) = 0 := by
    funext i
    have h := sum_derivation_mul_aeval_pderiv_eq_zero hρ D i
    rw [Fintype.sum_sum_type] at h
    simp only [hD, zero_mul, Finset.sum_const_zero, zero_add] at h
    simpa [Matrix.mulVec, dotProduct, mul_comm] using h
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hDetNe72 hWitness) j

theorem is_transcendence_basis_over_bot {K ι : Type} [Field K] [CharZero K] {v : ι → K}
    (hWitness : IsTranscendenceBasis ℚ v) : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) v :=
  (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).mp hWitness

theorem transcendence_basis_of_jacobian_ne (hDerivExists : DualDerivationsExist) {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν]
    [DecidableEq ν] [Field K] [CharZero K] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → K} (hgen : gen x = ⊤)
    (hρ : ∀ i, aeval x (ρ i) = 0) (hDetNe72 : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0)
    (hind : AlgebraicIndependent ℚ (x ∘ .inl)) : IsTranscendenceBasis ℚ (x ∘ .inl) := by
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) K := by
    refine IntermediateField.isAlgebraic_adjoin_iff_top.mp ⟨fun z => ?_⟩
    have hz : z ∈ IntermediateField.adjoin ℚ (Set.range x) := by
      rw [show IntermediateField.adjoin ℚ (Set.range x) = ⊤ from hgen]
      exact IntermediateField.mem_top
    exact isAlgebraic_algebraMap (⟨z, hz⟩ : IntermediateField.adjoin ℚ (Set.range x))
  obtain ⟨u, huSub, hut, hu⟩ := exists_isTranscendenceBasis_between (R := ℚ) (Set.range (x ∘ .inl))
    (Set.range x) (Set.range_comp_subset_range _ _) hind.to_subtype_range
  have : Fintype u := ((Set.finite_range x).subset hut).fintype
  let e := (Fintype.equivFin u).symm
  obtain ⟨D, -, hDerivSpec9⟩ := hDerivExists K ⊥ _ _ (is_transcendence_basis_over_bot (hu.comp_equiv e))
  have hus : u ⊆ Set.range (x ∘ .inl) := by
    intro z hz
    by_contra hzs
    set i := e.symm ⟨z, hz⟩
    have h0 : ∀ t, D i (x (.inl t)) = 0 := by
      intro t
      have hm : x (.inl t) ∈ u := huSub ⟨t, rfl⟩
      have h := hDerivSpec9 i (e.symm ⟨_, hm⟩)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
      rw [h, ite_eq_right_iff]
      intro hij
      exact (hzs ⟨t, by simpa [i] using congrArg Subtype.val (e.symm.injective hij).symm⟩).elim
    obtain ⟨l, rfl⟩ := hut hz
    have hl : D i (x l) = 0 := by
      cases l with
      | inl t => exact h0 t
      | inr j => exact deriv_inr_eq_zero_of_inl_eq_zero hρ hDetNe72 (D i) h0 j
    have h1 := hDerivSpec9 i i
    simp only [Function.comp_apply, i, Equiv.apply_symm_apply, ite_true] at h1
    exact zero_ne_one (hl.symm.trans h1)
  have hb := hu.isAlgebraic
  rw [Subtype.range_coe, Set.Subset.antisymm hus huSub] at hb
  exact isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨hind, hb⟩

end TangentBasisOfDualDerivations

open TangentBasisOfDualDerivations in
theorem tangent_basis_of_dual_derivations : TangentBasisOfDualDerivations := by
  intro hDerivExists sizeParam σ ν K _ _ _ _ _ _ ρ x hgen hρ hDetNe72 hind
  have hMain := is_transcendence_basis_over_bot (transcendence_basis_of_jacobian_ne hDerivExists hgen hρ hDetNe72 hind)
  let e := (Fintype.equivFin σ).symm
  obtain ⟨D, -, hDerivSpec9⟩ := hDerivExists K ⊥ _ _ (hMain.comp_equiv e)
  let φ : Derivation ℚ K K →ₗ[K] σ → K :=
    { toFun := fun d t => d (x (.inl t))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).mpr fun d hd => sizeParam K ⊥ K _ _ hMain d ?_ fun t => congrFun hd t
    intro z hz
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hz
    exact d.map_algebraMap q
  have hsurj : Function.Surjective φ := by
    intro f
    refine ⟨∑ t, f t • D (e.symm t), funext fun s => ?_⟩
    have h := fun t => hDerivSpec9 (e.symm t) (e.symm s)
    simp only [Function.comp_apply, Equiv.apply_symm_apply, e.symm.injective.eq_iff] at h
    simp [φ, h]
  let b := Basis.ofEquivFun (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩)
  have hb : ∀ s, φ (b s) = Pi.single s 1 := fun s => by
    simp only [b, Basis.coe_ofEquivFun]
    exact (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).apply_symm_apply _
  refine ⟨b, hρ, hDetNe72, fun s t => ?_, fun s i => sum_derivation_mul_aeval_pderiv_eq_zero hρ (b s) i⟩
  have h := congrFun (hb s) t
  simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply] at h
  simpa only [eq_comm] using h

end ArithmeticCore.V.Vojta.Field
