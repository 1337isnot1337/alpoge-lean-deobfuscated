/- Reading edition
Proves that uncurrying finite-coordinate submodules intertwines matrix map, comap, and
block-sum operations over integers and rings with the regular matrix representation and
sum-product reindexing.
-/

module
public import P.ZeroEstimates.I.IntegralBasisModuleFlattening

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroEstimates.Field
open AuxiliaryTheory

attribute [local instance 2000] Pi.Function.module SubmoduleModel.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O)
  (W : Type) [AddCommGroup W] [Module ℤ W] {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem flatten_map_int_action (t : Matrix κ' κ ℤ) (A : Submodule ℤ (κ → BasisCoords ω W)) :
    (A.map (act2 (BasisCoords ω W) t)).map (uncurryLinearEquiv ω W κ' : (κ' → BasisCoords ω W) →ₗ[ℤ] (κ' × D → W)) =
      (A.map (uncurryLinearEquiv ω W κ : (κ → BasisCoords ω W) →ₗ[ℤ] (κ × D → W))).map
        (act2 W (reg2 ω (toCoordPolynomial t : Matrix κ' κ O))) := by
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, ← arithmeticAction_intCast,
    flatten_matrix_action]

theorem flatten_comap_int_action (t : Matrix κ' κ ℤ) (B : Submodule ℤ (κ' → BasisCoords ω W)) :
    (B.comap (act2 (BasisCoords ω W) t)).map (uncurryLinearEquiv ω W κ : (κ → BasisCoords ω W) →ₗ[ℤ] (κ × D → W)) =
      (B.map (uncurryLinearEquiv ω W κ' : (κ' → BasisCoords ω W) →ₗ[ℤ] (κ' × D → W))).comap
        (act2 W (reg2 ω (toCoordPolynomial t : Matrix κ' κ O))) := by
  ext y
  have h : (uncurryLinearEquiv ω W κ').symm (act2 W (reg2 ω (toCoordPolynomial t : Matrix κ' κ O)) y) =
      act2 (BasisCoords ω W) t ((uncurryLinearEquiv ω W κ).symm y) := by
    apply (uncurryLinearEquiv ω W κ').injective
    rw [LinearEquiv.apply_symm_apply, ← arithmeticAction_intCast, flatten_matrix_action, LinearEquiv.apply_symm_apply]
  simp only [Submodule.mem_map_equiv, Submodule.mem_comap, h]

theorem flatten_map_action (t : Matrix κ' κ O) (S : Submodule O (κ → BasisCoords ω W)) :
    ((S.map (act2 (BasisCoords ω W) t)).restrictScalars ℤ).map (uncurryLinearEquiv ω W κ' : (κ' → BasisCoords ω W) →ₗ[ℤ] (κ' × D → W)) =
      ((S.restrictScalars ℤ).map (uncurryLinearEquiv ω W κ : (κ → BasisCoords ω W) →ₗ[ℤ] (κ × D → W))).map (act2 W (reg2 ω t)) := by
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    rw [Submodule.restrictScalars_mem] at hz
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    exact Submodule.mem_map.mpr ⟨uncurryLinearEquiv ω W κ x, Submodule.mem_map.mpr ⟨x, hx, rfl⟩, (flatten_matrix_action ω W t x).symm⟩
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    refine Submodule.mem_map.mpr ⟨act2 (BasisCoords ω W) t x, ?_, flatten_matrix_action ω W t x⟩
    rw [Submodule.restrictScalars_mem]
    exact Submodule.mem_map_of_mem hx

theorem flatten_comap_action (t : Matrix κ' κ O) (S : Submodule O (κ' → BasisCoords ω W)) :
    ((S.comap (act2 (BasisCoords ω W) t)).restrictScalars ℤ).map (uncurryLinearEquiv ω W κ : (κ → BasisCoords ω W) →ₗ[ℤ] (κ × D → W)) =
      ((S.restrictScalars ℤ).map (uncurryLinearEquiv ω W κ' : (κ' → BasisCoords ω W) →ₗ[ℤ] (κ' × D → W))).comap
        (act2 W (reg2 ω t)) := by
  ext y
  have h : (uncurryLinearEquiv ω W κ').symm (act2 W (reg2 ω t) y) = act2 (BasisCoords ω W) t ((uncurryLinearEquiv ω W κ).symm y) := by
    apply (uncurryLinearEquiv ω W κ').injective
    rw [LinearEquiv.apply_symm_apply, flatten_matrix_action, LinearEquiv.apply_symm_apply]
  simp only [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.restrictScalars_mem, h]

theorem action_sumProdDistrib_matrix [DecidableEq ((κ ⊕ κ') × D)] (y : (κ × D) ⊕ (κ' × D) → W) :
    act2 W (equivMatrixInt (Equiv.sumProdDistrib κ κ' D).symm) y = y ∘ Equiv.sumProdDistrib κ κ' D := by
  funext b
  rw [arithmeticAction_apply, Function.comp_apply, Fintype.sum_eq_single (Equiv.sumProdDistrib κ κ' D b)]
  · rw [equivMatrixInt, if_pos (Equiv.symm_apply_apply _ _)]
    exact (‹Module ℤ W›).one_smul _
  · intro a ha
    rw [equivMatrixInt, if_neg]
    · exact (‹Module ℤ W›).zero_smul _
    intro h
    exact ha (by rw [← h, Equiv.apply_symm_apply])

theorem flatten_blockSum [DecidableEq ((κ ⊕ κ') × D)] (A : Submodule ℤ (κ → BasisCoords ω W))
    (B : Submodule ℤ (κ' → BasisCoords ω W)) :
    (AuxiliaryTheory.blockSum A B).map (uncurryLinearEquiv ω W (κ ⊕ κ') : (κ ⊕ κ' → BasisCoords ω W) →ₗ[ℤ] ((κ ⊕ κ') × D → W)) =
      (AuxiliaryTheory.blockSum (A.map (uncurryLinearEquiv ω W κ : (κ → BasisCoords ω W) →ₗ[ℤ] (κ × D → W)))
        (B.map (uncurryLinearEquiv ω W κ' : (κ' → BasisCoords ω W) →ₗ[ℤ] (κ' × D → W)))).map
          (act2 W (equivMatrixInt (Equiv.sumProdDistrib κ κ' D).symm)) := by
  ext y
  constructor
  · intro hy
    rw [Submodule.mem_map_equiv] at hy
    refine Submodule.mem_map.mpr ⟨y ∘ (Equiv.sumProdDistrib κ κ' D).symm, ?_, ?_⟩
    · simp only [AuxiliaryTheory.blockSum, Submodule.mem_inf, Submodule.mem_comap, LinearMap.funLeft_apply,
        Submodule.mem_map_equiv] at hy ⊢
      exact hy
    · rw [action_sumProdDistrib_matrix]
      funext b
      simp
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    rw [action_sumProdDistrib_matrix, Submodule.mem_map_equiv]
    simp only [AuxiliaryTheory.blockSum, Submodule.mem_inf, Submodule.mem_comap, LinearMap.funLeft_apply,
      Submodule.mem_map_equiv] at hz ⊢
    exact hz

end ZeroEstimates.Field
