/- Reading edition
Studies diagonal unit subgroups, twisted σ-conjugation identities, ring-hom transport of
group membership, and cocharacter units, showing they are additive, functorial, and fixed
by the Frobenius.
-/

import P.PureShimura.A.AdjointProjectorAndBoundAssembly
import P.PureShimura.C.ChevalleySubgroupsAndBasicRelations

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Reduction25
open Matrix TriBits
open Transfer4 (WeightedLieData)

section InDoubleCoset
variable {W K : Type} [CommRing W] [Field K] {n : ℕ} {ι : W →+* K} {σ₀ : W →+* W} {σ : K →+* K} {π z : K} {Δ γ : SquareMatrix5 n W} {μ η : (SquareMatrix5 n K)ˣ}
variable (n K) in
def diagonalUnits : Subgroup (SquareMatrix5 n K)ˣ where
  carrier := {g | ∃ d, g.1 = diagonal d}
  one_mem' := ⟨_, rfl⟩
  mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, by rw [Units.val_mul, a, b, diagonal_mul_diagonal]⟩
  inv_mem' := fun ⟨_, a⟩ => ⟨_, by rw [coe_units_inv, a, inv_diagonal]⟩
theorem map_mem_diagonalUnits (x) (h : x ∈ diagonalUnits K n) : unitsMatrixMap σ x ∈ diagonalUnits K n := let ⟨_, a⟩ := h; ⟨_, by rw [units_map_coe, a, diagonal_map (map_zero σ)]⟩
theorem val_pow_toNat_one_sub_eq_mul_zpow_neg (ϖ : Kˣ) {w : ℤ} (h : |w| ≤ 1) : ϖ.1 ^ (1 - w).toNat = ϖ.1 * (ϖ ^ (-w)).1 := by
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (abs_le.1 h).2), sub_eq_add_neg, _root_.zpow_one_add, Units.val_mul]
theorem twisted_conj_val_eq {h x : (SquareMatrix5 n K)ˣ} {b : SquareMatrix5 n K} (e : h.1⁻¹ * b * h.1.map σ = x.1) : (h * x * (unitsMatrixMap σ h)⁻¹).1 = b := by
  rw [Units.val_mul, Units.val_mul, ← e, ← units_map_coe, ← coe_units_inv, mul_assoc, Units.mul_inv_cancel_right, Units.mul_inv_cancel_left]
theorem twisted_eq_iff_conj (hμ : Δ.map ι = π • μ⁻¹.1) (p0 : π ≠ 0) (b h : (SquareMatrix5 n K)ˣ) (g : (SquareMatrix5 n W)ˣ) :
    b.1 * h.1.map σ * (Δ * g.1).map ι = π • h.1 ↔ h⁻¹ * b * unitsMatrixMap σ h = (unitsMatrixMap ι g)⁻¹ * μ := by
  rw [Matrix.map_mul, hμ, smul_mul_assoc, mul_smul_comm, (smul_right_injective _ p0).eq_iff, ← units_map_coe, ← units_map_coe, ← Units.val_mul, ← Units.val_mul,
    ← Units.val_mul, Units.val_inj, mul_assoc h⁻¹, inv_mul_eq_iff_eq_mul, ← eq_mul_inv_iff_mul_eq, _root_.mul_inv_rev, inv_inv]
theorem conj_relation_of_twisted_eq (hι : Function.Injective ι) (hσ : σ.comp ι = ι.comp σ₀) (hμ : Δ.map ι = π • μ⁻¹.1) (hγ : γ.map ι = z • η⁻¹.1) (hz : σ z = z)
    {g g' : (SquareMatrix5 n W)ˣ} (E : η⁻¹ * ((unitsMatrixMap ι g)⁻¹ * μ) * unitsMatrixMap σ η = (unitsMatrixMap ι g')⁻¹ * μ) : Δ * g'.1 * γ = γ.map σ₀ * (Δ * g.1) :=
  Matrix.map_injective hι (by
    simp only [Matrix.map_mul, ← map_map_eq_of_comp_eq hσ, hμ, hγ, matrix_map_smul, hz, smul_mul_assoc, mul_smul_comm, smul_comm z π]
    exact congrArg (fun x : (SquareMatrix5 n K)ˣ => π • z • x.1) (show μ⁻¹ * unitsMatrixMap ι g' * η⁻¹ = unitsMatrixMap σ η⁻¹ * (μ⁻¹ * unitsMatrixMap ι g) by
      rw [← inv_inv (unitsMatrixMap ι g'), ← _root_.mul_inv_rev, ← E, map_inv]; group))
theorem unitsMap_symm_apply (τ : K ≃+* K) (x : (SquareMatrix5 n K)ˣ) : unitsMatrixMap τ.toRingHom (unitsMatrixMap τ.symm.toRingHom x) = x :=
  Units.ext (Matrix.ext fun _ _ => τ.apply_symm_apply _)
end InDoubleCoset

variable {n l p N : ℕ} {H : WeightedLieData n l} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {R R' : Type} [CommRing R] [CommRing R'] {A : Subring R} {A' : Subring R'}
theorem map_mem_G2 (φ : R →+* R') (h2 : IsUnit (2 : R)) (h : ∀ a ∈ A, φ a ∈ A') {g : SquareMatrix n R} (hg : g ∈ FiniteGrowthAlgebra.G H Λ A) : g.map φ ∈ FiniteGrowthAlgebra.G H Λ A' :=
  (sup_le (FiniteGrowthAlgebra.add_bound_le_pow fun ν u a b => Submonoid.mem_comap.2 (by
      rw [FiniteGrowthAlgebra.mapMatrix_tensorPow]; exact FiniteGrowthAlgebra.T_le_G (FiniteGrowthAlgebra.torusElt_mem_T ν (h _ a) (h _ b))))
    (FiniteGrowthAlgebra.unipotentSubmonoid_le fun i a b c d => Submonoid.mem_comap.2 (by rw [FiniteGrowthAlgebra.mapMatrix_root φ h2]; exact FiniteGrowthAlgebra.rootElt_mem_G a b (h _ d))) :
      _ ≤ (FiniteGrowthAlgebra.G H Λ A').comap φ.mapMatrix) hg
theorem mem_lieAut_of_mem_G (γ : FiniteGrowthAlgebra.TaggedIndex H R) {g : SquareMatrix n R} (hg : g ∈ FiniteGrowthAlgebra.G H Λ A) : isLatticeAutomorphism H Λ g :=
  ⟨γ.mem_lieAut_of_mem_G hg, fun i j e => by_contra fun z => e ((γ.G_le_heightSubmodule hg).2 i j z)⟩
theorem exists_unit_preimage_of_mem_G {φ : R →+* R'} (hφ : Function.Injective φ) (γ : FiniteGrowthAlgebra.TaggedIndex H R) (h : ∀ a ∈ A', ∃ b, φ b = a) {g : (SquareMatrix n R')ˣ}
    (hg : g.1 ∈ FiniteGrowthAlgebra.G H Λ A') : ∃ k : (SquareMatrix n R)ˣ, isLatticeAutomorphism H Λ k.1 ∧ unitsMatrixMap φ k = g := by
  have : FiniteGrowthAlgebra.G H Λ A' ≤ (FiniteGrowthAlgebra.G H Λ ⊤).map φ.mapMatrix := sup_le (FiniteGrowthAlgebra.add_bound_le_pow fun ν u a b => by
    obtain ⟨x, hx⟩ := h _ a
    obtain ⟨y, hy⟩ := h _ b
    exact ⟨H.scale2 ν (Units.mkOfMulEqOne x y (hφ (by rw [map_mul, hx, hy, map_one, u.mul_inv]))), FiniteGrowthAlgebra.T_le_G (FiniteGrowthAlgebra.torusElt_mem_T ν trivial trivial),
      (FiniteGrowthAlgebra.mapMatrix_tensorPow φ ν _).trans (congrArg _ (Units.ext hx))⟩) (FiniteGrowthAlgebra.unipotentSubmonoid_le fun i a b c d => by
    obtain ⟨x, rfl⟩ := h _ d
    exact ⟨_, FiniteGrowthAlgebra.rootElt_mem_G a b trivial, FiniteGrowthAlgebra.mapMatrix_root φ γ.two i x⟩)
  obtain ⟨k, a, e⟩ := this hg
  obtain ⟨k, rfl⟩ := (γ.mem_lieAut_of_mem_G a).1
  exact ⟨k, mem_lieAut_of_mem_G γ a, Units.ext e⟩
variable (Λ A) in
def levelSubgroup3 (γ : FiniteGrowthAlgebra.TaggedIndex H R) : Subgroup (SquareMatrix n R)ˣ where
  carrier := {g | g.1 ∈ FiniteGrowthAlgebra.G H Λ A}
  one_mem' := (FiniteGrowthAlgebra.G H Λ A).one_mem
  mul_mem' := (FiniteGrowthAlgebra.G H Λ A).mul_mem
  inv_mem' := fun h => let ⟨_, a, b, _⟩ := γ.G_le_units h; Eq.mpr (congrArg (· ∈ FiniteGrowthAlgebra.G H Λ A) (Units.inv_eq_of_mul_eq_one_right b)) a
variable (H) in
def tensorPowUnit (ν : Fin l → ℤ) (u : Rˣ) : (SquareMatrix n R)ˣ :=
  ⟨H.scale2 ν u, H.scale2 (-ν) u, by rw [FiniteGrowthAlgebra.tensorPow_add]; simp [WeightedLieData.scale2], by rw [FiniteGrowthAlgebra.tensorPow_add]; simp [WeightedLieData.scale2]⟩
theorem cocharUnit_add (ν μ) (u : Rˣ) : tensorPowUnit H (ν + μ) u = tensorPowUnit H ν u * tensorPowUnit H μ u := Units.ext (FiniteGrowthAlgebra.tensorPow_add ν μ u).symm
theorem map_cocharUnit (φ : R →+* R') (ν) (u : Rˣ) : unitsMatrixMap φ (tensorPowUnit H ν u) = tensorPowUnit H ν (Units.map φ u) := Units.ext (FiniteGrowthAlgebra.mapMatrix_tensorPow φ ν u)
theorem exists_map_eq_pow_smul_inv_of_upper {φ : R →+* R'} (hφ : Function.Injective φ) (k : IsUnit (killingMatrix2 H.L R).det) {η : (SquareMatrix n R')ˣ} (a : isLatticeAutomorphism H Λ η.1) {γ' : SquareMatrix n R}
    (e' : γ'.map φ = (p : R') ^ N • η.1) : ∃ γ : SquareMatrix n R, γ.map φ = (p : R') ^ N • η⁻¹.1 ∧ Upper p H Λ N γ := by
  obtain ⟨γ, e⟩ : ∃ γ : SquareMatrix n R, γ.map φ = (p : R') ^ N • η⁻¹.1 := ⟨(killingMatrix2 H.L R)⁻¹ * (γ'ᵀ * killingMatrix2 H.L R), by
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map, e', killingMatrix_map2, transpose_smul, smul_mul_assoc, transpose_killing_eq_killing_inv a, mul_smul_comm, ← mul_assoc,
      ← killingMatrix_map2 φ, ← Matrix.map_mul, nonsing_inv_mul _ k, Matrix.map_one _ (map_zero φ) (map_one φ), one_mul, coe_units_inv]⟩
  have b := nonsing_inv a
  rw [← coe_units_inv] at b
  refine ⟨γ, e, fun x => Matrix.map_injective hφ ?_, ⟨γ', Matrix.map_injective hφ ?_⟩, fun i j z => b.2 i j fun t => z (hφ ?_)⟩
  · simp only [matrix_map_smul, Matrix.map_mul, ← ad_map_ringHom, ← map_mulVec_comp3, e, smul_mulVec, L.ad_smul, smul_mul_assoc, mul_smul_comm, b.1.2, map_pow, map_natCast]
  · simp only [matrix_map_smul, Matrix.map_mul, e, e', smul_mul_smul_comm, Units.inv_mul, map_pow, map_natCast, two_mul, pow_add, map_mul,
      Matrix.map_one _ (map_zero φ) (map_one φ)]
  · rw [map_zero, ← map_apply (f := φ), e, Matrix.smul_apply, t, smul_zero]
theorem sigma_mem (e : Loc p) (a : e.K) : e.σ a ∈ e.W ↔ a ∈ e.W :=
  (e.hMemIff14 _).trans ((iff_of_eq (congrArg (· ≤ 1) ((congrArg e.v.ν (e.hK.1 a)).trans (e.v.fr _).1))).trans (e.hMemIff14 _).symm)
theorem tensorMap_eq_p_smul_inv (e : Loc p) : (hCofWeight p e.H e.μ e.W).map e.W.subtype = (p : e.K) • (tensorPowUnit e.H e.μ e.ϖ)⁻¹.1 := by
  rw [pScaling_map, hCofWeight, ← e.hϖ]
  refine (congrArg diagonal (funext fun i => ?_)).trans (diagonal_smul _ _)
  rw [val_pow_toNat_one_sub_eq_mul_zpow_neg _ (abs_weight_dotProduct_le_one e.toTaggedSlotIndex i), ← dotProduct_neg]; rfl
theorem frob_cocharUnit (e : Loc p) (ν) : unitsMatrixMap e.σ.toRingHom (tensorPowUnit e.H ν e.ϖ) = tensorPowUnit e.H ν e.ϖ :=
  (map_cocharUnit _ ν _).trans (congrArg _ (Units.ext (show e.σ e.ϖ.1 = e.ϖ.1 by rw [e.hϖ, map_natCast])))

end PureShimura2.LatticeModel.Reduction25
