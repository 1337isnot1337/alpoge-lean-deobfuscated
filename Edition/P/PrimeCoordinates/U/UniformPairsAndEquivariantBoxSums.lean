/- Reading edition
Establishes conjugacy and shear invariance for uniform pairs, relates equivariant
assignments to transformed basis vectors, and evaluates weighted box sums on sparse
coefficients.
-/

module

public import P.PrimeCoordinates.P.PrimePowerBasisAndProjectiveLifts
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebra

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

section Uniform2
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E E₀ : SampleDomain → Γ} {E' baseMapRight : SampleDomain → Δ}
theorem Uniform2.conj (h₀ : Uniform2 E₀) (h : Uniform2 E) : ∃ g : RenamingGroup, PrimeCoordinates.rename2 g E₀ = E :=
  conj' h₀.1 h.1 fun c => (h₀.2 c).trans (h.2 c).symm
theorem Uniform2.conj_pair (h₀ : Uniform2 (pair2 E₀ baseMapRight)) (h : Uniform2 (pair2 E E')) :
    ∃ g : RenamingGroup, PrimeCoordinates.rename2 g E₀ = E ∧ PrimeCoordinates.rename2 g baseMapRight = E' :=
  let ⟨g, hg⟩ := h₀.conj h
  ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), funext fun ω => congrArg Prod.snd (congrFun hg ω)⟩
theorem Uniform2.toPaired (h : Uniform2 (pair2 E E')) : Uniform2 E := (nondegenerate_pair_iff.1 h).1
theorem Uniform2.snd (h : Uniform2 (pair2 E E')) : Uniform2 E' := (nondegenerate_pair_iff.1 h).2.1
theorem Uniform2.linear_independent_of_cover (h : Uniform2 (pair2 E E')) : Indep E E' := (nondegenerate_pair_iff.1 h).2.2
theorem Uniform2.swap (h : Uniform2 (pair2 E E')) : Uniform2 (pair2 E' E) := h.comp (uniform_fibers_equiv (Equiv.prodComm Γ Δ))
theorem Uniform2.shearMatrix (h : Uniform2 (pair2 E E')) (e : Δ → Γ ≃ Γ) : Uniform2 (pair2 (fun ω => e (E' ω) (E ω)) E') :=
  h.comp (uniform_fibers_equiv (Equiv.prodCongrLeft e))
theorem Uniform2.pair_add_function_of_snd [AddCommGroup Γ] (h : Uniform2 (pair2 E E')) (κ : Δ → Γ) :
    Uniform2 (pair2 (fun ω => E ω + κ (E' ω)) E') := h.shearMatrix fun c => Equiv.addRight (κ c)
theorem Uniform2.fin_two_of_pair {E' : SampleDomain → Γ} (h : Uniform2 (pair2 E E')) : Uniform2 fun ω α => ![E, E'] α ω := by
  convert h.comp (uniform_fibers_equiv (finTwoArrowEquiv Γ).symm) using 1
  ext ω α
  fin_cases α <;> rfl
theorem Uniform2.exists_representing_block (h : Uniform2 E) : ∃ B : SignedDigitExpansion, B.Is E := by
  obtain ⟨Z, -, ind⟩ := exists_nondegenerate_indep Unit h.1
  exact (h.exists_representative_of_blocks ind.symm).imp fun _ hB => hB.1

variable {K : Type} [Field K] {W : EquivariantModel K} {x y : (SampleDomain → Γ) → W.M.F}
theorem Eqv.inner_eq_integral_mul (hx : Eqv x) (hy : Eqv y) (h₀ : Uniform2 E₀) (h : Uniform2 E) : pairing2 (x E) (y E) = pairing2 (x E₀) (y E₀) := by
  obtain ⟨g, rfl⟩ := h₀.conj h
  rw [← hx g _ h₀, ← hy g _ h₀, inner_smul_smul2]
theorem Eqv.smul (hx : Eqv x) (c : ℝ≥0) : Eqv fun E => c • x E := fun g E hE => by
  rw [smul_comm, hx g E hE]
theorem Eqv.box (hx : Eqv x) (hy : Eqv y) : Eqv fun E => x E ⊞₂ y E := fun g E hE => by
  rw [smul_box2, hx g E hE, hy g E hE]
theorem Le.smul_mono3 [AddCommGroup Γ] (hx : Le x x) {ϱ secondWeight : ℝ≥0} (hGammaLe10 : ϱ ≤ secondWeight) :
    Le (fun E => ϱ • x E) fun E => secondWeight • x E := fun E E' hE => by
  obtain ⟨δ, rfl⟩ := exists_add_of_le hGammaLe10
  rw [← box_smul_assoc, ← box_smul_assoc, hx.smul ϱ E E' hE]
end Uniform2

open SignedCoordinate
namespace DegreeFiltration
theorem slot_compression_zero_eq_cast_hom (x : ZMod (p ^ (j + 1))) :
    slotCompression p 0 x = ZMod.castHom (dvd_pow_self p j.succ_ne_zero) (ZMod p) x := by
  simp [slotCompression, ZMod.natCast_val]
theorem reduceCoeffs_basis_ne_zero (i : ℕ) : reduceCoeffs (basisVector i : LevelVector p j) ≠ 0 := by simp [reduce_coeffs_basis]
theorem nondegenerate_transformed_basis (g : LinearGroup p j) (i : ℕ) : Uniform2 (evenLinearForm (survives g i)) := nondegenerate_of_nonzero_reduction (reduce_basis_image_ne_zero g i)
theorem nondegenerate_basis (i : ℕ) : Uniform2 (evenLinearForm (basisVector i : LevelVector p j)) := nondegenerate_of_nonzero_reduction (reduceCoeffs_basis_ne_zero i)
theorem nondegenerate_transformed_pair (g : LinearGroup p j) : Uniform2 (pair2 (evenLinearForm (survives g 0)) (evenLinearForm (survives g 1))) :=
  (nondegenerate_generator_family g Fin.valEmbedding).comp (uniform_fibers_equiv (finTwoArrowEquiv _))
theorem exists_map_basis_pair {a b : LevelVector p j} (h : LinearIndependent (ZMod p) ![reduceCoeffs a, reduceCoeffs b]) :
    ∃ g : LinearGroup p j, survives g 0 = a ∧ survives g 1 = b := by
  have e : (fun i => reduceCoeffs (![a, b] i)) = ![reduceCoeffs a, reduceCoeffs b] := by
    funext i
    fin_cases i <;> rfl
  exact (exists_partition_chain_coordinates ![a, b] (e ▸ h) Fin.valEmbedding).imp fun _ hg => ⟨hg 0, hg 1⟩
end DegreeFiltration
open DegreeFiltration
theorem Eqv.action_linear_form {x : LevelFunction W (j + 1)} (hx : Eqv x) (g : LinearGroup p j) {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) :
    rho2 _ evenEmbedding g • x (evenLinearForm a) = x (evenLinearForm (g.1 a)) := by
  rw [hx _ _ (nondegenerate_of_nonzero_reduction ha), rho_apply_linear_form _ two_le_prime_pow_succ]
theorem Eqv.adapted_of_ne_basis_index [W.IsDense] {x : LevelFunction W (j + 1)} (hx : Eqv x) (g : LinearGroup p j) {i i' : ℕ} (h : i ≠ i') :
    (coordinateExpansion evenEmbedding g i).IsAdapted W (x (evenLinearForm (survives g i'))) := by
  rw [SignedDigitExpansion.IsAdapted, ← hx.action_linear_form g (reduceCoeffs_basis_ne_zero i'), coordinateExpansion, inv_smul_smul]
  refine ((hx.perm_apply_eq_of_fixes_torsion (nondegenerate_basis i')).supported_on_of_depends_on (I := {digitIndex (p ^ (j + 1)) (evenEmbedding i')}) ?_).agreeOff ?_
  · rw [evenLinearForm, linear_form_single_one]
    intro ω ω' e
    rw [coord2, coord2, e _ (by simp)]
  · rw [Finset.disjoint_singleton]
    exact fun e => h (evenEmbedding.injective (congrArg Prod.snd e))

namespace DegreeFiltration
theorem boxSum_eq_box_of_support_pair {X σ : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] [DecidableEq σ] {a b : σ}
    (hab : a ≠ b) {s : Finset σ} (hs : s ⊆ {a, b}) {u : σ → X} (hu : ∀ i ∉ s, u i = 0) :
    coneSum s u = u a ⊞₂ u b := by
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
  · have perm := Finset.toList_insert (s := {b}) (Finset.notMem_singleton.2 hab)
    rw [Finset.toList_singleton, List.perm_pair] at perm
    rw [show s = {a, b} by grind, coneSum]
    rcases perm with e | e <;> simp [e, box_comm (u a)]
  · rw [show s = {a} by grind, finsetBoxSum_singleton, hu b hb, box_zero]
  · rw [show s = {b} by grind, finsetBoxSum_singleton, hu a ha, zero_box]
  · rw [show s = ∅ by grind, finsetBoxSum_empty, hu a ha, hu b hb, box_zero]
theorem signed_smul_of_nonneg {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (n n' : X) (c : ℝ≥0) : level2 n n' c = c • n := by
  simp [level2, Real.toNNReal_of_nonpos]
theorem weighted_boxSum_two_nonneg (g : LinearGroup p j) (a b : ℝ≥0) : signedCoordinateSum W evenEmbedding g (Finsupp.single 0 (a : ℝ) + Finsupp.single 1 (b : ℝ)) =
    a • partitionValue W (evenLinearForm (survives g 0)) ⊞₂ b • partitionValue W (evenLinearForm (survives g 1)) := by
  rw [signedCoordinateSum, boxSum_eq_box_of_support_pair zero_ne_one, (expansion_is_generator g 0).top, (expansion_is_generator g 1).top]
  · simp [signed_smul_of_nonneg]
  · exact Finsupp.support_add.trans
      (Finset.union_subset_union Finsupp.support_single_subset Finsupp.support_single_subset)
  · intro i hi
    rw [Finsupp.notMem_support_iff.1 hi]
    exact (signed_smul_of_nonneg _ _ 0).trans (MetricCone.zero_smul2 _)
theorem weighted_boxSum_single_zero (g : LinearGroup p j) (a : ℝ≥0) : signedCoordinateSum W evenEmbedding g (Finsupp.single 0 (a : ℝ)) = a • partitionValue W (evenLinearForm (survives g 0)) := by
  simpa using weighted_boxSum_two_nonneg (W := W) g a 0
theorem weighted_boxSum_single_neg_one (g : LinearGroup p j) (i : ℕ) : signedCoordinateSum W evenEmbedding g (Finsupp.single i (-1)) = (coordinateExpansion evenEmbedding g i).neg2 W := by
  rw [signedCoordinateSum, Finsupp.support_single _ (by norm_num), finsetBoxSum_singleton]
  simp [level2, Real.toNNReal_of_nonpos]
end DegreeFiltration
theorem EventuallyMatchesGrowth.mem_hom_iff_intertwines {G : LevelFunction W j} {g : LinearGroup p j} {β} {u : W.M.F} (hu : EventuallyMatchesGrowth G g β u) : u ∈ growthMatchingClosure G g :=
  subset_closure ⟨β, hu⟩

end AuxiliaryTheory.PrimeCoordinates
