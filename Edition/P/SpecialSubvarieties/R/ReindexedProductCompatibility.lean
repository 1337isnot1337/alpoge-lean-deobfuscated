/- Reading edition
Defines when a tuple of points and a single point correspond under reindexed block
products, and shows this relation is functional, injective, preserved by additive maps and
adjoint actions.
-/

import P.SpecialSubvarieties.B.BlockDiagonalPowersOfSymplecticMatrices
import P.SpecialSubvarieties.P.ProductEmbeddingsAndPeriodMaps
import P.PureShimura.S.SymplecticLieAlgebraIntegralBasis

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.B
open Matrix PureShimura2 PureShimura2.L PureShimura2.LinearGroup PureShimura2.LinearGroup.ResidueSubspaceFamily MixedShimura3 MixedShimura3.L MixedShimura3.MixedDatum
open Siegel2 (MatrixFamily CoordinateFamily)
open MixedShimura2 (siegelBlockMatrices)
variable {g r j : ℕ} {B : MixedDatum g} {B' : MixedDatum (g * j)} {e : Fin j × Fin B.D.n ≃ Fin B'.D.n}
  {b : Fin B.IsDirectSumDecomposition.n → MatrixFamily g ℤ} {b' : Fin B'.IsDirectSumDecomposition.n → MatrixFamily (g * j) ℤ}

theorem reindexProduct_injective {R : Type} : Function.Injective (PureShimuraBounds2.U.shiftedVertexProduct (R := R) e) := fun x y h => funext fun i => funext fun k => by
  simpa only [PureShimuraBounds2.U.shiftedVertexProduct, Equiv.symm_apply_apply] using congrFun h (e (i, k))
theorem reindexProduct_of_components {R : Type} (z : Vec2 B'.D.n R) : PureShimuraBounds2.U.shiftedVertexProduct e (fun i k => z (e (i, k))) = z := funext fun k =>
  congrArg z (e.apply_symm_apply k)
theorem ext_of_split {R : Type} {n : ℕ} {B : MixedDatum n} {z w : Vec2 B.E.n R} (h : z ∘ (B.e ∘ .inl) = w ∘ (B.e ∘ .inl))
    (h' : z ∘ (B.e ∘ .inr) = w ∘ (B.e ∘ .inr)) : z = w := funext fun i => by
  obtain ⟨i | i, rfl⟩ := B.e.surjective i
  exacts [congrFun h i, congrFun h' i]
section
variable {R S : Type} [Field R] [CharZero R] [Field S] {x x' : Fin j → Vec2 B.E.n R} {z z' : Vec2 B'.E.n R}
variable (e b b') in
def UniformPowerComparison {R : Type} [Field R] (x : Fin j → Vec2 B.E.n R) (z : Vec2 B'.E.n R) : Prop :=
  taggedConsistencyRows R b' (z ∘ (B'.e ∘ .inl)) = blockDiagEmbedding R j (fun i => taggedConsistencyRows R b (x i ∘ (B.e ∘ .inl))) ∧
    z ∘ (B'.e ∘ .inr) = PureShimuraBounds2.U.shiftedVertexProduct e fun i => x i ∘ (B.e ∘ .inr)
omit [CharZero R] in
theorem taggedRows_comp_addHom {n g : ℕ} (b : Fin n → MatrixFamily g ℤ) (f : R →+ S) (x : Vec2 n R) : taggedConsistencyRows S b (f ∘ x) = (taggedConsistencyRows R b x).map f := by
  ext p q
  simp only [latticeMap_apply, Matrix.sum_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_sum, mul_comm _ (Int.cast _),
    ← zsmul_eq_mul, map_zsmul, Function.comp_apply]
omit [CharZero R] in
theorem UniformPowerComparison.map (h : UniformPowerComparison e b b' x z) (f : R →+ S) : UniformPowerComparison e b b' (fun i => f ∘ x i) (f ∘ z) :=
  ⟨(taggedRows_comp_addHom b' f _).trans ((congrArg (Matrix.map · f) h.1).trans ((squareBlockPow_map f.map_zero j _).trans
    (congrArg _ (funext fun _ => (taggedRows_comp_addHom b f _).symm)))), congrArg (f ∘ ·) h.2⟩
variable (m : termModel B.IsDirectSumDecomposition b B.π) (m' : termModel B'.IsDirectSumDecomposition b' B'.π)
include m' in
theorem UniformPowerComparison.uniformPowerComparison_unique (h : UniformPowerComparison e b b' x z) (h' : UniformPowerComparison e b b' x z') : z = z' := ext_of_split (m'.basisCombination_injective (h.1.trans h'.1.symm)) (h.2.trans h'.2.symm)
include m
theorem UniformPowerComparison.inj (h : UniformPowerComparison e b b' x z) (h' : UniformPowerComparison e b b' x' z) : x = x' := funext fun i =>
  ext_of_split (m.basisCombination_injective (congrFun (squareBlockPow_injective j (h.1.symm.trans h'.1)) i)) (congrFun (reindexProduct_injective (h.2.symm.trans h'.2)) i)
include m'
omit [CharZero R] in
theorem UniformPowerComparison.monoElt (p : PureShimuraBounds2.U.PowerOfTwoConstraints e) (h : UniformPowerComparison e b b' x z) (h' : UniformPowerComparison e b b' x' z') :
    UniformPowerComparison e b b' (fun i => ad B.E.L R (x i) *ᵥ x' i) (ad B'.E.L R z *ᵥ z') := ⟨by
  rw [left_projection_preserves_bracket B'.levelPowerOperator_prod, m'.monoElt, h.1, h'.1, ← map_mul, ← map_mul, ← map_sub]
  exact congrArg _ (funext fun i => by rw [left_projection_preserves_bracket B.levelPowerOperator_prod, m.monoElt]; rfl), by
  rw [right_projection_preserves_bracket B'.levelPowerOperator_prod, h.2, h'.2, p.1]
  exact congrArg _ (funext fun i => (right_projection_preserves_bracket B.levelPowerOperator_prod _ _ _).symm)⟩
variable (e R) in
theorem exists_linear_comparison : ∃ t : (Fin j → Vec2 B.E.n R) →ₗ[R] Vec2 B'.E.n R, ∀ x, UniformPowerComparison e b b' x (t x) := by
  choose s hs using fun x : Fin j → Vec2 B.E.n R => m'.exists_coords_of_symplectic (squareBlockPow_symplectic_of_components j (fun i => taggedConsistencyRows R b (x i ∘ (B.e ∘ .inl))) fun _ => m.repMatrix _)
  obtain ⟨t, h⟩ : ∃ t : _ → Vec2 B'.E.n R, ∀ x, UniformPowerComparison e b b' x (t x) :=
    ⟨fun x => prob B'.e (s x) _, fun x => ⟨(congrArg _ (paired_vector_comp_left _ _)).trans (hs x), paired_vector_comp_right _ _⟩⟩
  refine ⟨⟨⟨t, fun x y => (h _).uniformPowerComparison_unique m' ⟨?_, congrArg₂ (· + ·) (h x).2 (h y).2⟩⟩, fun c x => (h _).uniformPowerComparison_unique m' ⟨?_, congrArg (c • ·) (h x).2⟩⟩, h⟩
  · rw [Pi.add_comp, map_add, (h x).1, (h y).1, ← map_add]
    exact congrArg _ (funext fun i => (map_add _ _ _).symm)
  · refine (map_smul _ c (t x ∘ _)).trans ?_
    rw [(h x).1, ← map_smul]
    exact congrArg _ (funext fun i => (map_smul (taggedConsistencyRows R b) c (x i ∘ _)).symm)
end
theorem exists_power_block_transfer (a : OptimalSubvarietyInputs) (p : PureShimuraBounds2.U.PowerOfTwoConstraints e) : ∃ q t, logBalancedWordCount (E := B.E) (F := B'.E) q t ∧
    ∀ x : Fin j → B.P r, (∀ i, (x i).1 ∈ siegelBlockMatrices g r) → B'.flipFirstBlock (ShimuraComponentBounds.shiftedVertexProduct e x) = t fun i => B.flipFirstBlock (x i) := by
  obtain ⟨b, -, m⟩ := exists_basis_of_siegelModel B.sum_single_mul_eq
  obtain ⟨b', -, m'⟩ := exists_basis_of_siegelModel B'.sum_single_mul_eq
  obtain ⟨q, hq⟩ := exists_linear_comparison e ℚ m m'
  obtain ⟨t, ht⟩ := exists_linear_comparison e ℝ m m'
  refine ⟨q, t, ⟨fun x y h => (ht x).inj m (h ▸ ht y), fun x y => ((hq x).monoElt m m' p (hq y)).uniformPowerComparison_unique m' (hq _),
    fun x y => ((ht x).monoElt m m' p (ht y)).uniformPowerComparison_unique m' (ht _), fun φ x => ((ht x).map φ.toAddMonoidHom).uniformPowerComparison_unique m' (hq _),
    fun x => ((hq x).map (Rat.castHom ℝ).toAddMonoidHom).uniformPowerComparison_unique m' (ht _)⟩, fun x h => UniformPowerComparison.uniformPowerComparison_unique m' ⟨?_,
      (paired_vector_comp_right _ _).trans (congrArg (PureShimuraBounds2.U.shiftedVertexProduct e) (funext fun i => (paired_vector_comp_right (e := B.e) _ (x i).2).symm))⟩ (ht _)⟩
  have c := branch_witness_shiftedProduct a h
  rw [m'.hcLe2 (MixedShimura2.tau2 _) (MixedShimura2.periodMatrix3.iterProduct_mem_domain j _ h).2, funext fun i => m.hcLe2 (MixedShimura2.tau2 _) (h i).2] at c
  simp only [flip_inl, paired_vector_comp_left]
  exact smul_right_injective _ two_ne_zero (c.trans (map_smul (blockDiagEmbedding ℝ j) (2 : ℝ) fun i => taggedConsistencyRows ℝ b (B.π (MixedShimura2.tau2 (x i).1))))
theorem update_sub_eq_single {α X : Type} [AddGroup X] (f : α → X) (p : Fin j → α) (i : Fin j) (z : α) :
    ((fun k => f (Function.update p i z k)) - fun k => f (p k)) = Pi.single i (f z - f (p i)) := funext fun k => by
  rcases eq_or_ne k i with rfl | h <;> simp [*]

theorem matrixBlock (a : OptimalSubvarietyInputs) (y : LieAndAnalyticInputs) (d : FormCharacterization) : BlockDiagonalCompat := fun g r j B B' e p => by
  have X : ∀ x : Fin j → B.P r, ShimuraComponentBounds.shiftedVertexProduct e x ∈ B'.X (r * j) ↔ ∀ i, x i ∈ B.X r := fun x =>
    ⟨fun h i => ⟨mem_of_shiftedProduct_mem j _ h.1 i, (p.2.1 fun i => (x i).2).1 h.2 i⟩, fun h => ⟨MixedShimura2.periodMatrix3.iterProduct_mem_domain j _ fun i => (h i).1, (p.2.1 _).2 fun i => (h i).2⟩⟩
  obtain ⟨q, t, L, f⟩ := exists_power_block_transfer (r := r) a p
  refine ⟨fun x z h => funext fun i => Prod.ext (congrFun (shiftedVertexProduct_injective j (congrArg Prod.fst h)) i)
      (congrFun (reindexProduct_injective (e := e) (a₁ := fun i => (x i).2) (a₂ := fun i => (z i).2) (congrArg Prod.snd h)) i),
    X, ?_, fun l x i o => ?_, fun l x₀ x o w => ?_⟩
  · obtain ⟨𝔨, h⟩ := exists_admissible_extension_criterion (g := g) (r := r) (j := j) a
    refine ⟨(𝔨, ⊤), fun z => ⟨fun o => ?_, ?_⟩⟩
    · obtain ⟨m, T, u⟩ := (h _).1 o.1
      exact ⟨mem_domain_of_paired_point m o.2.1, fun i => (T i, fun k => z.2 (e (i, k))), Prod.ext u (reindexProduct_of_components _)⟩
    · rintro ⟨m, x, rfl⟩
      exact ⟨(h _).2 ⟨m.1, _, rfl⟩, paired_point_mem_domain m, fun _ _ _ _ => trivial, mem_realSpan_top⟩
  · have m := (X x).1 (mem_domain_of_paired_point o.1.1 o.2.1)
    obtain ⟨𝔨, n, h⟩ := eval2 a o.1 i
    obtain ⟨k, n', h'⟩ := L.eval2 (f x (fun i => (m i).1) ▸ o.2) (paired_point_mem_domain (m i))
    refine ⟨(𝔨, k), ⟨n, n'⟩, Set.ext fun z => ?_⟩
    have c : ∀ u : ∀ k, Function.update x i z k ∈ B.X r, (MixedShimura2.inducedMap z.1 - MixedShimura2.inducedMap (x i).1 ∈ MixedShimura2.degreeBlock 𝔨 ↔
        MixedShimura2.inducedMap (ShimuraComponentBounds.shiftedVertexProduct e (Function.update x i z)).1 - MixedShimura2.inducedMap (ShimuraComponentBounds.shiftedVertexProduct e x).1 ∈ MixedShimura2.degreeBlock l.1) ∧ (B.flipFirstBlock z - B.flipFirstBlock (x i) ∈ project2 k ↔
        B'.flipFirstBlock (ShimuraComponentBounds.shiftedVertexProduct e (Function.update x i z)) - B'.flipFirstBlock (ShimuraComponentBounds.shiftedVertexProduct e x) ∈ project2 l.2) := fun u => ⟨by
      rw [h, ← update_sub_eq_single (fun z : B.P r => MixedShimura2.inducedMap z.1), map_sub, ← graph_vertexProduct_eq_blockPow a j _ fun i => (u i).1, ← graph_vertexProduct_eq_blockPow a j _ fun i => (m i).1]; rfl, by
      rw [h', ← update_sub_eq_single, map_sub, f _ fun i => (u i).1, f _ fun i => (m i).1]⟩
    refine ⟨fun v => ?_, fun v => ?_⟩
    · have u : ∀ k, Function.update x i z k ∈ B.X r :=
        (Function.forall_update_iff x fun _ z => z ∈ B.X r).2 ⟨mem_domain_of_paired_point v.1.1 v.2.1, fun k _ => m k⟩
      exact ⟨⟨((X _).2 u).1, (c u).1.1 v.1.2⟩, paired_point_mem_domain ((X _).2 u), (c u).2.1 v.2.2⟩
    · have u := (X _).1 (mem_domain_of_paired_point v.1.1 v.2.1)
      have s := ((Function.forall_update_iff x fun _ z => z ∈ B.X r).1 u).1
      exact ⟨⟨s.1, (c u).1.2 v.1.2⟩, paired_point_mem_domain s, (c u).2.2 v.2.2⟩
  · have s : ∀ r, MixedShimura2.Special2.depth4 (⊥ : MixedShimura2.Sub r) := fun _ S u => (Submodule.mem_bot ℚ).1 u ▸ isSymm_zero
    have n := fun i => ((((assemble_mixed_locus_properties a y d g r B).2 l x₀).2 o).2.2.1 _ (w i)).1
    have m := fun i => mem_domain_of_paired_point (n i).1.1 (n i).2.1
    have e1 := up a (T := fun i => (x i).1) (fun i => (n i).1) fun i k => by
      simpa only [sub_sub_sub_cancel_right] using sub_mem (w i).1.2 (w k).1.2
    have v := fun i => ((mixed_projection_maps_locus_onto a d o).2.1 _ (w i)).2
    have e2 := L.up (fun i => (mixed_projection_maps_locus_onto a d (n i)).1) (fun i k => by
      simpa only [sub_sub_sub_cancel_right] using sub_mem (v i) (v k)) (f x (fun i => (m i).1) ▸ paired_point_mem_domain ((X x).2 m))
    have hSumAddSumLe : ∑ i, MixedShimura2.hFinMod (l.1 ⊓ MixedShimura2.partner (x i).1 ⊓ blockKernel g r) (x i).1 + ∑ i, B.E.hFinMod (ignoreExtra l ⊓ B.E.partner (B.flipFirstBlock (x i))) (B.flipFirstBlock (x i)) ≤
        ∑ i, hFinMod (l ⊓ specialHull ⊥ (x i)) (x i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mixed_dim_eq_kernel_add_projected a (l := l ⊓ specialHull ⊥ (x i)) fun A u => o.1.2.1 A u.1, ← span_bot_eq_partner2]
      exact add_le_add le_rfl (period_dim_le_with_special_span a d y (s r) (n i))
    rw [hull_dim_eq_kernel_add_sd a d (s _) ((X x).2 m), span_bot_eq_partner2, f x fun i => (m i).1]
    exact (add_le_add e1 e2).trans (by omega)
end ShimuraComponentBounds.B
