/- Reading edition
Combines projection along diagonal increments with Gram estimates to compute pairings by
intersections and prove the join and meet identity for finitely generated block
filtrations.
-/

module
public import P.CoordinateModels.D.DiagonalBlockGeneratorFiltrations
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebra

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} [W.IsDense] (S : Scheme2 D) {γ : ℝ → ℝ≥0}
  {ι : ℕ ↪ ℕ} (hγ : isWindowWeight p γ) {N N' : Condition p m}

private theorem indep_remaining_coord_forms (g : LinearGroup p m) {d : ℕ} (l : Fin d) :
    Indep (fun ω (k : {k : Fin d // k ≠ l}) => coordForm ι (PrimeCoordinates.survives g k.1) ω) (coordForm ι (PrimeCoordinates.survives g l)) :=
  (nondegenerate_pair_iff.1 (Locality.nondegenerate_comp_equiv (coord_forms_nondegenerate (ι := ι) g d) (Equiv.funSplitAt l _))).2.2.symm

namespace Scheme2
include hγ

private theorem diagonal_sum_split_and_fixedPolar {g : LinearGroup p m} {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1) (l : Fin d) :
    S.diagonalGeneratorSum γ ι g j = (coneSum (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (coordForm ι (PrimeCoordinates.survives g k))) ⊞₂
      S.G γ (m + 1) (j l) (coordForm ι (PrimeCoordinates.survives g l)) ∧
    InFixedPolar (coneSum (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (coordForm ι (PrimeCoordinates.survives g k))) := by
  obtain ⟨ℒ, flat, sub, outputNode, -⟩ := S.exists_common_flat_orthogonal_cone (E := fun k : Fin d => coordForm ι (PrimeCoordinates.survives g k)) (coord_forms_nondegenerate g d)
  have mem : ∀ k : Fin d, S.G γ (m + 1) (j k) (coordForm ι (PrimeCoordinates.survives g k)) ∈ ℒ := fun k =>
    sub k _ (.gen (.inl ⟨γ, j k, hγ, hj k, rfl⟩))
  refine ⟨?_, (outputNode _ (flat.finsetBoxSum_mem fun k _ => mem k)).1⟩
  rw [box_comm, ← finset_box_sum_insert_of_flat flat (Finset.notMem_erase l _) fun k _ => mem k,
    Finset.insert_erase (Finset.mem_univ l), diagonalGeneratorSum]

private theorem stabilizerProj_diagonal_increment {g : LinearGroup p m} {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1) {l : Fin d} (hl : j l ≤ m) :
    stabilizerProj (restrictedCoords ι (diagonal2 g j)) (S.diagonalGeneratorSum γ ι g (Function.update j l (j l + 1))) = S.diagonalGeneratorSum γ ι g j := by
  have exists_uniform_multiplier_of_lifts : ∀ k : Fin d, Uniform2 (coordForm ι (PrimeCoordinates.survives g k)) := fun k => nondegenerate_of_primitive (basis_isPrimitive g k)
  have hl' : j l + 1 ≤ m + 1 := Nat.succ_le_succ hl
  have hj' : ∀ k, Function.update j l (j l + 1) k ≤ m + 1 := Function.forall_update_iff j (fun _ i => i ≤ m + 1) |>.2
    ⟨hl', fun k _ => hj k⟩
  obtain ⟨split, outputNode⟩ := S.diagonal_sum_split_and_fixedPolar (ι := ι) (g := g) hγ hj l
  let Z₁ : SampleDomain → ∀ k : {k : Fin d // k ≠ l}, ZMod (p ^ j k.1) := fun ω k => reduce2 p (j k.1) (coordForm ι (PrimeCoordinates.survives g k.1) ω)
  obtain ⟨fn, hFactor8⟩ := diagonal_determinedBy_iff (ι := ι) (g := g) hj
  have toPair : determinedBy (restrictedCoords ι (diagonal2 g j)) (pair2 Z₁ (reduce2 p (j l) ∘ coordForm ι (PrimeCoordinates.survives g l))) := fun ω ω' e =>
    fn ω ω' (funext fun k => (eq_or_ne k l).elim (fun h => h ▸ congrArg Prod.snd e)
      fun h => congrFun (congrArg Prod.fst e) ⟨k, h⟩)
  have ofPair : determinedBy (pair2 Z₁ (reduce2 p (j l) ∘ coordForm ι (PrimeCoordinates.survives g l))) (restrictedCoords ι (diagonal2 g j)) := fun ω ω' e =>
    Prod.ext (funext fun k => congrFun (hFactor8 ω ω' e) k.1) (congrFun (hFactor8 ω ω' e) l)
  have ind : Indep Z₁ (coordForm ι (PrimeCoordinates.survives g l)) :=
    (indep_remaining_coord_forms g l).mono (fun _ _ e => funext fun k => congrArg (reduce2 p (j k.1)) (congrFun e k)) fun _ _ e => e
  have fix : Invariant2 Z₁ (coneSum (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (coordForm ι (PrimeCoordinates.survives g k))) :=
    (stabilizer_fixed_closed_subcone Z₁).1.coneSum fun k hk => (S.generator_fixed_by_reduced_stabilizer hγ (hj k) (exists_uniform_multiplier_of_lifts k)).mono
      fun _ _ e => congrFun e ⟨k, Finset.ne_of_mem_erase hk⟩
  rw [(S.diagonal_sum_split_and_fixedPolar hγ hj' l).1, Function.update_self,
    finsetBoxSum_congr fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)], stabilizer_proj_eq_of_mutual_dep toPair ofPair,
    pair_proj_box_of_indep (Z := reduce2 p (j l) ∘ coordForm ι (PrimeCoordinates.survives g l)) ind (fun _ _ e => congrArg (reduce2 p (j l)) e) outputNode fix
      ((S.up_symmetric hγ hl').eqv.perm_apply_eq_of_fixes_torsion (exists_uniform_multiplier_of_lifts l)),
    S.stabilizerProj_generator_succ hγ hl' (exists_uniform_multiplier_of_lifts l), split]

private theorem gram_antitone_of_fixed (h : N'.FG) (le : N ≤ N') {u : W.M.F} (hu : Invariant2 (restrictedCoords ι N) u) :
    pairing2 (S.finiteBlockFiltration γ ι N') u ≤ pairing2 (S.finiteBlockFiltration γ ι N) u := by
  refine fg_diagonal_increment_induction h le (P := fun B => pairing2 (S.finiteBlockFiltration γ ι B) u ≤ pairing2 (S.finiteBlockFiltration γ ι N) u) le_rfl
    fun g d j l hj hl hN ih => le_trans ?_ ih
  have hj' : ∀ k, Function.update j l (j l + 1) k ≤ m + 1 := Function.forall_update_iff j (fun _ i => i ≤ m + 1) |>.2
    ⟨Nat.succ_le_succ hl, fun k _ => hj k⟩
  rw [S.finiteBlockFiltration_diagonal hγ hj, S.finiteBlockFiltration_diagonal hγ hj', ← S.stabilizerProj_diagonal_increment hγ hj hl]
  exact (subcone_projection_estimates (stabilizer_fixed_closed_subcone _).1 (stabilizer_fixed_closed_subcone _).2 _).2.2.1 u (hu.mono (determinedBy_of_le hN))

private theorem gram_finiteBlock_of_le (h : N'.FG) (le : N ≤ N') :
    pairing2 (S.finiteBlockFiltration γ ι N) (S.finiteBlockFiltration γ ι N') = logInner p γ γ * logRelIndex N ⊥ := by
  obtain ⟨-, fix, norm⟩ := S.finiteBlockFiltration_properties (ι := ι) hγ (fg_of_le h le)
  refine le_antisymm ?_ (S.le_gram_of_block_le hγ h le)
  rw [inner_comm, ← norm, ← inner_self]
  exact S.gram_antitone_of_fixed hγ h le fix

theorem stabilizerProj_finiteBlock_of_le (h : N'.FG) (le : N ≤ N') : stabilizerProj (restrictedCoords ι N) (S.finiteBlockFiltration γ ι N') = S.finiteBlockFiltration γ ι N := by
  obtain ⟨-, fix, norm⟩ := S.finiteBlockFiltration_properties (ι := ι) hγ (fg_of_le h le)
  obtain ⟨mem, self, -, -, controlled_approx_of_same_point⟩ := subcone_projection_estimates (stabilizer_fixed_closed_subcone (restrictedCoords ι N)).1 (stabilizer_fixed_closed_subcone _).2 (S.finiteBlockFiltration γ ι N')
  have close := controlled_approx_of_same_point _ fix
  have up := S.gram_antitone_of_fixed hγ h le mem
  have dist_eq := dist_sq_eq_norm_sq_sub_inner (S.finiteBlockFiltration γ ι N) (stabilizerProj (restrictedCoords ι N) (S.finiteBlockFiltration γ ι N'))
  rw [inner_comm, S.gram_finiteBlock_of_le hγ h le, ← norm] at close
  rw [self] at up
  refine (eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  rw [stabilizerProj] at dist_eq ⊢
  linarith

private theorem gram_finiteBlock_le_inf (h : N.FG) (h' : N'.FG) :
    pairing2 (S.finiteBlockFiltration γ ι N) (S.finiteBlockFiltration γ ι N') ≤ logInner p γ γ * logRelIndex (N ⊓ N') ⊥ := by
  have pr : stabilizerProj (restrictedCoords ι N) (S.finiteBlockFiltration γ ι N') = S.finiteBlockFiltration γ ι (N ⊓ N') := by
    rw [stabilizer_proj_eq_of_cond_indep (condIndep_inf h h') (determinedBy_of_le inf_le_left) (S.finiteBlockFiltration_properties hγ h').2.1, S.stabilizerProj_finiteBlock_of_le hγ h' inf_le_right]
  rw [← S.gram_finiteBlock_of_le (ι := ι) hγ h inf_le_left, ← pr, inner_comm]
  exact (subcone_projection_estimates (stabilizer_fixed_closed_subcone _).1 (stabilizer_fixed_closed_subcone _).2 _).2.2.1 _ (S.finiteBlockFiltration_properties hγ h).2.1

private theorem gram_inf_and_box_sup_inf (h : N.FG) (h' : N'.FG) :
    pairing2 (S.finiteBlockFiltration γ ι N) (S.finiteBlockFiltration γ ι N') = logInner p γ γ * logRelIndex (N ⊓ N') ⊥ ∧
    S.finiteBlockFiltration γ ι N ⊞₂ S.finiteBlockFiltration γ ι N' = S.finiteBlockFiltration γ ι (N ⊔ N') ⊞₂ S.finiteBlockFiltration γ ι (N ⊓ N') := by
  have hs : (N ⊔ N').FG := h.sup h'
  have len := congrArg (logInner p γ γ * ·) (logIndex_sup_inf h h')
  have left := normOf_box_sq (S.finiteBlockFiltration γ ι N) (S.finiteBlockFiltration γ ι N')
  have right := normOf_box_sq (S.finiteBlockFiltration γ ι (N ⊔ N')) (S.finiteBlockFiltration γ ι (N ⊓ N'))
  rw [(S.finiteBlockFiltration_properties hγ h).2.2, (S.finiteBlockFiltration_properties hγ h').2.2] at left
  rw [(S.finiteBlockFiltration_properties hγ hs).2.2, (S.finiteBlockFiltration_properties hγ (fg_of_le h inf_le_left)).2.2, inner_comm,
    S.gram_finiteBlock_of_le hγ hs inf_le_sup] at right
  have prod := inner_box_left_of_compatible (S.finiteBlockFiltration γ ι (N ⊔ N') ⊞₂ S.finiteBlockFiltration γ ι (N ⊓ N')) (S.finiteBlockFiltration γ ι N) (S.finiteBlockFiltration γ ι N')
  have hInner1 := inner_box_left_of_compatible (S.finiteBlockFiltration γ ι N) (S.finiteBlockFiltration γ ι (N ⊔ N')) (S.finiteBlockFiltration γ ι (N ⊓ N'))
  have hInner2 := inner_box_left_of_compatible (S.finiteBlockFiltration γ ι N') (S.finiteBlockFiltration γ ι (N ⊔ N')) (S.finiteBlockFiltration γ ι (N ⊓ N'))
  rw [S.gram_finiteBlock_of_le hγ hs le_sup_left, inner_comm, S.gram_finiteBlock_of_le hγ h inf_le_left, inner_comm] at hInner1
  rw [S.gram_finiteBlock_of_le hγ hs le_sup_right, inner_comm, S.gram_finiteBlock_of_le hγ h' inf_le_right, inner_comm] at hInner2
  have le := S.gram_finiteBlock_le_inf (ι := ι) hγ h h'
  have dist_eq := dist_sq_eq_norm_sq_sub_inner (S.finiteBlockFiltration γ ι (N ⊔ N') ⊞₂ S.finiteBlockFiltration γ ι (N ⊓ N')) (S.finiteBlockFiltration γ ι N ⊞₂ S.finiteBlockFiltration γ ι N')
  have nonneg := sq_nonneg (dist (S.finiteBlockFiltration γ ι (N ⊔ N') ⊞₂ S.finiteBlockFiltration γ ι (N ⊓ N')) (S.finiteBlockFiltration γ ι N ⊞₂ S.finiteBlockFiltration γ ι N'))
  simp only [mul_add] at len
  exact ⟨by linarith,
    (eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) nonneg))).symm⟩

theorem gram_finiteBlock_eq_inf (h : N.FG) (h' : N'.FG) : pairing2 (S.finiteBlockFiltration γ ι N) (S.finiteBlockFiltration γ ι N') = logInner p γ γ * logRelIndex (N ⊓ N') ⊥ :=
  (S.gram_inf_and_box_sup_inf hγ h h').1
theorem box_finiteBlock_eq_sup_inf (h : N.FG) (h' : N'.FG) :
    S.finiteBlockFiltration γ ι N ⊞₂ S.finiteBlockFiltration γ ι N' = S.finiteBlockFiltration γ ι (N ⊔ N') ⊞₂ S.finiteBlockFiltration γ ι (N ⊓ N') :=
  (S.gram_inf_and_box_sup_inf hγ h h').2

end Scheme2
end AuxiliaryTheory.CoordinateModels
