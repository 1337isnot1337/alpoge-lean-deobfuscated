/- Reading edition
Proves that finite block filtrations of finitely generated submodules behave like a
modular lattice under the inner product. Projections recover smaller blocks and pairings
depend on log relative indices of intersections.
-/

module
public import P.CoordinateModels.F.FiniteBlockFiltrationDiagonalsPart2
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} [W.IsDense] (S : Scheme2 D)
  {γ : ℝ → ℝ≥0} {ι : ℕ ↪ ℕ} (hγ : isWindowWeight p γ) {N N' : Condition p m}

private theorem indep_remaining_coord_forms (g : LinearGroup p m) {d : ℕ} (l : Fin d) :
    Indep (fun ω (k : {k : Fin d // k ≠ l}) => coordForm ι (PrimeCoordinates.survives g k.1) ω)
      (coordForm ι (PrimeCoordinates.survives g l)) :=
  Uniform2.linear_independent_of_cover (E := coordForm ι (PrimeCoordinates.survives g l)) ((coord_forms_nondegenerate (ι := ι) g d).comp
    (uniform_fibers_equiv (Equiv.piSplitAt l fun _ => ZMod (p ^ (m + 1))))) |>.symm

private theorem update_succ_le_succ {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1) {l : Fin d}
    (hl : j l ≤ m) (k : Fin d) : Function.update j l (j l + 1) k ≤ m + 1 := by
  by_cases hk : k = l <;> simp [hk, hj, hl]

namespace Scheme2
include hγ

private theorem diagonal_sum_split_and_fixedPolar {g : LinearGroup p m} {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1)
    (l : Fin d) :
    S.diagonalGeneratorSum γ ι g j = (coneSum (Finset.univ.erase l) fun k =>
      S.G γ (m + 1) (j k) (coordForm ι (PrimeCoordinates.survives g k))) ⊞₂
      S.G γ (m + 1) (j l) (coordForm ι (PrimeCoordinates.survives g l)) ∧
    InFixedPolar (coneSum (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (coordForm ι (PrimeCoordinates.survives g k))) := by
  obtain ⟨ℒ, flat, mem, hL, -⟩ := S.exists_common_flat_orthogonal_cone (n := m + 1)
    (E := fun k : Fin d => coordForm ι (PrimeCoordinates.survives g k)) (coord_forms_nondegenerate (ι := ι) g d)
  have hm : ∀ k, S.G γ (m + 1) (j k) (coordForm ι (PrimeCoordinates.survives g k)) ∈ ℒ :=
    fun k => mem k _ (.gen (.inl ⟨γ, j k, hγ, hj k, rfl⟩))
  refine ⟨?_, (hL _ (flat.finsetBoxSum_mem fun k _ => hm k)).1⟩
  conv_lhs => rw [diagonalGeneratorSum, ← Finset.insert_erase (Finset.mem_univ l)]
  rw [finset_box_sum_insert_of_flat flat (Finset.notMem_erase l _) fun k _ => hm k, box_comm]

private theorem stabilizerProj_diagonal_increment {g : LinearGroup p m} {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1)
    {l : Fin d} (hl : j l ≤ m) :
    stabilizerProj (restrictedCoords ι (diagonal2 g j)) (S.diagonalGeneratorSum γ ι g (Function.update j l (j l + 1))) = S.diagonalGeneratorSum γ ι g j := by
  have hSurvivesNondeg : ∀ k, Uniform2 (coordForm ι (PrimeCoordinates.survives g k)) := fun k => nondegenerate_of_primitive (ι := ι) (basis_isPrimitive g k)
  let Z₁ := fun ω (k : {k : Fin d // k ≠ l}) => reduce2 p (j k) (coordForm ι (PrimeCoordinates.survives g k.1) ω)
  let Z := reduce2 p (j l) ∘ coordForm ι (PrimeCoordinates.survives g l)
  have ind : Indep Z₁ (coordForm ι (PrimeCoordinates.survives g l)) :=
    (indep_remaining_coord_forms (ι := ι) g l).mono (fun _ _ e => funext fun k => by
      simp only [Z₁]; rw [show coordForm ι (PrimeCoordinates.survives g k.1) _ = _ from congrFun e k]) fun _ _ e => e
  have fix : Invariant2 Z₁ (coneSum (Finset.univ.erase l) fun k =>
      S.G γ (m + 1) (j k) (coordForm ι (PrimeCoordinates.survives g k))) :=
    (stabilizer_fixed_closed_subcone Z₁).1.coneSum fun k hk =>
      (S.generator_fixed_by_reduced_stabilizer hγ (hj k) (hSurvivesNondeg k)).mono fun _ _ e => congrFun e ⟨k, Finset.ne_of_mem_erase hk⟩
  have key := pair_proj_box_of_indep ind (Z := Z) (fun _ _ e => congrArg (reduce2 p (j l)) e)
    (S.diagonal_sum_split_and_fixedPolar hγ hj l).2 fix ((S.generator_fixed_by_reduced_stabilizer (j := j l + 1) hγ (by omega) (hSurvivesNondeg l)).mono
      fun _ _ e => congrArg (reduce2 p (j l + 1)) e)
  obtain ⟨v, v'⟩ := diagonal_determinedBy_iff (ι := ι) (g := g) hj
  have toT : determinedBy (fun ω k => reduce2 p (j k) (coordForm ι (PrimeCoordinates.survives g k) ω)) (pair2 Z₁ Z) :=
    fun _ _ e => funext fun k => by
      rcases eq_or_ne k l with rfl | hk
      exacts [congrArg Prod.snd e, congrFun (congrArg Prod.fst e) ⟨k, hk⟩]
  rw [stabilizer_proj_eq_of_mutual_dep (fun _ _ e => v _ _ (toT _ _ e))
      (fun _ _ e => Prod.ext (funext fun k => congrFun (v' _ _ e) k.1) (congrFun (v' _ _ e) l)),
    (S.diagonal_sum_split_and_fixedPolar hγ (update_succ_le_succ hj hl) l).1, (S.diagonal_sum_split_and_fixedPolar hγ hj l).1, Function.update_self,
    finsetBoxSum_congr fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)], key,
    S.stabilizerProj_generator_succ hγ (by omega) (hSurvivesNondeg l)]

private theorem gram_antitone_of_fixed (h : N'.FG) (le : N ≤ N') {u : W.M.F} (hu : Invariant2 (restrictedCoords ι N) u) :
    pairing2 (S.finiteBlockFiltration γ ι N') u ≤ pairing2 (S.finiteBlockFiltration γ ι N) u := by
  refine fg_diagonal_increment_induction h le (P := fun M => pairing2 (S.finiteBlockFiltration γ ι M) u ≤ pairing2 (S.finiteBlockFiltration γ ι N) u) le_rfl ?_
  intro g d j l hj hl hN ih
  have up := (subcone_projection_estimates (stabilizer_fixed_closed_subcone (restrictedCoords ι (diagonal2 g j))).1 (stabilizer_fixed_closed_subcone _).2
    (S.diagonalGeneratorSum γ ι g (Function.update j l (j l + 1)))).2.2.1 u (hu.mono (determinedBy_of_le (ι := ι) hN))
  rw [S.finiteBlockFiltration_diagonal hγ (update_succ_le_succ hj hl)]
  rw [S.finiteBlockFiltration_diagonal hγ hj] at ih
  exact (up.trans_eq (congrArg (pairing2 · u) (S.stabilizerProj_diagonal_increment hγ hj hl))).trans ih

private theorem gram_finiteBlock_of_le (h : N'.FG) (le : N ≤ N') :
    pairing2 (S.finiteBlockFiltration γ ι N) (S.finiteBlockFiltration γ ι N') = logInner p γ γ * logRelIndex N ⊥ := by
  obtain ⟨-, fix, hn⟩ := S.finiteBlockFiltration_properties (ι := ι) hγ (fg_of_le h le)
  refine le_antisymm ?_ (S.le_gram_of_block_le hγ h le)
  rw [inner_comm, ← hn, ← inner_self]
  exact S.gram_antitone_of_fixed hγ h le fix

theorem stabilizerProj_finiteBlock_of_le (h : N'.FG) (le : N ≤ N') : stabilizerProj (restrictedCoords ι N) (S.finiteBlockFiltration γ ι N') = S.finiteBlockFiltration γ ι N := by
  obtain ⟨-, fix, hn⟩ := S.finiteBlockFiltration_properties (ι := ι) hγ (fg_of_le h le)
  obtain ⟨mem, self, -, -, hProjEstimate⟩ :=
    subcone_projection_estimates (stabilizer_fixed_closed_subcone (restrictedCoords ι N)).1 (stabilizer_fixed_closed_subcone _).2 (S.finiteBlockFiltration γ ι N')
  rw [stabilizerProj]
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  have a := hProjEstimate _ fix
  rw [dist_sq_eq_norm_sq_sub_inner] at a ⊢
  linarith [S.gram_antitone_of_fixed hγ h le mem, self, hn, S.gram_finiteBlock_of_le (ι := ι) hγ h le,
    inner_comm (S.finiteBlockFiltration γ ι N) (S.finiteBlockFiltration γ ι N')]

private theorem gram_finiteBlock_le_inf (h : N.FG) (h' : N'.FG) :
    pairing2 (S.finiteBlockFiltration γ ι N) (S.finiteBlockFiltration γ ι N') ≤ logInner p γ γ * logRelIndex (N ⊓ N') ⊥ := by
  have up := (subcone_projection_estimates (stabilizer_fixed_closed_subcone (restrictedCoords ι N)).1 (stabilizer_fixed_closed_subcone _).2 (S.finiteBlockFiltration γ ι N')).2.2.1 _
    (S.finiteBlockFiltration_properties (ι := ι) hγ h).2.1
  rw [← stabilizerProj, stabilizer_proj_eq_of_cond_indep (condIndep_inf (ι := ι) h h') (determinedBy_of_le (ι := ι) inf_le_left)
    (S.finiteBlockFiltration_properties (ι := ι) hγ h').2.1, S.stabilizerProj_finiteBlock_of_le hγ h' inf_le_right,
    S.gram_finiteBlock_of_le hγ h inf_le_left] at up
  rwa [inner_comm]

private theorem gram_inf_and_box_sup_inf (h : N.FG) (h' : N'.FG) :
    pairing2 (S.finiteBlockFiltration γ ι N) (S.finiteBlockFiltration γ ι N') = logInner p γ γ * logRelIndex (N ⊓ N') ⊥ ∧
    S.finiteBlockFiltration γ ι N ⊞₂ S.finiteBlockFiltration γ ι N' = S.finiteBlockFiltration γ ι (N ⊔ N') ⊞₂ S.finiteBlockFiltration γ ι (N ⊓ N') := by
  have hs := h.sup h'
  have hi : N ⊓ N' ≤ N := inf_le_left
  have mod : logInner p γ γ * logRelIndex (N ⊔ N') ⊥ + logInner p γ γ * logRelIndex (N ⊓ N') ⊥ =
      logInner p γ γ * logRelIndex N ⊥ + logInner p γ γ * logRelIndex N' ⊥ := by
    rw [← mul_add, ← mul_add, logIndex_sup_inf h h']
  have n {M : Condition p m} (hM : M.FG) := (S.finiteBlockFiltration_properties (ι := ι) hγ hM).2.2
  have e {M M' : Condition p m} (hM : M'.FG) (le : M ≤ M') := S.gram_finiteBlock_of_le (ι := ι) hγ hM le
  set x := S.finiteBlockFiltration γ ι N
  set y := S.finiteBlockFiltration γ ι N'
  set s := S.finiteBlockFiltration γ ι (N ⊔ N')
  set i := S.finiteBlockFiltration γ ι (N ⊓ N')
  have le := S.gram_finiteBlock_le_inf (ι := ι) hγ h h'
  refine ⟨le.antisymm ?_, dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)⟩ <;>
  linarith [n h, n h', n hs, n (fg_of_le h hi), e hs le_sup_left,
    e hs le_sup_right, e h hi, e h' (inf_le_right : N ⊓ N' ≤ N'), e hs (hi.trans le_sup_left),
    normOf_box_sq x y, normOf_box_sq s i, inner_box_left_of_compatible (x ⊞₂ y) s i, inner_box_left_of_compatible s x y, inner_box_left_of_compatible i x y,
    inner_comm (x ⊞₂ y) s, inner_comm (x ⊞₂ y) i, inner_comm x s, inner_comm y s, inner_comm i s,
    dist_sq_eq_norm_sq_sub_inner (x ⊞₂ y) (s ⊞₂ i), sq_nonneg (dist (x ⊞₂ y) (s ⊞₂ i))]

theorem gram_finiteBlock_eq_inf (h : N.FG) (h' : N'.FG) :
    pairing2 (S.finiteBlockFiltration γ ι N) (S.finiteBlockFiltration γ ι N') = logInner p γ γ * logRelIndex (N ⊓ N') ⊥ :=
  (S.gram_inf_and_box_sup_inf hγ h h').1

theorem box_finiteBlock_eq_sup_inf (h : N.FG) (h' : N'.FG) :
    S.finiteBlockFiltration γ ι N ⊞₂ S.finiteBlockFiltration γ ι N' = S.finiteBlockFiltration γ ι (N ⊔ N') ⊞₂ S.finiteBlockFiltration γ ι (N ⊓ N') :=
  (S.gram_inf_and_box_sup_inf hγ h h').2

end Scheme2
end AuxiliaryTheory.CoordinateModels
