/- Reading edition
Orders sequences of subobjects and rational matrices by controlled comparison maps, then
constructs an ultralimit rank satisfying shift, block matrix, and monotonicity laws.
-/

module

public import P.Auxiliary.R.RestrictedHeightEstimates
public import P.Auxiliary.S.ShiftDataRealNonempty
public import P.Auxiliary.U.UltrafilterExponentialGrowthBounds
import P.Auxiliary.A.AugmentedIntegerMatrixVolumeComparisons

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

theorem scaleFactor_pos (u ϑ : ℝ) : 0 < rationalExp u ϑ := AsymptoticFamilies.rational_exp_pos u ϑ
theorem abs_log_scaleFactor_sub_le {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) : |Real.log (rationalExp u ϑ) - ϑ * u| ≤ Real.log 2 :=
  AsymptoticFamilies.abs_log_rational_exp_sub_le hu ϑ

structure StageRepresentative (A : ArithmeticModel) (σ : UltrafilterScale) where
  m : ℕ → ℕ
  S : ∀ J, A.M.Sub (Fin (m J))
  t : ∀ J, Matrix Unit (Fin (m J)) ℚ
  word : ∀ J, A.Generated (S J)
  rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J
  norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), entriesBoundedBy (t J) (Real.exp (c * σ.u J))

namespace StageRepresentative
open ArithmeticModel AsymptoticFamilies
variable {A : ArithmeticModel} {σ : UltrafilterScale}

def Le (l' l : StageRepresentative A σ) : Prop := ∃ g : ∀ J, Matrix (Fin (l.m J)) (Fin (l'.m J)) ℚ,
  (∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), entriesBoundedBy (g J) (Real.exp (ε * σ.u J))) ∧
  ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l'.S J).map (g J) : A.M.Sub _) ≤ l.S J ∧
    l'.S J ≤ SubmoduleModel.Sub.comap2 (l'.t J - l.t J * g J) ⊥

private theorem rank_bound_fin (l : StageRepresentative A σ) : AsymptoticFamilies.UniformlyBounded σ fun J => Fintype.card (Fin (l.m J)) := by
  simpa only [Fintype.card_fin, AsymptoticFamilies.UniformlyBounded] using l.rank
private abbrev toFamily2 (l : StageRepresentative A σ) : SubFamily A σ := ⟨fun J => Fin (l.m J), l.S, l.word, l.rank_bound_fin⟩
private theorem le_iff_zero_cost_comparison {l' l : StageRepresentative A σ} : Le l' l ↔ reducesTo 0 l'.toFamily2 l'.t l.toFamily2 l.t := by
  refine exists_congr fun g => and_congr (by simp only [MatrixExpBound, zero_add]) (eventually_congr (.of_forall fun J => ?_))
  rw [SubmoduleModel.Sub.map_le_iff_le_comap2]
  simp only [SubmoduleModel.Sub.le_iff_mem, SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.mem_bot2, arithmeticAction_sub_apply, arithmeticAction_mul_apply, sub_eq_zero]
  exact ⟨fun h x hx => ⟨h.1 x hx, h.2 x hx⟩, fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩⟩
private theorem exists_growth_bound (l : StageRepresentative A σ) : ∃ c, MatrixExpBound σ c l.t := l.norm.imp fun _ => matrix_exp_bound_of_eventually_le

theorem Le.refl2 (l : StageRepresentative A σ) : Le l l := le_iff_zero_cost_comparison.2 (.refl2 _ _)
theorem Le.trans {l₁ l₂ l₃ : StageRepresentative A σ} (h : Le l₁ l₂) (h' : Le l₂ l₃) : Le l₁ l₃ :=
  le_iff_zero_cost_comparison.2 ((le_iff_zero_cost_comparison.1 h).trans (le_iff_zero_cost_comparison.1 h'))
instance : Preorder (StageRepresentative A σ) where
  le := Le
  le_refl := Le.refl2
  le_trans _ _ _ := Le.trans

theorem norm_bound_reindex_fin {ι : ℕ → Type} [∀ J, Fintype (ι J)] {t : ∀ J, Matrix Unit (ι J) ℚ}
    (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), entriesBoundedBy (t J) (Real.exp (c * σ.u J))) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
      entriesBoundedBy ((t J).submatrix id (Fintype.equivFin (ι J)).symm) (Real.exp (c * σ.u J)) :=
  h.imp fun _ hc => hc.mono fun _ hIndexJ k _ => hIndexJ k _
def of_dist_le2 {ι : ℕ → Type} [∀ J, Fintype (ι J)] (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (word : ∀ J, A.Generated (S J))
    (rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card (ι J) : ℝ) ^ 3 ≤ c * σ.u J)
    (norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), entriesBoundedBy (t J) (Real.exp (c * σ.u J))) : StageRepresentative A σ :=
  ⟨fun J => Fintype.card (ι J), fun J => perm_matrix (Fintype.equivFin (ι J)) (S J),
    fun J => (t J).submatrix id (Fintype.equivFin (ι J)).symm, fun J => generated_map _ (word J), rank, norm_bound_reindex_fin norm⟩

theorem unit_rank_bound (σ : UltrafilterScale) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card Unit : ℝ) ^ 3 ≤ c * σ.u J := cube_bounded_const σ _
theorem unit_identity_norm_bound (σ : UltrafilterScale) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    entriesBoundedBy (1 : Matrix Unit Unit ℚ) (Real.exp (c * σ.u J)) := ⟨0, .of_forall fun _ _ _ => by simp⟩
def sub2 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.Generated (S J)) : StageRepresentative A σ :=
  of_dist_le2 (ι := fun _ => Unit) S (fun _ => 1) h (unit_rank_bound σ) (unit_identity_norm_bound σ)
def o : StageRepresentative A σ := sub2 (fun _ => ⊤) fun _ => generated_top

theorem shift_norm_bound (ϑ : ℝ) (l : StageRepresentative A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    entriesBoundedBy (rationalExp (σ.u J) ϑ • l.t J) (Real.exp (c * σ.u J)) :=
  let ⟨_, h⟩ := l.exists_growth_bound
  ⟨_, h.smul (scalar_exp_bound_rational_exp σ ϑ) 1 one_pos⟩
def shift2 (ϑ : ℝ) (l : StageRepresentative A σ) : StageRepresentative A σ :=
  ⟨l.m, l.S, fun J => rationalExp (σ.u J) ϑ • l.t J, l.word, l.rank, shift_norm_bound ϑ l⟩
def modularAction (g : ℕ → finiteRenamingGroup CoordSlot) (l : StageRepresentative A σ) : StageRepresentative A σ :=
  ⟨l.m, fun J => (A.act.hom (g J)).app _ (l.S J), l.t, fun J => generated_action _ (l.word J), l.rank, l.norm⟩
def BoundedBelowByShift (l : StageRepresentative A σ) : Prop := ∃ φ, shift2 (-φ) o ≤ l

private theorem shift_origin_compare_top (φ : ℝ) :
    reducesTo 0 (shift2 (-φ) (o : StageRepresentative A σ)).toFamily2 (shift2 (-φ) o).t (SubFamily.top A σ Unit) (scalarMatrix σ Unit φ) :=
  .of_reindex (fun _ => Fintype.equivFin Unit) fun J x _ => ⟨SubmoduleModel.Sub.mem_top2 _, by
    rw [action_scalarMatrix]
    exact (arithmeticAction_smul_apply _ _ x).trans (congrArg _ ((arithmeticAction_submatrix _ _ _ x).trans (arithmeticAction_one_apply _)))⟩
private theorem top_compare_shift_origin (φ : ℝ) :
    reducesTo 0 (SubFamily.top A σ Unit) (scalarMatrix σ Unit φ) (shift2 (-φ) (o : StageRepresentative A σ)).toFamily2 (shift2 (-φ) o).t :=
  .of_reindex (fun _ => (Fintype.equivFin Unit).symm) fun J x _ =>
    ⟨⟨x, SubmoduleModel.Sub.mem_top2 _, arithmeticAction_of_selection_entries (R := ℚ) (Fintype.equivFin Unit).symm _
      (fun k => ite_eq_left (Equiv.apply_symm_apply _ k)) (fun _ _ h => (h rfl).elim) x⟩, by
      rw [action_scalarMatrix]
      refine ((arithmeticAction_smul_apply _ _ _).trans (congrArg _ ((arithmeticAction_submatrix _ _ _ _).trans ?_))).symm
      exact arithmeticAction_one_apply (R := ℚ) x⟩

section Family
variable {ρ κ : Type} [Fintype ρ] [Fintype κ]
open Classical in
def augmentedSubobject (ρ : Type) [Fintype ρ] (l : κ → StageRepresentative A σ) (J : ℕ) : A.M.Sub ((Σ i, Fin ((l i).m J)) ⊕ ρ) :=
  blockSum2 (⨅ i, ((l i).S J).comap2 fun (a : Fin ((l i).m J)) (p : Σ i, Fin ((l i).m J)) =>
    if p = ⟨i, a⟩ then (1 : ℚ) else 0) ⊤
open Classical in
def augmentedMatrix (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → StageRepresentative A σ) (J : ℕ) :
    Matrix ρ ((Σ i, Fin ((l i).m J)) ⊕ ρ) ℚ :=
  Matrix.fromCols (fun j p => v j p.1 * (l p.1).t J () p.2) (rationalExp (σ.u J) (-φ) • 1)
variable (d : DegreeTheory A)
def r (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → StageRepresentative A σ) : ℝ :=
  Fintype.card ρ * φ + exists_ultrafilter_limit σ.𝒰 fun J => d.rationalVolume (augmentedSubobject ρ l J) (augmentedMatrix φ v l J) / σ.u J
theorem augmentedSubobject_word (l : κ → StageRepresentative A σ) (J : ℕ) : A.Generated (augmentedSubobject ρ l J) :=
  generated_direct_sum (generated_iInf fun i => generated_comap _ ((l i).word J)) generated_top

private abbrev rankNumerator (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → StageRepresentative A σ) : ℕ → ℝ :=
  volume3 d (augmentedSystem ρ fun i => (l i).toFamily2) (joinShiftedUnit φ v fun i => (l i).t)
private theorem augmented_value_eq_rankNumerator (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → StageRepresentative A σ) (J : ℕ) :
    d.rationalVolume (augmentedSubobject ρ l J) (augmentedMatrix φ v l J) = rankNumerator d φ v l J := by
  have : augmentedSubobject ρ l J = (augmentedSystem ρ fun i => (l i).toFamily2).S J := by
    refine congrArg (blockSum2 · ⊤) (iInf_congr fun i => congrArg (SubmoduleModel.Sub.comap2 · _) ?_)
    ext a p
    simp [selectionMatrix]
  rw [this]
  rfl
private theorem tendsto_rankNumerator_div (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → StageRepresentative A σ) :
    Tendsto (fun J => rankNumerator d φ v l J / σ.u J) σ.𝒰 (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  choose c hc using fun i => (l i).exists_growth_bound
  obtain ⟨C, hC⟩ := Finite.bddAbove_range c
  simp only [r, add_sub_cancel_left, augmented_value_eq_rankNumerator]
  exact tendsto_volume_of_two_comparisons d (compare_top_augmented φ v) (compare_augmented_top_of_exp_bound (c := max C (-φ)) v
    (fun i => (hc i).mono ((hC ⟨i, rfl⟩).trans (le_max_left _ _))) (neg_le.1 (le_max_right _ _)))
private theorem rank_le_of_comparison {κ' : Type} [Fintype κ'] {a φ φ' : ℝ} {v : Matrix ρ κ ℤ} {l : κ → StageRepresentative A σ}
    {v' : Matrix ρ κ' ℤ} {l' : κ' → StageRepresentative A σ} (h : reducesTo a (augmentedSystem ρ fun i => (l' i).toFamily2) (joinShiftedUnit φ' v' fun i => (l' i).t)
      (augmentedSystem ρ fun i => (l i).toFamily2) (joinShiftedUnit φ v fun i => (l i).t)) :
    r d φ' v' l' ≤ r d φ v l + Fintype.card ρ * (φ' - φ + a) := by
  linarith [h.normalized_volume_limit_le d (full_augmented φ' v') (tendsto_rankNumerator_div d φ' v' l') (tendsto_rankNumerator_div d φ v l)]

theorem tendsto_augmented_value_div (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → StageRepresentative A σ) :
    Tendsto (fun J => d.rationalVolume (augmentedSubobject ρ l J) (augmentedMatrix φ v l J) / σ.u J) σ.𝒰
      (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  simpa only [augmented_value_eq_rankNumerator] using tendsto_rankNumerator_div d φ v l
theorem rank_action_invariant (g : ℕ → finiteRenamingGroup CoordSlot) (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → StageRepresentative A σ) :
    r d φ v (fun i => modularAction g (l i)) = r d φ v l := by
  have sub : ∀ J, augmentedSubobject ρ (fun i => modularAction g (l i)) J = (A.act.hom (g J)).app _ (augmentedSubobject ρ l J) := fun J => by
    rw [augmentedSubobject, augmentedSubobject, SubmoduleModel.Hom.app_prod, SubmoduleModel.Hom.app_top, ← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
    refine congrArg (blockSum2 · ⊤) (((A.act.hom (g J)).app_finset_inf _ _).trans ?_).symm
    exact Finset.inf_congr rfl fun i _ => (A.act.hom (g J)).comapComm _ _
  refine congrArg (_ + exists_ultrafilter_limit σ.𝒰 ·) (funext fun J => congrArg (· / _) ?_)
  rw [sub]
  exact d.rationalVolume_renaming (g J) (augmentedSubobject_word l J) _
end Family

theorem tendsto_rank_error_div_zero {m : ℕ → ℕ} (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J) :
    Tendsto (fun J => m J * sizeLogCost (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine tendsto_div_of_mutual_bounds (f := fun _ => 0) (fun ε hε => ?_) (UniformlyBounded.mul_error_asymptotic_le_zero h) (by simp)
  filter_upwards [eventually_const_le_mul_scale σ 0 hε] with J hIndexJ using add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sizeLogCost_nonneg _)) hIndexJ

private theorem compare_shift_self (ϑ : ℝ) (l : StageRepresentative A σ) : reducesTo ϑ (shift2 ϑ l).toFamily2 (shift2 ϑ l).t l.toFamily2 l.t :=
  .of_scalar (X := l.toFamily2) (scalar_exp_bound_rational_exp σ ϑ) fun _ => rfl
private theorem compare_self_shift (ϑ : ℝ) (l : StageRepresentative A σ) : reducesTo (-ϑ) l.toFamily2 l.t (shift2 ϑ l).toFamily2 (shift2 ϑ l).t :=
  .of_scalar (X := l.toFamily2) (scalar_exp_bound_inv_rational_exp σ ϑ) fun _ => (inv_smul_smul₀ (scaleFactor_pos _ _).ne' _).symm

variable (d : DegreeTheory A)
theorem shift_monotone (ϑ : ℝ) : Monotone (shift2 ϑ : StageRepresentative A σ → StageRepresentative A σ) :=
  fun _ _ h => le_iff_zero_cost_comparison.2 ((le_iff_zero_cost_comparison.1 h).smul _)
theorem shift_shift_equiv_shift_add (ϑ outerShift : ℝ) (l : StageRepresentative A σ) : shift2 outerShift (shift2 ϑ l) ≤ shift2 (ϑ + outerShift) l ∧ shift2 (ϑ + outerShift) l ≤ shift2 outerShift (shift2 ϑ l) :=
  ⟨le_iff_zero_cost_comparison.2 ((((compare_shift_self outerShift _).trans' (compare_shift_self ϑ l)).trans' (compare_self_shift (ϑ + outerShift) l)).mono (by linarith)),
    le_iff_zero_cost_comparison.2 ((((compare_shift_self (ϑ + outerShift) l).trans' (compare_self_shift ϑ l)).trans' (compare_self_shift outerShift _)).mono (by linarith))⟩
theorem shift_zero_le (l : StageRepresentative A σ) : shift2 0 l ≤ l := le_iff_zero_cost_comparison.2 (compare_shift_self 0 l)
theorem le_shift_of_nonneg (ϑ : ℝ) (h : 0 ≤ ϑ) (l : StageRepresentative A σ) : l ≤ shift2 ϑ l := le_iff_zero_cost_comparison.2 ((compare_self_shift ϑ l).mono (neg_nonpos.2 h))

private theorem rank_eq_zero_of_growth_bound {φ : ℝ} {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l : κ → StageRepresentative A σ}
    (h : ∀ i, MatrixExpBound σ (-φ) (l i).t) : r d φ v l = 0 := by
  have lim := tendsto_rankNumerator_div d φ v l
  have h₁ := (compare_top_augmented φ v).normalized_volume_limit_le d (full_scaled_identity φ) (tendsto_scaled_identity_volume d φ) lim
  have h₂ := (compare_augmented_top_of_exp_bound (X := fun i => (l i).toFamily2) v h (neg_neg φ).le).normalized_volume_limit_le d (full_augmented φ v) lim
    (tendsto_scaled_identity_volume d _)
  linarith
theorem rank_empty_columns (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ → StageRepresentative A σ) :
    r d φ v l = 0 := rank_eq_zero_of_growth_bound d v isEmptyElim
theorem rank_append_shifted_identity (φ φ' : ℝ) (h : φ ≤ φ') {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (l : κ → StageRepresentative A σ) : r d φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => shift2 (-φ) o) =
      r d φ v l + Fintype.card ρ * (φ' - φ) := by
  obtain ⟨h₁, h₂⟩ := compare_augmented_append_identity (X := fun i => (Sum.elim l (fun _ => shift2 (-φ) o) i).toFamily2)
    (t := fun i => (Sum.elim l (fun _ => shift2 (-φ) o) i).t) h v (fun _ => shift_origin_compare_top φ) fun _ => top_compare_shift_origin φ
  linarith [rank_le_of_comparison d (l := l) h₁, rank_le_of_comparison d (l' := l) h₂]
theorem rank_sub_shift (φ ϑ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → StageRepresentative A σ) :
    r d (φ - ϑ) v (fun i => shift2 ϑ (l i)) = r d φ v l := by
  classical
  have diag : ∀ {i i' : κ}, (1 : Matrix κ κ ℤ) i i' ≠ 0 → i = i' :=
    fun h => by_contra fun ne => h (Matrix.one_apply_ne ne)
  have h₁ := rank_le_of_comparison d (l := l) (l' := fun i => shift2 ϑ (l i)) (compare_augmented_right_mul (a := ϑ) (φ := φ) (φ' := φ - ϑ) v 1
    (fun i i' h => by obtain rfl := diag h; exact compare_shift_self ϑ (l i)) (by linarith))
  have h₂ := rank_le_of_comparison d (l := fun i => shift2 ϑ (l i)) (l' := l) (compare_augmented_right_mul (a := -ϑ) (φ := φ - ϑ) (φ' := φ) v 1
    (fun i i' h => by obtain rfl := diag h; exact compare_self_shift ϑ (l i)) (by linarith))
  rw [Matrix.mul_one] at h₁ h₂
  linarith
theorem rank_blockDiagonal (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → StageRepresentative A σ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → StageRepresentative A σ) :
    r d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') = r d φ v l + r d φ v' l' := by
  have add : ∀ J, rankNumerator d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') J = rankNumerator d φ v l J + rankNumerator d φ v' l' J := by
    intro J
    refine (volume_augmented_block_triangular d _ φ v 0 v' J).trans (.trans (congrArg (d.rationalVolume _) ?_)
      (d.rationalVolume_blockDiagonal (SubFamily.word _ J) (SubFamily.word _ J) _ _))
    refine congrArg (Matrix.fromBlocks _ · 0 _) ?_
    ext j (p | k)
    exacts [mul_eq_zero_of_left Int.cast_zero _, rfl]
  have lim := tendsto_rankNumerator_div d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l')
  simp only [add, add_div, Fintype.card_sum, Nat.cast_add] at lim
  linarith [tendsto_nhds_unique lim ((tendsto_rankNumerator_div d φ v l).add (tendsto_rankNumerator_div d φ v' l'))]
theorem rank_mul_right_le (φ : ℝ) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ) (l : κ → StageRepresentative A σ)
    (q : Matrix κ κ' ℤ) (l' : κ' → StageRepresentative A σ) (h : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) :
    r d φ (v * q) l' ≤ r d φ v l := by
  simpa using rank_le_of_comparison d (compare_augmented_right_mul (φ := φ) (φ' := φ) v q (fun i i' hq => le_iff_zero_cost_comparison.1 (h i i' hq)) (sub_self φ).le)
theorem add_rank_le_blockTriangular (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → StageRepresentative A σ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → StageRepresentative A σ) :
    r d φ v l + r d φ v' l' ≤ r d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l') := by
  have hSum : AsymptoticLE σ (fun J => rankNumerator d φ v l J + rankNumerator d φ v' l' J)
      (rankNumerator d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l')) := by
    rw [rankNumerator, rankNumerator, rankNumerator, funext (volume_augmented_block_triangular d _ φ v w v')]
    exact volume_add_le_upper_block_volume d _ (full_augmented φ v) (full_augmented φ v')
  have := hSum.normalized_volume_limit_le (by simpa only [add_div] using (tendsto_rankNumerator_div d φ v l).add (tendsto_rankNumerator_div d φ v' l'))
    (tendsto_rankNumerator_div d φ _ _)
  rw [Fintype.card_sum, Nat.cast_add] at this
  linarith
theorem rank_mul_left_le (φ : ℝ) {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ)
    (l : κ → StageRepresentative A σ) : r d φ (p * v) l ≤ r d φ v l := by
  classical
  let none : Empty → StageRepresentative A σ := Empty.elim
  have diag : ∀ {i i' : κ}, (1 : Matrix κ κ ℤ) i i' ≠ 0 → l i' ≤ l i :=
    fun h => (by_contra fun ne => h (Matrix.one_apply_ne ne) : _ = _) ▸ le_rfl
  have h₁ := add_rank_le_blockTriangular d φ (0 : Matrix ρ Empty ℤ) none v (p * v) l
  have h₂ := rank_mul_right_le d φ (Matrix.fromRows v (p * v)) l (Matrix.fromCols (0 : Matrix κ Empty ℤ) 1) (Sum.elim none l)
    (by rintro i (⟨⟨⟩⟩ | i') h; exact diag h)
  have h₃ := (volume_le_of_det_one_left_mul d φ (p := Matrix.fromBlocks 1 0 p 1) (p' := Matrix.fromBlocks 1 0 (-p) 1)
    (by simp [Matrix.fromBlocks_multiply]) (by simp) (Matrix.fromRows v 0)).normalized_volume_limit_le
    (tendsto_rankNumerator_div d φ _ l) (tendsto_rankNumerator_div d φ _ l)
  have h₄ := rank_mul_right_le d φ (Matrix.fromBlocks v 0 0 (0 : Matrix ρ' Empty ℤ)) (Sum.elim l none)
    (Matrix.fromRows 1 (0 : Matrix Empty κ ℤ)) l (by rintro (i | ⟨⟨⟩⟩) i' h; exact diag h)
  have h₅ := rank_blockDiagonal d φ v l (0 : Matrix ρ' Empty ℤ) none
  rw [rank_empty_columns d φ _ none] at h₁ h₅
  simp only [Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.mul_one,
    Matrix.one_mul, add_zero] at h₂ h₃ h₄
  linarith
theorem tendsto_unit_rank_atBot (l : StageRepresentative A σ) :
    Tendsto (fun φ => r d φ (fun _ _ : Unit => (1 : ℤ)) fun _ => l) atBot (𝓝 0) := by
  obtain ⟨c, hc⟩ := l.exists_growth_bound
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (-c)] with φ hφ using (rank_eq_zero_of_growth_bound d _ fun _ => hc.mono (le_neg.1 hφ)).symm

def rankStructure (σ : UltrafilterScale) : ShiftData (StageRepresentative A σ) where
  o := o
  sh := shift2
  shift_monotone := shift_monotone
  shift_shift_equiv_shift_add := shift_shift_equiv_shift_add
  shift_zero_le := shift_zero_le
  le_shift_of_nonneg := le_shift_of_nonneg
  r φ := fun v l => r d φ v l
  rank_empty_columns := rank_empty_columns d
  rank_append_shifted_identity := rank_append_shifted_identity d
  rank_sub_shift := rank_sub_shift d
  rank_blockDiagonal := rank_blockDiagonal d
  rank_mul_right_le := rank_mul_right_le d
  rank_mul_left_le := rank_mul_left_le d
  add_rank_le_blockTriangular := add_rank_le_blockTriangular d
  tendsto_unit_rank_atBot := tendsto_unit_rank_atBot d

variable {d} (R : (rankStructure d σ).Real)
theorem exists_lifted_group_action : ∃ a : R.C.GroupAction2 (ℕ → finiteRenamingGroup CoordSlot), ∀ g l, a.app g (R.U l) = R.U (modularAction g l) := by
  refine R.exists_lifted_group_action modularAction (fun l => .of_eq ?_) (fun g h l => .of_eq ?_) (fun g => .of_eq ?_) (fun _ _ _ => .rfl)
    fun g φ => rank_action_invariant d g φ
  · simp only [modularAction, Pi.one_apply, A.act.one]
  · simp only [modularAction, Pi.mul_apply, A.act.mul]
    rfl
  · simp only [rankStructure, modularAction, o, sub2, of_dist_le2]
    congr
    exact funext fun J => ((A.act.hom (g J)).mapComm _ _).trans (congrArg _ (A.act.hom (g J)).app_top)
private theorem BoundedBelowByShift.exists_shift_and_top_comparison {l : StageRepresentative A σ} (h : l.BoundedBelowByShift) :
    ∃ φ, shift2 (-φ) o ≤ l ∧ reducesTo 0 (SubFamily.top A σ Unit) (scalarMatrix σ Unit φ) l.toFamily2 l.t :=
  h.imp fun φ hφ => ⟨hφ, (top_compare_shift_origin φ).trans (le_iff_zero_cost_comparison.1 hφ)⟩
theorem BoundedBelowByShift.eventually_map_eq_top {l : StageRepresentative A σ} (h : l.BoundedBelowByShift) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l.S J).map (l.t J) : A.M.Sub Unit) = ⊤ :=
  let ⟨φ, _, hφ⟩ := h.exists_shift_and_top_comparison
  hφ.intervalModel (full_scaled_identity φ)
theorem BoundedBelowByShift.U {l : StageRepresentative A σ} (h : l.BoundedBelowByShift) : R.U l ∈ R.C.L Unit ∧
    (∃ φ, R.C.scale2 φ R.C.o ≤ R.U l ∧ R.U l ≤ R.C.scale2 (-φ) R.C.o) ∧
    Tendsto (fun J => d.rationalVolume (l.S J) (l.t J) / σ.u J) σ.𝒰 (𝓝 (R.C.toMeasuredLattice.volume3 (R.U l))) := by
  obtain ⟨φ, hφ, floor⟩ := h.exists_shift_and_top_comparison
  obtain ⟨c, hc⟩ := l.exists_growth_bound
  have hOriginMem : R.C.o ∈ R.C.C Unit := R.origin2 ▸ R.mem _
  have hShiftOrigin : ∀ ψ, R.U (shift2 (-ψ) o) = R.C.scale2 ψ R.C.o := fun ψ => by
    rw [← R.origin2]
    exact (R.shift4 (-ψ) o).trans (by rw [neg_neg]; rfl)
  have low : R.C.scale2 φ R.C.o ≤ R.U l := hShiftOrigin φ ▸ R.mono hφ
  have high : R.U l ≤ R.C.scale2 (-c) R.C.o :=
    hShiftOrigin (-c) ▸ R.mono (le_iff_zero_cost_comparison.2 ((hc.compare_scaled_identity_of_bound (X := l.toFamily2)).trans (top_compare_shift_origin (-c))))
  have shifted_unit_eq_shift_base : R.C.joinShiftedUnit φ (R.U l) = R.U l := by rwa [Closed2.joinShiftedUnit, Closed2.pow_unit, sup_eq_left]
  refine ⟨shifted_unit_eq_shift_base ▸ R.C.supShiftedOriginMem φ _ (R.mem l), ⟨max φ c, (Closed2.shift_antitone (le_max_left _ _) hOriginMem).trans low,
    high.trans (Closed2.shift_antitone (neg_le_neg (le_max_right _ _)) hOriginMem)⟩, ?_⟩
  let v : Matrix Unit Unit ℤ := 1
  have span : SubmoduleModel.Sub.span_bounded_elements_eq_top v (fun _ => R.U l) = R.U l := by
    rw [SubmoduleModel.Sub.span_bounded_elements_eq_top, Finset.univ_unique, Finset.sup_singleton]
    exact SubmoduleModel.Sub.map_one2 (R.U l)
  have one : ∀ J, vectorTimesRow (X := l.toFamily2) (v · ()) l.t J = l.t J := fun J => by
    ext
    simp [vectorTimesRow, v]
  have up := (reducesTo.of_eq2 fun J => (one J).symm).trans
    (compare_column_augmented (X := fun _ => l.toFamily2) (t := fun _ => l.t) φ v ())
  have down := lowSup_le_pow (X := fun _ => l.toFamily2) (t := fun _ => l.t) (v := v) (fun _ => .of_eq2 one) floor
  rw [← shifted_unit_eq_shift_base, ← span, R.value]
  exact tendsto_div_of_mutual_bounds (down.volume_le_of_zero_error d (full_augmented φ v)) (up.volume_le_of_zero_error d (floor.intervalModel (full_scaled_identity φ)))
    (tendsto_rankNumerator_div d φ v fun _ => l)

end StageRepresentative
end AuxiliaryTheory
