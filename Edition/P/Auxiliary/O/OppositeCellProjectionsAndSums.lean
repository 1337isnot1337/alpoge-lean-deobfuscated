/- Reading edition
Uses idempotent projections from opposite filtrations to describe opposite cells, proves
their existence and disjointness properties, and computes weighted sums of step dimensions
for integer step filtrations in terms of norm, moment, and mass.
-/

module
public import P.Auxiliary.S.SymmetricPowerSlotFiltrations
public import P.Auxiliary.I.InvariantSubspacesAndIdempotents

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace AuxiliaryTheory.LocalModels
namespace Filtration11
open SubmoduleModel.Sub FiniteRankModel MetricCone
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (c : CellDecomposition M)

def gradedComponent (m : ℤ) : M.Sub Unit := c.z.step m ⊓ c.z'.step (-m)

structure IsCellProjection (m : ℤ) (π : Module.End K M.W) : Prop where
  mem : ∀ w, (fun _ => π w) ∈ (gradedComponent c m).1
  fix : ∀ w, (fun _ => w) ∈ (gradedComponent c m).1 → π w = w
  sub : ∀ w, (fun _ => w) ∈ (c.z.step m).1 → (fun _ => w - π w) ∈ (c.z.step (m + 1)).1
  zero : ∀ w, (fun _ => w) ∈ (c.z.step (m + 1)).1 → π w = 0
  keep : ∀ S : M.Sub Unit, Filtration2.IsCellSplit c.z c.z' S → ∀ w, (fun _ => w) ∈ S.1 → (fun _ => π w) ∈ S.1

private theorem proj_apply_proj (m : ℤ) (w : M.W) :
    (c.exists_idempotent_of_opposite.choose m).1 ((c.exists_idempotent_of_opposite.choose m).1 w) = (c.exists_idempotent_of_opposite.choose m).1 w :=
  LinearMap.congr_fun (congrArg Subtype.val (c.exists_idempotent_of_opposite.choose_spec.1 m)) w

private theorem sum_proj_apply_eq_self (w : M.W) : ∑ l ∈ Finset.Icc (-(c.R : ℤ)) c.R, (c.exists_idempotent_of_opposite.choose l).1 w = w := by
  simpa using LinearMap.congr_fun (congrArg Subtype.val c.exists_idempotent_of_opposite.choose_spec.2.2.1) w

private theorem proj_apply_proj_of_ne {l m : ℤ} (h : l ≠ m) (w : M.W) :
    (c.exists_idempotent_of_opposite.choose l).1 ((c.exists_idempotent_of_opposite.choose m).1 w) = 0 :=
  LinearMap.congr_fun (congrArg Subtype.val (c.exists_idempotent_of_opposite.choose_spec.2.1 l m h)) w

private theorem proj_eq_zero_of_mem_iSup_of_not {P : ℤ → Prop} {l : ℤ} (hl : ¬ P l) {w : M.W} (h : (fun _ => w) ∈
    (⨆ i, ⨆ (_ : P i), SubmoduleModel.Sub.mapEnd (c.exists_idempotent_of_opposite.choose i) (⊤ : M.Sub Unit)).1) :
    (c.exists_idempotent_of_opposite.choose l).1 w = 0 := by
  have hle : (⨆ i, ⨆ (_ : P i), SubmoduleModel.Sub.mapEnd (c.exists_idempotent_of_opposite.choose i) (⊤ : M.Sub Unit)) ≤
      SubmoduleModel.Sub.comapEnd (c.exists_idempotent_of_opposite.choose l) ⊥ := iSup₂_le fun i hi => (SubmoduleModel.Sub.gc_mapEnd_comapEnd _).le_iff_le.1 (by
    rw [← SubmoduleModel.Sub.mapEnd_mul, c.exists_idempotent_of_opposite.choose_spec.2.1 l i (fun e => hl (e ▸ hi)), SubmoduleModel.Sub.mapEnd_zero])
  exact congrFun (SubmoduleModel.Sub.mem_bot2.1 (SubmoduleModel.Sub.mem_comapEnd.1 (hle h))) ()

private theorem const_mem_step_iff_proj_eq_zero (m : ℤ) (w : M.W) :
    (fun _ => w) ∈ (c.z.step m).1 ↔ ∀ l < m, (c.exists_idempotent_of_opposite.choose l).1 w = 0 := by
  rw [c.exists_idempotent_of_opposite.choose_spec.2.2.2.2.1 m]
  refine ⟨fun h l hl => proj_eq_zero_of_mem_iSup_of_not c (P := fun i => i ≥ m) (not_le.2 hl) h, fun h => ?_⟩
  rw [show (fun _ : Unit => w) = ∑ l ∈ Finset.Icc (-(c.R : ℤ)) c.R, fun _ => (c.exists_idempotent_of_opposite.choose l).1 w by
    funext; simp [Finset.sum_apply, sum_proj_apply_eq_self]]
  refine Submodule.sum_mem _ fun l _ => ?_
  by_cases hl : l < m
  · simp only [h l hl]; exact Submodule.zero_mem _
  · exact (le_iSup₂ (f := fun i (_ : i ≥ m) => SubmoduleModel.Sub.mapEnd (c.exists_idempotent_of_opposite.choose i) (⊤ : M.Sub Unit)) l
      (not_lt.1 hl)) ⟨fun _ => w, trivial, rfl⟩

private theorem mem_step_succ_iff_proj_eq_zero (m : ℤ) (w : M.W) :
    (fun _ => w) ∈ (c.z.step ((m : ℝ) + 1)).1 ↔ ∀ l ≤ m, (c.exists_idempotent_of_opposite.choose l).1 w = 0 := by
  simpa only [Int.cast_add, Int.cast_one, Int.lt_add_one_iff] using const_mem_step_iff_proj_eq_zero c (m + 1) w

private theorem proj_eq_zero_of_mem_opposite_step {m : ℤ} {w : M.W} (h : (fun _ => w) ∈ (c.z'.step (-m)).1) {l : ℤ} (hl : m < l) :
    (c.exists_idempotent_of_opposite.choose l).1 w = 0 :=
  proj_eq_zero_of_mem_iSup_of_not c (P := fun i => i ≤ m) (not_le.2 hl) (c.exists_idempotent_of_opposite.choose_spec.2.2.2.2.2.1 m ▸ h)

private theorem oppositeCell_eq_map_proj (m : ℤ) : gradedComponent c m = SubmoduleModel.Sub.mapEnd (c.exists_idempotent_of_opposite.choose m) ⊤ :=
  (c.exists_idempotent_of_opposite.choose_spec.2.2.2.1 m).symm

theorem exists_projection (m : ℤ) : ∃ π, IsCellProjection c m π := by
  refine ⟨(c.exists_idempotent_of_opposite.choose m).1, fun w => oppositeCell_eq_map_proj c m ▸ ⟨fun _ => w, trivial, rfl⟩, fun w hw => ?_,
    fun w hw => (mem_step_succ_iff_proj_eq_zero c m _).2 fun l hl => ?_, fun w hw => (mem_step_succ_iff_proj_eq_zero c m w).1 hw m le_rfl,
    fun S hS w hw => (c.exists_idempotent_of_opposite.choose_spec.2.2.2.2.2.2 S).1 hS m ⟨_, hw, rfl⟩⟩
  · obtain ⟨v, -, hWitness⟩ := (oppositeCell_eq_map_proj c m ▸ hw : (fun _ => w) ∈ (SubmoduleModel.Sub.mapEnd _ ⊤).1)
    rw [← congrFun hWitness ()]
    exact proj_apply_proj c m (v ())
  · rcases hl.lt_or_eq with hl | rfl
    · rw [map_sub, (const_mem_step_iff_proj_eq_zero c m w).1 hw l hl, proj_apply_proj_of_ne c hl.ne, sub_zero]
    · rw [map_sub, proj_apply_proj, sub_self]

theorem step_succ_inf_oppositeCell_eq_bot (m : ℤ) : c.z.step (m + 1) ⊓ gradedComponent c m = ⊥ := by
  refine eq_bot_iff.2 fun v hWitness => (Submodule.mem_bot K).2 (funext fun u => ?_)
  obtain ⟨h₁, -, h₂⟩ := hWitness
  rw [show v = fun _ => v u from funext fun _ => rfl] at h₁ h₂
  rw [← sum_proj_apply_eq_self c (v u)]
  exact Finset.sum_eq_zero fun l _ => (le_or_gt l m).elim ((mem_step_succ_iff_proj_eq_zero c m _).1 h₁ l) (proj_eq_zero_of_mem_opposite_step c h₂)

theorem oppositeCell_eq_bot_of_lt_neg_radius {m : ℤ} (h : m < -c.R) : gradedComponent c m = ⊥ := by
  have h0 : c.exists_idempotent_of_opposite.choose m = 0 := by
    calc c.exists_idempotent_of_opposite.choose m = c.exists_idempotent_of_opposite.choose m * ∑ l ∈ Finset.Icc (-(c.R : ℤ)) c.R,
        c.exists_idempotent_of_opposite.choose l := by rw [c.exists_idempotent_of_opposite.choose_spec.2.2.1, mul_one]
      _ = 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun l hl =>
          c.exists_idempotent_of_opposite.choose_spec.2.1 m l (by have := (Finset.mem_Icc.1 hl).1; omega)
  rw [oppositeCell_eq_map_proj, h0, SubmoduleModel.Sub.mapEnd_zero]

theorem sum_dim_cell_subspaces_le {T : M.Sub Unit} {Y : ℕ → M.Sub Unit} (N : ℕ) (hT : ∀ i < N, Y i ≤ T)
    (hY : ∀ i, Y i ≤ gradedComponent c (c.R - i)) : ∑ i ∈ Finset.range N, size2 (Y i) ≤ size2 T := by
  have hYLeStep : ∀ n i, i < n → Y i ≤ c.z.step ((c.R - n : ℤ) + 1) := fun n i hi =>
    (hY i).trans (inf_le_left.trans (c.z.anti (by
      push_cast; linarith [(by exact_mod_cast hi : (i : ℝ) + 1 ≤ n)])))
  have hsum : ∀ n, size2 ((Finset.range n).sup Y) = ∑ i ∈ Finset.range n, size2 (Y i) := by
    intro n
    induction n with
    | zero => simp [dim_bot]
    | succ n ih =>
      have hd : Y n ⊓ (Finset.range n).sup Y = ⊥ := by
        refine eq_bot_iff.2 ((inf_le_inf (hY n) (Finset.sup_le fun i hi =>
          hYLeStep n i (Finset.mem_range.1 hi))).trans ?_)
        rw [inf_comm]
        exact (step_succ_inf_oppositeCell_eq_bot c (c.R - n)).le
      have h := dim_sup_add_dim_inf (Y n) ((Finset.range n).sup Y)
      rw [hd, dim_bot] at h
      rw [Finset.sum_range_succ, Finset.range_add_one, Finset.sup_insert, ← ih]; linarith
  rw [← hsum]
  exact dim_mono (Finset.sup_le fun i hi => hT i (Finset.mem_range.1 hi))

theorem oppositeCell_inf_step_le_box_step {x : M.F} {R q : ℕ} (hx : IsIntegerStep x R) (hq : q ≠ 0) (m a : ℤ) :
    gradedComponent c m ⊓ x.step a ≤ (x ⊞₂ (q : ℝ≥0) • c.z').step (a - q * m : ℤ) := by
  have hq' : ((q : ℝ≥0)) ≠ 0 := by exact_mod_cast hq
  rw [IsIntegerStep.box_step_eq_iSup_int hx (c.boundedBy_dual.smul q)]
  refine le_trans ?_ (le_iSup _ a)
  refine le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans (le_of_eq ?_)))
  rw [Filtration2.smul_step_of_ne_zero hq']
  congr 1; push_cast; field_simp; ring

theorem trunc_action_eq_restrict {q e : ℕ} (x : Fin e → M.W) (i : Fin q) :
    act2 M.W (trunc K q e) x i = if h : (i : ℕ) < e then x ⟨i, h⟩ else 0 := by
  rw [arithmeticAction_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun j _ hj => ?_) (by simp)]
    · simp [trunc]
    · simp [trunc, show (i : ℕ) ≠ j from fun e => hj (Fin.ext e.symm)]
  · exact Finset.sum_eq_zero fun j _ => by simp [trunc, show (i : ℕ) ≠ j by omega]

theorem IsCellProjection.projected_coeff_mem_gradedJetSpace {𝔟 : SaturatedFamily M} {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {κ : Fin e → M.W}
    (hκ : act2 M.W (symPowMatrix g e) κ ∈ (𝔟.b e).1) {i : Fin e}
    (h : ∀ i' : Fin e, (fun _ => κ i') ∈ (c.z.step (c.R - i' + if (i' : ℕ) < i then 1 else 0)).1)
    {π} (hπ : IsCellProjection c (c.R - i) π) : (fun _ => π (κ i)) ∈ (𝔟.gradedJetSpace g c).1 := by
  by_cases hi : (i : ℕ) ≤ 2 * c.R
  · have hc : (((c.R : ℤ) - (i : ℕ) : ℤ) : ℝ) = (c.R : ℝ) - (i : ℕ) := by push_cast; ring
    have hKappaMem : (fun _ => κ i) ∈ (c.z.step (((c.R : ℤ) - (i : ℕ) : ℤ) : ℝ)).1 := by
      rw [hc]; simpa using h i
    have hlead : (fun _ => κ i) ∈ ((𝔟.jets g (2 * c.R + 1) ⊓ productSub fun i' : Fin (2 * c.R + 1) =>
        c.z.step (c.R - i' + if (i' : ℕ) < (i : ℕ) then 1 else 0)).map (coord2 K _ i)).1 := by
      refine ⟨act2 M.W (trunc K (2 * c.R + 1) e) κ, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
      · exact (le_iSup (fun e' => ((𝔟.b e').comap2 (symPowMatrix g e')).map (trunc K (2 * c.R + 1) e')) e)
          ⟨κ, hκ, rfl⟩
      · refine (mem_sigmaTensor_iff _ _).2 fun i' => ?_
        rw [trunc_action_eq_restrict]
        by_cases h' : (i' : ℕ) < e <;> simp only [h', ↓reduceDIte]
        exacts [h ⟨i', h'⟩, Submodule.zero_mem _]
      · funext u
        rw [arithmeticAction_apply, Finset.sum_eq_single ⟨i, by omega⟩ (fun j _ hj => ?_) (by simp)]
        · simp [coord2, trunc_action_eq_restrict]
        · simp [coord2, show (j : ℕ) ≠ i from fun e => hj (Fin.ext e)]
    have hcell : (fun _ => π (κ i)) ∈ (𝔟.leadingCoefficientSpace g c.z c.R i).1 := by
      rw [← sub_sub_cancel (fun _ : Unit => κ i) (fun _ => π (κ i))]
      refine Submodule.sub_mem _ (Submodule.mem_sup_left hlead) (Submodule.mem_sup_right ?_)
      rw [← hc]; exact hπ.sub (κ i) hKappaMem
    have hPiKappaMem : (fun _ => π (κ i)) ∈ (c.z'.step (((i : ℕ) : ℝ) - c.R)).1 := by
      rw [← neg_sub, ← hc]
      exact (Submodule.mem_inf.1 (hπ.mem (κ i))).2
    exact (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.leadingCoefficientSpace g c.z c.R j ⊓ c.z'.step (j - c.R))
      ⟨i, by omega⟩) (Submodule.mem_inf.2 ⟨hcell, hPiKappaMem⟩)
  · have hm := hπ.mem (κ i)
    rw [oppositeCell_eq_bot_of_lt_neg_radius c (m := c.R - i) (by omega)] at hm
    rw [(Submodule.mem_bot K).1 hm]; exact Submodule.zero_mem _

theorem sum_range_partial_sums (f : ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ Finset.range N, ∑ i ∈ Finset.range (d + 1), f i = ∑ i ∈ Finset.range N, (N - i : ℝ) * f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Finset.sum_range_succ, Nat.cast_succ, add_sub_right_comm _ (1 : ℝ), add_mul, one_mul,
      Finset.sum_add_distrib]
    ring

private theorem sum_range_sub_eq_triangular (k : ℕ) : ∑ i ∈ Finset.range k, ((k : ℝ) - i) = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Finset.sum_range_succ, Nat.cast_succ, add_sub_right_comm _ (1 : ℝ), Finset.sum_add_distrib, ih,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring

variable {x : M.F} {R : ℕ}

private theorem step_eq_top_of_le_neg_bound (hx : IsIntegerStep x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ :=
  top_unique (hx.2.1 ▸ x.anti ha)

private theorem weighted_step_dim_sum_eq (hx : IsIntegerStep x R) {N : ℕ} (hN : 2 * R ≤ N) :
    ∑ i ∈ Finset.range N, (N - i : ℝ) * size2 (x.step (R - i)) =
      (norm2 x ^ 2 + (2 * (N - R) + 1) * x.mean2 + (N - R) * (N - R + 1) * M.mass2) / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  have htop : ∀ i : ℕ, size2 (x.step (R - (2 * R + i : ℕ))) = M.mass2 := fun i => by
    rw [step_eq_top_of_le_neg_bound hx (by push_cast; linarith), dim_top]; simp
  have hxFirstProp := hx.state_comparison_of_same_subset
  have hxSecondProp := hx.norm_sq_eq_weighted_step_sum
  set A := ∑ i ∈ Finset.range (2 * R), size2 (x.step (R - i))
  set B := ∑ i ∈ Finset.range (2 * R), (i : ℝ) * size2 (x.step (R - i))
  have h1 : ∑ i ∈ Finset.range (2 * R), (((2 * R + k : ℕ) : ℝ) - i) * size2 (x.step (R - i)) =
      (2 * R + k) * A - B := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  have h2 : ∑ i ∈ Finset.range (2 * R), (2 * ((R : ℝ) - i) - 1) * size2 (x.step (R - i)) =
      (2 * R - 1) * A - 2 * B := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∑ i ∈ Finset.range k, (((2 * R + k : ℕ) : ℝ) - ((2 * R + i : ℕ) : ℝ)) *
      size2 (x.step (R - (2 * R + i : ℕ))) = k * (k + 1) / 2 * M.mass2 := by
    simp only [htop]
    rw [← Finset.sum_mul, ← sum_range_sub_eq_triangular k]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [Finset.sum_range_add, h1, h3]
  push_cast
  linear_combination (-(2 * R + 2 * k + 1 : ℝ) / 2) * hxFirstProp + (-1 / 2 : ℝ) * (hxSecondProp + h2)

theorem sum_step_formula (hx : IsIntegerStep x R) {N : ℕ} (hN : 2 * R ≤ N) :
    ∑ i ∈ Finset.range N, size2 (x.step (R - i)) = x.mean2 + (N - R) * M.mass2 ∧
    ∑ i ∈ Finset.range N, (N - i : ℝ) * size2 (x.step (R - i)) =
      (norm2 x ^ 2 + (2 * (N - R) + 1) * x.mean2 + (N - R) * (N - R + 1) * M.mass2) / 2 := by
  refine ⟨?_, weighted_step_dim_sum_eq hx hN⟩
  have h1 := weighted_step_dim_sum_eq hx (N := N + 1) (by omega)
  have h0 := weighted_step_dim_sum_eq hx hN
  have hN' : size2 (x.step (R - N)) = M.mass2 := by
    have : (2 * R : ℝ) ≤ N := by exact_mod_cast hN
    rw [step_eq_top_of_le_neg_bound hx (by linarith), dim_top]; simp
  have hs := sum_range_partial_sums (fun i => size2 (x.step (R - i))) (N + 1)
  rw [Finset.sum_range_succ (fun d => ∑ i ∈ Finset.range (d + 1), size2 (x.step (R - i))) N, sum_range_partial_sums,
    Finset.sum_range_succ (fun i => size2 (x.step (R - i))) N, hN'] at hs
  push_cast at h1 hs
  linarith

theorem triangular_sum_dim_le_moment_deficits (hx : IsIntegerStep x R) {a : ℝ} {s : ℕ} (ha : a + s = R) {n : ℕ} (hn : 2 * R ≤ n) :
    ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1), size2 (x.step (a - i)) ≤
      ((n + 2).choose 2 : ℕ) * M.mass2 - (n + 1) * PrimeCoordinates.linearMomentDeficit x a + PrimeCoordinates.quadraticMomentDeficit x a := by
  obtain rfl : a = R - s := by linarith
  rw [sum_range_partial_sums (fun i => size2 (x.step (R - s - i))) (n + 1)]
  have hb := weighted_step_dim_sum_eq hx (N := s + (n + 1)) (by omega)
  rw [Finset.sum_range_add] at hb
  have ht : ∀ i ∈ Finset.range (n + 1),
      (((s + (n + 1) : ℕ) : ℝ) - ((s + i : ℕ) : ℝ)) * size2 (x.step (R - ((s + i : ℕ) : ℝ))) =
        (((n + 1 : ℕ) : ℝ) - i) * size2 (x.step (R - s - i)) := fun i _ => by
    push_cast; ring_nf
  rw [Finset.sum_congr rfl ht] at hb
  have hnn : 0 ≤ ∑ i ∈ Finset.range s, (((s + (n + 1) : ℕ) : ℝ) - i) * size2 (x.step (R - i)) := by
    refine Finset.sum_nonneg fun i hi => mul_nonneg ?_ ENNReal.toReal_nonneg
    have : (i : ℝ) < s := by exact_mod_cast Finset.mem_range.1 hi
    push_cast; linarith
  rw [Nat.cast_choose_two, PrimeCoordinates.linearMomentDeficit, PrimeCoordinates.quadraticMomentDeficit]
  push_cast at hb hnn ⊢
  linear_combination hb + hnn

end Filtration11
end AuxiliaryTheory.LocalModels
