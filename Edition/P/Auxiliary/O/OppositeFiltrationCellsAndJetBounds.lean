/- Reading edition
Constructs projections onto opposite filtration cells, relates projected coefficients to
graded jet spaces, and bounds triangular dimension sums using moment deficits.
-/

module

public import P.Auxiliary.P.ProjectiveStarSlotDimensionBounds
public import P.Auxiliary.E.EndomorphismStabilityAndCellSplitting

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace AuxiliaryTheory.LocalModels
namespace ProjectiveStarData
open SubmoduleModel.Sub FiniteRankModel MetricCone
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (c : CellDecomposition M)

def oppositeCell (m : ℤ) : M.Sub Unit := c.z.step m ⊓ c.z'.step (-m)

structure IsCellProjection (m : ℤ) (π : Module.End K M.W) : Prop where
  mem : ∀ w, (fun _ => π w) ∈ (oppositeCell c m).1
  fix : ∀ w, (fun _ => w) ∈ (oppositeCell c m).1 → π w = w
  sub : ∀ w, (fun _ => w) ∈ (c.z.step m).1 → (fun _ => w - π w) ∈ (c.z.step (m + 1)).1
  zero : ∀ w, (fun _ => w) ∈ (c.z.step (m + 1)).1 → π w = 0
  keep : ∀ S : M.Sub Unit, Filtration2.IsCellSplit c.z c.z' S → ∀ w, (fun _ => w) ∈ S.1 → (fun _ => π w) ∈ S.1

theorem exists_projection (m : ℤ) : ∃ π, IsCellProjection c m π := by
  obtain ⟨π, idem, hPiOrthogonal, sum, hPiRange, up, -, keep⟩ := c.exists_idempotent_of_opposite
  have hPiIdempotent : ∀ i w, (π i).1 ((π i).1 w) = (π i).1 w := fun i w =>
    LinearMap.congr_fun (congrArg Subtype.val (idem i)) w
  have hProjOrth : ∀ i i', i ≠ i' → ∀ w, (π i).1 ((π i').1 w) = 0 := fun i i' h w =>
    LinearMap.congr_fun (congrArg Subtype.val (hPiOrthogonal i i' h)) w
  have mem : ∀ i w, (fun _ => (π i).1 w) ∈ (oppositeCell c i).1 := fun i w => (hPiRange i).le ⟨fun _ => w, trivial, rfl⟩
  have kill : ∀ i n : ℤ, i < n → ∀ w, (fun _ => w) ∈ (c.z.step n).1 → (π i).1 w = 0 := fun i n h w hw => by
    have : c.z.step n ≤ mapEnd (1 - π i) ⊤ := (up n).trans_le <| iSup₂_le fun i' hi' => by
      rintro _ ⟨x, -, rfl⟩
      exact ⟨fun u => (π i').1 (x u), trivial, funext fun u => by simp [hProjOrth i i' (by omega)]⟩
    obtain ⟨x, -, e⟩ := this hw
    rw [← congrFun e ()]
    simp [hPiIdempotent]
  refine ⟨(π m).1, mem m, fun w hw => ?_, fun w hw => ?_, fun w hw => kill m (m + 1) (by omega) w ?_,
    fun S hS w hw => (keep S).1 hS m ⟨_, hw, rfl⟩⟩
  · obtain ⟨x, -, e⟩ := (hPiRange m).ge hw
    rw [← congrFun e ()]
    exact hPiIdempotent m _
  · have e : (fun _ : Unit => w - (π m).1 w) =
        ∑ i ∈ Finset.Icc (-(c.R : ℤ)) c.R, fun _ : Unit => (π i).1 (w - (π m).1 w) := by
      funext u
      simpa using (LinearMap.congr_fun (congrArg Subtype.val sum) (w - (π m).1 w)).symm
    rw [e]
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases lt_trichotomy i m with h | rfl | h
    · rw [map_sub, kill i m h w hw, hProjOrth i m h.ne, sub_zero]
      exact Submodule.zero_mem _
    · rw [map_sub, hPiIdempotent, sub_self]
      exact Submodule.zero_mem _
    · exact c.z.anti (by exact_mod_cast h) (mem i _).1
  · exact_mod_cast hw

theorem step_succ_inf_oppositeCell_eq_bot (m : ℤ) : c.z.step (m + 1) ⊓ oppositeCell c m = ⊥ := by
  obtain ⟨π, hπ⟩ := exists_projection c m
  exact le_bot_iff.1 fun x hx => mem_bot2.2 (funext fun _ => (hπ.fix _ hx.2).symm.trans (hπ.zero _ hx.1))

theorem oppositeCell_eq_bot_of_lt_neg_radius {m : ℤ} (h : m < -c.R) : oppositeCell c m = ⊥ :=
  le_bot_iff.1 (inf_le_right.trans ((c.z'.anti (by exact_mod_cast (by omega : (c.R : ℤ) + 1 ≤ -m))).trans
    c.boundedBy_dual.2.2.le))

theorem sum_dim_cell_subspaces_le {T : M.Sub Unit} {Y : ℕ → M.Sub Unit} (N : ℕ) (hT : ∀ i < N, Y i ≤ T)
    (hY : ∀ i, Y i ≤ oppositeCell c (c.R - i)) : ∑ i ∈ Finset.range N, relativeDimension (Y i) ≤ relativeDimension T := by
  have h : ∀ n ≤ N, ∑ i ∈ Finset.range n, relativeDimension (Y i) ≤ relativeDimension (M := M) (T ⊓ c.z.step ((c.R - n : ℤ) + 1)) := by
    intro n hn
    induction n with
    | zero => simpa using dim_nonneg _
    | succ n ih =>
      have h₁ := dim_sup_add_dim_inf (M := M) (T ⊓ c.z.step ((c.R - n : ℤ) + 1)) (Y n)
      have h₂ : T ⊓ c.z.step ((c.R - n : ℤ) + 1) ⊓ Y n = ⊥ :=
        le_bot_iff.1 ((inf_le_inf inf_le_right (hY n)).trans (step_succ_inf_oppositeCell_eq_bot c _).le)
      have h₃ : T ⊓ c.z.step ((c.R - n : ℤ) + 1) ⊔ Y n ≤ T ⊓ c.z.step ((c.R - (n + 1 : ℕ) : ℤ) + 1) :=
        sup_le (inf_le_inf_left _ (c.z.anti (by push_cast; linarith)))
          (le_inf (hT n hn) ((hY n).trans (inf_le_left.trans (c.z.anti (by push_cast; linarith)))))
      rw [h₂, dim_bot] at h₁
      rw [Finset.sum_range_succ]
      linarith [ih (by omega), dim_mono h₃]
  exact (h N le_rfl).trans (dim_mono inf_le_left)

theorem oppositeCell_inf_step_le_box_step {x : M.F} {R q : ℕ} (hx : IsIntegerStep x R) (hq : q ≠ 0) (m a : ℤ) :
    oppositeCell c m ⊓ x.step a ≤ (x ⊞₂ (q : ℝ≥0) • c.z').step (a - q * m : ℤ) := by
  rw [hx.box_step_eq_iSup_int (c.boundedBy_dual.smul q)]
  refine le_iSup_of_le a (le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans ?_)))
  rw [Filtration2.smul_step_of_ne_zero (by exact_mod_cast hq)]
  refine c.z'.anti (le_of_eq ?_)
  push_cast
  field_simp
  ring

theorem trunc_action_eq_restrict {q e : ℕ} (x : Fin e → M.W) (i : Fin q) :
    matrixAction M.W (trunc K q e) x i = if h : (i : ℕ) < e then x ⟨i, h⟩ else 0 := by
  rw [matrixAction_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun j _ hj => by simp [trunc, Fin.ext_iff.not.1 hj.symm]) (by simp)]
    simp [trunc]
  · exact Finset.sum_eq_zero fun j _ => by rw [trunc, ite_eq_right (by omega), zero_smul]

theorem IsCellProjection.projected_coeff_mem_gradedJetSpace {𝔟 : SaturatedFamily M} {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {κ : Fin e → M.W}
    (hκ : matrixAction M.W (symPowMatrix g e) κ ∈ (𝔟.b e).1) {i : Fin e}
    (h : ∀ i' : Fin e, (fun _ => κ i') ∈ (c.z.step (c.R - i' + if (i' : ℕ) < i then 1 else 0)).1)
    {π} (hπ : IsCellProjection c (c.R - i) π) : (fun _ => π (κ i)) ∈ (𝔟.gradedJetSpace g c).1 := by
  rcases lt_or_ge (2 * c.R) i with hi | hi
  · exact bot_le (a := 𝔟.gradedJetSpace g c) ((oppositeCell_eq_bot_of_lt_neg_radius c (by omega)).le (hπ.mem _))
  have hcell : (fun _ => κ i) ∈ (𝔟.leadingCoefficientSpace g c.z c.R i).1 := by
    refine le_sup_left (b := c.z.step (c.R - i + 1)) (a := SubmoduleModel.Sub.map _ _) ⟨matrixAction M.W (trunc K _ e) κ, ⟨?_, ?_⟩, ?_⟩
    · exact le_iSup (fun e => (((𝔟.b e).comap2 (symPowMatrix g e)).map (trunc K (2 * c.R + 1) e) : M.Sub _)) e ⟨κ, hκ, rfl⟩
    · refine (mem_productSub_iff _ _).2 fun i' => ?_
      rw [trunc_action_eq_restrict]
      by_cases h₁ : (i' : ℕ) < e
      · rw [dite_eq_left h₁]
        exact h ⟨i', h₁⟩
      · rw [dite_eq_right h₁]
        exact Submodule.zero_mem _
    · funext _
      rw [matrixAction_apply, Finset.sum_eq_single ⟨i, by omega⟩
        (fun j _ hj => by rw [coord2, ite_eq_right fun h => hj (Fin.ext h), zero_smul]) (by simp)]
      simp [coord2, trunc_action_eq_restrict]
  rw [← SaturatedFamily.gradedJetSpace_slice_eq_leading hg 𝔟 c i hi] at hcell
  obtain ⟨y, hy, y', hy', e⟩ := mem_sup2.1 hcell
  rw [← congrFun e (), Pi.add_apply, map_add, hπ.zero (y' ()) (by simpa using hy'), add_zero]
  exact hπ.keep _ (SaturatedFamily.isCellSplit_gradedJetSpace hg 𝔟 c) _ hy.1

theorem sum_range_partial_sums (f : ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ Finset.range N, ∑ i ∈ Finset.range (d + 1), f i = ∑ i ∈ Finset.range N, (N - i : ℝ) * f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc,
      ← Finset.sum_add_distrib]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring

variable {x : M.F} {R : ℕ}

theorem sum_dim_step (hx : IsIntegerStep x R) {N : ℕ} (hN : 2 * R ≤ N) :
    ∑ i ∈ Finset.range N, relativeDimension (x.step (R - i)) = x.firstMoment + (N - R) * M.mass2 ∧
    ∑ i ∈ Finset.range N, (N - i : ℝ) * relativeDimension (x.step (R - i)) =
      (norm2 x ^ 2 + (2 * (N - R) + 1) * x.firstMoment + (N - R) * (N - R + 1) * M.mass2) / 2 := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h₁ := hx.firstMoment_add_eq_step_sum
    have h₂ := hx.norm_sq_eq_weighted_step_sum
    have e : ∑ i ∈ Finset.range (2 * R), ((2 * R : ℕ) - i : ℝ) * relativeDimension (x.step (R - i)) =
        (∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * relativeDimension (x.step (R - i)) +
          (2 * R + 1) * ∑ i ∈ Finset.range (2 * R), relativeDimension (x.step (R - i))) / 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [e, ← h₁, h₂]
    push_cast
    constructor <;> ring
  | succ N hN ih =>
    have top : relativeDimension (x.step (R - N)) = M.mass2 := by
      have : (2 * R : ℝ) ≤ N := by exact_mod_cast hN
      rw [top_unique (hx.2.1.ge.trans (x.anti (by linarith)))]
      rfl
    rw [← sum_range_partial_sums] at ih ⊢
    rw [Finset.sum_range_succ _ N, Finset.sum_range_succ _ N, Finset.sum_range_succ _ N, ih.1, ih.2, top]
    push_cast
    constructor <;> ring

theorem triangular_sum_dim_le_moment_deficits (hx : IsIntegerStep x R) {a : ℝ} {s : ℕ} (ha : a + s = R) {n : ℕ} (hn : 2 * R ≤ n) :
    ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1), relativeDimension (x.step (a - i)) ≤
      ((n + 2).choose 2 : ℕ) * M.mass2 - (n + 1) * PrimeCoordinates.linearMomentDeficit x a + PrimeCoordinates.quadraticMomentDeficit x a := by
  have h := (sum_dim_step hx (N := s + (n + 1)) (by omega)).2
  have h₀ : 0 ≤ ∑ i ∈ Finset.range s, ((s + (n + 1) : ℕ) - i : ℝ) * relativeDimension (x.step (R - i)) :=
    Finset.sum_nonneg fun i hi => mul_nonneg
      (sub_nonneg.2 (by have := Finset.mem_range.1 hi; exact_mod_cast (by omega))) (dim_nonneg _)
  have e : ∑ i ∈ Finset.range (n + 1), ((s + (n + 1) : ℕ) - (s + i : ℕ) : ℝ) * relativeDimension (x.step (R - (s + i : ℕ))) =
      ∑ i ∈ Finset.range (n + 1), ((n + 1 : ℕ) - i : ℝ) * relativeDimension (x.step (a - i)) :=
    Finset.sum_congr rfl fun i _ => by
      rw [show (R - (s + i : ℕ) : ℝ) = a - i by push_cast; linarith]
      push_cast
      ring
  rw [Finset.sum_range_add, e, ← ha] at h
  rw [← ha] at h₀
  rw [sum_range_partial_sums, Nat.cast_choose_two, PrimeCoordinates.linearMomentDeficit, PrimeCoordinates.quadraticMomentDeficit]
  push_cast at h h₀ ⊢
  linarith

end ProjectiveStarData
end AuxiliaryTheory.LocalModels
