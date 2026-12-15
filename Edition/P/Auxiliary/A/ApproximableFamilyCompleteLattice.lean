/- Reading edition
Shows approximable families form a lattice with strictly monotone growth rate,
constructing meet and join envelopes by asymptotic approximation and deriving existence of
least upper bounds for arbitrary sets.
-/

module
public import P.Auxiliary.A.ApproximableFamiliesOverProjectiveLinePart2

@[expose] public section

open Filter Topology
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace SupremumConstruction
open ValuedLattice
variable {K : Type} [Field K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

private theorem rel_le_dist_right_of_le {L : Type*} [Lattice L] [ValuedLattice L] {a b : L} (c : L) (h : a ≤ b) :
    rel a c ≤ dist2 c b := by
  linarith [rel_triangle a b c, rel_eq_zero_of_le h, valDist_eq_rel_add_rel b c, valDist_comm b c, rel_nonneg c b]

private theorem rel_le_dist_left_of_le {L : Type*} [Lattice L] [ValuedLattice L] (a : L) {b c : L} (h : b ≤ c) :
    rel a c ≤ dist2 a b := by
  linarith [rel_triangle a b c, rel_eq_zero_of_le h, valDist_eq_rel_add_rel a b, rel_nonneg b a]

theorem isCompatible_const (S : M.Sub Unit) : UniformlyApproximable Λ fun _ => S := fun ε hε =>
  ⟨0, SaturatedFamily.const S, (SaturatedFamily.const_finiteDegree_and_degree_zero S).1, fun s => by simp [SaturatedFamily.at, SaturatedFamily.eval_const2, valDist_self, hε.le]⟩

theorem val_strictMono2 : StrictMono (ApproximableFamily.growthRate : ApproximableFamily Λ M → ℝ) := fun x y h => by
  have hle : ∀ s, x.1 s ≤ y.1 s := fun s => h.le s
  refine lt_of_le_of_ne ?_ fun he => h.ne (ApproximableFamily.ext fun s => eq_of_le_of_val_le (hle s) ?_)
  · simpa only [val_apply2] using val_mono (hle OnePoint.infty)
  · rw [val_apply2, val_apply2, he]

theorem uniformlyApproximable_of_dist_eq {g : OnePoint K → M.Sub Unit} {a : ℕ → ApproximableFamily Λ M}
    (lim : ∀ s, Tendsto (fun n => (a n).growthRate) atTop (𝓝 (val (g s))))
    (h : ∀ n s, dist2 (g s) ((a n).1 s) = |val (g s) - (a n).growthRate|) : UniformlyApproximable Λ g := by
  have hValEqInfty : ∀ s, val (g s) = val (g OnePoint.infty) := fun s => tendsto_nhds_unique (lim s) (lim _)
  refine uniformlyApproximable_of_approx fun ε hε => ?_
  obtain ⟨n, hn⟩ := ((lim OnePoint.infty).eventually (Metric.ball_mem_nhds _ hε)).exists
  have hn' := Metric.mem_ball.1 hn
  rw [Real.dist_eq] at hn'
  exact ⟨a n, fun s => by rw [h, hValEqInfty, abs_sub_comm]; exact hn'.le⟩

theorem exists_ub_tendsto_val_of_monotone (a : ℕ → ApproximableFamily Λ M) (h : Monotone a) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => (a n).growthRate) atTop (𝓝 b.growthRate) := by
  let g : OnePoint K → M.Sub Unit := fun s => ⨆ n, (a n).1 s
  have le : ∀ n s, (a n).1 s ≤ g s := fun n s => le_iSup (fun n => (a n).1 s) n
  have lim : ∀ s, Tendsto (fun n => (a n).growthRate) atTop (𝓝 (val (g s))) := fun s => by
    simpa only [val_apply2] using
      CompleteValuedLattice.tendsto_val_iSup (fun m n hmn => h hmn s : Monotone fun n => (a n).1 s)
  let b : ApproximableFamily Λ M := ⟨g, uniformlyApproximable_of_dist_eq lim fun n s => by
    rw [valDist_comm, valDist_of_le (le n s), val_apply2,
      abs_of_nonneg (sub_nonneg.2 (val_apply2 (a n) s ▸ val_mono (le n s)))]⟩
  exact ⟨b, fun n s => le n s, val_apply2 b OnePoint.infty ▸ lim _⟩

theorem exists_lb_tendsto_val_of_antitone (a : ℕ → ApproximableFamily Λ M) (h : Antitone a) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => (a n).growthRate) atTop (𝓝 b.growthRate) := by
  let g : OnePoint K → M.Sub Unit := fun s => ⨅ n, (a n).1 s
  have le : ∀ n s, g s ≤ (a n).1 s := fun n s => iInf_le (fun n => (a n).1 s) n
  have lim : ∀ s, Tendsto (fun n => (a n).growthRate) atTop (𝓝 (val (g s))) := fun s => by
    simpa only [val_apply2] using
      CompleteValuedLattice.tendsto_val_iInf (fun m n hmn => h hmn s : Antitone fun n => (a n).1 s)
  let b : ApproximableFamily Λ M := ⟨g, uniformlyApproximable_of_dist_eq lim fun n s => by
    rw [valDist_of_le (le n s), val_apply2, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (val_apply2 (a n) s ▸ val_mono (le n s)))]⟩
  exact ⟨b, fun n s => le n s, val_apply2 b OnePoint.infty ▸ lim _⟩

theorem tendsto_val_of_dist_tendsto_zero2 {c : ApproximableFamily Λ M} {g : OnePoint K → M.Sub Unit}
    (h : Tendsto (fun s => dist2 (c.1 s) (g s)) cofinite (𝓝 0)) : Tendsto (fun s => val (g s)) cofinite (𝓝 c.growthRate) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) h
  rw [Real.norm_eq_abs, ← val_apply2 c s, abs_sub_comm]
  exact abs_val_sub_le_valDist _ _

variable [Infinite K]

section FiniteDegree
variable {𝔞 𝔟 : SaturatedFamily M} (ha : 𝔞.HasFiniteDegree) (hb : 𝔟.HasFiniteDegree) (f : ℕ)
include ha hb

theorem tendsto_dist_inf_at :
    Tendsto (fun s => dist2 ((𝔞.inf2 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have e : ∀ s, dist2 ((𝔞.inf2 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) =
      val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) - (𝔞.inf2 𝔟).growthRate := fun s => by
    have hle : (𝔞.inf2 𝔟).at Λ f s ≤ 𝔞.at Λ f s ⊓ 𝔟.at Λ f s :=
      le_inf (SaturatedFamily.eval_mono (SaturatedFamily.le_iff_pointwise.2 fun e => inf_le_left) _)
        (SaturatedFamily.eval_mono (SaturatedFamily.le_iff_pointwise.2 fun e => inf_le_right) _)
    rw [valDist_of_le hle, val_at_eq_growthRate]
  simp only [e]
  simpa using (tendsto_val_inf_at ha hb f).sub_const (𝔞.inf2 𝔟).growthRate

theorem tendsto_dist_join_at :
    Tendsto (fun s => dist2 ((𝔞.join2 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have e : ∀ s, dist2 ((𝔞.join2 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) =
      val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) - (𝔞.inf2 𝔟).growthRate := fun s => by
    have hle : 𝔞.at Λ f s ⊔ 𝔟.at Λ f s ≤ (𝔞.join2 𝔟).at Λ f s :=
      sup_le (SaturatedFamily.eval_mono SaturatedFamily.le_join_left2 _) (SaturatedFamily.eval_mono SaturatedFamily.le_join_right _)
    rw [valDist_comm, valDist_of_le hle]
    linarith [ValuedLattice.val_sup_add_val_inf2 (𝔞.at Λ f s) (𝔟.at Λ f s), val_at_eq_growthRate (Λ := Λ) (𝔞.join2 𝔟) f s,
      val_at_eq_growthRate (Λ := Λ) 𝔞 f s, val_at_eq_growthRate (Λ := Λ) 𝔟 f s, SaturatedFamily.growthRate_join_add_inf ha hb]
  simp only [e]
  simpa using (tendsto_val_inf_at ha hb f).sub_const (𝔞.inf2 𝔟).growthRate
end FiniteDegree

theorem exists_approx_pointwise_inf (x y : ApproximableFamily Λ M) : ∃ m : ApproximableFamily Λ M, Tendsto (fun s => dist2 (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) := by
  refine exists_limit_of_approx fun ε hε => ?_
  obtain ⟨f, 𝔞, 𝔟, ⟨ha, ha'⟩, hb, hb'⟩ := exists_common_controlledApprox x y (by positivity : 0 < ε / 3)
  refine ⟨ApproximableFamily.gen Λ f _ (ha.inf2 hb), ?_⟩
  filter_upwards [(tendsto_dist_inf_at (Λ := Λ) ha hb f).eventually
    (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 3))] with s hs
  show dist2 ((𝔞.inf2 𝔟).at Λ f s) _ ≤ ε
  linarith [valDist_triangle ((𝔞.inf2 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) (x.1 s ⊓ y.1 s), ha' s, hb' s,
    dist_inf_le_add (𝔞.at Λ f s) (x.1 s) (𝔟.at Λ f s) (y.1 s), valDist_comm (x.1 s) (𝔞.at Λ f s),
    valDist_comm (y.1 s) (𝔟.at Λ f s), Set.mem_Iic.1 hs]

theorem exists_join (x y : ApproximableFamily Λ M) : ∃ j : ApproximableFamily Λ M, Tendsto (fun s => dist2 (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) := by
  refine exists_limit_of_approx fun ε hε => ?_
  obtain ⟨f, 𝔞, 𝔟, ⟨ha, ha'⟩, hb, hb'⟩ := exists_common_controlledApprox x y (by positivity : 0 < ε / 3)
  refine ⟨ApproximableFamily.gen Λ f _ (ha.join2 hb), ?_⟩
  filter_upwards [(tendsto_dist_join_at (Λ := Λ) ha hb f).eventually
    (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 3))] with s hs
  show dist2 ((𝔞.join2 𝔟).at Λ f s) _ ≤ ε
  linarith [valDist_triangle ((𝔞.join2 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) (x.1 s ⊔ y.1 s), ha' s, hb' s,
    dist_sup_le_add (𝔞.at Λ f s) (x.1 s) (𝔟.at Λ f s) (y.1 s), valDist_comm (x.1 s) (𝔞.at Λ f s),
    valDist_comm (y.1 s) (𝔟.at Λ f s), Set.mem_Iic.1 hs]

theorem isGLB_of_tendsto_dist_inf {x y m : ApproximableFamily Λ M} (h : Tendsto (fun s => dist2 (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0)) :
    IsGLB {x, y} m := by
  have hx : m ≤ x := le_of_tendsto_rel_zero h fun s => rel_le_dist_left_of_le _ inf_le_left
  have hy : m ≤ y := le_of_tendsto_rel_zero h fun s => rel_le_dist_left_of_le _ inf_le_right
  refine ⟨by rintro z (rfl | rfl) <;> assumption, fun w hw => le_of_tendsto_rel_zero h fun s => ?_⟩
  exact rel_le_dist_right_of_le _ (le_inf (hw (Set.mem_insert _ _) s) (hw (Set.mem_insert_of_mem _ rfl) s))

theorem isLUB_of_tendsto_dist_sup {x y j : ApproximableFamily Λ M} (h : Tendsto (fun s => dist2 (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0)) :
    IsLUB {x, y} j := by
  have hx : x ≤ j := le_of_tendsto_rel_zero h fun s => rel_le_dist_right_of_le _ le_sup_left
  have hy : y ≤ j := le_of_tendsto_rel_zero h fun s => rel_le_dist_right_of_le _ le_sup_right
  refine ⟨by rintro z (rfl | rfl) <;> assumption, fun w hw => le_of_tendsto_rel_zero h fun s => ?_⟩
  exact rel_le_dist_left_of_le _ (sup_le (hw (Set.mem_insert _ _) s) (hw (Set.mem_insert_of_mem _ rfl) s))

theorem tendsto_dist_inf_of_isGLB {x y m : ApproximableFamily Λ M} (h : IsGLB {x, y} m) :
    Tendsto (fun s => dist2 (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨m', hm'⟩ := exists_approx_pointwise_inf x y
  rwa [h.unique (isGLB_of_tendsto_dist_inf hm')]

theorem tendsto_dist_sup_of_isLUB {x y j : ApproximableFamily Λ M} (h : IsLUB {x, y} j) :
    Tendsto (fun s => dist2 (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨j', hj'⟩ := exists_join x y
  rwa [h.unique (isLUB_of_tendsto_dist_sup hj')]

theorem val_sup_add_val_inf {x y j m : ApproximableFamily Λ M} (hj : IsLUB {x, y} j) (hm : IsGLB {x, y} m) :
    j.growthRate + m.growthRate = x.growthRate + y.growthRate := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  refine tendsto_nhds_unique ((tendsto_val_of_dist_tendsto_zero2 (tendsto_dist_sup_of_isLUB hj)).add
    (tendsto_val_of_dist_tendsto_zero2 (tendsto_dist_inf_of_isGLB hm))) ?_
  simp only [ValuedLattice.val_sup_add_val_inf2, val_apply2]
  exact tendsto_const_nhds

theorem exists_lub_directed (S : Set (ApproximableFamily Λ M)) : ∃ b, IsLUB S b := by
  let _ : Lattice (ApproximableFamily Λ M) :=
    { (inferInstance : PartialOrder (ApproximableFamily Λ M)) with
      sup := fun x y => (exists_join x y).choose
      inf := fun x y => (exists_approx_pointwise_inf x y).choose
      le_sup_left := fun x y => (isLUB_of_tendsto_dist_sup (exists_join x y).choose_spec).1 (Set.mem_insert _ _)
      le_sup_right := fun x y =>
        (isLUB_of_tendsto_dist_sup (exists_join x y).choose_spec).1 (Set.mem_insert_of_mem _ rfl)
      sup_le := fun x y z hx hy =>
        (isLUB_of_tendsto_dist_sup (exists_join x y).choose_spec).2 (by rintro w (rfl | rfl) <;> assumption)
      inf_le_left := fun x y => (isGLB_of_tendsto_dist_inf (exists_approx_pointwise_inf x y).choose_spec).1 (Set.mem_insert _ _)
      inf_le_right := fun x y =>
        (isGLB_of_tendsto_dist_inf (exists_approx_pointwise_inf x y).choose_spec).1 (Set.mem_insert_of_mem _ rfl)
      le_inf := fun x y z hy hz =>
        (isGLB_of_tendsto_dist_inf (exists_approx_pointwise_inf y z).choose_spec).2 (by rintro w (rfl | rfl) <;> assumption) }
  let _ : ValuedLattice (ApproximableFamily Λ M) := ⟨ApproximableFamily.growthRate,
    fun a b => val_sup_add_val_inf (isLUB_of_tendsto_dist_sup (exists_join a b).choose_spec)
      (isGLB_of_tendsto_dist_inf (exists_approx_pointwise_inf a b).choose_spec),
    val_strictMono2, fun a h _ => exists_ub_tendsto_val_of_monotone a h, fun a h _ => exists_lb_tendsto_val_of_antitone a h⟩
  let _ : BoundedOrder (ApproximableFamily Λ M) :=
    { top := ⟨_, isCompatible_const ⊤⟩, le_top := fun _ _ => le_top,
      bot := ⟨_, isCompatible_const ⊥⟩, bot_le := fun _ _ => bot_le }
  exact ValuedLattice.exists_isLUB2 S

end SupremumConstruction
end LocalModels
end AuxiliaryTheory
