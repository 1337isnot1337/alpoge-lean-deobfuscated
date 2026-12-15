/- Reading edition
Defines the cut-out submodule as a greatest lower bound of tagged column spans over a ray,
with finite approximation, monotonicity in height and slope, and correspondence between
two rank realizations.
-/

module

public import P.Auxiliary.M.MatchedSubspaceRelationScalingPart2
public import P.Auxiliary.G.GreatestLowerBoundApproximation

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.NormRealization
open SubmoduleModel SubmoduleModel.Sub RankRealization
variable {C R : Type} {r r' : TaggedMatrixRank C R} (ρ : RankRealization r) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem coordinate_le_high (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a :=
  Finset.le_sup (f := ρ.U ∘ a) (mem_univ i)
theorem low_le (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) :=
  Finset.inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem high_option2 (x : Tag C) (a : ι → Tag C) :
    ρ.high (fun o : Option ι => o.elim x a) = ρ.U x ⊔ ρ.high a :=
  eq_of_forall_ge_iff fun z => by simp [RankRealization.high, Option.forall]

theorem low_option2 (x : Tag R) (b : κ → Tag R) :
    ρ.low (fun o : Option κ => o.elim x b) = ρ.K x ⊓ ρ.low b :=
  eq_of_forall_le_iff fun z => by simp [RankRealization.low, Option.forall]

theorem high_unit (x : Tag C) : ρ.high (fun _ : Unit => x) = ρ.U x := by simp [RankRealization.high]
theorem low_unit_eq2 (x : Tag R) : ρ.low (fun _ : Unit => x) = ρ.K x := by simp [RankRealization.low]

theorem U_le_sup_low_of_col_relation {u u₀ : C} (h : r.ColumnDominatedBy u u₀) (c : ℝ) (b : κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b := by
  have e := fun v => rel_high_low_eq_ofReal ρ (fun o : Option Unit => o.elim ⟨v, c⟩ fun _ => ⟨u₀, c⟩) b
  simp only [high_option2, high_unit] at e
  have hu0 := e u₀
  rw [sup_idem] at hu0
  have h1 := ρ.M.rel_add (A := ρ.U ⟨u, c⟩ ⊔ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b) le_sup_right
    (sup_le_sup_right le_sup_right _)
  rw [ρ.M.rel_sup_left, ρ.M.rel_sup_left] at h1
  have h0 : ρ.M.rel (ρ.U ⟨u, c⟩ ⊔ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b) (ρ.U ⟨u₀, c⟩ ⊔ ρ.low b) ≤ 0 := by
    have hf : ρ.M.rel (ρ.U ⟨u₀, c⟩) (ρ.low b) ≠ ⊤ := by rw [hu0]; exact ENNReal.coe_ne_top
    rw [← ENNReal.add_le_add_iff_right hf, zero_add, ← h1, e, hu0]
    exact_mod_cast h b (fun _ : Unit => ⟨u₀, c⟩) (fun _ _ => 1) c
  exact le_sup_left.trans (le_sup_left.trans (ρ.M.strict (le_zero_iff.1 h0)))

theorem K_inf_high_le_of_row_relation {τ t₀ : R} (h : r.RowDominatedBy τ t₀) (c : ℝ) (a : ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ := by
  have e := fun v => rel_high_low_eq_ofReal ρ a fun o : Option Unit => o.elim ⟨v, c⟩ fun _ => ⟨t₀, c⟩
  simp only [low_option2, low_unit_eq2] at e
  have ht := e t₀
  rw [inf_idem] at ht
  have h1 := rel_inf_eq_add (M := ρ.M.toMeasuredSystem) (ρ.high a) (ρ.K ⟨t₀, c⟩) (ρ.K ⟨τ, c⟩)
  rw [inf_comm (ρ.K ⟨t₀, c⟩)] at h1
  have h0 : ρ.M.rel (ρ.high a ⊓ ρ.K ⟨t₀, c⟩) (ρ.K ⟨τ, c⟩) ≤ 0 := by
    have hf : ρ.M.rel (ρ.high a) (ρ.K ⟨t₀, c⟩) ≠ ⊤ := by rw [ht]; exact ENNReal.coe_ne_top
    rw [← ENNReal.add_le_add_iff_left hf, add_zero, ← h1, e, ht]
    exact_mod_cast h (fun _ : Unit => ⟨t₀, c⟩) a (fun _ _ => 1) c
  exact (inf_comm _ _).trans_le (ρ.M.strict (le_zero_iff.1 h0))

section cut
variable (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

private theorem exists_glb_finite_approx : ∃ G, IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} G ∧
    ∀ ε > (0 : ℝ≥0∞), ∃ t : Finset (ρ.Sub Unit),
      (t : Set _) ⊆ {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} ∧
        ρ.M.rel (t.inf id) G ≤ ε :=
  exists_glb_finite_approx2 ρ.M _ (ρ.K k₀) (ρ.U ⟨γ 0, c - 0 * b⟩ ⊔ ρ.K k₀) ⟨0, le_rfl, rfl⟩
    (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)
    (by rw [ρ.M.rel_sup_left, rel_U_K_eq_one]; exact ENNReal.coe_ne_top)

theorem isGLB_ray_cut :
    IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} (ρ.cut2 k₀ γ c b) := by
  have h := (exists_glb_finite_approx ρ k₀ γ c b).imp fun _ h => h.1
  rw [RankRealization.cut2, dite_eq_left h]
  exact h.choose_spec

theorem cutOutInWeight_le {y : ℝ} (hy : 0 ≤ y) : ρ.cut2 k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (isGLB_ray_cut ρ k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem le_ray_cut {A : ρ.Sub Unit} (h : ∀ y ≥ (0 : ℝ), A ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) :
    A ≤ ρ.cut2 k₀ γ c b :=
  (isGLB_ray_cut ρ k₀ γ c b).2 <| by rintro _ ⟨y, hy, rfl⟩; exact h y hy

theorem exists_finite_inf_approx_ray_cut {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ Y : Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
    ρ.M.rel (Y.inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.cut2 k₀ γ c b) ≤ ε := by
  obtain ⟨G, hG, ht⟩ := exists_glb_finite_approx ρ k₀ γ c b
  obtain ⟨t, htMem, hle⟩ := ht ε hε
  rw [hG.unique (isGLB_ray_cut ρ k₀ γ c b)] at hle
  simp only [Set.subset_def, mem_coe, Set.mem_ofPred_eq] at htMem
  choose! f hfNeZero2 hf using htMem
  refine ⟨t.image f, by simpa using hfNeZero2,
    (ρ.M.rel_mono_left (Finset.le_inf fun A hA => ?_) _).trans hle⟩
  rw [id, hf A hA]
  exact Finset.inf_le (mem_image_of_mem f hA)

theorem ray_cut_mono_height_antitone_slope {c c' b b' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) :
    ρ.cut2 k₀ γ c b ≤ ρ.cut2 k₀ γ c' b' :=
  le_ray_cut ρ k₀ γ c' b' fun y hy => (cutOutInWeight_le ρ k₀ γ c b hy).trans <|
    sup_le_sup_right (ρ.monoLeft (show (⟨γ y, c - y * b⟩ : Tag C) ≤ ⟨γ y, c' - y * b'⟩ from
      ⟨rfl, by nlinarith⟩)) _

theorem rel_up_sup_eq (h : r.IsEigen) (x : Tag C) {δ : ℝ} (hδ : 0 ≤ δ) :
    ρ.M.rel (ρ.U (x.up δ) ⊔ ρ.K k₀) (ρ.U x ⊔ ρ.K k₀) =
      ENNReal.ofReal ((Real.exp δ - 1) * r.one2 k₀ x) := by
  have hx : ρ.U x ≤ ρ.U (x.up δ) := ρ.monoLeft ⟨rfl, le_add_of_nonneg_right hδ⟩
  have hn : (r.N (fun _ : Unit => k₀) (fun _ => x.up δ) 1 : ℝ) = Real.exp δ * r.one2 k₀ x :=
    h.col _ (fun _ => x) 1 δ
  have e := ρ.M.rel_add (A := ρ.U (x.up δ) ⊔ ρ.K k₀) le_sup_right (sup_le_sup_right hx _)
  rw [ρ.M.rel_sup_left, ρ.M.rel_sup_left, rel_U_K_eq_one, rel_U_K_eq_one] at e
  rw [ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top e.symm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_sub _ (NNReal.coe_nonneg _), hn, OrderedMatrixRank.one2]
  ring_nf

theorem isGLB_ray_cut_of_smaller_slopes (h : r.IsEigen) :
    IsGLB {A | ∃ b' < b, A = ρ.cut2 k₀ γ c b'} (ρ.cut2 k₀ γ c b) := by
  refine ⟨by rintro _ ⟨b', hb', rfl⟩; exact ray_cut_mono_height_antitone_slope ρ k₀ γ le_rfl hb'.le,
    fun G hG => le_ray_cut ρ k₀ γ c b fun y hy => ρ.M.strict (le_zero_iff.1 ?_)⟩
  have ht : Tendsto (fun η : ℝ =>
      ENNReal.ofReal ((Real.exp (y * η) - 1) * r.one2 k₀ ⟨γ y, c - y * b⟩)) (𝓝[>] 0) (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    simpa using ((by fun_prop : Continuous fun η : ℝ =>
      (Real.exp (y * η) - 1) * r.one2 k₀ ⟨γ y, c - y * b⟩)).tendsto 0
  refine ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) => ?_)
  rw [← rel_up_sup_eq ρ k₀ h _ (mul_nonneg hy hη.le)]
  have e : (⟨γ y, c - y * (b - η)⟩ : Tag C) = Tag.up (y * η) ⟨γ y, c - y * b⟩ :=
    Tag.ext rfl (by simp only [Tag.up]; ring)
  exact ρ.M.rel_mono_left (e ▸ (hG ⟨b - η, by linarith, rfl⟩).trans (cutOutInWeight_le ρ k₀ γ c _ hy)) _

variable (ρ' : RankRealization r')

theorem matched_gen_sup_low (x : Tag C) :
    CorrespondingSubmodules ρ ρ' (fun _ : Unit => k₀) Unit (ρ.U x ⊔ ρ.K k₀) (ρ'.U x ⊔ ρ'.K k₀) := by
  simpa [ones_map_eq_sup, cutOut_of_isEmpty, pow_unit, low_unit_eq2] using CorrespondingSubmodules.basic (ρ := ρ) (ρ' := ρ')
    (b₀ := fun _ : Unit => k₀) (fun _ : Unit => x) (Empty.elim : Empty → Tag R)
    (Matrix.of fun (_ : Unit) (_ : Unit) => (1 : ℚ)) 0 (1 : Matrix Unit Unit ℚ)

theorem matched_finset_inf {Y : Finset ℝ} (hY : Y.Nonempty) (x : ℝ → Tag C) :
    CorrespondingSubmodules ρ ρ' (fun _ : Unit => k₀) Unit
    (Y.inf fun y => ρ.U (x y) ⊔ ρ.K k₀) (Y.inf fun y => ρ'.U (x y) ⊔ ρ'.K k₀) := by
  induction hY using Finset.Nonempty.cons_induction with
  | singleton a => simpa using matched_gen_sup_low ρ k₀ ρ' (x a)
  | cons a s _ _ ih => simpa using (matched_gen_sup_low ρ k₀ ρ' (x a)).inf ih

private theorem tendsto_rel_both_zero {ε : ℕ → ℝ≥0∞} (hε : Tendsto ε atTop (𝓝 0)) {Y Z : ℕ → Finset ℝ}
    (hY : ∀ n, ρ.M.rel ((Y n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.cut2 k₀ γ c b) ≤ ε n)
    (hYSubZ : ∀ n, Y n ⊆ Z n) (hDataZ : ∀ n, ∀ y ∈ Z n, 0 ≤ y) :
    Tendsto (fun n => ρ.M.rel ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.cut2 k₀ γ c b) +
      ρ.M.rel (ρ.cut2 k₀ γ c b) ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _ => zero_le)
    fun n => ?_
  rw [ρ.M.rel_eq_zero_of_le (Finset.le_inf fun y hy => cutOutInWeight_le ρ k₀ γ c b (hDataZ n y hy)), add_zero]
  exact (ρ.M.rel_mono_left (Finset.inf_mono (hYSubZ n)) _).trans (hY n)

theorem ray_cuts_correspond : CorrespondingSubmodules ρ ρ' (fun _ : Unit => k₀) Unit (ρ.cut2 k₀ γ c b) (ρ'.cut2 k₀ γ c b) := by
  have hn (n : ℕ) : 0 < ((n : ℝ≥0∞))⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
  choose Y hYProp4 hY using fun n => exists_finite_inf_approx_ray_cut ρ k₀ γ c b (hn n)
  choose Y' hValPos11 hY' using fun n => exists_finite_inf_approx_ray_cut ρ' k₀ γ c b (hn n)
  have hDataZ (n : ℕ) : ∀ y ∈ insert 0 (Y n ∪ Y' n), 0 ≤ y := by
    simp only [mem_insert, mem_union]
    rintro y (rfl | hy | hy); exacts [le_rfl, hYProp4 n y hy, hValPos11 n y hy]
  exact CorrespondingSubmodules.lim (fun n => matched_finset_inf ρ k₀ ρ' (insert_nonempty 0 (Y n ∪ Y' n)) _)
    (tendsto_rel_both_zero ρ k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero hY
      (fun _ => subset_union_left.trans (subset_insert _ _)) hDataZ)
    (tendsto_rel_both_zero ρ' k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero hY'
      (fun _ => subset_union_right.trans (subset_insert _ _)) hDataZ)
end cut

end AuxiliaryTheory.PlanarValuation.NormRealization
