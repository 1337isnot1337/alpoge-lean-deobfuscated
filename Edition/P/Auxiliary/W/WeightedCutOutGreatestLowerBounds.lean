/- Reading edition
Constructs a greatest lower bound of a weight-parametrized family of subspaces with finite
approximations, computes relative sizes of shifted generators, and shows the bound is
matched between two realizations.
-/

module

public import P.Auxiliary.M.MatchedSubspaceRelationScaling
public import P.Auxiliary.G.GreatestLowerBoundFiniteApproximation

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.NormRealization
open SubmoduleModel SubmoduleModel.Sub RankRealization
variable {C R : Type} {r r' : TaggedMatrixRank C R} (ρ : RankRealization r) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem U_le_high (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a := le_sup (f := ρ.U ∘ a) (mem_univ i)
theorem low_le (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) := inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem high_option2 (x : Tag C) (a : ι → Tag C) : ρ.high (fun o : Option ι => o.elim x a) = ρ.U x ⊔ ρ.high a := by
  refine le_antisymm (Finset.sup_le ?_) (sup_le (U_le_high ρ (fun o : Option ι => o.elim x a) none)
    (Finset.sup_le fun i _ => U_le_high ρ (fun o : Option ι => o.elim x a) (some i)))
  rintro (_ | i) -
  exacts [le_sup_left, le_sup_of_le_right (U_le_high ρ a i)]

theorem low_option2 (x : Tag R) (b : κ → Tag R) : ρ.low (fun o : Option κ => o.elim x b) = ρ.K x ⊓ ρ.low b := by
  refine le_antisymm (le_inf (low_le ρ (fun o : Option κ => o.elim x b) none)
    (Finset.le_inf fun k _ => low_le ρ (fun o : Option κ => o.elim x b) (some k))) (Finset.le_inf ?_)
  rintro (_ | k) -
  exacts [inf_le_left, inf_le_of_right_le (low_le ρ b k)]

theorem high_unit (x : Tag C) : ρ.high (fun _ : Unit => x) = ρ.U x := by simp [high]
theorem low_unit_eq_K (x : Tag R) : ρ.low (fun _ : Unit => x) = ρ.K x := by simp [low]

theorem U_le_sup_low_of_col_relation {u u₀ : C} (h : r.ColumnDominatedBy u u₀) (c : ℝ) (b : κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b := by
  have le := ENNReal.coe_le_coe.2 (h b (fun _ : Unit => ⟨u₀, c⟩) (fun _ _ => 1) c)
  rw [← rel_high_low_eq_ofReal ρ, ← rel_high_low_eq_ofReal ρ, high_option2, high_option2, high_unit, sup_idem] at le
  have fin : ρ.M.rel (ρ.U ⟨u₀, c⟩) (ρ.low b) ≠ ∞ := by
    rw [← high_unit, rel_high_low_eq_ofReal]; exact ENNReal.coe_ne_top
  rw [← ρ.M.rel_sup_left, sup_assoc, ρ.M.rel_add (le_sup_right : _ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b) le_sup_right,
    ρ.M.rel_sup_left, ρ.M.rel_sup_left] at le
  exact ρ.M.strict (le_zero_iff.1 ((ENNReal.add_le_add_iff_right fin).1 (le.trans_eq (zero_add _).symm)))

theorem K_inf_high_le_of_row_relation {τ t₀ : R} (h : r.RowDominatedBy τ t₀) (c : ℝ) (a : ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ := by
  have le := ENNReal.coe_le_coe.2 (h (fun _ : Unit => ⟨t₀, c⟩) a (fun _ _ => 1) c)
  rw [← rel_high_low_eq_ofReal ρ, ← rel_high_low_eq_ofReal ρ, low_option2, low_option2, low_unit_eq_K, inf_idem] at le
  have fin : ρ.M.rel (ρ.high a) (ρ.K ⟨t₀, c⟩) ≠ ∞ := by
    rw [← low_unit_eq_K, rel_high_low_eq_ofReal]; exact ENNReal.coe_ne_top
  rw [inf_comm, rel_inf_eq_add, inf_comm] at le
  exact ρ.M.strict (le_zero_iff.1 ((ENNReal.add_le_add_iff_left fin).1 (le.trans_eq (add_zero _).symm)))

section cut
variable (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

theorem rel_gen_sup_low_ne_top (x : Tag C) : ρ.M.rel (ρ.U x ⊔ ρ.K k₀) (ρ.K k₀) ≠ ∞ := by
  rw [ρ.M.rel_sup_left, rel_U_K_eq_one]; exact ENNReal.coe_ne_top

private theorem exists_glb_finite_approx : ∃ G, IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} G ∧
    ∀ ε > (0 : ℝ≥0∞), ∃ t : Finset (ρ.Sub Unit),
      (t : Set _) ⊆ {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} ∧ ρ.M.rel (t.inf id) G ≤ ε :=
  exists_glb_finite_approx2 ρ.M _ (ρ.K k₀) _ ⟨0, le_rfl, rfl⟩ (fun _ ⟨_, _, e⟩ => e ▸ le_sup_right) (rel_gen_sup_low_ne_top ρ k₀ _)

theorem isGLB_ray_cut : IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} (ρ.cut2 k₀ γ c b) := by
  have h := (exists_glb_finite_approx ρ k₀ γ c b).imp fun _ => And.left
  rw [cut2, dite_eq_left h]
  exact h.choose_spec

theorem cutOutInWeight_le {y : ℝ} (hy : 0 ≤ y) : ρ.cut2 k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (isGLB_ray_cut ρ k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem trace_zero_on_orthogonal_center {A : ρ.Sub Unit} (h : ∀ y ≥ (0 : ℝ), A ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) : A ≤ ρ.cut2 k₀ γ c b :=
  (isGLB_ray_cut ρ k₀ γ c b).2 fun _ ⟨y, hy, e⟩ => e ▸ h y hy

theorem exists_finite_inf_approx_ray_cut {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ Y : Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
    ρ.M.rel (Y.inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.cut2 k₀ γ c b) ≤ ε := by
  obtain ⟨G, hG, controlled_approx_of_same_point⟩ := exists_glb_finite_approx ρ k₀ γ c b
  obtain ⟨t, ht, le⟩ := controlled_approx_of_same_point ε hε
  choose! y hy e using ht
  refine ⟨t.image y, fun _ h => ?_, ?_⟩
  · obtain ⟨A, hA, rfl⟩ := mem_image.1 h
    exact hy hA
  · rw [(isGLB_ray_cut ρ k₀ γ c b).unique hG]
    exact (ρ.M.rel_mono_left (Finset.le_inf fun A hA => (inf_le (mem_image_of_mem y hA)).trans (e hA).ge) G).trans le

theorem ray_cut_mono_height_antitone_slope {c c' b b' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) : ρ.cut2 k₀ γ c b ≤ ρ.cut2 k₀ γ c' b' :=
  trace_zero_on_orthogonal_center ρ k₀ γ c' b' fun y hy => (cutOutInWeight_le ρ k₀ γ c b hy).trans <| sup_le_sup_right
    (ρ.monoLeft (show (⟨γ y, c - y * b⟩ : Tag C) ≤ ⟨γ y, c' - y * b'⟩ from
      ⟨rfl, sub_le_sub hc (mul_le_mul_of_nonneg_left hb hy)⟩)) _

theorem rel_up_sup_eq (h : r.IsEigen) (x : Tag C) {δ : ℝ} (hδ : 0 ≤ δ) :
    ρ.M.rel (ρ.U (x.up δ) ⊔ ρ.K k₀) (ρ.U x ⊔ ρ.K k₀) = ENNReal.ofReal ((Real.exp δ - 1) * r.one2 k₀ x) := by
  have le : ρ.U x ≤ ρ.U (x.up δ) := ρ.monoLeft ⟨rfl, le_add_of_nonneg_right hδ⟩
  have add := ρ.M.rel_add (le_sup_right : ρ.K k₀ ≤ ρ.U x ⊔ ρ.K k₀) (sup_le_sup_right le _)
  rw [ρ.M.rel_sup_left, ρ.M.rel_sup_left, rel_U_K_eq_one, rel_U_K_eq_one] at add
  have shift : (r.N (fun _ : Unit => k₀) (fun _ : Unit => x.up δ) 1 : ℝ) = Real.exp δ * r.one2 k₀ x :=
    h.col (fun _ : Unit => k₀) (fun _ : Unit => x) 1 δ
  rw [ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top add.symm, sub_mul, one_mul, ← shift, OrderedMatrixRank.one2,
    ENNReal.ofReal_sub _ (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

theorem isGLB_ray_cut_of_smaller_slopes (h : r.IsEigen) : IsGLB {A | ∃ b' < b, A = ρ.cut2 k₀ γ c b'} (ρ.cut2 k₀ γ c b) := by
  refine ⟨fun _ ⟨b', hb, e⟩ => e ▸ ray_cut_mono_height_antitone_slope ρ k₀ γ le_rfl hb.le, fun G hG => trace_zero_on_orthogonal_center ρ k₀ γ c b fun y hy => ?_⟩
  let x : Tag C := ⟨γ y, c - y * b⟩
  have lim : Tendsto (fun η : ℝ => ENNReal.ofReal ((Real.exp (y * η) - 1) * r.one2 k₀ x)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun η : ℝ => ENNReal.ofReal ((Real.exp (y * η) - 1) * r.one2 k₀ x) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ρ.M.strict (le_zero_iff.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun η hη => ?_)))
  have hη : 0 < η := hη
  rw [← rel_up_sup_eq ρ k₀ h x (mul_nonneg hy hη.le)]
  refine ρ.M.rel_mono_left ((hG ⟨b - η, sub_lt_self b hη, rfl⟩).trans ((cutOutInWeight_le ρ k₀ γ c _ hy).trans_eq ?_)) _
  rw [show x.up (y * η) = ⟨γ y, c - y * (b - η)⟩ from Tag.ext rfl (by simp only [Tag.up, x]; ring)]

variable (ρ' : RankRealization r')

theorem matched_gen_sup_low (x : Tag C) :
    CorrespondingSubmodules ρ ρ' (fun _ : Unit => k₀) Unit (ρ.U x ⊔ ρ.K k₀) (ρ'.U x ⊔ ρ'.K k₀) := by
  have h := CorrespondingSubmodules.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k₀) (fun _ : Unit => x) (Empty.elim : Empty → _)
    (Matrix.of fun (_ : Unit) _ => 1) 0 (1 : Matrix Unit Unit ℚ)
  simpa [ones_map_eq_sup, cutOut_of_isEmpty, pow_unit, low_unit_eq_K] using h

theorem matched_finset_inf {Y : Finset ℝ} (hY : Y.Nonempty) (x : ℝ → Tag C) : CorrespondingSubmodules ρ ρ' (fun _ : Unit => k₀) Unit
    (Y.inf fun y => ρ.U (x y) ⊔ ρ.K k₀) (Y.inf fun y => ρ'.U (x y) ⊔ ρ'.K k₀) := by
  induction hY using Finset.Nonempty.cons_induction with
  | singleton y => simpa only [inf_singleton] using matched_gen_sup_low ρ k₀ ρ' (x y)
  | cons y Y hy _ ih => simpa only [inf_cons] using (matched_gen_sup_low ρ k₀ ρ' (x y)).inf ih

private theorem tendsto_rel_both_zero {ε : ℕ → ℝ≥0∞} (hε : Tendsto ε atTop (𝓝 0)) {Y Z : ℕ → Finset ℝ}
    (hY : ∀ n, ρ.M.rel ((Y n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.cut2 k₀ γ c b) ≤ ε n)
    (hZ3 : ∀ n, Y n ⊆ Z n) (hDataZ : ∀ n, ∀ y ∈ Z n, 0 ≤ y) :
    Tendsto (fun n => ρ.M.rel ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.cut2 k₀ γ c b) +
      ρ.M.rel (ρ.cut2 k₀ γ c b) ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _ => zero_le) fun n => ?_
  rw [ρ.M.rel_eq_zero_of_le (Finset.le_inf fun y hy => cutOutInWeight_le ρ k₀ γ c b (hDataZ n y hy)), add_zero]
  exact (ρ.M.rel_mono_left (inf_mono (hZ3 n)) _).trans (hY n)

theorem ray_cuts_correspond : CorrespondingSubmodules ρ ρ' (fun _ : Unit => k₀) Unit (ρ.cut2 k₀ γ c b) (ρ'.cut2 k₀ γ c b) := by
  have pos : ∀ n : ℕ, (0 : ℝ≥0∞) < (n : ℝ≥0∞)⁻¹ := fun n => ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
  choose Y hY controlled_approx_of_same_point using fun n => exists_finite_inf_approx_ray_cut ρ k₀ γ c b (pos n)
  choose Y' hY' hApproxBound2 using fun n => exists_finite_inf_approx_ray_cut ρ' k₀ γ c b (pos n)
  have hDataZ : ∀ n, ∀ y ∈ insert 0 (Y n ∪ Y' n), (0 : ℝ) ≤ y := fun n y hy => by
    rcases mem_insert.1 hy with rfl | hy
    exacts [le_rfl, (mem_union.1 hy).elim (hY n y) (hY' n y)]
  exact .lim (fun n => matched_finset_inf ρ k₀ ρ' (insert_nonempty 0 (Y n ∪ Y' n)) fun y => ⟨γ y, c - y * b⟩)
    (tendsto_rel_both_zero ρ k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero controlled_approx_of_same_point
      (fun _ => subset_union_left.trans (subset_insert _ _)) hDataZ)
    (tendsto_rel_both_zero ρ' k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero hApproxBound2
      (fun _ => subset_union_right.trans (subset_insert _ _)) hDataZ)
end cut

end AuxiliaryTheory.PlanarValuation.NormRealization
