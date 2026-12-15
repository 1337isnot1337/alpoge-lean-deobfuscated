/- Reading edition
Studies top and staircase weight vectors, tail sums and interlacing, and computes Gram
pairings, squared distances, masses and norms of combinations in a height model for graded
process families.
-/

module

public import P.Auxiliary.H.HeightModelAndLocalPointAxiomsPart2
public import P.Auxiliary.J.JointBoxLawShiftAndResidues

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

theorem sum_top_mul {n : ℕ} (hn : 0 < n) (t : ℝ≥0) (f : ℕ → ℝ) :
    ∑ j : Fin n, (top n t j : ℝ) * f j = t * f (n - 1) := by
  rw [Fintype.sum_eq_single ⟨n - 1, by omega⟩ fun j hj => by
    have : (j : ℕ) + 1 ≠ n := fun e => hj (Fin.ext (by simp; omega))
    simp [top, this]]
  simp [top, Nat.sub_add_cancel hn]

theorem mass_top {n : ℕ} (κ : ℝ) (t : ℝ≥0) : mass2 n κ (top n t) = t * (n * κ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [mass2]
  · simp only [mass2, mul_assoc]
    rw [sum_top_mul hn t fun j => ((j : ℝ) + 1) * κ]
    push_cast [Nat.cast_sub hn]
    ring

theorem tail_sum_eq_zero_of_le {n l : ℕ} (a : Fin n → ℝ≥0) (h : n ≤ l) : level2 a l = 0 :=
  Finset.sum_eq_zero fun j _ => by have := j.isLt; simp only [ite_eq_right_iff]; omega

theorem tail_sum_eq_add_succ {n : ℕ} (a : Fin n → ℝ≥0) (l : Fin n) : level2 a l = a l + level2 a (l + 1) := by
  simp only [level2, ← Fintype.sum_ite_eq' l a, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp_all [Fin.ext_iff] <;> omega

theorem filtration_add {n : ℕ} (a a' : Fin n → ℝ≥0) (l : ℕ) : level2 (a + a') l = level2 a l + level2 a' l := by
  simp only [level2, Pi.add_apply, ← Finset.sum_add_distrib, ite_add_zero]

private theorem tail_sum_succ_le {n : ℕ} (a : Fin n → ℝ≥0) (l : ℕ) : level2 a (l + 1) ≤ level2 a l :=
  Finset.sum_le_sum fun j _ => by split_ifs <;> first | omega | simp

theorem tail_sum_top_le (n : ℕ) (t : ℝ≥0) (l : ℕ) : level2 (top n t) l ≤ t := by
  refine (Finset.sum_le_sum fun j _ => (ite_le_sup _ _ _).trans_eq (max_eq_left bot_le)).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact_mod_cast (by simpa using sum_top_mul hn t 1 : ∑ j : Fin n, (top n t j : ℝ) = t).le

theorem wt_succ_eq_add_top (n i : ℕ) : wt n (i + 1) = wt n i + top n 1 := by
  funext j; simp only [wt, top, Pi.add_apply]; split_ifs <;> simp

theorem interlacing_tails_wt_succ (n i : ℕ) : InterlacingTails (wt n (i + 1)) (wt n i) := by
  intro l
  simp only [wt_succ_eq_add_top, filtration_add]
  refine ⟨le_self_add, add_le_add le_rfl (tail_sum_top_le n 1 l), ?_⟩
  by_cases hl : l + 1 < n
  · have e := tail_sum_eq_add_succ (wt n i) ⟨l, by omega⟩
    have h1 : wt n i ⟨l, by omega⟩ = 1 := by simp only [wt, ite_eq_right_iff]; omega
    simp only [h1] at e
    rw [e, add_comm 1]
    exact add_le_add le_rfl (tail_sum_top_le n 1 _)
  · rw [tail_sum_eq_zero_of_le (top n 1) (by omega : n ≤ l + 1), add_zero]
    exact tail_sum_succ_le _ _

theorem block_min_gram_sum_eq_sum_blocks2 {σ : Type} [Fintype σ] [DecidableEq σ] (n : ℕ) (κ : ℝ) (f g : σ × Fin n → ℝ) :
    ∑ p, ∑ q, f p * blockMinGram σ n κ p q * g q =
      ∑ α, ∑ j : Fin n, ∑ j' : Fin n, f (α, j) * g (α, j') * ((min (j : ℕ) j' + 1) * κ) := by
  simp only [Fintype.sum_prod_type, blockMinGram, mul_ite, ite_mul, mul_zero, zero_mul]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp [mul_right_comm]

theorem sum_min_add_one (m : ℕ) :
    ∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m, ((min j j' : ℕ) + 1 : ℝ) =
    m * (m + 1) * (2 * m + 1) / 6 := by
  have row (m : ℕ) : ∑ j ∈ Finset.range m, ((min j m : ℕ) + 1 : ℝ) = m * (m + 1) / 2 := by
    rw [Finset.sum_congr rfl fun j hj => by rw [min_eq_left (Finset.mem_range.1 hj).le]]
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_congr rfl fun j _ => Finset.sum_range_succ _ m,
      Finset.sum_add_distrib, ih, row m, Finset.sum_range_succ, min_self]
    simp only [min_comm m, row m]
    push_cast
    ring

theorem wt_sub_top_quadratic_le (n i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((wt n i j : ℝ) - top n i j) * (wt n i j' - top n i j') * (min (j : ℕ) j' + 1) ≤
      n ^ 3 / 3 := by
  have hc (j : Fin n) : ((wt n i j : ℝ) - top n i j) = if (j : ℕ) + 1 = n then 0 else 1 := by
    unfold wt top; split_ifs <;> simp
  simp only [hc]
  rcases n with _ | m
  · simp
  have hNonzero (j : Fin m) : ¬ ((j : ℕ) + 1 = m + 1) := by have := j.isLt; omega
  simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, hNonzero, ite_false, ite_true,
    one_mul, mul_one, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  have key := sum_min_add_one m
  simp only [Finset.sum_range] at key
  rw [key]
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  push_cast
  nlinarith [mul_nonneg hm hm]

namespace HeightModel
variable {R : GrowthScale} (W : HeightModel R)
def StructuralData {σ : Type} [Fintype σ] (R : GrowthScale) (Z : σ → IntegerProcess) : Prop :=
  (∀ α, ∃ z, R.BoxLaw (Z α) z) ∧ R.UniformPrimePowerResidues Z
variable {σ τ : Type} [Fintype σ] [Fintype τ] {Z : σ → IntegerProcess}

theorem StructuralData.of_joint_box_law {z} (h : R.JointBoxLaw Z z) : StructuralData R Z :=
  ⟨fun α => ⟨z α, h.coordinate2 α⟩, h.prime_power_equidistribution⟩

theorem StructuralData.compare_of_coordinate_dependence (h : StructuralData R Z) (α i) : Loc (Z α i) :=
  (h.1 α).choose_spec.1 () i

theorem StructuralData.comp (h : StructuralData R Z) (e : τ ↪ σ) : StructuralData R (Z ∘ e) :=
  ⟨fun β => h.1 (e β), h.2.comp h.compare_of_coordinate_dependence e⟩

theorem StructuralData.shearMatrix [DecidableEq σ] (h : StructuralData R Z) {α γ : σ} (hNonzero : α ≠ γ) {β χ : IntegerSequence} (hβ : R.ExpBounded β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.BoxLaw (β • Z α + χ • Z γ) z) :
    StructuralData R (Function.update Z α (β • Z α + χ • Z γ)) := by
  refine ⟨fun δ => ?_, h.2.shearMatrix h.compare_of_coordinate_dependence hNonzero hβ h0⟩
  by_cases hδ : δ = α
  · subst hδ
    simpa using hs
  · rw [Function.update_of_ne hδ]
    exact h.1 δ

theorem action_zero (g : ProjectiveVarieties2) : g • (0 : W.X) = 0 := by
  simpa [GramCone.zero_smul'] using W.smul_comm2 g 0 0

theorem dist_action_action (g : ProjectiveVarieties2) (x y : W.X) : dist (g • x) (g • y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, GramCone.dist_sq_eq_integral_shiftOverlap, GramCone.dist_sq_eq_integral_shiftOverlap, W.inner_smul_smul2, W.inner_smul_smul2,
    W.inner_smul_smul2]

theorem combination_add (h : StructuralData R Z) (a b) : W.K Z (a + b) = W.K Z a ⊞ W.K Z b := by
  classical
  obtain ⟨c, hc⟩ := W.exists_comb_eq_combination Z h.1 h.2
  exact hc ▸ c.weightedGeneratorSum_add a b

theorem combination_smul (h : StructuralData R Z) (t : ℝ≥0) (a) : W.K Z (t • a) = t • W.K Z a := by
  classical
  obtain ⟨c, hc⟩ := W.exists_comb_eq_combination Z h.1 h.2
  exact hc ▸ c.weighted_sum_smul t a

theorem combination_zero (h : StructuralData R Z) : W.K Z 0 = 0 := by
  simpa [GramCone.zero_smul'] using W.combination_smul h 0 0

theorem gram_combination_eq_sum (h : StructuralData R Z) (a b) : pairing2 (W.K Z a) (W.K Z b) =
    ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (a (α, j) : ℝ) * b (α, j') * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.exists_comb_eq_combination Z h.1 h.2
  rw [← hc, c.gram_comb_eq_triple_form, block_min_gram_sum_eq_sum_blocks2]

theorem dist_combination_sq_eq_sum (h : StructuralData R Z) (a b) : dist (W.K Z a) (W.K Z b) ^ 2 = ∑ α, ∑ j : Fin R.n,
    ∑ j' : Fin R.n,
      ((a (α, j) : ℝ) - b (α, j)) * (a (α, j') - b (α, j')) * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.exists_comb_eq_combination Z h.1 h.2
  rw [← hc, c.dist_comb_sq, block_min_gram_sum_eq_sum_blocks2]

theorem continuous_combination (h : StructuralData R Z) : Continuous (W.K Z) := by
  classical
  obtain ⟨c, hc⟩ := W.exists_comb_eq_combination Z h.1 h.2
  exact hc ▸ c.continuous_comb

theorem combination_reindex_equiv (h : StructuralData R Z) (e : τ ≃ σ) (a) :
    W.K (Z ∘ e) (fun p => a (e p.1, p.2)) = W.K Z a :=
  (W.combination_comp_embedding Z e.toEmbedding a h.1 h.2 fun p hp => absurd ⟨e.symm p.1, by simp⟩ hp).symm

theorem combination_congr_on_support {Z' : σ → IntegerProcess} (h : StructuralData R Z) (h' : StructuralData R Z') (a)
    (e : ∀ α, (∃ j, a (α, j) ≠ 0) → Z α = Z' α) : W.K Z a = W.K Z' a := by
  classical
  let ι : {α // ∃ j, a (α, j) ≠ 0} ↪ σ := Function.Embedding.subtype _
  have hWitness (p : σ × Fin R.n) (hp : p.1 ∉ Set.range ι) : a p = 0 :=
    by_contra fun hNonzero => hp ⟨⟨p.1, p.2, hNonzero⟩, rfl⟩
  rw [W.combination_comp_embedding Z ι a h.1 h.2 hWitness, W.combination_comp_embedding Z' ι a h'.1 h'.2 hWitness,
    show Z ∘ ι = Z' ∘ ι from funext fun α => e α.1 α.2]

theorem combination_single_block [DecidableEq σ] (h : StructuralData R Z) (α : σ) (y : Fin R.n → ℝ≥0) :
    W.K Z (fun p => if p.1 = α then y p.2 else 0) = W.K (fun _ : Unit => Z α) fun p => y p.2 := by
  let ι : Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
  have hWitness (p : σ × Fin R.n) (hp : p.1 ∉ Set.range ι) : (if p.1 = α then y p.2 else 0) = 0 :=
    ite_eq_right_iff.2 fun hα => absurd ⟨(), hα.symm⟩ hp
  rw [W.combination_comp_embedding Z ι _ h.1 h.2 hWitness]
  exact congrArg (W.K _) (funext fun p => ite_eq_left_iff.2 fun hα => absurd rfl hα)

theorem combination_pair_eq_box {X Y : IntegerProcess} (h : StructuralData R ![X, Y]) (a : Fin 2 × Fin R.n → ℝ≥0) : W.K ![X, Y] a =
    W.K (fun _ : Unit => X) (fun p => a (0, p.2)) ⊞ W.K (fun _ : Unit => Y) fun p => a (1, p.2) :=
  by
  have hs : a = (fun p => if p.1 = 0 then a (0, p.2) else 0) +
      fun p => if p.1 = 1 then a (1, p.2) else 0 := by
    funext ⟨i, j⟩; fin_cases i <;> simp
  conv_lhs => rw [hs]
  rw [W.combination_add h, W.combination_single_block h 0 fun j => a (0, j), W.combination_single_block h 1 fun j => a (1, j)]
  rfl

theorem zeta_eq_smul_one {X z} (h : R.BoxLaw X z) (t : ℝ≥0) : W.ζ t X = t • W.ζ 1 X := by
  rw [HeightModel.ζ, HeightModel.ζ, ← W.combination_smul (StructuralData.of_joint_box_law (z := fun _ => z) h)]
  congr 1; funext p; simp [top]

theorem gram_combination_zeta_eq_mass (h : StructuralData R Z) (a) (α : σ) :
    pairing2 (W.K Z a) (W.ζ 1 (Z α)) = mass2 R.n W.κ fun j => a (α, j) := by
  classical
  rw [HeightModel.ζ, ← W.combination_single_block h α (top R.n 1), W.gram_combination_eq_sum h, Fintype.sum_eq_single α fun β hβ => by
    simp [hβ]]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hn : 0 < R.n := j.pos
  rw [Fintype.sum_eq_single ⟨R.n - 1, by omega⟩ fun j' hj' => by
    have : (j' : ℕ) + 1 ≠ R.n := fun e => hj' (Fin.ext (by simp; omega))
    simp [top, this]]
  have hm : min (j : ℕ) (R.n - 1) = j := min_eq_left (by omega)
  simp [top, Nat.sub_add_cancel hn, hm, mul_assoc]

theorem norm_zeta {X z} (h : R.BoxLaw X z) (t : ℝ≥0) : norm2 (W.ζ t X) = t * √W.topGram := by
  have h2 : norm2 (W.ζ 1 X) ^ 2 = W.topGram := by
    rw [GramCone.norm_sq_eq_weighted_step_sum]
    have := W.gram_combination_zeta_eq_mass (StructuralData.of_joint_box_law (z := fun _ => z) h) (fun p => top R.n 1 p.2) ()
    simp only [mass_top, NNReal.coe_one, one_mul] at this
    exact this
  rw [W.zeta_eq_smul_one h, GramCone.normOf_smul, ← h2, Real.sqrt_sq dist_nonneg]

theorem height_box_le_add (x y : W.X) : W.D (x ⊞ y) ≤ W.D x + W.D y := by
  have := W.col (ι := Empty) Empty.elim (fun e => e.elim) x y (fun e => e.elim)
    (by intro e; exact e.elim)
  simp at this
  linarith

theorem D_zero : W.D 0 = 0 := by
  simpa [GramCone.zero_smul'] using W.D_smul_translate 0 0

theorem height_combination_le_sum {z : σ → ℕ → ℝ} (h : ∀ α, R.BoxLaw (Z α) (z α)) (hi : R.UniformPrimePowerResidues Z) (a) :
    W.D (W.K Z a) ≤ ∑ α, mass2 R.n W.κ (fun j => a (α, j)) * R.budget (z α) := by
  classical
  have hf : StructuralData R Z := ⟨fun α => ⟨z α, h α⟩, hi⟩
  let b : σ → σ × Fin R.n → ℝ≥0 := fun α p => if p.1 = α then a (α, p.2) else 0
  have hs (s : Finset σ) : W.D (W.K Z (∑ α ∈ s, b α)) ≤ ∑ α ∈ s, W.D (W.K Z (b α)) := by
    refine Finset.induction_on s (by simp [W.combination_zero hf, W.D_zero]) ?_
    intro β s hβ ih
    rw [Finset.sum_insert hβ, Finset.sum_insert hβ, W.combination_add hf]
    exact (W.height_box_le_add _ _).trans (add_le_add le_rfl ih)
  have ha : a = ∑ α, b α := by
    funext p; simp [b, Finset.sum_apply]
  calc W.D (W.K Z a) = W.D (W.K Z (∑ α, b α)) := by rw [← ha]
    _ ≤ _ := hs _
    _ ≤ _ := Finset.sum_le_sum fun α _ =>
      (congrArg W.D (W.combination_single_block hf α fun j => a (α, j))).trans_le
        (W.height_combination_single_le (Z α) (z α) (fun j => a (α, j)) (h α))

theorem inv2 {Z' : σ → IntegerProcess} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.ApproxEqualJointLaws Z Z') :
    ∃ g : ProjectiveVarieties2, ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ),
      (∀ γ, ∃ y, R.BoxLaw (fun i ω => f γ i fun α => Z α i ω) y) → ∀ a,
      g • W.K (fun γ i ω => f γ i fun α => Z α i ω) a =
        W.K (fun γ i ω => f γ i fun α => Z' α i ω) a := by
  obtain ⟨g, hg⟩ := GrowthScale.exists_renaming_of_close_laws l l' hl
  refine ⟨g, fun f hy a => ?_⟩
  rw [W.smul_combination _ g a hy]
  refine W.combination_congr_of_equiv _ _ a (fun γ => ?_) (fun γ i => (PrimeCoordinates.Loc.stack (l' · i)).comp (f γ i))
    fun γ => GrowthScale.ApproxEqualProcesses.comp hg (f γ)
  obtain ⟨y, hy⟩ := hy γ
  exact ⟨y, GrowthScale.JointBoxLaw.smul hy g⟩

end HeightModel

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
