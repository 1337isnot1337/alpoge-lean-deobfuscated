/- Reading edition
Derives Gram and distance formulas, reindexing invariance and height bounds.
BoxLawsWithUniformResidues requires a box law per coordinate and joint uniform prime-power residues.
-/

module

public import P.Auxiliary.H.HeightModelAndLocalPointAxioms
public import P.Auxiliary.B.BoxLawShiftsAndModularEquidistribution

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.GrowthScaleModels

theorem sum_top_mul {n : ℕ} (hn : 0 < n) (t : ℝ≥0) (f : ℕ → ℝ) :
    ∑ j : Fin n, (top n t j : ℝ) * f j = t * f (n - 1) := by
  rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
  · rw [top, ite_eq_left (by simp only; omega)]
  · intro j _ hj
    rw [top, ite_eq_right fun h => hj (Fin.ext (by simp only; omega)), NNReal.coe_zero, zero_mul]
  · simp
theorem mass_top {n : ℕ} (κ : ℝ) (t : ℝ≥0) : weightedLevelMass n κ (top n t) = t * (n * κ) := by
  cases n with
  | zero => simp [weightedLevelMass]
  | succ m => simpa [weightedLevelMass, mul_assoc] using sum_top_mul m.succ_pos t fun j => (j + 1) * κ
theorem tail_sum_eq_zero_of_le {n l : ℕ} (a : Fin n → ℝ≥0) (h : n ≤ l) : tailWeight a l = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
theorem tail_sum_eq_add_succ {n : ℕ} (a : Fin n → ℝ≥0) (l : Fin n) : tailWeight a l = a l + tailWeight a (l + 1) := by
  rw [tailWeight, tailWeight, ← Finset.sum_ite_eq_of_mem' Finset.univ l a (Finset.mem_univ l), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | simp
theorem filtration_add {n : ℕ} (a a' : Fin n → ℝ≥0) (l : ℕ) : tailWeight (a + a') l = tailWeight a l + tailWeight a' l := by
  rw [tailWeight, tailWeight, tailWeight, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
theorem tail_sum_top_le (n : ℕ) (t : ℝ≥0) (l : ℕ) : tailWeight (top n t) l ≤ t := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [tailWeight]
  · refine (Finset.sum_le_sum fun j _ => ite_le_sup _ _ _).trans (le_of_eq (NNReal.eq ?_))
    simpa using sum_top_mul hn t fun _ => 1
theorem wt_succ_eq_add_top (n i : ℕ) : wt n (i + 1) = wt n i + top n 1 := by
  funext j
  simp only [wt, top, Pi.add_apply]
  split_ifs <;> simp
theorem interlacing_tails_wt_succ (n i : ℕ) : InterlacingTails (wt n (i + 1)) (wt n i) := fun l => by
  have up : ∀ l, tailWeight (wt n (i + 1)) l ≤ tailWeight (wt n i) l + 1 := fun l => by
    rw [wt_succ_eq_add_top, filtration_add]
    exact add_le_add le_rfl (tail_sum_top_le n 1 l)
  refine ⟨?_, up l, ?_⟩
  · rw [wt_succ_eq_add_top, filtration_add]
    exact le_self_add
  · rcases lt_or_ge (l + 1) n with h | h
    · have := tail_sum_eq_add_succ (wt n i) ⟨l, by omega⟩
      rw [wt, ite_eq_right h.ne, add_comm] at this
      exact (up (l + 1)).trans this.ge
    · rw [tail_sum_eq_zero_of_le _ h]
      exact zero_le
theorem sum_block_min_gram {σ : Type} [Fintype σ] [DecidableEq σ] (n : ℕ) (κ : ℝ) (f g : σ × Fin n → ℝ) :
    ∑ p, ∑ q, f p * blockMinGram σ n κ p q * g q =
      ∑ α, ∑ j : Fin n, ∑ j' : Fin n, f (α, j) * g (α, j') * ((min (j : ℕ) j' + 1) * κ) := by
  simp only [Fintype.sum_prod_type, blockMinGram, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_right_comm (f _)]
theorem sum_min_add_one (m : ℕ) : ∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m, ((min j j' : ℕ) + 1 : ℝ) =
    m * (m + 1) * (2 * m + 1) / 6 := by
  have side : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((j : ℝ) + 1) = m * (m + 1) / 2 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  induction m with
  | zero => simp
  | succ m ih =>
    have row : ∑ j ∈ Finset.range m, ((min j m : ℕ) + 1 : ℝ) = m * (m + 1) / 2 := by
      rw [← side]
      exact Finset.sum_congr rfl fun j hj => by rw [min_eq_left (Finset.mem_range.1 hj).le]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib (g := fun j => ((min j m : ℕ) + 1 : ℝ)), ih, row,
      min_comm m, min_self]
    push_cast
    ring
theorem wt_sub_top_quadratic_le (n i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((wt n i j : ℝ) - top n i j) * (wt n i j' - top n i j') * (min (j : ℕ) j' + 1) ≤ n ^ 3 / 3 := by
  cases n with
  | zero => simp
  | succ m =>
    have last : (wt (m + 1) i (Fin.last m) : ℝ) - top (m + 1) i (Fin.last m) = 0 := by simp [wt, top]
    have init : ∀ j : Fin m, (wt (m + 1) i j.castSucc : ℝ) - top (m + 1) i j.castSucc = 1 := fun j => by
      simp [wt, top, j.2.ne]
    simp only [Fin.sum_univ_castSucc, last, init, Fin.val_castSucc, mul_zero, zero_mul, add_zero, one_mul,
      Finset.sum_const_zero]
    have := sum_min_add_one m
    simp only [Finset.sum_range] at this
    rw [this]
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    push_cast
    nlinarith [mul_nonneg hm hm]

namespace HeightModel
variable {R : GrowthScale} (W : HeightModel R)
def BoxLawsWithUniformResidues {σ : Type} [Fintype σ] (R : GrowthScale) (Z : σ → IntegerProcess) : Prop := (∀ α, ∃ z, R.BoxLaw (Z α) z) ∧ R.UniformPrimePowerResidues Z
variable {σ τ : Type} [Fintype σ] [Fintype τ] {Z : σ → IntegerProcess}
theorem BoxLawsWithUniformResidues.of_joint_box_law {z} (h : R.JointBoxLaw Z z) : BoxLawsWithUniformResidues R Z := ⟨fun α => ⟨_, h.coordinate2 α⟩, h.prime_power_equidistribution⟩
theorem BoxLawsWithUniformResidues.coord_local (h : BoxLawsWithUniformResidues R Z) (α i) : Loc (Z α i) := (h.1 α).elim fun _ hz => hz.1 () i
theorem BoxLawsWithUniformResidues.comp (h : BoxLawsWithUniformResidues R Z) (e : τ ↪ σ) : BoxLawsWithUniformResidues R (Z ∘ e) := ⟨fun β => h.1 (e β), h.2.comp h.coord_local e⟩
theorem BoxLawsWithUniformResidues.row_update [DecidableEq σ] (h : BoxLawsWithUniformResidues R Z) {α γ : σ} (hNe : α ≠ γ) {β χ : IntegerSequence} (hβ : R.ExpBounded β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.BoxLaw (β • Z α + χ • Z γ) z) :
    BoxLawsWithUniformResidues R (Function.update Z α (β • Z α + χ • Z γ)) := by
  refine ⟨fun δ => ?_, h.2.row_update h.coord_local hNe hβ h0⟩
  by_cases hδ : δ = α
  · rwa [hδ, Function.update_self]
  · rw [Function.update_of_ne hδ]
    exact h.1 δ
theorem action_zero (g : FiniteRenamingSequence) : g • (0 : W.X) = 0 := by
  rw [← GramCone.zero_smul' (0 : W.X), W.smul_comm2, GramCone.zero_smul', GramCone.zero_smul']
theorem dist_action_action (g : FiniteRenamingSequence) (x y : W.X) : dist (g • x) (g • y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, GramCone.dist_sq_eq_gram, GramCone.dist_sq_eq_gram, W.inner_smul_smul2, W.inner_smul_smul2, W.inner_smul_smul2]
theorem combination_zero (h : BoxLawsWithUniformResidues R Z) : W.K Z 0 = 0 := by
  classical
  obtain ⟨c, hc⟩ := W.exists_comb_eq_combination Z h.1 h.2
  rw [← hc, c.comb_zero]
theorem combination_add (h : BoxLawsWithUniformResidues R Z) (a b) : W.K Z (a + b) = W.K Z a ⊞ W.K Z b := by
  classical
  obtain ⟨c, hc⟩ := W.exists_comb_eq_combination Z h.1 h.2
  rw [← hc, c.weightedGeneratorSum_add]
theorem combination_smul (h : BoxLawsWithUniformResidues R Z) (t : ℝ≥0) (a) : W.K Z (t • a) = t • W.K Z a := by
  classical
  obtain ⟨c, hc⟩ := W.exists_comb_eq_combination Z h.1 h.2
  rw [← hc, c.weighted_sum_smul]
theorem gram_combination_eq_sum (h : BoxLawsWithUniformResidues R Z) (a b) : pairing2 (W.K Z a) (W.K Z b) =
    ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n, (a (α, j) : ℝ) * b (α, j') * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.exists_comb_eq_combination Z h.1 h.2
  rw [← hc, c.gram_comb_eq_bilinear, sum_block_min_gram]
theorem dist_combination_sq_eq_sum (h : BoxLawsWithUniformResidues R Z) (a b) : dist (W.K Z a) (W.K Z b) ^ 2 = ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    ((a (α, j) : ℝ) - b (α, j)) * (a (α, j') - b (α, j')) * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.exists_comb_eq_combination Z h.1 h.2
  rw [← hc, c.dist_comb_sq, sum_block_min_gram]
theorem continuous_combination (h : BoxLawsWithUniformResidues R Z) : Continuous (W.K Z) := by
  classical
  obtain ⟨c, hc⟩ := W.exists_comb_eq_combination Z h.1 h.2
  exact hc ▸ c.continuous_comb
theorem combination_reindex_equiv (h : BoxLawsWithUniformResidues R Z) (e : τ ≃ σ) (a) : W.K (Z ∘ e) (fun p => a (e p.1, p.2)) = W.K Z a :=
  (W.combination_comp_embedding Z e.toEmbedding a h.1 h.2 fun p hp => absurd (e.surjective p.1) hp).symm
theorem combination_congr_on_support {Z' : σ → IntegerProcess} (h : BoxLawsWithUniformResidues R Z) (h' : BoxLawsWithUniformResidues R Z') (a) (e : ∀ α, (∃ j, a (α, j) ≠ 0) → Z α = Z' α) :
    W.K Z a = W.K Z' a := by
  classical
  let i : {α // ∃ j, a (α, j) ≠ 0} ↪ σ := Function.Embedding.subtype _
  have off : ∀ p, p.1 ∉ Set.range i → a p = 0 := fun p hp => by
    by_contra hNonzero
    exact hp ⟨⟨p.1, p.2, hNonzero⟩, rfl⟩
  rw [W.combination_comp_embedding Z i a h.1 h.2 off, W.combination_comp_embedding Z' i a h'.1 h'.2 off]
  exact congrArg (W.K · _) (funext fun α => e α α.2)
theorem combination_single_block [DecidableEq σ] (h : BoxLawsWithUniformResidues R Z) (α : σ) (y : Fin R.n → ℝ≥0) :
    W.K Z (fun p => if p.1 = α then y p.2 else 0) = W.K (fun _ : Unit => Z α) fun p => y p.2 := by
  rw [W.combination_comp_embedding Z ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ h.1 h.2 fun p hp => ite_eq_right fun e => hp ⟨(), e.symm⟩]
  exact congrArg (W.K _) (funext fun p => ite_eq_left rfl)
theorem combination_pair_eq_box {X Y : IntegerProcess} (h : BoxLawsWithUniformResidues R ![X, Y]) (a : Fin 2 × Fin R.n → ℝ≥0) : W.K ![X, Y] a =
    W.K (fun _ : Unit => X) (fun p => a (0, p.2)) ⊞ W.K (fun _ : Unit => Y) fun p => a (1, p.2) := by
  have split : a = (fun p => if p.1 = 0 then a (0, p.2) else 0) + fun p => if p.1 = 1 then a (1, p.2) else 0 := by
    funext ⟨α, j⟩
    fin_cases α <;> simp
  conv_lhs => rw [split]
  rw [W.combination_add h, W.combination_single_block h 0 fun j => a (0, j), W.combination_single_block h 1 fun j => a (1, j)]
  rfl
theorem zeta_eq_smul_one {X z} (h : R.BoxLaw X z) (t : ℝ≥0) : W.ζ t X = t • W.ζ 1 X := by
  rw [ζ, ζ, ← W.combination_smul (BoxLawsWithUniformResidues.of_joint_box_law h)]
  refine congrArg (W.K _) (funext fun p => ?_)
  simp [top]
theorem gram_combination_zeta_eq_mass (h : BoxLawsWithUniformResidues R Z) (a) (α : σ) : pairing2 (W.K Z a) (W.ζ 1 (Z α)) = weightedLevelMass R.n W.κ fun j => a (α, j) := by
  classical
  rw [ζ, ← W.combination_single_block h α (top R.n 1), W.gram_combination_eq_sum h, Finset.sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have last := sum_top_mul j.pos 1 fun j' => ((min (j : ℕ) j' : ℕ) + 1) * W.κ
  rw [min_eq_left (by omega), NNReal.coe_one, one_mul] at last
  simp only [ite_true, mul_assoc, ← Finset.mul_sum, last]
theorem norm_zeta {X z} (h : R.BoxLaw X z) (t : ℝ≥0) : norm2 (W.ζ t X) = t * √W.topGram := by
  have one : norm2 (W.ζ 1 X) ^ 2 = W.topGram := by
    rw [GramCone.norm_sq_eq_gram_self]
    exact (W.gram_combination_zeta_eq_mass (BoxLawsWithUniformResidues.of_joint_box_law h) _ ()).trans ((mass_top _ _).trans (one_mul _))
  rw [W.zeta_eq_smul_one h, GramCone.normOf_smul, ← one, Real.sqrt_sq dist_nonneg]
theorem height_box_le_add (x y : W.X) : W.D (x ⊞ y) ≤ W.D x + W.D y := by
  have := W.col (ι := Empty) (fun a => a.elim) (fun a => a.elim) x y (fun a => a.elim) fun a => a.elim
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at this
  linarith
theorem D_zero : W.D 0 = 0 := by
  rw [← GramCone.zero_smul' (0 : W.X), W.D_smul, NNReal.coe_zero, zero_mul]
theorem height_combination_le_sum {z : σ → ℕ → ℝ} (h : ∀ α, R.BoxLaw (Z α) (z α)) (hi : R.UniformPrimePowerResidues Z) (a) :
    W.D (W.K Z a) ≤ ∑ α, weightedLevelMass R.n W.κ (fun j => a (α, j)) * R.budget (z α) := by
  classical
  have hRZ : BoxLawsWithUniformResidues R Z := ⟨fun α => ⟨_, h α⟩, hi⟩
  have part : ∀ s : Finset σ, W.D (W.K Z fun p => if p.1 ∈ s then a p else 0) ≤
      ∑ α ∈ s, weightedLevelMass R.n W.κ (fun j => a (α, j)) * R.budget (z α) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ((congrArg W.D (W.combination_zero hRZ)).trans W.D_zero).le
    | insert α s hα ih =>
      have split : (fun p : σ × Fin R.n => if p.1 ∈ insert α s then a p else 0) =
          (fun p => if p.1 = α then a (α, p.2) else 0) + fun p => if p.1 ∈ s then a p else 0 := by
        funext ⟨β, j⟩
        by_cases hβ : β = α <;> simp [hβ, hα]
      rw [split, W.combination_add hRZ, W.combination_single_block hRZ α fun j => a (α, j), Finset.sum_insert hα]
      exact (W.height_box_le_add _ _).trans (add_le_add (W.height_combination_single_le _ _ (fun j => a (α, j)) (h α)) ih)
  simpa using part Finset.univ
theorem exists_renaming_of_approxEqualJointLaws {Z' : σ → IntegerProcess} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i)) (hl : R.ApproxEqualJointLaws Z Z') :
    ∃ g : FiniteRenamingSequence, ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ),
      (∀ γ, ∃ y, R.BoxLaw (fun i ω => f γ i fun α => Z α i ω) y) → ∀ a,
      g • W.K (fun γ i ω => f γ i fun α => Z α i ω) a = W.K (fun γ i ω => f γ i fun α => Z' α i ω) a := by
  obtain ⟨g, hg⟩ := GrowthScale.exists_renaming_of_close_laws l l' hl
  refine ⟨g, fun f hf a => ?_⟩
  rw [W.smul_combination _ g a hf]
  exact W.combination_congr_of_equiv _ _ a (fun γ => (hf γ).imp fun _ hy => hy.smul g)
    (fun γ i => (PrimeCoordinates.Loc.stack fun α => l' α i).comp (f γ i)) fun γ => GrowthScale.ApproxEqualProcesses.comp hg (f γ)
end HeightModel

end AuxiliaryTheory.GrowthScaleModels
