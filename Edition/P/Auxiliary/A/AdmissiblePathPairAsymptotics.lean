/- Reading edition
Defines admissible path pairs of integer processes with logarithmic offsets and derives
their limiting budgets, eventual exponential bounds, shifted box laws and uniform residue
statements for sheared combinations.
-/

module
public import P.Auxiliary.J.JointBoxLawShiftAndResidues
import P.Auxiliary.G.GrowthScaleBoxLawEstimates
import P.Auxiliary.C.CoprimeResidueCouplings

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

namespace GrowthScale
open ModularEquidistribution Encoding2
variable {R : GrowthScale} {κ τ : Type} [Fintype κ] [Fintype τ]
structure AdmissiblePathPair (R : GrowthScale) (X Y : κ → IntegerProcess) (W : τ → IntegerProcess) (x y : ℕ → ℝ) (w : τ → ℕ → ℝ) (u : ℕ → ℕ) : Prop where
  hCoordFamily : R.JointBoxLaw (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w))
  hXEq8 : ∀ᶠ i in (R.U : Filter ℕ), x i = y i + 2 * Real.log (R.J i)
  hLowerBound32 : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i ∧ Real.log (u i) + Real.log (R.J i) ≤ y i
  depth : 0 < R.budget fun i => Real.log (u i)
  yBound3 : R.AdmissibleLogWidth y
  size : R.AdmissibleLogWidth fun i => x i + Real.log (u i)
variable {X Y : κ → IntegerProcess} {W : τ → IntegerProcess} {x y w u}
private theorem AdmissiblePathPair.tendsto_log_u_div_J (h : R.AdmissiblePathPair X Y W x y w u) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.budget fun i => Real.log (u i))) := by
  obtain ⟨c, -, hc⟩ := h.yBound3.2
  refine tendsto_ultralimit_of_bounded (C := c) ?_
  filter_upwards [h.hLowerBound32, hc, eventually_one_le_log_J (R := R), eventually_J_pos] with i hu hy hl hIndexJ
  have h0 : 0 ≤ Real.log (u i) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ u i))
  rw [abs_of_nonneg (div_nonneg h0 hIndexJ.le), div_le_iff₀ hIndexJ]
  linarith [hu.2]
private theorem AdmissiblePathPair.tendsto_x_div_J (h : R.AdmissiblePathPair X Y W x y w u) :
    Tendsto (fun i => x i / R.J i) (R.U : Filter ℕ) (𝓝 (R.budget y)) := by
  have := h.yBound3.tendsto_pairing.add ((tendsto_log_J_div_J (R := R)).const_mul 2)
  rw [mul_zero, add_zero] at this
  refine this.congr' ?_
  filter_upwards [h.hXEq8] with i hi
  rw [hi, add_div, mul_div_assoc]
private theorem AdmissiblePathPair.tendsto_add_log_u_div_J (h : R.AdmissiblePathPair X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t + R.budget fun i => Real.log (u i))) :=
  (hz.add h.tendsto_log_u_div_J).congr fun _ => (add_div _ _ _).symm
private theorem AdmissiblePathPair.tendsto_sub_log_u_div_J (h : R.AdmissiblePathPair X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t - R.budget fun i => Real.log (u i))) :=
  (hz.sub h.tendsto_log_u_div_J).congr fun _ => (sub_div _ _ _).symm
private theorem AdmissiblePathPair.eventually_scale_and_exp_bounds (h : R.AdmissiblePathPair X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i ∧ 1 ≤ R.J i ∧
    2 ≤ u i ∧ 0 ≤ Real.log (R.J i) ∧ R.J i * u i ≤ Real.exp (y i) ∧ Real.exp (x i) = Real.exp (y i) * R.J i ^ 2 := by
  filter_upwards [h.hLowerBound32, h.hXEq8, eventually_J_pos, eventually_one_le_log_J] with i hu hx hIndexJ hl
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast (by omega : 0 < u i)
  have h1 := Real.add_one_le_exp (Real.log (R.J i))
  rw [Real.exp_log hIndexJ] at h1
  refine ⟨hIndexJ, by linarith, hu.1, by linarith, ?_, ?_⟩
  · calc R.J i * u i = Real.exp (Real.log (u i) + Real.log (R.J i)) := by
          rw [Real.exp_add, Real.exp_log hu0, Real.exp_log hIndexJ, mul_comm]
      _ ≤ Real.exp (y i) := Real.exp_le_exp.2 hu.2
  · rw [hx, Real.exp_add, show 2 * Real.log (R.J i) = Real.log (R.J i) + Real.log (R.J i) by ring,
      Real.exp_add, Real.exp_log hIndexJ, sq]
private theorem AdmissiblePathPair.eventually_exp_y_bounds (h : R.AdmissiblePathPair X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (y i) ∧ R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i) := by
  filter_upwards [h.eventually_scale_and_exp_bounds] with i ⟨hIndexJ, hJ1, hu, _, hy, hx⟩
  refine ⟨by omega, hy, ?_⟩
  have hu' : (2 : ℝ) ≤ u i := by exact_mod_cast hu
  rw [hx, Nat.cast_one, one_mul]
  nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ (u i : ℝ) * R.J i by nlinarith) (Real.exp_pos (y i)).le]
private theorem AdmissiblePathPair.eventually_exp_x_bounds (h : R.AdmissiblePathPair X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (x i) ∧ R.J i * ((1 : ℕ) * Real.exp (x i)) ≤ u i * Real.exp (y i) := by
  have h1 := h.tendsto_log_u_div_J.eventually (lt_mem_nhds (half_lt_self h.depth))
  have h2 := (tendsto_log_J_div_J (R := R)).eventually (gt_mem_nhds (show (0 : ℝ) < (R.budget fun i => Real.log (u i)) / 6 by
    linarith [h.depth]))
  filter_upwards [h.eventually_scale_and_exp_bounds, h1, h2] with i ⟨hIndexJ, hJ1, hu, hl, hy, hx⟩ h1 h2
  rw [lt_div_iff₀ hIndexJ] at h1
  rw [div_lt_iff₀ hIndexJ] at h2
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast (by omega : 0 < u i)
  have h3 : R.J i ^ 3 ≤ u i := by
    have e : Real.exp (Real.log (R.J i) + Real.log (R.J i) + Real.log (R.J i)) = R.J i ^ 3 := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hIndexJ]
      ring
    rw [← e, ← Real.exp_log hu0]
    exact Real.exp_le_exp.2 (by linarith)
  have := Real.exp_pos (y i)
  refine ⟨by omega, ?_, ?_⟩
  · rw [hx]
    exact hy.trans (le_mul_of_one_le_right this.le (one_le_pow₀ hJ1))
  · rw [hx, Nat.cast_one, one_mul]
    calc R.J i * (Real.exp (y i) * R.J i ^ 2) = R.J i ^ 3 * Real.exp (y i) := by ring
      _ ≤ u i * Real.exp (y i) := mul_le_mul_of_nonneg_right h3 this.le
private theorem AdmissiblePathPair.y_add_log_u_admissible (h : R.AdmissiblePathPair X Y W x y w u) : R.AdmissibleLogWidth fun i => y i + Real.log (u i) := by
  obtain ⟨c, hc, hc'⟩ := h.size.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [h.yBound3.1, h.eventually_scale_and_exp_bounds] with i hy ⟨_, _, hu, _⟩
    have := Real.log_nonneg (show (1 : ℝ) ≤ u i by exact_mod_cast (by omega : 1 ≤ u i))
    linarith
  · filter_upwards [hc', h.hXEq8, h.eventually_scale_and_exp_bounds] with i h1 h2 ⟨_, _, _, hl, _⟩
    linarith
private theorem constantLift_one_smul (Z : IntegerProcess) : constantLift (fun _ => 1) • Z = Z := funext fun _ => funext fun _ => by simp

theorem AdmissiblePathPair.box_law_add_smul_right (h : R.AdmissiblePathPair X Y W x y w u) (k : κ) :
    R.BoxLaw (X k + constantLift u • Y k) fun i => y i + Real.log (u i) := by
  have := box_of_coprime_linear_form h.hCoordFamily (α := Sum.inr (Sum.inl k)) (γ := Sum.inl k) (by simp) (a := fun _ => 1) (c := u)
    (Eventually.of_forall fun i => Nat.coprime_one_left _) h.eventually_exp_x_bounds h.y_add_log_u_admissible
  rw [constantLift_one_smul, add_comm] at this
  exact this
theorem AdmissiblePathPair.box_law_smul_left_add (h : R.AdmissiblePathPair X Y W x y w u) (k : κ) :
    R.BoxLaw (constantLift u • X k + Y k) fun i => x i + Real.log (u i) := by
  have := box_of_coprime_linear_form h.hCoordFamily (α := Sum.inl k) (γ := Sum.inr (Sum.inl k)) (by simp) (a := fun _ => 1) (c := u)
    (Eventually.of_forall fun i => Nat.coprime_one_left _) h.eventually_exp_y_bounds h.size
  rw [constantLift_one_smul] at this
  exact this
theorem AdmissiblePathPair.budget_relations (h : R.AdmissiblePathPair X Y W x y w u) : R.budget (fun i => Real.log (u i)) ≤ R.budget y ∧ R.budget x = R.budget y ∧
    R.budget (fun i => x i + Real.log (u i)) = R.budget y + R.budget (fun i => Real.log (u i)) ∧
    R.budget (fun i => y i + Real.log (u i)) = R.budget y + R.budget fun i => Real.log (u i) := by
  refine ⟨le_of_tendsto_of_tendsto h.tendsto_log_u_div_J h.yBound3.tendsto_pairing ?_, ultralimit_eq_of_tendsto h.tendsto_x_div_J,
    ultralimit_eq_of_tendsto (h.tendsto_add_log_u_div_J h.tendsto_x_div_J), ultralimit_eq_of_tendsto (h.tendsto_add_log_u_div_J h.yBound3.tendsto_pairing)⟩
  filter_upwards [h.hLowerBound32, h.eventually_scale_and_exp_bounds] with i hu ⟨hIndexJ, _, _, hl, _⟩
  exact div_le_div_of_nonneg_right (by linarith [hu.2]) hIndexJ.le
theorem AdmissiblePathPair.mod_equidist_add_smul_right (h : R.AdmissiblePathPair X Y W x y w u) :
    R.UniformResiduesBelowDepth (Sum.elim (fun k => X k + constantLift u • Y k) (Sum.elim Y W))
      (Sum.elim (fun _ => R.budget y + R.budget fun i => Real.log (u i))
        (Sum.elim (fun _ => R.budget y - R.budget fun i => Real.log (u i)) fun β => R.budget (w β))) := by
  let e := ((Equiv.sumAssoc κ κ τ).symm.trans ((Equiv.sumComm κ κ).sumCongr (Equiv.refl τ))).trans
    (Equiv.sumAssoc κ κ τ)
  have hc : R.JointBoxLaw (Sum.elim Y (Sum.elim X W)) (Sum.elim (fun _ => y) (Sum.elim (fun _ => x) w)) := by
    convert h.hCoordFamily.comp e.toEmbedding using 1 <;> funext a <;> rcases a with k | k | β <;> rfl
  have := paired_linear_form_mod_estimate hc h.eventually_exp_x_bounds (h.tendsto_add_log_u_div_J h.yBound3.tendsto_pairing) (h.tendsto_sub_log_u_div_J h.tendsto_x_div_J)
  rw [show (fun k => X k + constantLift u • Y k) = fun k => constantLift u • Y k + X k from funext fun k => add_comm _ _]
  exact this
theorem AdmissiblePathPair.mod_equidist_smul_left_add (h : R.AdmissiblePathPair X Y W x y w u) :
    R.UniformResiduesBelowDepth (Sum.elim (fun k => constantLift u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => R.budget y + R.budget fun i => Real.log (u i))
        (Sum.elim (fun _ => R.budget y - R.budget fun i => Real.log (u i)) fun β => R.budget (w β))) :=
  paired_linear_form_mod_estimate h.hCoordFamily h.eventually_exp_y_bounds (h.tendsto_add_log_u_div_J h.tendsto_x_div_J) (h.tendsto_sub_log_u_div_J h.yBound3.tendsto_pairing)
theorem exists_coprime_block_actions {σ ι : Type} [Fintype σ] [DecidableEq κ] [DecidableEq ι] {Z : σ → IntegerProcess} (l : ∀ α i, Loc (Z α i))
    (matrixBlock : σ → ι) (c : κ → ι) (Q : κ → ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b, 2 ≤ Q b i) ∧
      Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i))
    (hu : R.UniformResidues Z fun α i => ∏ b with c b = matrixBlock α, Q b i) :
    ∃ H : κ → Set ProjectiveVarieties2, DisjointCoordinateStabilizers H ∧ ∀ b, ∀ g ∈ H b, ∀ α, matrixBlock α = c b → R.CompatibleOrder (Q b) (Z α) (g • Z α) := by
  classical
  let idx : κ × σ ↪ ℕ := (Fintype.equivFin (κ × σ)).toEmbedding.trans Fin.valEmbedding
  let P : ℕ → Prop := fun i => (∀ b, 2 ≤ Q b i) ∧ Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i)
  let g : ProjectiveVarieties2 := fun i => if hi : P i then (local_model_log_estimate matrixBlock c (fun α => l α i) hi.1 hi.2 idx).choose else 1
  let I : κ → ℕ → Finset CoordSlot := fun b i => {α | matrixBlock α = c b}.toFinset.image fun α => PrimeCoordinates.digitIndex (Q b i) (idx (b, α))
  have hI : ∀ i, Pairwise fun a b => Disjoint (I a i) (I b i) := fun i a b hab => by
    refine Finset.disjoint_left.2 fun m ha hb => ?_
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨α', -, he⟩ := Finset.mem_image.1 hb
    exact hab (congrArg Prod.fst (idx.injective (congrArg Prod.snd he))).symm
  refine ⟨fun b => {h | ∀ i ω, ∀ m ∈ I b i, ((g i)⁻¹ * h i * g i : finiteRenamingGroup).1 ω m = ω m}, ⟨g, I, hI, fun _ => rfl⟩, ?_⟩
  intro b h hh α hb
  refine IsInverseScaleError.mono' (IsInverseScaleError.const_mul2 hu 2) (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hQ] with i hi
  have e : g i = (local_model_log_estimate matrixBlock c (fun α => l α i) hi.1 hi.2 idx).choose := dite_eq_left hi
  refine (local_model_log_estimate matrixBlock c (fun α => l α i) hi.1 hi.2 idx).choose_spec b α hb (h i) fun ω => ?_
  rw [← e]
  exact hh i ω (PrimeCoordinates.digitIndex (Q b i) (idx (b, α))) (Finset.mem_image.2 ⟨α, by simpa using hb, rfl⟩)
end GrowthScale

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
