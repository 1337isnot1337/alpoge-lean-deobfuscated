/- Reading edition
For an admissible place and box laws with uniform residues, pairing superadditivity on the range
forces zero Busemann defect by scaling to zero. Studies shear invariance on interlacing tails,
preservation of box laws and a pairing lower bound with loss 6e times the reference norm.
-/

module

public import P.Auxiliary.H.HeightModelWeightAndGramEstimates
public import P.Auxiliary.P.ProjectionDefectAndFlatness

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

namespace AuxiliaryTheory.GrowthScaleModels

theorem GrowthScale.JointBoxLaw.level_add_smul {R : GrowthScale} {σ : Type} [Fintype σ] {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) {α γ : σ}
    (hNe : α ≠ γ) {u : IntegerSequence}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i)) :
    R.BoxLaw (Z α + u • Z γ) (z α) := by
  refine (GrowthScale.box_indep_add_small_shift (h.coordinate2 α) (V := Z ∘ fun _ : Unit => γ) (fun _ => h.1 γ) (h.approx_indep_of_other_coords α _ fun _ => hNe.symm)
    (fun i v => u i * v ()) ⟨1, ?_⟩).1
  refine GrowthScale.IsInverseScaleError.mono' (h.coordinate2 γ).bounded_by_exp (.of_forall fun _ => MeasureTheory.measureReal_nonneg) ?_
  filter_upwards [hu, GrowthScale.tendsto_scale_atTop.eventually_gt_atTop 0] with i hi hJPos
  refine MeasureTheory.measureReal_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq, ← not_le] at hω ⊢
  refine fun small => hω ?_
  rw [Int.cast_mul, abs_mul, one_mul, le_div_iff₀' hJPos, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left small (by positivity)).trans hi

namespace HeightModel
variable {R : GrowthScale} (W : HeightModel R) {𝔭 : Place2} {σ τ : Type} [Fintype σ] [Fintype τ] {Z Z' : σ → IntegerProcess}

def pairingSuperadditive (𝔭 : Place2) (x z : W.X) : Prop := ∀ p, W.busemannSlope 𝔭 x p + W.busemannSlope 𝔭 z p ≤ W.busemannSlope 𝔭 (x ⊞ z) p

theorem defect_le_of_superadditive (hWithinBounds3 : 𝔭.IsAdmissiblePlace R) {x z : W.X} {ς : ℝ≥0} (hScalePos10 : 0 < ς) (h : W.pairingSuperadditive 𝔭 x (ς • z)) :
    W.busemannDefect 𝔭 z x ≤ ς * (norm2 z ^ 2 / 2) := by
  have col := h (W.ν 𝔭 x)
  have self := W.pairing_proj_smul_self hWithinBounds3 1 x
  have hPairingDiff := W.pairing_sub_le_norm_mul_dist hWithinBounds3 (x ⊞ ς • z) (W.ν 𝔭 x) (W.ν 𝔭 0)
  have norm := GramCone.gram_box_self x (ς • z)
  rw [one_smul, NNReal.coe_one, one_mul] at self
  rw [W.busemann_base _ _ hWithinBounds3, W.dist_lift_base _ _ hWithinBounds3] at hPairingDiff
  rw [← GramCone.norm_sq_eq_gram_self, ← GramCone.norm_sq_eq_gram_self, ← GramCone.norm_sq_eq_gram_self, GramCone.normOf_smul, GramCone.gram_smul_right] at norm
  rw [W.busemann_smul _ _ _ _ hWithinBounds3, self] at col
  refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 hScalePos10)
  rw [busemannDefect]
  nlinarith [sq_nonneg (norm2 (x ⊞ ς • z) - norm2 x)]

theorem superadditive_of_dense (hWithinBounds3 : 𝔭.IsAdmissiblePlace R) (hDataZ : BoxLawsWithUniformResidues R Z) {T : Set (σ × Fin R.n → ℝ≥0)} (hT : Dense T)
    (h : ∀ a ∈ T, ∀ b ∈ T, W.pairingSuperadditive 𝔭 (W.K Z a) (W.K Z b)) (a b) : W.pairingSuperadditive 𝔭 (W.K Z a) (W.K Z b) := fun p => by
  have busemannSlope : Continuous fun x => W.busemannSlope 𝔭 x p := (W.continuous_rayPairing hWithinBounds3).comp (continuous_id.prodMk continuous_const)
  have fst := (W.continuous_combination hDataZ).comp (continuous_fst (Y := σ × Fin R.n → ℝ≥0))
  have snd := (W.continuous_combination hDataZ).comp (continuous_snd (X := σ × Fin R.n → ℝ≥0))
  exact closure_minimal (fun c hc => h c.1 hc.1 c.2 hc.2 p)
    (isClosed_le ((busemannSlope.comp fst).add (busemannSlope.comp snd)) (busemannSlope.comp (GramCone.continuous_box.comp (fst.prodMk snd))))
    (hT.prod hT (a, b))

theorem isFlat_range_of_superadditive (hWithinBounds3 : 𝔭.IsAdmissiblePlace R) (hDataZ : BoxLawsWithUniformResidues R Z) (h : ∀ a b, W.pairingSuperadditive 𝔭 (W.K Z a) (W.K Z b)) :
    W.DefectVanishesOn 𝔭 (Set.range (W.K Z)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  refine le_antisymm ?_ (W.defect_nonneg hWithinBounds3 _ _)
  have lim : Tendsto (fun ς : ℝ≥0 => (ς : ℝ) * (norm2 (W.K Z b) ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) :=
    ((NNReal.continuous_coe.mul continuous_const).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun ς hScalePos10 => W.defect_le_of_superadditive hWithinBounds3 hScalePos10 ?_)
  rw [← W.combination_smul hDataZ]
  exact h _ _

theorem isFlat_range_of_smul (hWithinBounds3 : 𝔭.IsAdmissiblePlace R) {g : FiniteRenamingSequence} (hg : ∀ a, g • W.K Z a = W.K Z' a)
    (h : W.DefectVanishesOn 𝔭 (Set.range (W.K Z))) : W.DefectVanishesOn 𝔭 (Set.range (W.K Z')) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [← hg, ← hg, W.defect_smul2 hWithinBounds3]
  exact h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩

theorem isFlat_range_comp_equiv (hDataZ : BoxLawsWithUniformResidues R Z) (e : τ ≃ σ) (h : W.DefectVanishesOn 𝔭 (Set.range (W.K Z))) :
    W.DefectVanishesOn 𝔭 (Set.range (W.K (Z ∘ e))) := by
  have sub : Set.range (W.K (Z ∘ e)) ⊆ Set.range (W.K Z) := by
    rintro _ ⟨a, rfl⟩
    exact ⟨fun p => a (e.symm p.1, p.2), by simpa using (W.combination_reindex_equiv hDataZ e fun p => a (e.symm p.1, p.2)).symm⟩
  exact fun x hx z hz => h x (sub hx) z (sub hz)

theorem isFlat_range_of_same_level (hWithinBounds3 : 𝔭.IsAdmissiblePlace R) {z} (hDataZ : R.JointBoxLaw Z z) (hZ' : R.JointBoxLaw Z' z)
    (h : W.DefectVanishesOn 𝔭 (Set.range (W.K Z))) : W.DefectVanishesOn 𝔭 (Set.range (W.K Z')) := by
  obtain ⟨g, hg⟩ := W.exists_renaming_of_approxEqualJointLaws hDataZ.1 hZ'.1 (hDataZ.close_laws hZ')
  exact W.isFlat_range_of_smul hWithinBounds3 (hg (fun α _ v => v α) fun α => ⟨_, hDataZ.coordinate2 α⟩) h

theorem graded_add_pair {Z : Fin 2 → IntegerProcess} {z} (hDataZ : R.JointBoxLaw Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) : BoxLawsWithUniformResidues R ![Z 0 + Z 1, Z 0] := by
  have size : R.BoxLaw (Z 0 + (1 : IntegerSequence) • Z 1) (z 0) := hDataZ.level_add_smul zero_ne_one (by simpa using hz)
  have hUpdated := (BoxLawsWithUniformResidues.of_joint_box_law hDataZ).row_update (α := 1) (γ := 0) one_ne_zero (β := 1) (χ := 1) (GrowthScale.exponential_bound_const 1)
    (.of_forall fun _ => one_ne_zero) ⟨z 0, by rwa [add_comm, one_smul _ (Z 0)]⟩
  convert hUpdated.comp (Equiv.swap 0 1).toEmbedding using 1
  funext α
  fin_cases α <;> simp [add_comm]

theorem isFlat_pair_of_same_level (hWithinBounds3 : 𝔭.IsAdmissiblePlace R) {Z Z' : Fin 2 → IntegerProcess} {z} (hDataZ : R.JointBoxLaw Z z) (hZ' : R.JointBoxLaw Z' z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i))
    (h : W.DefectVanishesOn 𝔭 (Set.range (W.K ![Z 0 + Z 1, Z 0]))) : W.DefectVanishesOn 𝔭 (Set.range (W.K ![Z' 0 + Z' 1, Z' 0])) := by
  obtain ⟨g, hg⟩ := W.exists_renaming_of_approxEqualJointLaws hDataZ.1 hZ'.1 (hDataZ.close_laws hZ')
  have form : ∀ Y : Fin 2 → IntegerProcess, (fun γ i ω => ![fun _ v => v 0 + v 1, fun _ (v : Fin 2 → ℤ) => v 0] γ i
      fun α => Y α i ω) = ![Y 0 + Y 1, Y 0] := fun Y => by
    funext γ
    fin_cases γ <;> rfl
  have move := hg ![fun _ v => v 0 + v 1, fun _ v => v 0] (by
    simpa only [fun γ => congrFun (form Z) γ] using (graded_add_pair hDataZ hz).1)
  rw [form, form] at move
  exact W.isFlat_range_of_smul hWithinBounds3 move h

section Step
variable [DecidableEq σ] [DecidableEq τ] {α γ : σ} {u : IntegerSequence}

def shearInvariant (𝔭 : Place2) (u : IntegerSequence) (Z : σ → IntegerProcess) (α γ : σ) : Prop :=
  ∀ a, InterlacingTails (fun j => a (α, j)) (fun j => a (γ, j)) →
    W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)

theorem BoxLawsWithUniformResidues.update_add_smul (hDataZ : BoxLawsWithUniformResidues R Z) (hNe : α ≠ γ) (hs : ∃ y, R.BoxLaw (Z α + u • Z γ) y) :
    BoxLawsWithUniformResidues R (Function.update Z α (Z α + u • Z γ)) := by
  simpa only [one_smul] using hDataZ.row_update hNe (β := 1) (χ := u) (GrowthScale.exponential_bound_const 1) (.of_forall fun _ => one_ne_zero)
    (by simpa only [one_smul] using hs)

omit [DecidableEq σ] in
theorem norm_combination_eq (hDataZ : BoxLawsWithUniformResidues R Z) (hZ' : BoxLawsWithUniformResidues R Z') (a) : norm2 (W.K Z' a) = norm2 (W.K Z a) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, GramCone.norm_sq_eq_gram_self, GramCone.norm_sq_eq_gram_self, W.gram_combination_eq_sum hDataZ, W.gram_combination_eq_sum hZ']

theorem shearInvariant_of_dense (hWithinBounds3 : 𝔭.IsAdmissiblePlace R) (hDataZ : BoxLawsWithUniformResidues R Z) (hNe : α ≠ γ) (hs : ∃ y, R.BoxLaw (Z α + u • Z γ) y)
    {T : Set (σ × Fin R.n → ℝ≥0)} (hT : {a | InterlacingTails (fun j => a (α, j)) fun j => a (γ, j)} ⊆ closure T)
    (h : ∀ a ∈ T, W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)) :
    W.shearInvariant 𝔭 u Z α γ := fun _ ha => by
  have ν : Continuous (W.ν 𝔭) := (LipschitzWith.mk_one fun x y => W.dist_lift_le 𝔭 x y hWithinBounds3).continuous
  exact closure_minimal h
    (isClosed_eq (ν.comp (W.continuous_combination (hDataZ.update_add_smul hNe hs))) (ν.comp (W.continuous_combination hDataZ))) (hT ha)

theorem shearInvariant_comp_equiv (hDataZ : BoxLawsWithUniformResidues R Z) (e : τ ≃ σ) {α γ : τ} (hNe : α ≠ γ)
    (hs : ∃ y, R.BoxLaw (Z (e α) + u • Z (e γ)) y) (h : W.shearInvariant 𝔭 u Z (e α) (e γ)) :
    W.shearInvariant 𝔭 u (Z ∘ e) α γ := fun a ha => by
  have step := h (fun p => a (e.symm p.1, p.2)) (by simpa using ha)
  rw [← W.combination_reindex_equiv hDataZ e, ← W.combination_reindex_equiv (hDataZ.update_add_smul (e.injective.ne hNe) hs) e,
    Function.update_comp_eq_of_injective _ e.injective] at step
  simpa using step

theorem shearInvariant_of_same_level (hWithinBounds3 : 𝔭.IsAdmissiblePlace R) {z} (hDataZ : R.JointBoxLaw Z z) (hZ' : R.JointBoxLaw Z' z) (hNe : α ≠ γ)
    (hs : ∃ y, R.BoxLaw (Z α + u • Z γ) y) (h : W.shearInvariant 𝔭 u Z α γ) : W.shearInvariant 𝔭 u Z' α γ := fun a ha => by
  obtain ⟨g, hg⟩ := W.exists_renaming_of_approxEqualJointLaws hDataZ.1 hZ'.1 (hDataZ.close_laws hZ')
  have form : ∀ Y : σ → IntegerProcess, (fun δ i ω => (fun δ i (v : σ → ℤ) => if δ = α then v α + u i * v γ else v δ) δ i
      fun β => Y β i ω) = Function.update Y α (Y α + u • Y γ) := fun Y => by
    funext δ i ω
    by_cases hδ : δ = α <;> simp [hδ]
  have move := hg (fun δ i v => if δ = α then v α + u i * v γ else v δ) (by
    simpa only [← form Z] using ((BoxLawsWithUniformResidues.of_joint_box_law hDataZ).update_add_smul hNe hs).1) a
  have hSmulKEq : g • W.K Z a = W.K Z' a := hg (fun δ _ v => v δ) (fun δ => ⟨_, hDataZ.coordinate2 δ⟩) a
  rw [form, form] at move
  rw [← move, ← hSmulKEq, W.lift_equivariant _ _ _ hWithinBounds3, W.lift_equivariant _ _ _ hWithinBounds3, h a ha]
end Step

theorem pairing_lower_bound_perturb (hWithinBounds3 : 𝔭.IsAdmissiblePlace R) {z₀ xs2 x₀ xs c : W.X} {e : ℝ} (hn : norm2 xs2 = norm2 z₀) (hx : norm2 x₀ ≤ norm2 z₀)
    (h₀ : dist x₀ z₀ ≤ e) (hs : dist xs xs2 ≤ e) (hc : dist z₀ c ≤ e) (hNormCLe : norm2 c ≤ norm2 z₀)
    (h : norm2 x₀ ^ 2 - dist c x₀ * norm2 x₀ ≤ W.busemannSlope 𝔭 xs (W.ν 𝔭 c)) :
    norm2 z₀ ^ 2 - 6 * e * norm2 z₀ ≤ W.busemannSlope 𝔭 xs2 (W.ν 𝔭 z₀) := by
  have he : 0 ≤ e := dist_nonneg.trans hc
  have hz : 0 ≤ norm2 z₀ := dist_nonneg
  have low : norm2 z₀ - e ≤ norm2 x₀ := by
    linarith [dist_triangle_left z₀ 0 x₀]
  have hDistMulNormBound : dist c x₀ * norm2 x₀ ≤ 2 * e * norm2 z₀ :=
    mul_le_mul (by linarith [dist_triangle_left c x₀ z₀, dist_comm x₀ z₀]) hx dist_nonneg (by positivity)
  have hPairingShift := W.pairing_sub_le_dist_mul hWithinBounds3 xs xs2 (W.ν 𝔭 c)
  have point := W.pairing_sub_le_norm_mul_dist hWithinBounds3 xs2 (W.ν 𝔭 c) (W.ν 𝔭 z₀)
  rw [W.dist_lift_base _ _ hWithinBounds3] at hPairingShift
  rw [hn] at point
  have e₁ : dist xs xs2 * norm2 c ≤ e * norm2 z₀ := mul_le_mul hs hNormCLe dist_nonneg he
  have e₂ : norm2 z₀ * dist (W.ν 𝔭 c) (W.ν 𝔭 z₀) ≤ norm2 z₀ * e :=
    mul_le_mul_of_nonneg_left ((W.dist_lift_le 𝔭 c z₀ hWithinBounds3).trans ((dist_comm c z₀).trans_le hc)) hz
  nlinarith [sq_nonneg (norm2 x₀ - norm2 z₀), mul_le_mul_of_nonneg_left low hz]

end HeightModel
end AuxiliaryTheory.GrowthScaleModels
