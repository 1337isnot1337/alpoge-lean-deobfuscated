/- Reading edition
Defines pairing superadditivity and shear invariance, then transfers defect vanishing and
shear invariance across dense parameter sets, reindexing equivalences, and families
sharing the same joint box law.
-/

module
public import P.Auxiliary.H.HeightModelWeightsAndGramDistances
public import P.Auxiliary.H.HeightModelPairingDefect

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

theorem GrowthScale.JointBoxLaw.level_add_smul {R : GrowthScale} {σ : Type} [Fintype σ] {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) {α γ : σ}
    (hNonzero : α ≠ γ) {u : IntegerSequence}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i)) :
    R.BoxLaw (Z α + u • Z γ) (z α) := by
  classical
  have small : R.ImportedBelow (fun i ω => u i * Z γ i ω) fun i => 1 * Real.exp (z α i) / R.J i := by
    refine (h.coordinate2 γ).le_ack_five_factorial_add.mono' (.of_forall fun _ => MeasureTheory.measureReal_nonneg) ?_
    filter_upwards [hu, GrowthScale.tendsto_scale_atTop.eventually_gt_atTop 0] with i hi hIndexJ
    refine MeasureTheory.measureReal_mono fun ω (hω : _ < _) => ?_
    rw [one_mul, Int.cast_mul, abs_mul, div_lt_iff₀ hIndexJ] at hω
    have key : R.J i * |(u i : ℝ)| * Real.exp (z γ i) < R.J i * |(u i : ℝ)| * |(Z γ i ω : ℝ)| := by linarith
    exact lt_of_mul_lt_mul_left key (by positivity)
  obtain ⟨hFst, -⟩ := GrowthScale.box_update_add_small_shift h α (fun i x => u i * x γ)
    (fun i _ _ hxy => congrArg (u i * ·) (hxy γ hNonzero.symm)) ⟨1, small⟩
  have hs := hFst.coordinate2 α
  rw [Function.update_self] at hs
  exact hs

namespace HeightModel
variable {R : GrowthScale} (W : HeightModel R) {𝔭 : Place2} {σ τ : Type} [Fintype σ] [Fintype τ] {Z Z' : σ → IntegerProcess}

def pairingSuperadditive (𝔭 : Place2) (x z : W.X) : Prop := ∀ p, W.busemannSlope 𝔭 x p + W.busemannSlope 𝔭 z p ≤ W.busemannSlope 𝔭 (x ⊞ z) p

theorem defect_le_of_superadditive (hWithinBounds3 : 𝔭.withinBounds R) {x z : W.X} {ς : ℝ≥0} (hScalePos16 : 0 < ς) (h : W.pairingSuperadditive 𝔭 x (ς • z)) :
    W.lexKey 𝔭 z x ≤ ς * (norm2 z ^ 2 / 2) := by
  have hs := h (W.ν 𝔭 x)
  rw [W.busemann_smul_shift 𝔭 ς z _ hWithinBounds3] at hs
  have hx : W.busemannSlope 𝔭 x (W.ν 𝔭 x) = norm2 x ^ 2 := by simpa using W.pairing_proj_smul_self hWithinBounds3 1 x
  have up := W.pairing_sub_le_norm_mul_dist hWithinBounds3 (x ⊞ ς • z) (W.ν 𝔭 x) (W.ν 𝔭 0)
  rw [W.slopeAtBase 𝔭 _ hWithinBounds3, sub_zero, W.busemann 𝔭 x hWithinBounds3] at up
  have sq : norm2 (x ⊞ ς • z) ^ 2 = norm2 x ^ 2 + ς ^ 2 * norm2 z ^ 2 + 2 * (ς * pairing2 x z) := by
    rw [GramCone.norm_sq_eq_weighted_step_sum, GramCone.gram_box_self2, ← GramCone.norm_sq_eq_weighted_step_sum, ← GramCone.norm_sq_eq_weighted_step_sum, GramCone.normOf_smul, GramCone.gram_smul_right,
      mul_pow]
  have am : norm2 (x ⊞ ς • z) * norm2 x ≤ norm2 x ^ 2 + ς * pairing2 x z + ς ^ 2 * norm2 z ^ 2 / 2 := by
    nlinarith [sq_nonneg (norm2 (x ⊞ ς • z) - norm2 x)]
  have split : W.busemannSlope 𝔭 z (W.ν 𝔭 x) = W.lexKey 𝔭 z x + pairing2 x z := by
    rw [lexKey]
    ring
  rw [hx, split] at hs
  have key : (ς : ℝ) * W.lexKey 𝔭 z x ≤ ς * (ς * (norm2 z ^ 2 / 2)) := by nlinarith
  exact le_of_mul_le_mul_left key (NNReal.coe_pos.2 hScalePos16)

theorem superadditive_of_dense (hWithinBounds3 : 𝔭.withinBounds R) (hDataZ : StructuralData R Z) {T : Set (σ × Fin R.n → ℝ≥0)} (hT : Dense T)
    (h : ∀ a ∈ T, ∀ b ∈ T, W.pairingSuperadditive 𝔭 (W.K Z a) (W.K Z b)) (a b) : W.pairingSuperadditive 𝔭 (W.K Z a) (W.K Z b) := by
  intro p
  have hb := W.continuous_rayPairing hWithinBounds3
  have hK := W.continuous_combination hDataZ
  have hContComp : ∀ f : (σ × Fin R.n → ℝ≥0) × (σ × Fin R.n → ℝ≥0) → W.X, Continuous f →
      Continuous fun q => W.busemannSlope 𝔭 (f q) p := fun f hf => hb.comp (hf.prodMk continuous_const)
  have cont : Continuous fun q : (σ × Fin R.n → ℝ≥0) × (σ × Fin R.n → ℝ≥0) =>
      W.busemannSlope 𝔭 (W.K Z q.1) p + W.busemannSlope 𝔭 (W.K Z q.2) p - W.busemannSlope 𝔭 (W.K Z (q.1 + q.2)) p :=
    ((hContComp _ (hK.comp continuous_fst)).add (hContComp _ (hK.comp continuous_snd))).sub
      (hContComp _ (hK.comp (continuous_fst.add continuous_snd)))
  have sub : T ×ˢ T ⊆
      {q | W.busemannSlope 𝔭 (W.K Z q.1) p + W.busemannSlope 𝔭 (W.K Z q.2) p - W.busemannSlope 𝔭 (W.K Z (q.1 + q.2)) p ≤ 0} :=
    fun q hq => by
      have := h q.1 hq.1 q.2 hq.2 p
      rw [← W.combination_add hDataZ] at this
      exact sub_nonpos.2 this
  have mem := (isClosed_le cont continuous_const).closure_subset_iff.2 sub ((hT.prod hT) (a, b))
  have := sub_nonpos.1 mem
  rwa [W.combination_add hDataZ] at this

theorem isFlat_range_of_superadditive (hWithinBounds3 : 𝔭.withinBounds R) (hDataZ : StructuralData R Z) (h : ∀ a b, W.pairingSuperadditive 𝔭 (W.K Z a) (W.K Z b)) :
    W.DefectVanishesOn 𝔭 (Set.range (W.K Z)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  refine le_antisymm ?_ (W.defect_nonneg hWithinBounds3 _ _)
  have bound : ∀ ς : ℝ≥0, 0 < ς → W.lexKey 𝔭 (W.K Z b) (W.K Z a) ≤ ς * (norm2 (W.K Z b) ^ 2 / 2) :=
    fun ς hScalePos16 =>
    W.defect_le_of_superadditive hWithinBounds3 hScalePos16 (by rw [← W.combination_smul hDataZ]; exact h a (ς • b))
  have lim : Tendsto (fun ς : ℝ≥0 => (ς : ℝ) * (norm2 (W.K Z b) ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) := by
    refine ((by fun_prop : Continuous fun ς : ℝ≥0 => (ς : ℝ) * (norm2 (W.K Z b) ^ 2 / 2)).tendsto' 0 0
      (by simp)).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ς hScalePos16 => bound ς hScalePos16)

theorem isFlat_range_of_smul (hWithinBounds3 : 𝔭.withinBounds R) {g : ProjectiveVarieties2} (hg : ∀ a, g • W.K Z a = W.K Z' a)
    (h : W.DefectVanishesOn 𝔭 (Set.range (W.K Z))) : W.DefectVanishesOn 𝔭 (Set.range (W.K Z')) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [← hg a, ← hg b, W.defect_smul2 hWithinBounds3]
  exact h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩

private theorem K_comp_equiv (hDataZ : StructuralData R Z) (e : τ ≃ σ) (c : τ × Fin R.n → ℝ≥0) :
    W.K (Z ∘ e) c = W.K Z fun p => c (e.symm p.1, p.2) := by
  rw [← W.combination_reindex_equiv hDataZ e]
  exact congrArg (W.K (Z ∘ e)) (funext fun p => by simp)

theorem isFlat_range_comp_equiv (hDataZ : StructuralData R Z) (e : τ ≃ σ) (h : W.DefectVanishesOn 𝔭 (Set.range (W.K Z))) :
    W.DefectVanishesOn 𝔭 (Set.range (W.K (Z ∘ e))) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [W.K_comp_equiv hDataZ, W.K_comp_equiv hDataZ]
  exact h _ ⟨_, rfl⟩ _ ⟨_, rfl⟩

theorem isFlat_range_of_same_level (hWithinBounds3 : 𝔭.withinBounds R) {z} (hDataZ : R.JointBoxLaw Z z) (hZ' : R.JointBoxLaw Z' z)
    (h : W.DefectVanishesOn 𝔭 (Set.range (W.K Z))) : W.DefectVanishesOn 𝔭 (Set.range (W.K Z')) := by
  obtain ⟨g, hg⟩ := W.inv2 hDataZ.1 hZ'.1 (hDataZ.close_laws hZ')
  exact W.isFlat_range_of_smul hWithinBounds3 (fun a => hg (fun δ _ v => v δ) (fun δ => ⟨z δ, hDataZ.coordinate2 δ⟩) a) h

theorem graded_add_pair {Z : Fin 2 → IntegerProcess} {z} (hDataZ : R.JointBoxLaw Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) : StructuralData R ![Z 0 + Z 1, Z 0] := by
  have h₁ : R.BoxLaw (Z 0 + (1 : IntegerSequence) • Z 1) (z 0) :=
    hDataZ.level_add_smul (by decide) (hz.mono fun i hi => by simpa using hi)
  have f₁ := (StructuralData.of_joint_box_law hDataZ).shearMatrix (α := 0) (γ := 1) (by decide) (β := 1) (χ := 1) (R.exponential_bound_const 1)
    (.of_forall fun _ => one_ne_zero) ⟨z 0, by convert h₁ using 1; funext i ω; simp⟩
  have f₂ := f₁.shearMatrix (α := 1) (γ := 0) (by decide) (β := -1) (χ := 1) (R.exponential_bound_const (-1))
    (.of_forall fun _ => by simp) ⟨z 0, by
      convert hDataZ.coordinate2 0 using 1
      funext i ω
      simp [Function.update]⟩
  convert f₂ using 1
  funext k
  fin_cases k <;> funext i ω <;> simp [Function.update]

theorem isFlat_pair_of_same_level (hWithinBounds3 : 𝔭.withinBounds R) {Z Z' : Fin 2 → IntegerProcess} {z} (hDataZ : R.JointBoxLaw Z z) (hZ' : R.JointBoxLaw Z' z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i))
    (h : W.DefectVanishesOn 𝔭 (Set.range (W.K ![Z 0 + Z 1, Z 0]))) : W.DefectVanishesOn 𝔭 (Set.range (W.K ![Z' 0 + Z' 1, Z' 0])) := by
  obtain ⟨g, hg⟩ := W.inv2 hDataZ.1 hZ'.1 (hDataZ.close_laws hZ')
  let f : Fin 2 → ℕ → (Fin 2 → ℤ) → ℤ := fun δ _ v => ![v 0 + v 1, v 0] δ
  have e : ∀ Y : Fin 2 → IntegerProcess, (fun δ i ω => f δ i fun β => Y β i ω) = ![Y 0 + Y 1, Y 0] := fun Y => by
    funext δ i ω
    fin_cases δ <;> rfl
  have hf : ∀ δ, ∃ y, R.BoxLaw (fun i ω => f δ i fun β => Z β i ω) y := fun δ => by
    have := (graded_add_pair hDataZ hz).1 δ
    rw [← e Z] at this
    exact this
  refine W.isFlat_range_of_smul hWithinBounds3 (g := g) (fun a => ?_) h
  have := hg f hf a
  rwa [e Z, e Z'] at this

section Step
variable [DecidableEq σ] [DecidableEq τ] {α γ : σ} {u : IntegerSequence}

def shearInvariant (𝔭 : Place2) (u : IntegerSequence) (Z : σ → IntegerProcess) (α γ : σ) : Prop :=
  ∀ a, InterlacingTails (fun j => a (α, j)) (fun j => a (γ, j)) →
    W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)

theorem StructuralData.update_add_smul (hDataZ : StructuralData R Z) (hNonzero : α ≠ γ) (hs : ∃ y, R.BoxLaw (Z α + u • Z γ) y) :
    StructuralData R (Function.update Z α (Z α + u • Z γ)) := by
  have e : (1 : IntegerSequence) • Z α + u • Z γ = Z α + u • Z γ := by
    funext i ω
    simp
  have := hDataZ.shearMatrix hNonzero (β := 1) (χ := u) (R.exponential_bound_const 1) (.of_forall fun _ => one_ne_zero)
    (by rw [e]; exact hs)
  rwa [e] at this

omit [DecidableEq σ] in
theorem norm_combination_eq (hDataZ : StructuralData R Z) (hZ' : StructuralData R Z') (a) : norm2 (W.K Z' a) = norm2 (W.K Z a) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, GramCone.norm_sq_eq_weighted_step_sum, GramCone.norm_sq_eq_weighted_step_sum, W.gram_combination_eq_sum hDataZ, W.gram_combination_eq_sum hZ']

theorem shearInvariant_of_dense (hWithinBounds3 : 𝔭.withinBounds R) (hDataZ : StructuralData R Z) (hNonzero : α ≠ γ) (hs : ∃ y, R.BoxLaw (Z α + u • Z γ) y)
    {T : Set (σ × Fin R.n → ℝ≥0)} (hT : {a | InterlacingTails (fun j => a (α, j)) fun j => a (γ, j)} ⊆ closure T)
    (h : ∀ a ∈ T, W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)) :
    W.shearInvariant 𝔭 u Z α γ := by
  intro a ha
  have hν : Continuous (W.ν 𝔭) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by simpa using W.dist_le3 𝔭 x y hWithinBounds3).continuous
  have closed :=
    isClosed_eq (hν.comp (W.continuous_combination (hDataZ.update_add_smul hNonzero hs))) (hν.comp (W.continuous_combination hDataZ))
  exact closed.closure_subset_iff.2 (fun b hb => h b hb) (hT ha)

theorem shearInvariant_comp_equiv (hDataZ : StructuralData R Z) (e : τ ≃ σ) {α γ : τ} (hNonzero : α ≠ γ)
    (hs : ∃ y, R.BoxLaw (Z (e α) + u • Z (e γ)) y) (h : W.shearInvariant 𝔭 u Z (e α) (e γ)) :
    W.shearInvariant 𝔭 u (Z ∘ e) α γ := by
  intro a ha
  have hne' : e α ≠ e γ := e.injective.ne hNonzero
  have comp : Function.update (Z ∘ e) α ((Z ∘ e) α + u • (Z ∘ e) γ) =
      Function.update Z (e α) (Z (e α) + u • Z (e γ)) ∘ e := by
    funext t
    by_cases ht : t = α
    · subst ht
      simp
    · simp [Function.update_of_ne ht, Function.update_of_ne (e.injective.ne ht)]
  rw [comp, W.K_comp_equiv (hDataZ.update_add_smul hne' hs), W.K_comp_equiv hDataZ]
  exact h _ (by simpa using ha)

theorem shearInvariant_of_same_level (hWithinBounds3 : 𝔭.withinBounds R) {z} (hDataZ : R.JointBoxLaw Z z) (hZ' : R.JointBoxLaw Z' z) (hNonzero : α ≠ γ)
    (hs : ∃ y, R.BoxLaw (Z α + u • Z γ) y) (h : W.shearInvariant 𝔭 u Z α γ) : W.shearInvariant 𝔭 u Z' α γ := by
  intro a ha
  obtain ⟨g, hg⟩ := W.inv2 hDataZ.1 hZ'.1 (hDataZ.close_laws hZ')
  let f : σ → ℕ → (σ → ℤ) → ℤ := fun δ i v => if δ = α then v α + u i * v γ else v δ
  have e : ∀ Y : σ → IntegerProcess, (fun δ i ω => f δ i fun β => Y β i ω) = Function.update Y α (Y α + u • Y γ) :=
    fun Y => by
      funext δ i ω
      by_cases hδ : δ = α
      · subst hδ
        simp [f]
      · simp [f, hδ]
  have hf : ∀ δ, ∃ y, R.BoxLaw (fun i ω => f δ i fun β => Z β i ω) y := fun δ => by
    have := ((StructuralData.of_joint_box_law hDataZ).update_add_smul hNonzero hs).1 δ
    rw [← e Z] at this
    exact this
  have h₁ : g • W.K (Function.update Z α (Z α + u • Z γ)) a =
      W.K (Function.update Z' α (Z' α + u • Z' γ)) a := by
    have := hg f hf a
    rwa [e Z, e Z'] at this
  have h₀ : g • W.K Z a = W.K Z' a := hg (fun δ _ v => v δ) (fun δ => ⟨z δ, hDataZ.coordinate2 δ⟩) a
  rw [← h₁, ← h₀, W.actOn 𝔭 g _ hWithinBounds3, W.actOn 𝔭 g _ hWithinBounds3, h a ha]
end Step

theorem pairing_lower_bound_perturb (hWithinBounds3 : 𝔭.withinBounds R) {z₀ xs2 x₀ xs c : W.X} {e : ℝ} (hn : norm2 xs2 = norm2 z₀) (hx : norm2 x₀ ≤ norm2 z₀)
    (h₀ : dist x₀ z₀ ≤ e) (hs : dist xs xs2 ≤ e) (hc : dist z₀ c ≤ e) (hComparison5 : norm2 c ≤ norm2 z₀)
    (h : norm2 x₀ ^ 2 - dist c x₀ * norm2 x₀ ≤ W.busemannSlope 𝔭 xs (W.ν 𝔭 c)) :
    norm2 z₀ ^ 2 - 6 * e * norm2 z₀ ≤ W.busemannSlope 𝔭 xs2 (W.ν 𝔭 z₀) := by
  set N := norm2 z₀ with hN
  have e0 : 0 ≤ e := dist_nonneg.trans h₀
  have hNNonneg : 0 ≤ N := dist_nonneg
  have t0 : 0 ≤ norm2 x₀ := dist_nonneg
  have hDistEq7 : dist (W.ν 𝔭 z₀) (W.ν 𝔭 0) = N := W.busemann 𝔭 z₀ hWithinBounds3
  have low : -(N * N) ≤ W.busemannSlope 𝔭 xs2 (W.ν 𝔭 z₀) := by
    have := W.pairing_sub_le_norm_mul_dist hWithinBounds3 xs2 (W.ν 𝔭 0) (W.ν 𝔭 z₀)
    rw [W.slopeAtBase 𝔭 xs2 hWithinBounds3, dist_comm (W.ν 𝔭 0), hDistEq7, hn] at this
    linarith
  have l₁ := W.pairing_sub_le_dist_mul hWithinBounds3 xs xs2 (W.ν 𝔭 z₀)
  rw [hDistEq7] at l₁
  have l₂ := W.pairing_sub_le_norm_mul_dist hWithinBounds3 xs (W.ν 𝔭 c) (W.ν 𝔭 z₀)
  have hDistLe16 : dist (W.ν 𝔭 c) (W.ν 𝔭 z₀) ≤ e := (W.dist_le3 𝔭 c z₀ hWithinBounds3).trans (by rw [dist_comm]; exact hc)
  have t₁ : norm2 xs ≤ dist xs xs2 + norm2 xs2 := dist_triangle xs xs2 0
  have t₂ : N ≤ dist z₀ x₀ + norm2 x₀ := dist_triangle z₀ x₀ 0
  have t₃ : dist c x₀ ≤ dist c z₀ + dist z₀ x₀ := dist_triangle c z₀ x₀
  have h₀' : dist z₀ x₀ ≤ e := by rw [dist_comm]; exact h₀
  have hc' : dist c z₀ ≤ e := by rw [dist_comm]; exact hc
  have p₁ : norm2 xs * dist (W.ν 𝔭 c) (W.ν 𝔭 z₀) ≤ (N + e) * e :=
    mul_le_mul (by linarith) hDistLe16 dist_nonneg (by linarith)
  have p₂ : dist xs xs2 * N ≤ e * N := mul_le_mul_of_nonneg_right hs hNNonneg
  have p₃ : dist c x₀ * norm2 x₀ ≤ 2 * e * norm2 x₀ := mul_le_mul_of_nonneg_right (by linarith) t0
  rcases le_total e N with hle | hle
  · have a₁ : 0 ≤ (norm2 x₀ - (N - e)) * (N - e) := mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg (N - norm2 x₀), sq_nonneg e]
  · nlinarith [mul_le_mul_of_nonneg_right hle hNNonneg]

end HeightModel
end AuxiliaryTheory.EffectiveMixedShimuraModelForm
