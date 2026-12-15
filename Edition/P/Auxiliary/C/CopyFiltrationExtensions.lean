/- Reading edition
Defines weight extensions onto added copy coordinates, computes their Gram pairings and
invariance under updates, and produces intermediate pair scales realizing the four-index
scale configuration from logarithmic gap hypotheses.
-/

module
public import P.Auxiliary.C.ConeLimitAdditionInvariance

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.BoxFamilyLemmas
open Function (update update_of_ne)

variable {R : GrowthScale} {σ : Type} [Fintype σ] {m : ℕ}

def ext {n : ℕ} (m : ℕ) (a : σ × Fin n → ℝ≥0) (p : (σ ⊕ Fin m × Fin 2) × Fin n) : ℝ≥0 :=
  Sum.elim (fun β => a (β, p.2)) 0 p.1

def copyFiltration {n : ℕ} (σ : Type) (y : Fin 2 → Fin n → ℝ≥0) (l : Fin m) (p : (σ ⊕ Fin m × Fin 2) × Fin n) : ℝ≥0 :=
  Sum.elim 0 (fun k => if k.1 = l then y k.2 p.2 else 0) p.1

variable (W : HeightModel R) {V : σ ⊕ Fin m × Fin 2 → IntegerProcess}

theorem K_ext_eq_restrict (h : HeightModel.StructuralData R V) (a : σ × Fin R.n → ℝ≥0) : W.K V (ext m a) = W.K (V ∘ Sum.inl) a := by
  rw [W.combination_comp_embedding V Function.Embedding.inl _ h.1 h.2 (by rintro ⟨β | k, j⟩ hp <;> simp_all [ext])]
  rfl

theorem gram_K_copy_filtration (h : HeightModel.StructuralData R V) (y : Fin 2 → Fin R.n → ℝ≥0) (l l' : Fin m) :
    pairing2 (W.K V (copyFiltration σ y l)) (W.K V (copyFiltration σ y l')) = if l = l' then
      ∑ b, ∑ j : Fin R.n, ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.gram_combination_eq_sum h, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_eq_single l (fun l'' _ hNonzero => by simp [copyFiltration, hNonzero]) (by simp)]
  split_ifs with hl <;> simp [copyFiltration, hl]

theorem K_copy_filtration_update_inl [DecidableEq σ] {α : σ} {Z : IntegerProcess} (h : HeightModel.StructuralData R V) (h' : HeightModel.StructuralData R (update V (.inl α) Z))
    (y : Fin 2 → Fin R.n → ℝ≥0) (l : Fin m) : W.K (update V (.inl α) Z) (copyFiltration σ y l) = W.K V (copyFiltration σ y l) :=
  W.combination_congr_on_support h' h _ fun β hβ => by
    rcases β with β | k
    · simp [copyFiltration] at hβ
    · exact update_of_ne (by simp) _ _

noncomputable def intermediatePairScales (R : GrowthScale) (w' : ℕ → ℝ) : Fin 2 → ℕ → ℝ :=
  ![fun i => w' i + 3 * Real.log (R.J i), fun i => w' i + Real.log (R.J i)]

theorem intermediate_pair_scale_admissible {u : ℕ → ℕ} {w w' : ℕ → ℝ} (hw : R.AdmissibleLogWidth w) (hw' : R.AdmissibleLogWidth w')
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) (b : Fin 2) :
    R.AdmissibleLogWidth (intermediatePairScales R w' b) := by
  obtain ⟨c, hc, hwc⟩ := hw.2
  refine ⟨(hw'.1.and (eventually_log_J_nonneg (R := R))).mono fun i ⟨h, hIndexJ⟩ => ?_, c, hc,
    ((h2.and (eventually_log_J_nonneg (R := R))).and hwc).mono fun i ⟨⟨h, hIndexJ⟩, h'⟩ => ?_⟩
  · fin_cases b <;> simp [intermediatePairScales] <;> linarith
  · have := Real.log_natCast_nonneg (u i)
    fin_cases b <;> simp [intermediatePairScales] <;> linarith

omit [Fintype σ] in
theorem log_width_separation_insert_pair {u : ℕ → ℕ} {z : σ → ℕ → ℝ} {α γ : σ} (hNonzero : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ z α i) (l : Fin m) :
    LogWidthSeparation R u (Sum.elim z fun k : Fin m × Fin 2 => intermediatePairScales R (z γ) k.2) (.inl α) (.inr (l, 0)) (.inr (l, 1))
      (.inl γ) := by
  refine ⟨by simp, by simp, by simpa using hNonzero, by simp, by simp, ?_, ?_, ?_⟩
  · filter_upwards [h1, eventually_log_J_nonneg (R := R)] with i h hIndexJ
    simp [intermediatePairScales]
    constructor <;> linarith
  · filter_upwards [h2, eventually_log_J_nonneg (R := R)] with i h hIndexJ
    simp [intermediatePairScales]
    linarith
  · exact Filter.Eventually.of_forall fun i => by simp [intermediatePairScales]

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.BoxFamilyLemmas
