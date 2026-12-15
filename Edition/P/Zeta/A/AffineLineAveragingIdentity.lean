/- Reading edition
Introduces a bilinearity predicate on profile forms and proves that averaging a bilinear
form over all affine lines yields the averaged diagonal plus explicit fiber corrections,
with consequences for correlations and mass products.
-/

module

public import P.Zeta.A.AffinePairSummation
public import P.Zeta.S.ShortSupportVanishing

@[expose] public section

namespace ZetaTheory.ParameterEstimates

open Real MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

structure IsChainBilinear (Φ : (G → ℝ → ℝ) → (G → ℝ → ℝ) → ℝ) : Prop where
  sum_left : ∀ {ι : Type} (s : Finset ι) (f : ι → G → ℝ → ℝ) (g : G → ℝ → ℝ),
    (∀ i ∈ s, ShiftChainCondition (f i)) → ShiftChainCondition g → Φ (∑ i ∈ s, f i) g = ∑ i ∈ s, Φ (f i) g
  sum_right : ∀ {ι : Type} (s : Finset ι) (f : G → ℝ → ℝ) (g : ι → G → ℝ → ℝ),
    ShiftChainCondition f → (∀ i ∈ s, ShiftChainCondition (g i)) → Φ f (∑ i ∈ s, g i) = ∑ i ∈ s, Φ f (g i)
  smul_left : ∀ (c : ℝ) (f g : G → ℝ → ℝ), Φ (c • f) g = c * Φ f g
  smul_right : ∀ (c : ℝ) (f g : G → ℝ → ℝ), Φ f (c • g) = c * Φ f g

theorem primeShiftBilinear_isChainBilinear (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) : IsChainBilinear (primeShiftBilinear sh K0 T) :=
  ⟨fun s f _ hf hg => primeShiftBilinear_sum_left sh K0 T s f hf hg,
    fun s _ g hf hg => primeShiftBilinear_sum_right sh K0 T s hf g hg,
    primeShiftBilinear_smul_left sh K0 T, primeShiftBilinear_smul_right sh K0 T⟩

theorem massProduct_isChainBilinear (T : ℝ) :
    IsChainBilinear (fun f g : G → ℝ → ℝ => dampedMass T f * mass2 T g) := by
  refine ⟨fun s f g hf _ => ?_, fun s f g _ hg => ?_, fun c f g => ?_, fun c f g => ?_⟩
  · simp only [dampedMass_finset_sum T s f hf, Finset.sum_mul]
  · simp only [mass_sum T s g hg, Finset.mul_sum]
  · simp only [dampedMass_smul, mul_assoc]
  · simp only [mass_smul]
    ring

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def fiberAverage (X : F → G → ℝ → ℝ) : G → ℝ → ℝ :=
  (Fintype.card F : ℝ)⁻¹ • ∑ u, X u

noncomputable def affineLineSum (e : ι → F) (X : ι → F → G → ℝ → ℝ) (selectedCoordinates : F × F) : G → ℝ → ℝ :=
  ∑ i, X i (selectedCoordinates.1 * e i + selectedCoordinates.2)

noncomputable def pairAverage (Φ : F × F → ℝ) : ℝ :=
  ((Fintype.card F : ℝ)⁻¹) ^ 2 * ∑ selectedCoordinates, Φ selectedCoordinates

theorem pairAverage_bilinear_affineLineSum {Φ : (G → ℝ → ℝ) → (G → ℝ → ℝ) → ℝ} (hΦ : IsChainBilinear Φ) (e : ι → F)
    (he : Function.Injective e) (X : ι → F → G → ℝ → ℝ) (hX : ∀ i u, ShiftChainCondition (X i u)) :
    pairAverage (fun selectedCoordinates => Φ (affineLineSum e X selectedCoordinates) (affineLineSum e X selectedCoordinates)) =
      Φ (∑ i, fiberAverage (X i)) (∑ i, fiberAverage (X i)) - ∑ i, Φ (fiberAverage (X i)) (fiberAverage (X i)) +
        ∑ i, (Fintype.card F : ℝ)⁻¹ * ∑ u, Φ (X i u) (X i u) := by
  classical
  set c : ℝ := (Fintype.card F : ℝ) with hc
  have hc0 : c ≠ 0 := by rw [hc]; exact_mod_cast Fintype.card_ne_zero
  have hY : ∀ selectedCoordinates : F × F, ∀ i, ShiftChainCondition (X i (selectedCoordinates.1 * e i + selectedCoordinates.2)) := fun selectedCoordinates i => hX _ _
  have hm : ∀ i, ShiftChainCondition (fiberAverage (X i)) := fun i =>
    (shift_chain_condition_sum Finset.univ (X i) fun u _ => hX i u).smul _
  have hPhiDiagonal : ∀ selectedCoordinates : F × F, Φ (affineLineSum e X selectedCoordinates) (affineLineSum e X selectedCoordinates) =
      ∑ i, ∑ j, Φ (X i (selectedCoordinates.1 * e i + selectedCoordinates.2)) (X j (selectedCoordinates.1 * e j + selectedCoordinates.2)) := by
    intro selectedCoordinates
    unfold affineLineSum
    rw [hΦ.sum_left _ _ _ (fun i _ => hY selectedCoordinates i) (shift_chain_condition_sum _ _ fun j _ => hY selectedCoordinates j)]
    exact Finset.sum_congr rfl fun i _ =>
      hΦ.sum_right _ _ _ (hY selectedCoordinates i) (fun j _ => hY selectedCoordinates j)
  have hmm : ∀ i j, Φ (fiberAverage (X i)) (fiberAverage (X j)) =
      c⁻¹ * c⁻¹ * ∑ u, ∑ v, Φ (X i u) (X j v) := by
    intro i j
    unfold fiberAverage
    rw [hΦ.smul_left, hΦ.smul_right,
      hΦ.sum_left _ _ _ (fun u _ => hX i u) (shift_chain_condition_sum _ _ fun v _ => hX j v),
      Finset.sum_congr rfl fun u _ =>
        hΦ.sum_right Finset.univ (X i u) (X j) (hX i u) fun v _ => hX j v]
    ring
  have hsum : Φ (∑ i, fiberAverage (X i)) (∑ i, fiberAverage (X i)) =
      ∑ i, ∑ j, Φ (fiberAverage (X i)) (fiberAverage (X j)) := by
    rw [hΦ.sum_left _ _ _ (fun i _ => hm i) (shift_chain_condition_sum _ _ fun j _ => hm j)]
    exact Finset.sum_congr rfl fun i _ => hΦ.sum_right _ _ _ (hm i) (fun j _ => hm j)
  unfold pairAverage
  simp only [hPhiDiagonal]
  rw [sum_affine_double_index e he (fun i j u v => Φ (X i u) (X j v)), hsum]
  simp only [hmm]
  conv_lhs => rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [Finset.mul_sum]
  have key : ∀ j, c⁻¹ ^ 2 * (if i = j then c * ∑ u, Φ (X i u) (X i u)
      else ∑ u, ∑ v, Φ (X i u) (X j v)) =
      c⁻¹ * c⁻¹ * ∑ u, ∑ v, Φ (X i u) (X j v) +
        (if i = j then c⁻¹ * ∑ u, Φ (X i u) (X i u) -
          c⁻¹ * c⁻¹ * ∑ u, ∑ v, Φ (X i u) (X j v) else 0) := by
    intro j
    split_ifs
    · field_simp
      ring
    · ring
  rw [Finset.sum_congr rfl fun j _ => key j]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

theorem fiberAverage_support {X : F → G → ℝ → ℝ} {A w : ℝ}
    (hA : ∀ u τ v, X u τ v ≠ 0 → A ≤ v ∧ v < A + w) (τ : G) (v : ℝ)
    (h : fiberAverage X τ v ≠ 0) : A ≤ v ∧ v < A + w := by
  have h' : ∑ u, X u τ v ≠ 0 := by
    intro h0
    apply h
    simp [fiberAverage, Finset.sum_apply, h0]
  obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
  exact hA u τ v hu

theorem pairAverage_correlation_eq_of_short_support (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (e : ι → F)
    (he : Function.Injective e) (X : ι → F → G → ℝ → ℝ) (hX : ∀ i u, ShiftChainCondition (X i u)) {w : ℝ}
    (hw : w ≤ Real.log 2)
    (hA : ∀ i, ∃ A : ℝ, ∀ u τ v, X i u τ v ≠ 0 → A ≤ v ∧ v < A + w) :
    pairAverage (fun selectedCoordinates => ZetaTheory.primeShiftCorrelation sh K0 T (affineLineSum e X selectedCoordinates)) =
      ZetaTheory.primeShiftCorrelation sh K0 T (∑ i, fiberAverage (X i)) := by
  simp only [primeShiftCorrelation_eq_bilinear_diag]
  rw [pairAverage_bilinear_affineLineSum (primeShiftBilinear_isChainBilinear sh K0 T) e he X hX]
  have h1 : ∀ i, primeShiftBilinear sh K0 T (fiberAverage (X i)) (fiberAverage (X i)) = 0 := fun i => by
    obtain ⟨A, hA⟩ := hA i
    exact primeShiftBilinear_eq_zero_of_short_support sh T hw (fiberAverage_support hA) (fiberAverage_support hA)
  have h2 : ∀ i u, primeShiftBilinear sh K0 T (X i u) (X i u) = 0 := fun i u => by
    obtain ⟨A, hA⟩ := hA i
    exact primeShiftBilinear_eq_zero_of_short_support sh T hw (hA u) (hA u)
  simp [h1, h2]

theorem pairAverage_massProduct_le (T : ℝ) (hT : 0 ≤ T) (e : ι → F) (he : Function.Injective e)
    (X : ι → F → G → ℝ → ℝ) (hX : ∀ i u, ShiftChainCondition (X i u)) (hpos : ∀ i u τ v, 0 ≤ X i u τ v) :
    pairAverage (fun selectedCoordinates => dampedMass T (affineLineSum e X selectedCoordinates) * mass2 T (affineLineSum e X selectedCoordinates)) ≤
      dampedMass T (∑ i, fiberAverage (X i)) * mass2 T (∑ i, fiberAverage (X i)) +
        ∑ i, (Fintype.card F : ℝ)⁻¹ * ∑ u, dampedMass T (X i u) * mass2 T (X i u) := by
  rw [pairAverage_bilinear_affineLineSum (massProduct_isChainBilinear T) e he X hX]
  have hm : ∀ i τ v, 0 ≤ fiberAverage (X i) τ v := fun i τ v => by
    simp only [fiberAverage, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => hpos i u τ v)
  have hd : 0 ≤ ∑ i, dampedMass T (fiberAverage (X i)) * mass2 T (fiberAverage (X i)) := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ ?_
    · exact Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT
        fun v _ => mul_nonneg (hm i τ v) (Real.exp_pos _).le
    · exact Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT
        fun v _ => hm i τ v
  linarith

end ZetaTheory.ParameterEstimates
