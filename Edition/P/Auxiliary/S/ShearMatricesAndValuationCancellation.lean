/- Reading edition
Defines coordinate shears on integer processes, proves inverse and commutator identities,
and shows shears preserving joint laws and valuations compose, including iterated powers
along forward chains.
-/

module

public import P.Auxiliary.H.HeightModelWeightsAndGramDistances

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.TransvectionCancel
open GrowthScale Function

variable {R : GrowthScale} {σ : Type}

theorem rank_multiplier_nonneg (𝔭 : Place2) (i : ℕ) : 0 ≤ 𝔭.convolveMatrix i := by
  cases 𝔭 <;> simp [Place2.convolveMatrix]
theorem imported_below_smul {Y : IntegerProcess} {N N' : ℕ → ℝ} (h : R.ImportedBelow Y N) (u : IntegerSequence)
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.ImportedBelow (u • Y) N' := by
  unfold GrowthScale.ImportedBelow at h ⊢
  refine h.mono' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hu] with i hi
  refine measureReal_mono fun ω hω => ?_
  simp only [Set.mem_setOf_eq, smul_process_apply, Int.cast_mul, abs_mul] at hω ⊢
  nlinarith [abs_nonneg (u i : ℝ)]
def shearMatrix [DecidableEq σ] (α γ : σ) (u : IntegerSequence) (Z : σ → IntegerProcess) : σ → IntegerProcess :=
  update Z α (Z α + u • Z γ)

section PointDifferenceCriterion
variable [DecidableEq σ] {α β γ : σ}

theorem transvect_neg_cancel (hNonzero : α ≠ γ) (u : IntegerSequence) (Z : σ → IntegerProcess) :
    shearMatrix α γ u (shearMatrix α γ (-u) Z) = Z := by
  simp [shearMatrix, hNonzero.symm]
theorem transvect_commutator (hαβ : α ≠ β) (hBetaNeGamma : β ≠ γ) (hαγ : α ≠ γ) (u v : IntegerSequence)
    (Z : σ → IntegerProcess) :
    shearMatrix α β (-u) (shearMatrix β γ (-v) (shearMatrix α β u (shearMatrix β γ v Z))) = shearMatrix α γ (u * v) Z := by
  funext δ i ω
  simp only [shearMatrix, update_apply, hαβ, hBetaNeGamma, hαγ, hαβ.symm, hBetaNeGamma.symm, hαγ.symm, if_false]
  split_ifs <;> subst_vars <;> simp <;> ring
variable [Fintype σ]

theorem nondeg_transvect {Z : σ → IntegerProcess} {s} (h : R.JointBoxLaw Z s) (hNonzero : α ≠ γ) {u : IntegerSequence}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (s γ i) ≤ Real.exp (s α i)) :
    R.JointBoxLaw (shearMatrix α γ u Z) s := by
  refine (box_update_add_small_shift h α (fun i v => u i * v γ) (fun i x y e => by
    simp only [e γ hNonzero.symm]) ⟨1, imported_below_smul (h.coordinate2 γ).le_ack_five_factorial_add u ?_⟩).1
  filter_upwards [hu, R.tendsto_scale_atTop.eventually_gt_atTop 0] with i hi hj
  rw [one_mul, le_div_iff₀ hj]
  linarith
variable (W : HeightModel R) (𝔭 : Place2) (s : σ → ℕ → ℝ) (a : σ × Fin R.n → ℝ≥0)

def CancelsOnSteps (α γ : σ) (u : IntegerSequence) : Prop := ∀ Z : σ → IntegerProcess, R.JointBoxLaw Z s →
  R.JointBoxLaw (shearMatrix α γ u Z) s ∧ W.ν 𝔭 (W.K (shearMatrix α γ u Z) a) = W.ν 𝔭 (W.K Z a)

variable {W 𝔭 s a}

theorem CancelsOnSteps.dual_cover_package (hαβ : α ≠ β) (hBetaNeGamma : β ≠ γ) (hαγ : α ≠ γ) {u v : IntegerSequence}
    (hu : CancelsOnSteps W 𝔭 s a α β u) (hu' : CancelsOnSteps W 𝔭 s a α β (-u)) (hWitness : CancelsOnSteps W 𝔭 s a β γ v)
    (hv' : CancelsOnSteps W 𝔭 s a β γ (-v)) :
    CancelsOnSteps W 𝔭 s a α γ (u * v) := by
  intro Z hDataZ
  obtain ⟨h1, e1⟩ := hWitness Z hDataZ
  obtain ⟨h2, e2⟩ := hu _ h1
  obtain ⟨h3, hV⟩ := hv' _ h2
  obtain ⟨h4, hU⟩ := hu' _ h3
  rw [← transvect_commutator hαβ hBetaNeGamma hαγ u v Z]
  exact ⟨h4, hU.trans (hV.trans (e2.trans e1))⟩
theorem cancels_on_steps_of_step_data {𝔖} (hs : ∀ δ, s δ ∈ 𝔖) (hNonzero : α ≠ γ) (hE : W.ForwardStep 𝔭 𝔖 (s α) (s γ))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.convolveMatrix i * Real.exp (s γ i) ≤ Real.exp (s α i))
    (ha : InterlacingTails (fun j => a (α, j)) fun j => a (γ, j)) :
    CancelsOnSteps W 𝔭 s a α γ 𝔭.convolveMatrix ∧ CancelsOnSteps W 𝔭 s a α γ (-𝔭.convolveMatrix) := by
  have hc : ∀ {Z : σ → IntegerProcess}, R.JointBoxLaw Z s → ∀ u : IntegerSequence, (u = 𝔭.convolveMatrix ∨ u = -𝔭.convolveMatrix) →
      R.JointBoxLaw (shearMatrix α γ u Z) s := fun hDataZ u hu' => nondeg_transvect hDataZ hNonzero (by
    filter_upwards [hu] with i hi
    rcases hu' with rfl | rfl <;> simpa [abs_of_nonneg, rank_multiplier_nonneg] using hi)
  have key : ∀ Z, R.JointBoxLaw Z s → W.ν 𝔭 (W.K (shearMatrix α γ 𝔭.convolveMatrix Z) a) = W.ν 𝔭 (W.K Z a) :=
    fun Z hDataZ => hE Z s α γ a hNonzero hDataZ rfl rfl (fun δ _ _ => hs δ) ha
  refine ⟨fun Z hDataZ => ⟨hc hDataZ _ (.inl rfl), key Z hDataZ⟩, fun Z hDataZ => ⟨hc hDataZ _ (.inr rfl), ?_⟩⟩
  have := key _ (hc hDataZ _ (.inr rfl))
  rwa [transvect_neg_cancel hNonzero, eq_comm] at this
theorem cancels_on_steps_chain_pow_and_neg {𝔖 r z} (hl : W.ForwardChain 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = wt R.n (r - k)) (k : ℕ) (hk : k < r) :
    CancelsOnSteps W 𝔭 s a (e 0) (e (k + 1)) (𝔭.convolveMatrix ^ (k + 1)) ∧
      CancelsOnSteps W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.convolveMatrix ^ (k + 1)) := by
  have st : ∀ k < r, CancelsOnSteps W 𝔭 s a (e k) (e (k + 1)) 𝔭.convolveMatrix ∧
      CancelsOnSteps W 𝔭 s a (e k) (e (k + 1)) (-𝔭.convolveMatrix) := fun k hk => by
    refine cancels_on_steps_of_step_data hs (he _ _ (by omega) hk) ?_ ?_ ?_
    · rw [hz k hk.le, hz (k + 1) hk]; exact ((hl.2 k hk).1)
    · rw [hz k hk.le, hz (k + 1) hk]; exact ((hl.2 k hk).2)
    · rw [ha k hk.le, ha (k + 1) hk, show r - k = r - (k + 1) + 1 by omega]
      exact interlacing_tails_wt_succ _ _
  induction k with
  | zero => simpa using st 0 hk
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := st (k + 1) hk
    have d1 := he 0 (k + 1) (by omega) (by omega)
    have d2 := he (k + 1) (k + 2) (by omega) hk
    have d3 := he 0 (k + 2) (by omega) hk
    rw [pow_succ, ← neg_mul]
    exact ⟨h1.dual_cover_package d1 d2 d3 h2 h3 h4, h2.dual_cover_package d1 d2 d3 (by rwa [neg_neg]) h3 h4⟩
end PointDifferenceCriterion

theorem eventually_pow_mul_exp_le {W : HeightModel R} {𝔭 : Place2} {𝔖 r z} (hl : W.ForwardChain 𝔭 𝔖 r z) (k : ℕ)
    (hk : k ≤ r) :
    ∀ᶠ i in (R.U : Filter ℕ), (𝔭.convolveMatrix i : ℝ) ^ k * Real.exp (z k i) ≤ Real.exp (z 0 i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    filter_upwards [ih (by omega), (hl.2 k hk).2, R.tendsto_scale_atTop.eventually_ge_atTop 1]
      with i h1 h2 h3
    have hm : (0 : ℝ) ≤ 𝔭.convolveMatrix i := by exact_mod_cast rank_multiplier_nonneg 𝔭 i
    rw [pow_succ, mul_assoc]
    refine (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hm k)).trans h1
    nlinarith [mul_nonneg (sub_nonneg.2 h3) (mul_nonneg hm (Real.exp_pos (z (k + 1) i)).le)]
end AuxiliaryTheory.EffectiveMixedShimuraModelForm.TransvectionCancel
