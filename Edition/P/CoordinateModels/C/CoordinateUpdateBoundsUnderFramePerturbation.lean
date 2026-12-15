/- Reading edition
Shows coordinate-update Gram bounds survive perturbing a prime-power combination by a
controlled distance, and transfers norm bounds and little-o estimates between
asymptotically close families along a filter of primes.
-/

module
public import P.Auxiliary.A.AdmissibleFiltrationsAndLevelWitnessesPart2
import P.Auxiliary.G.GluedFiberChartPropertiesPart2
import P.Auxiliary.R.ResiduePointCombinationGram
import P.Auxiliary.T.TaggedLimitApproximations

@[expose] public section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.FrameApproximation
open EffectiveMixedShimuraModelForm MetricCone

theorem lattice_unitDim_eq (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) : EffectiveMixedShimuraModelForm.mass2 n κ a = EffectiveMixedShimuraModelForm.mass2 n 1 a * κ := by
  simp [EffectiveMixedShimuraModelForm.mass2, Finset.sum_mul]

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem norm_sq_eq_unit_gram_mul_scale {ζ : PrimePowerCombination W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : PrimePowerCombinationLaws ζ κ κ₁ l) {E : σ → SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    norm2 (ζ E a) ^ 2 = (∑ x, ∑ y, (a x : ℝ) * blockMinGram σ n 1 x y * a y) * κ := by
  rw [← MetricCone.inner_self, h.gram E a a hE, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [blockMinGram]
  split_ifs <;> ring

theorem coordinate_gram_bound_of_close {ζ ζ' : PrimePowerCombination W n} {κ κ' e δ r : ℝ} {α γ : σ} (hNonzero : α ≠ γ) {a : σ × Fin n → ℝ≥0} {k : ℕ}
    (controlled_approx_of_same_point : ∀ E : σ → SampleDomain → ZMod (p ^ n), (Uniform2 fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ δ)
    (size : ∀ E : σ → SampleDomain → ZMod (p ^ n), (Uniform2 fun ω α => E α ω) → norm2 (ζ E a) ≤ r)
    (h : CoordinateUpdateGramBound ζ κ α γ a k e) :
    CoordinateUpdateGramBound ζ' κ' α γ a k (e + (EffectiveMixedShimuraModelForm.mass2 n 1 (fun j => a (α, j)) - EffectiveMixedShimuraModelForm.mass2 n 1 fun j => a (γ, j)) * (κ - κ') +
      2 * k * (δ * (2 * r + δ))) := by
  intro E N β χ s hE hN hβ hs
  have key := h E N β χ s hE hN hβ hs
  beta_reduce at key ⊢
  have hUpdate : ∀ v, Uniform2 fun ω δ => Function.update E α (fun ω => E α ω + N v * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using ElementaryShear.nondegenerate_update_unimodular hE hNonzero isUnit_one (N v)
  have hInvariant := ElementaryShear.nondegenerate_update_unimodular hE hNonzero hβ χ
  have hinj : Function.Injective fun v => residueProjectivePoint (reduceModPrime (N v)) := fun v w hvw => hN (by
    simpa [residueProjectivePoint, (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective.eq_iff] using hvw)
  set z := fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a
  set z' := fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a
  set y := ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  set y' := ζ' (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  have hδ : 0 ≤ δ := dist_nonneg.trans (controlled_approx_of_same_point E hE)
  have hNormShift : ∀ {x x' : W.M.F}, dist x' x ≤ δ → MetricCone.norm2 x ≤ r → MetricCone.norm2 x' ≤ r + δ := fun {x x'} hd hx =>
    show dist x' 0 ≤ r + δ from ((dist_triangle x' x 0).trans (add_le_add hd hx)).trans_eq (add_comm _ _)
  obtain ⟨hd, -⟩ := dist_and_norm_charPGlued_le W.mass p hinj z z' (residueProjectivePoint s)
  obtain ⟨-, hn⟩ := dist_and_norm_charPGlued_le W.mass p hinj z' z (residueProjectivePoint s)
  have hd' : dist (perfectFieldFiltration p (fun v => residueProjectivePoint (reduceModPrime (N v))) z (residueProjectivePoint s)) (perfectFieldFiltration p (fun v => residueProjectivePoint (reduceModPrime (N v))) z' (residueProjectivePoint s)) ≤ k * δ :=
    hd.trans ((Finset.sum_le_sum fun v _ => (dist_comm (z v) (z' v)).le.trans (controlled_approx_of_same_point _ (hUpdate v))).trans_eq (by simp))
  have hn' : MetricCone.norm2 (perfectFieldFiltration p (fun v => residueProjectivePoint (reduceModPrime (N v))) z' (residueProjectivePoint s)) ≤ k * (r + δ) :=
    hn.trans ((Finset.sum_le_sum fun v _ => hNormShift (controlled_approx_of_same_point _ (hUpdate v)) (size _ (hUpdate v))).trans_eq (by simp [mul_add]))
  have q₁ := MetricCone.inner_four_point_le (perfectFieldFiltration p (fun v => residueProjectivePoint (reduceModPrime (N v))) z (residueProjectivePoint s)) (perfectFieldFiltration p (fun v => residueProjectivePoint (reduceModPrime (N v))) z' (residueProjectivePoint s)) y 0
  have q₂ := MetricCone.inner_four_point_le (perfectFieldFiltration p (fun v => residueProjectivePoint (reduceModPrime (N v))) z' (residueProjectivePoint s)) 0 y y'
  simp only [MetricCone.inner_zero_right2, MetricCone.gram_zero_left4, sub_zero, add_zero] at q₁ q₂
  change _ ≤ _ * MetricCone.norm2 y at q₁
  change _ ≤ MetricCone.norm2 _ * _ at q₂
  have hy : MetricCone.norm2 y ≤ r := size _ hInvariant
  have hDistLe : dist y y' ≤ δ := (dist_comm y y').le.trans (controlled_approx_of_same_point _ hInvariant)
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hr : 0 ≤ r := (MetricCone.normOf_nonneg _).trans hy
  have m₁ := mul_le_mul hd' hy (MetricCone.normOf_nonneg _) (mul_nonneg hk hδ)
  have m₂ := mul_le_mul hn' hDistLe dist_nonneg (mul_nonneg hk (by linarith))
  have u := size E hE
  have u' := hNormShift (controlled_approx_of_same_point E hE) u
  have hNormDiff : |MetricCone.norm2 (ζ' E a) - MetricCone.norm2 (ζ E a)| ≤ δ := (abs_dist_sub_le _ _ 0).trans (controlled_approx_of_same_point E hE)
  rw [abs_le] at hNormDiff
  have sq : MetricCone.norm2 (ζ' E a) ^ 2 - MetricCone.norm2 (ζ E a) ^ 2 ≤ δ * (2 * r + δ) := by
    nlinarith [MetricCone.normOf_nonneg (ζ E a), MetricCone.normOf_nonneg (ζ' E a)]
  have hMulLe32 := mul_le_mul_of_nonneg_left sq hk
  rw [lattice_unitDim_eq n κ, lattice_unitDim_eq n κ] at key
  rw [lattice_unitDim_eq n κ', lattice_unitDim_eq n κ']
  linarith

private theorem gram_bound_mono_error {ζ : PrimePowerCombination W n} {κ : ℝ} {α γ : σ} {a : σ × Fin n → ℝ≥0} {k : ℕ} {e e' : ℝ}
    (h : CoordinateUpdateGramBound ζ κ α γ a k e) (he : e ≤ e') : CoordinateUpdateGramBound ζ κ α γ a k e' :=
  fun E N β χ s h₁ h₂ h₃ h₄ => le_trans (by linarith) (h E N β χ s h₁ h₂ h₃ h₄)
end Prime

variable {R : GrowthScale} (S : FinitePlace2 R) {ζ : ∀ p : ℕ × Nat.Primes, PrimePowerCombination (p := p.2) (S.A.res p.2) R.n}

abbrev AsymptoticallyCloseFrames (ζ : ∀ p : ℕ × Nat.Primes, PrimePowerCombination (p := p.2) (S.A.res p.2) R.n) : Prop :=
  ∀ ε > 0, ∀ᶠ p in R.indexedPrimeFilter, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → SampleDomain → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), Uniform2 (fun ω α => E α ω) →
    dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1

theorem eventually_frame_norm_le_scale {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ × Fin R.n → ℝ≥0) : ∃ c : ℝ, ∀ᶠ p in R.indexedPrimeFilter,
    ∀ E : σ → SampleDomain → ZMod ((p.2 : ℕ) ^ R.n), (Uniform2 fun ω α => E α ω) → norm2 (S.ζ p E a) ≤ c * S.lam p.1 := by
  have hk : ∀ᶠ p in R.indexedPrimeFilter, 0 < S.numerator p.1 ∧ S.numerator p.1 ≤ (S.κ + 1) * (S.lam p.1 : ℝ) ^ 2 := by
    filter_upwards [(S.tendstoKappa.comp R.tendsto_fst_primesFilter).eventually (Ioo_mem_nhds S.growth (lt_add_one S.κ)),
      TaggedLimits.eventually_lam_pos (S := S)] with p hp hl
    have e : S.numerator p.1 = S.numerator p.1 / (S.lam p.1 : ℝ) ^ 2 * (S.lam p.1 : ℝ) ^ 2 := (div_mul_cancel₀ _ (by positivity)).symm
    rw [e]
    exact ⟨mul_pos hp.1 (by positivity), mul_le_mul_of_nonneg_right hp.2.le (by positivity)⟩
  obtain ⟨G, hG⟩ : ∃ G, ∑ x, ∑ y, (a x : ℝ) * blockMinGram σ R.n 1 x y * a y = G := ⟨_, rfl⟩
  refine ⟨√(max G 0 * (S.κ + 1)), ?_⟩
  filter_upwards [S.scheme_tensor_admissible, hk, TaggedLimits.eventually_lam_pos (S := S)] with p hz hkp hl E hE
  have hsq : MetricCone.norm2 (S.ζ p E a) ^ 2 ≤ max G 0 * (S.κ + 1) * (S.lam p.1 : ℝ) ^ 2 := by
    rw [norm_sq_eq_unit_gram_mul_scale hz hE a, hG, mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_max_left G 0) hkp.1.le).trans
      (mul_le_mul_of_nonneg_left hkp.2 (le_max_right G 0))
  calc MetricCone.norm2 (S.ζ p E a) = √(MetricCone.norm2 (S.ζ p E a) ^ 2) := (Real.sqrt_sq (MetricCone.normOf_nonneg _)).symm
    _ ≤ √(max G 0 * (S.κ + 1) * (S.lam p.1 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hl.le]

variable {S}

theorem eventually_coordinate_gram_bound {numerator : ℕ → ℝ} (lim : Tendsto (fun i => numerator i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (controlled_approx_of_same_point : AsymptoticallyCloseFrames S ζ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ}
    (hNonzero : α ≠ γ) (ha : InterlacingTails (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) :
    ∀ᶠ p in R.indexedPrimeFilter, CoordinateUpdateGramBound (ζ p) (numerator p.1) α γ a k (ε * (S.lam p.1 : ℝ) ^ 2) := by
  obtain ⟨c, hc⟩ := eventually_frame_norm_le_scale S a
  obtain ⟨totalMass, hsa⟩ : ∃ totalMass, ∑ q, (a q : ℝ) = totalMass := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, (EffectiveMixedShimuraModelForm.mass2 R.n 1 fun j => a (α, j)) - EffectiveMixedShimuraModelForm.mass2 R.n 1 (fun j => a (γ, j)) = D :=
    ⟨_, rfl⟩
  have hSumNonneg15 : 0 ≤ totalMass := hsa ▸ Finset.sum_nonneg fun q _ => (a q).2
  obtain ⟨M, hM⟩ : ∃ M, 2 * k * totalMass * (2 * |c| + totalMass) + 1 = M := ⟨_, rfl⟩
  have M0 : 0 < M := hM ▸ by positivity
  obtain ⟨η, hη⟩ : ∃ η, min 1 (ε / (4 * M)) = η := ⟨_, rfl⟩
  have hEtaPos : 0 < η := hη ▸ lt_min one_pos (by positivity)
  have hEtaLeOne : η ≤ 1 := hη ▸ min_le_left _ _
  have hEtaM : η * M ≤ ε / 4 := by
    have h := hη ▸ min_le_right 1 (ε / (4 * M))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hdiff := (((S.tendstoKappa.sub lim).const_mul D).comp R.tendsto_fst_primesFilter).eventually
    (gt_mem_nhds (show D * (S.κ - S.κ) < ε / 4 by rw [sub_self, mul_zero]; positivity))
  filter_upwards [S.auxiliary_arithmetic_input α γ a k (ε / 2) hNonzero ha (by positivity), controlled_approx_of_same_point η hEtaPos, hc, TaggedLimits.eventually_lam_pos (S := S),
    hdiff] with p hcb hControlledApprox hcp hl hs
  have size : ∀ E : σ → SampleDomain → ZMod ((p.2 : ℕ) ^ R.n), (Uniform2 fun ω α => E α ω) →
      MetricCone.norm2 (S.ζ p E a) ≤ |c| * S.lam p.1 :=
    fun E hE => (hcp E hE).trans (mul_le_mul_of_nonneg_right (le_abs_self c) hl.le)
  refine gram_bound_mono_error (coordinate_gram_bound_of_close hNonzero (fun E hE => hControlledApprox E a hE) size hcb) ?_
  rw [hsa, hD]
  set l : ℝ := (S.lam p.1 : ℝ)
  have e₁ : D * (S.numerator p.1 - numerator p.1) = D * (S.numerator p.1 / l ^ 2 - numerator p.1 / l ^ 2) * l ^ 2 := by
    field_simp
  have m₁ : D * (S.numerator p.1 - numerator p.1) ≤ ε / 4 * l ^ 2 := e₁ ▸ mul_le_mul_of_nonneg_right hs.le (by positivity)
  have hkNonneg : (0 : ℝ) ≤ k := k.cast_nonneg
  have m₂ : 2 * k * totalMass * (2 * |c| + η * totalMass) ≤ M := by
    have : η * totalMass ≤ totalMass := mul_le_of_le_one_left hSumNonneg15 hEtaLeOne
    have : 0 ≤ 2 * k * totalMass := by positivity
    nlinarith
  have m₃ : 2 * k * (η * totalMass * l * (2 * (|c| * l) + η * totalMass * l)) ≤ ε / 4 * l ^ 2 :=
    calc _ = η * (2 * k * totalMass * (2 * |c| + η * totalMass)) * l ^ 2 := by ring
      _ ≤ η * M * l ^ 2 := by gcongr
      _ ≤ ε / 4 * l ^ 2 := by gcongr
  linarith

theorem single_frame_dist_is_little_o (controlled_approx_of_same_point : AsymptoticallyCloseFrames S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → SampleDomain → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.indexedPrimeFilter, Uniform2 fun ω α => E p α ω) (j : Fin R.n) :
    (fun p => dist (ζ p (E p) (Pi.single ((), j) 1)) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.indexedPrimeFilter]
      fun p => (S.lam p.1 : ℝ) := by
  refine IsLittleO.of_bound fun ⦃c⦄ hc => ?_
  filter_upwards [controlled_approx_of_same_point c hc, hE] with p hp hPair
  have h := hp (E p) (Pi.single ((), j) 1) hPair
  have one : ∑ q, ((Pi.single (M := fun _ => ℝ≥0) ((), j) 1 q : ℝ≥0) : ℝ) = 1 := by
    simp [Pi.single_apply, apply_ite (fun x : ℝ≥0 => (x : ℝ))]
  rw [one, mul_one] at h
  rwa [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg _)]

theorem dist_to_close_frame_is_little_o (controlled_approx_of_same_point : AsymptoticallyCloseFrames S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → SampleDomain → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.indexedPrimeFilter, Uniform2 fun ω α => E p α ω) {j : Fin R.n} {w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F}
    (red : (fun p => dist (w p) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.indexedPrimeFilter] fun p => (S.lam p.1 : ℝ)) :
    (fun p => dist (w p) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.indexedPrimeFilter] fun p => (S.lam p.1 : ℝ) := by
  refine (IsBigO.of_bound 1 (Eventually.of_forall fun p => ?_)).trans_isLittleO (red.add (single_frame_dist_is_little_o controlled_approx_of_same_point hE j))
  rw [one_mul, Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
  exact dist_triangle_right _ _ _

end AuxiliaryTheory.CoordinateModels.FrameApproximation
