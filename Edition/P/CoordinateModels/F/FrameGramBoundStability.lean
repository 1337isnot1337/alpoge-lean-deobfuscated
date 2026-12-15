/- Reading edition
Quantifies how coordinate update Gram bounds change under frame perturbations and
transfers asymptotic bounds and single coordinate approximations to nearby frames.
-/

module
public import P.Auxiliary.A.AdmissibleFiltrationsAndLevelWitnesses
import P.Auxiliary.G.GluedFiltrationAndEntropyBounds
import P.Auxiliary.P.PointCombinationsAndPairStepBounds
import P.Auxiliary.T.TaggedZetaLimitEstimates

@[expose] public section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.FrameApproximation
open EffectiveMixedShimuraModelForm MetricCone

theorem lattice_unitDim_eq (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) : EffectiveMixedShimuraModelForm.mass2 n κ a = EffectiveMixedShimuraModelForm.mass2 n 1 a * κ := by
  simp only [EffectiveMixedShimuraModelForm.mass2, Finset.sum_mul, mul_one]

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem norm_sq_eq_unit_gram_mul_scale {ζ : PrimePowerCombination W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : PrimePowerCombinationLaws ζ κ κ₁ l) {E : σ → SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    norm2 (ζ E a) ^ 2 = (∑ x, ∑ y, (a x : ℝ) * blockMinGram σ n 1 x y * a y) * κ := by
  rw [← inner_self, h.gram E a a hE]
  simp only [Finset.sum_mul, TaggedLimits.gram_scale σ n κ]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem coordinate_gram_bound_of_close {ζ ζ' : PrimePowerCombination W n} {κ κ' e δ r : ℝ} {α γ : σ} (hNonzero : α ≠ γ) {a : σ × Fin n → ℝ≥0} {k : ℕ}
    (controlled_approx_of_same_point : ∀ E : σ → SampleDomain → ZMod (p ^ n), (Uniform2 fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ δ)
    (size : ∀ E : σ → SampleDomain → ZMod (p ^ n), (Uniform2 fun ω α => E α ω) → norm2 (ζ E a) ≤ r)
    (h : CoordinateUpdateGramBound ζ κ α γ a k e) :
    CoordinateUpdateGramBound ζ' κ' α γ a k (e + (EffectiveMixedShimuraModelForm.mass2 n 1 (fun j => a (α, j)) - EffectiveMixedShimuraModelForm.mass2 n 1 fun j => a (γ, j)) * (κ - κ') +
      2 * k * (δ * (2 * r + δ))) := by
  intro E N β χ s hE hN hβ hs
  have main := h E N β χ s hE hN hβ hs
  have label : ∀ v, Uniform2 fun ω δ => Function.update E α (fun ω => E α ω + N v * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using ElementaryShear.nondegenerate_update_unimodular hE hNonzero isUnit_one (N v)
  have test := ElementaryShear.nondegenerate_update_unimodular hE hNonzero hβ χ
  have inj : Function.Injective fun v => residueProjectivePoint (reduceModPrime (N v)) := ElementaryShear.residue_point_injective.comp hN
  have hδ : 0 ≤ δ := dist_nonneg.trans (controlled_approx_of_same_point E hE)
  have hr : 0 ≤ r := (normOf_nonneg _).trans (size E hE)
  have y_add_log_u_admissible : ∀ E : σ → SampleDomain → ZMod (p ^ n), (Uniform2 fun ω α => E α ω) → norm2 (ζ' E a) ≤ norm2 (ζ E a) + δ :=
    fun E hE => (dist_triangle _ (ζ E a) _).trans (by linarith [controlled_approx_of_same_point E hE, show dist (ζ E a) 0 = norm2 (ζ E a) from rfl])
  obtain ⟨profile_le_add_abs, bound⟩ := dist_and_norm_charPGlued_le W.mass p inj (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a)
    (fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a) (residueProjectivePoint s)
  have hDist3 := profile_le_add_abs.trans (Finset.sum_le_card_nsmul _ _ δ fun v _ => (dist_comm _ _).trans_le (controlled_approx_of_same_point _ (label v)))
  have bound' := bound.trans (Finset.sum_le_card_nsmul _ _ r fun v _ => size _ (label v))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hDist3 bound'
  set h := perfectFieldFiltration p (fun v => residueProjectivePoint (reduceModPrime (N v))) (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a) (residueProjectivePoint s)
  set h' := perfectFieldFiltration p (fun v => residueProjectivePoint (reduceModPrime (N v))) (fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a) (residueProjectivePoint s)
  set w := ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  set w' := ζ' (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  have first : pairing2 h w - pairing2 h w' ≤ k * r * δ := (inner_sub_le_norm_mul_dist h w w').trans
    (mul_le_mul bound' (dist_comm w w' ▸ controlled_approx_of_same_point _ test) dist_nonneg (by positivity))
  have second : pairing2 w' h - pairing2 w' h' ≤ (r + δ) * (k * δ) := (inner_sub_le_norm_mul_dist w' h h').trans
    (mul_le_mul ((y_add_log_u_admissible _ test).trans (by linarith [size _ test])) hDist3 dist_nonneg (by positivity))
  have square : norm2 (ζ' E a) ^ 2 ≤ norm2 (ζ E a) ^ 2 + δ * (2 * r + δ) := by
    have := pow_le_pow_left₀ (normOf_nonneg _) (y_add_log_u_admissible E hE) 2
    nlinarith [mul_le_mul_of_nonneg_left (size E hE) hδ]
  rw [inner_comm w' h, inner_comm w' h'] at second
  rw [lattice_unitDim_eq n κ, lattice_unitDim_eq n κ] at main
  rw [lattice_unitDim_eq n κ', lattice_unitDim_eq n κ']
  nlinarith [mul_le_mul_of_nonneg_left square (Nat.cast_nonneg (α := ℝ) k)]
end Prime

variable {R : GrowthScale} (S : FinitePlace2 R) {ζ : ∀ p : ℕ × Nat.Primes, PrimePowerCombination (p := p.2) (S.A.res p.2) R.n}

abbrev AsymptoticallyCloseFrames (ζ : ∀ p : ℕ × Nat.Primes, PrimePowerCombination (p := p.2) (S.A.res p.2) R.n) : Prop :=
  ∀ ε > 0, ∀ᶠ p in R.indexedPrimeFilter, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → SampleDomain → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), Uniform2 (fun ω α => E α ω) →
    dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1

theorem eventually_frame_norm_le_scale {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ × Fin R.n → ℝ≥0) : ∃ c : ℝ, ∀ᶠ p in R.indexedPrimeFilter,
    ∀ E : σ → SampleDomain → ZMod ((p.2 : ℕ) ^ R.n), (Uniform2 fun ω α => E α ω) → norm2 (S.ζ p E a) ≤ c * S.lam p.1 := by
  set g := ∑ x, ∑ y, (a x : ℝ) * blockMinGram σ R.n 1 x y * a y
  refine ⟨√(g * S.κ + 1), ?_⟩
  filter_upwards [((S.tendstoKappa.comp R.tendsto_fst_primesFilter).const_mul g).eventually_le_const (lt_add_one _), S.scheme_tensor_admissible,
    TaggedLimits.eventually_lam_pos (S := S)] with p hp hζ pos E hE
  rw [Function.comp_apply, ← mul_div_assoc, ← norm_sq_eq_unit_gram_mul_scale hζ hE, ← div_pow] at hp
  exact (div_le_iff₀ pos).1 (Real.le_sqrt_of_sq_le hp)

variable {S}

theorem eventually_coordinate_gram_bound {hCeilLe : ℕ → ℝ} (lim : Tendsto (fun i => hCeilLe i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (controlled_approx_of_same_point : AsymptoticallyCloseFrames S ζ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ}
    (hNonzero : α ≠ γ) (ha : InterlacingTails (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) :
    ∀ᶠ p in R.indexedPrimeFilter, CoordinateUpdateGramBound (ζ p) (hCeilLe p.1) α γ a k (ε * (S.lam p.1 : ℝ) ^ 2) := by
  obtain ⟨c, size⟩ := eventually_frame_norm_le_scale S a
  set t := ∑ q, (a q : ℝ)
  set m := EffectiveMixedShimuraModelForm.mass2 R.n 1 (fun j => a (α, j)) - EffectiveMixedShimuraModelForm.mass2 R.n 1 fun j => a (γ, j)
  have hEps3 : 0 < ε / 3 := by positivity
  have cont : Tendsto (fun x : ℝ => 2 * k * (x * t * (2 * c + x * t))) (𝓝[>] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun x : ℝ => 2 * k * (x * t * (2 * c + x * t))).tendsto' 0 _ (by simp)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨x, small, hx⟩ := ((cont.eventually_le_const hEps3).and self_mem_nhdsWithin).exists
  have transferCost := ((S.tendstoKappa.sub lim).const_mul m).comp R.tendsto_fst_primesFilter
  rw [sub_self, mul_zero] at transferCost
  filter_upwards [S.auxiliary_arithmetic_input α γ a k _ hNonzero ha hEps3, controlled_approx_of_same_point x hx, size, transferCost.eventually_le_const hEps3, TaggedLimits.eventually_lam_pos (S := S)]
    with p to_combined_input controlled_approx_of_same_point size transferCost pos E N β χ s hE hN hβ hs
  refine le_trans (sub_le_sub_left ?_ _) (coordinate_gram_bound_of_close hNonzero (fun E => controlled_approx_of_same_point E a) size to_combined_input E N β χ s hE hN hβ hs)
  rw [Function.comp_apply, ← sub_div, ← mul_div_assoc, div_le_iff₀ (by positivity)] at transferCost
  nlinarith [mul_le_mul_of_nonneg_right small (sq_nonneg (S.lam p.1 : ℝ))]

theorem single_frame_dist_is_little_o (controlled_approx_of_same_point : AsymptoticallyCloseFrames S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → SampleDomain → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.indexedPrimeFilter, Uniform2 fun ω α => E p α ω) (j : Fin R.n) :
    (fun p => dist (ζ p (E p) (Pi.single ((), j) 1)) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.indexedPrimeFilter]
      fun p => (S.lam p.1 : ℝ) := by
  refine .of_bound fun ε hε => ?_
  filter_upwards [controlled_approx_of_same_point ε hε, hE] with p controlled_approx_of_same_point hE
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast]
  refine (controlled_approx_of_same_point (E p) _ hE).trans_eq ?_
  rw [← NNReal.coe_sum, Finset.sum_pi_single']
  simp

theorem dist_to_close_frame_is_little_o (controlled_approx_of_same_point : AsymptoticallyCloseFrames S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → SampleDomain → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.indexedPrimeFilter, Uniform2 fun ω α => E p α ω) {j : Fin R.n} {w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F}
    (red : (fun p => dist (w p) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.indexedPrimeFilter] fun p => (S.lam p.1 : ℝ)) :
    (fun p => dist (w p) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.indexedPrimeFilter] fun p => (S.lam p.1 : ℝ) :=
  IsBigO.trans_isLittleO (.of_bound' (.of_forall fun _ => (Real.norm_of_nonneg dist_nonneg).trans_le
    ((dist_triangle_right _ _ _).trans (le_abs_self _)))) (red.add (single_frame_dist_is_little_o controlled_approx_of_same_point hE j))

end AuxiliaryTheory.CoordinateModels.FrameApproximation
