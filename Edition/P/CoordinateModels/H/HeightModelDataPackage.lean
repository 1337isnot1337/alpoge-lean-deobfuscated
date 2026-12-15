/- Reading edition
Packages height model data into tight lattice families, finite-index distances and
asymptotic prime estimates, proving triangle, supremum and infimum bounds, eventual
smallness, and representability of lattice expressions by model subspaces.
-/

module

public import P.Auxiliary.F.FlatnessJoinDefectBounds
public import P.Auxiliary.A.AdmissibleSequenceFlatness
public import P.Auxiliary.F.FrobeniusLiftHeightComparison
public import P.Auxiliary.P.PrimeReductionLatticeCompatibility
public import P.CoordinateModels.A.AdmissibleShiftedWeightFamilies
public import P.CoordinateModels.A.AdaptedGaussianFinitePlacesPart2
public import P.Auxiliary.F.FinitePlaceHeightEstimateModelPart2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.CoordinateModels
open EffectiveMixedShimuraModelForm EffectiveMixedShimuraModelForm.FinitePlace2 ValuedLattice

variable {R : GrowthScale}

def unitHeightEstimateModel (S : FinitePlace2 R) (hn : 0 < R.n) : HeightEstimateModel R (fun _ => 1) (fun _ => 1) fun _ => 2 :=
  S.toHeightEstimateModel2 hn (fun _ => ⟨one_pos, le_rfl, rfl, Nat.coprime_one_left 1⟩) (GrowthScale.exponential_bound_const _)

structure Data2 (X : ExponentVector) (R : GrowthScale) (τ : Fin 7 → ℝ≥0) where
  S : IsAdapted2 X R
  hn : 0 < R.n
  hτ : ∀ l, 0 < τ l ∧ τ l < 2
  Z : IsPlaneNorm R.n → IntegerProcess
  hCoordFamily : R.JointBoxLaw Z (branchGrowthSequence R τ)
  E : ∀ p : ℕ × Nat.Primes, IsPlaneNorm R.n → SampleDomain → ZMod ((p.2 : ℕ) ^ R.n)
  hat : R.PrimePowerApproximation Z E

namespace Data2
variable {X : ExponentVector} {τ : Fin 7 → ℝ≥0} (d : Data2 X R τ)

abbrev T : FinitePlace2 R := d.S.toFinitePlace2
def s : ℝ := √d.T.κ
def point2 (y : CoordinateFamily IntegerSequence) (s t : SignedDigitExpansion R.n → ℝ≥0) : d.T.X := weightedWittPoint (unitHeightEstimateModel d.T d.hn) d.Z y s t
def filtration (y : CoordinateFamily IntegerSequence) : d.T.X := d.point2 y (fun β => τ β.slot) 0
def val (x : StageDatum (CoordinateFamily IntegerSequence) R.n) : d.T.LimitLattice := (d.T.copyIndex (d.point2 x.y x.s x.t)).step (x.β * d.s)
def IsFlatAt (z : CoordinateFamily IntegerSequence) : Set d.T.LimitLattice := {U | ∃ V, d.T.weightLevelSet V = U ∧ d.T.IsFlatAt (d.filtration z) V}
def finiteIndex (u : ℕ → ℕ) (g : ℝ) (U U' : d.T.LimitLattice) : ℝ :=
    d.T.residueCount u (g * d.s) (d.T.outputMatrix U) (d.T.outputMatrix U') / d.s
def σ (p : ℕ × Nat.Primes) : ℝ := √(d.T.numerator p.1)

theorem scale_pos : 0 < d.s :=
  Real.sqrt_pos.2 d.T.growth

include d in
theorem zero_admissible : IsAdmissibleExtension R τ 0 :=
  zero_admissible2 fun l => (d.hτ l).1

variable {y z : CoordinateFamily IntegerSequence} {u : ℕ → ℕ} {g : ℝ}

theorem top (hy : IsAdmissibleExtension R τ y) : d.T.exists_geometric_base_change.Top (P₀ R) (d.filtration y) :=
  witt_filtration_top (W := unitHeightEstimateModel d.T d.hn) d.hn d.hτ d.hCoordFamily hy inf_u0_withinBounds_and_depth.1 inf_u0_withinBounds_and_depth.2

theorem point_to_model_eq_zero_family (hy : IsAdmissibleExtension R τ y) {s t : SignedDigitExpansion R.n → ℝ≥0} (h : ∀ β, s β ≤ t β ∨ y β.slot = 0) :
    d.point2 y s t = d.point2 0 s t :=
  weighted_point_eq_zero_family d.hn d.hτ d.hCoordFamily hy h

theorem point_to_model_add (hy : IsAdmissibleExtension R τ y) (s s' t t' : SignedDigitExpansion R.n → ℝ≥0) :
    d.point2 y (s + s') (t + t') = d.point2 y s t ⊞ d.point2 y s' t' :=
  weighted_point_add d.hn d.hτ d.hCoordFamily hy s s' t t'

theorem exists_smul_pointToModel_action (hy : IsAdmissibleExtension R τ y) (ξ : ℝ≥0) (s t : SignedDigitExpansion R.n → ℝ≥0) :
    d.point2 y (ξ • s) (ξ • t) = ξ • d.point2 y s t :=
  weighted_point_smul d.hn d.hτ d.hCoordFamily hy ξ s t

theorem degree_eq_gram_filtration (hy : IsAdmissibleExtension R τ y) (s t : SignedDigitExpansion R.n → ℝ≥0) :
    d.T.D (d.point2 y s t) = pairing2 (d.point2 y s t) (d.filtration y) :=
  degree_eq_gram_witt_filtration (W := unitHeightEstimateModel d.T d.hn) d.hn d.hτ d.hCoordFamily hy s t

theorem gram_pointToModel_pair (hy : IsAdmissibleExtension R τ y) (s t : SignedDigitExpansion R.n → ℝ≥0) : pairing2 (d.point2 y s 0) (d.point2 y 0 t) = 0 :=
  gram_opposite_weights_eq_zero d.hn d.hτ d.hCoordFamily hy s t

theorem upperRay (hy : IsAdmissibleExtension R τ y) (t : SignedDigitExpansion R.n → ℝ≥0) :
    d.T.exists_geometric_base_change.PairingBoxLowerBound (P₀ R) (d.filtration y) (d.point2 y 0 t) :=
  weighted_points_pairing_box_lower (W := unitHeightEstimateModel d.T d.hn) d.hn d.hCoordFamily hy inf_u0_withinBounds_and_depth.1 (inf_u0_withinBounds_and_depth.2 ▸ one_pos) _ _ _ _

theorem point_to_model_integral_basis_change (hy : IsAdmissibleExtension R τ y) (s t : SignedDigitExpansion R.n → ℝ≥0) :
    d.T.IntegralChangeOfBasis (d.point2 y s t) fun p => d.T.ζ p (survives (upper_companion p.1 ((p.2 : ℕ) ^ R.n) y) (d.E p)) (wt s t) :=
  d.T.combination_integralChange (fun α => ⟨_, (joint_box_law_shear d.hCoordFamily hy).coordinate2 α⟩) (prime_power_approx_shear d.hat) _

theorem continuous_val_step {x : StageDatum (CoordinateFamily IntegerSequence) R.n} (hy : IsAdmissibleExtension R τ x.y) (hx : x.SlotIndex) :
    Continuous fun c => AuxiliaryTheory.val ((d.T.copyIndex (d.point2 x.y x.s x.t)).step c) :=
  (d.point_to_model_integral_basis_change hy _ _).continuous_val_step_of_gaussian ((weighted_point_eq_zero_iff d.hn d.hτ d.hCoordFamily hy).not.2 (not_and_or.2 hx)) <|
    (d.S.normal.and (prime_power_approx_shear d.hat).1).mono fun _ h => h.1 _ _ h.2

theorem val_mem_tight (x : StageDatum (CoordinateFamily IntegerSequence) R.n) (hy : IsAdmissibleExtension R τ x.y) (hx : x.SlotIndex) :
    d.val x ∈ d.IsFlatAt x.y := by
  have e : d.T.basePairing (d.point2 x.y x.s x.t) (d.filtration x.y) = d.T.D _ := (d.top hy _).antisymm <|
    (d.degree_eq_gram_filtration hy _ _).trans_le (d.T.exists_geometric_base_change.gramLe _ _ _ FinitePlace2.inf_u0_withinBounds_and_depth.1)
  obtain ⟨V, hV, h⟩ := d.T.exists_liftStep _ (d.continuous_val_step hy hx).continuousAt (d.top hy) e
  exact ⟨V, hV, h _ (d.top hy) e⟩

theorem tight_zero (y : CoordinateFamily ℤ) : d.IsFlatAt (fun l => (y l : IntegerSequence)) = d.IsFlatAt 0 :=
  Set.ext fun _ => exists_congr fun _ => and_congr_right fun _ => d.T.is_flat_at_iff_of_nu_eq <|
    inf_valuation_int_family_eq_zero (W := unitHeightEstimateModel d.T d.hn) d.hn d.hτ d.hCoordFamily (FinitePlace2.scale_transfer_props _)
      FinitePlace2.inf_u0_withinBounds_and_depth.1 FinitePlace2.inf_u0_withinBounds_and_depth.2 y

theorem gridCorner (t : SignedDigitExpansion R.n → ℝ≥0) (U : d.T.LimitLattice)
    (h : ∀ β, U ≤ d.val ⟨0, 0, Pi.single β 1, 0⟩) :
    U ≤ d.val ⟨0, 0, t, 0⟩ := by
  let P := fun t => U ≤ (d.T.copyIndex (d.point2 0 0 t)).step 0
  have hz : P 0 := by
    have h0 : d.point2 0 0 0 = 0 := (weighted_point_eq_zero_iff d.hn d.hτ d.hCoordFamily d.zero_admissible).2 ⟨rfl, rfl⟩
    show U ≤ _
    rw [h0, d.T.copyIndex_preservesGram.topPath, Filtration2.zero_step]; simp
  have e : t = ∑ β, t β • Pi.single β 1 := by ext; simp [Pi.single_apply]
  show U ≤ (d.T.copyIndex (d.point2 0 0 t)).step (0 * d.s)
  rw [zero_mul, e]
  refine Finset.sum_induction _ P (fun a b ha hb => ?_) hz fun β _ => ?_
  · have := d.point_to_model_add d.zero_admissible 0 0 a b
    rw [add_zero] at this
    show U ≤ _
    rw [this, d.T.copyIndex_preservesGram.box, ← add_zero (0 : ℝ)]
    exact (le_inf ha hb).trans (Filtration2.inf_steps_le_add_step _ _ _ _)
  rcases eq_or_ne (t β) 0 with h0 | h0
  · rwa [h0, zero_smul]
  have := d.exists_smul_pointToModel_action d.zero_admissible (t β) 0 (Pi.single β 1)
  rw [smul_zero] at this
  show U ≤ _
  rw [this, d.T.copyIndex_preservesGram.smul, Filtration2.smul_step_of_ne_zero h0, zero_div]
  simpa [val] using h β

theorem finite_index_weight_level_set (hu : (Place2.fin u).withinBounds R) (hg : 0 ≤ g) (V V' : d.T.SubmoduleSequence) :
    d.finiteIndex u g (d.T.weightLevelSet V) (d.T.weightLevelSet V') = d.T.residueCount u (g * d.s) V V' / d.s := by
  rw [finiteIndex, d.T.limLocalRel_congr hu (mul_nonneg hg d.scale_pos.le) (d.T.class_representative _) (d.T.class_representative _)]

theorem rel_bound (U U' : d.T.LimitLattice) (hu : (Place2.fin u).withinBounds R) (hg : 0 ≤ g) :
    d.finiteIndex u g U U' ≤ (Place2.fin u).depth R * g * rel U U' := by
  have h := d.T.stage_sequence_length_le hu (mul_nonneg hg d.scale_pos.le) (d.T.outputMatrix U) (d.T.outputMatrix U')
  rw [d.T.class_representative, d.T.class_representative] at h
  rw [finiteIndex, div_le_iff₀ d.scale_pos]
  exact h.trans_eq (by ring)

theorem finiteIndex_triangle (U U' targetSteps : d.T.LimitLattice) (hu : (Place2.fin u).withinBounds R) (hg : 0 ≤ g) :
    d.finiteIndex u g U targetSteps ≤ d.finiteIndex u g U U' + d.finiteIndex u g U' targetSteps := by
  rw [finiteIndex, finiteIndex, finiteIndex, ← add_div]
  exact div_le_div_of_nonneg_right (d.T.limLocalRel_triangle hu (mul_nonneg hg d.scale_pos.le) ..) d.scale_pos.le

theorem supMono (U' : d.T.LimitLattice) (hu : (Place2.fin u).withinBounds R) (hg : 0 ≤ g) (hz : IsAdmissibleExtension R τ z) :
    ∀ U₁ ∈ d.IsFlatAt z, ∀ U₂ ∈ d.IsFlatAt z,
      d.finiteIndex u g (U₁ ⊔ U₂) U' ≤ d.finiteIndex u g U₁ U' + d.finiteIndex u g U₂ U' := by
  rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
  rw [← d.T.class_representative U', ← d.T.class_sup, d.finite_index_weight_level_set hu hg, d.finite_index_weight_level_set hu hg, d.finite_index_weight_level_set hu hg, ← add_div]
  refine div_le_div_of_nonneg_right ?_ d.scale_pos.le
  simpa [(h.sup_inf_and_defect_eq_zero (d.top hz) h').2.2] using h.1.limLocalRel_sup_left_le h'.1 hu (mul_nonneg hg d.scale_pos.le) _

theorem inf_bound (U' : d.T.LimitLattice) (hu : (Place2.fin u).withinBounds R) (hg : 0 ≤ g) (hz : IsAdmissibleExtension R τ z) :
    ∀ U₁ ∈ d.IsFlatAt z, ∀ U₂ ∈ d.IsFlatAt z,
      d.finiteIndex u g U' (U₁ ⊓ U₂) ≤ d.finiteIndex u g U' U₁ + d.finiteIndex u g U' U₂ := by
  rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
  rw [← d.T.class_representative U', ← d.T.class_inf, d.finite_index_weight_level_set hu hg, d.finite_index_weight_level_set hu hg, d.finite_index_weight_level_set hu hg, ← add_div]
  refine div_le_div_of_nonneg_right ?_ d.scale_pos.le
  simpa [(h.sup_inf_and_defect_eq_zero (d.top hz) h').2.2] using h.1.limLocalRel_inf_right_le h'.1 hu (mul_nonneg hg d.scale_pos.le) _

theorem localPairing (s : SignedDigitExpansion R.n → ℝ≥0) (β : ℝ) (hu : (Place2.fin u).withinBounds R) (hd : 0 < (Place2.fin u).depth R)
    (h2 : 2 * (Place2.fin u).depth R < τ 6) (hg : 0 ≤ g) (hz : IsAdmissibleExtension R τ z) (e : z 6 = constantLift u)
    (hs : ∀ b, s b = if SignedDigitExpansion.slot b = 6 then 1 else 0) :
    d.finiteIndex u g (d.val ⟨z, s, 0, β⟩) (d.val ⟨0, s, 0, β - g⟩) ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (d.T.shifted_rel_nonpos_of_nu_eq hu (mul_nonneg hg d.scale_pos.le)
    (finite_valuation_slot_six_eq_zero_family (W := unitHeightEstimateModel d.T d.hn) d.hn d.hτ d.hCoordFamily hz hu hd h2 e hs) (d.T.class_representative _).le
    (by rw [d.T.class_representative, val, sub_mul]; rfl)) d.scale_pos.le

theorem hFiniteEstimate {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ) (g : ι → ℝ)
    (ω : Fin 7 → ℝ≥0) (γ : ℝ) (U K : d.T.LimitLattice)
    (hu : ∀ f, (Place2.fin (u f)).withinBounds R ∧ 0 ≤ g f)
    (hd : Pairwise fun f f' => (Place2.fin (u f)).IsCoprime2 R (.fin (u f')))
    (hz : IsAdmissibleExtension R τ z) (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0)
    (hU : U ∈ d.IsFlatAt z) (hK : K ∈ d.IsFlatAt 0)
    (lo : U ≤ d.val ⟨0, 0, fun β => ω β.slot, 0⟩)
    (hi : (U ⊔ K) ⊓ d.val ⟨0, 0, fun β => ω β.slot, γ⟩ ≤ K) :
    (∑ f, (Place2.fin (u f)).depth R * g f - γ) * rel U K ≤ ∑ f, d.finiteIndex (u f) (g f) U K := by
  obtain ⟨⟨V, rfl, hV⟩, ⟨V', rfl, hV'⟩⟩ := And.intro hU hK
  have i : ∀ s t, (∀ β, s β ≤ t β ∨ z β.slot = 0) → d.point2 z s t = d.point2 0 s t :=
    fun _ _ => d.point_to_model_eq_zero_family hz
  have i0 := i 0 (fun β => ω β.slot) fun _ => .inl bot_le
  have := d.T.hFiniteEstimate (c₀ := 0 * d.s) (c₁ := γ * d.s) (g := fun f => g f * d.s)
    (d.top d.zero_admissible) ((d.degree_eq_gram_filtration d.zero_admissible _ _).trans ((cone_gram_comm _ _).trans (d.gram_pointToModel_pair d.zero_admissible _ _)))
    (d.gram_pointToModel_pair d.zero_admissible _ _).ge (d.upperRay d.zero_admissible _) (i0 ▸ d.upperRay hz _)
    ((congrArg (d.filtration z ⊞ ·) i0).symm.trans ((d.point_to_model_add hz _ 0 0 _).symm.trans ((i _ _ fun β => by
      simpa using (hω β.slot).imp (·.ge) (·.2)).trans (d.point_to_model_add d.zero_admissible _ _ _ _))))
    hV hV' lo hi (fun f => ⟨(hu f).1, mul_nonneg (hu f).2 d.scale_pos.le⟩) hd
  rw [Finset.sum_congr rfl fun f _ => d.finite_index_weight_level_set (hu f).1 (hu f).2 V V', ← Finset.sum_div,
    le_div_iff₀ d.scale_pos]
  convert this using 1
  simp only [← mul_assoc, ← Finset.sum_mul]; ring

theorem tendsto_sigma_div_lambda :
    Tendsto (fun p : ℕ × Nat.Primes => d.σ p / d.T.lam p.1) R.indexedPrimeFilter (𝓝 d.s) := by
  have := ((d.T.tendstoKappa.comp R.tendsto_fst_primesFilter).sqrt)
  refine this.congr fun p => ?_
  simp [σ, Real.sqrt_div', Real.sqrt_sq (Nat.cast_nonneg _)]

theorem exists_lattice_expr_representative {x : LatticeExpression (StageDatum (CoordinateFamily IntegerSequence) R.n)} (hx : x.everyAtom fun a => IsAdmissibleExtension R τ a.y ∧ a.SlotIndex) :
    ∃ V, d.T.weightLevelSet V = x.eval d.val ∧
      d.T.RepresentsReduction V fun p =>
        (x.map (StageDatum.map (upper_companion p.1 _))).eval (stageSubspace (d.T.ζ p) (d.E p) (d.σ p)) := by
  induction x with
  | atom a =>
    obtain ⟨T, e, hT⟩ := d.val_mem_tight a hx.1 hx.2
    exact ⟨T, e, (d.point_to_model_integral_basis_change hx.1 a.s a.t).approx_step_of_continuousAt (d.continuous_val_step hx.1 hx.2).continuousAt hT.1 e
      ((d.tendsto_sigma_div_lambda.const_mul a.β).congr fun _ => (mul_div_assoc ..).symm)⟩
  | sup _ _ h₁ h₂ =>
    obtain ⟨⟨V, e, h⟩, V', e', h'⟩ := And.intro (h₁ hx.1) (h₂ hx.2)
    exact ⟨V ⊔ V', by rw [d.T.class_sup, e, e']; rfl, h.sup2 h'⟩
  | inf _ _ h₁ h₂ =>
    obtain ⟨⟨V, e, h⟩, V', e', h'⟩ := And.intro (h₁ hx.1) (h₂ hx.2)
    exact ⟨V ⊓ V', by rw [d.T.class_inf, e, e']; rfl, h.inf2 h'⟩

theorem tendsto_lam_atTop : Tendsto (fun p : ℕ × Nat.Primes => (d.T.lam p.1 : ℝ)) R.indexedPrimeFilter atTop :=
  tendsto_natCast_atTop_atTop.comp (d.T.tendsto_lambda_atTop.comp (R.tendsto_fst_primesFilter.mono_right R.hU))

theorem hundred_le_lam : Tendsto d.σ R.indexedPrimeFilter atTop :=
  (d.tendsto_sigma_div_lambda.pos_mul_atTop (Real.sqrt_pos.2 d.T.growth) d.tendsto_lam_atTop).congr' <|
    (d.tendsto_lam_atTop.eventually_gt_atTop 0).mono fun _ h => div_mul_cancel₀ _ h.ne'

theorem small (C : ℝ) : ∀ᶠ p in R.indexedPrimeFilter, (C * d.σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ) := by
  have hIndexJ : ∀ᶠ p in R.indexedPrimeFilter, 1 ≤ R.J p.1 :=
    (R.hIndexJ.comp (R.tendsto_fst_primesFilter.mono_right R.hU)).eventually_ge_atTop 1
  filter_upwards [d.tendsto_lam_atTop.eventually_ge_atTop (max (|C| * (d.s + 1)) 1), hIndexJ,
    R.eventually_mem_primeWindow.comap _,
    R.tendsto_fst_primesFilter.eventually (d.T.eventualGrowthBound.filter_mono R.hU),
    d.tendsto_sigma_div_lambda.eventually (gt_mem_nhds (lt_add_one d.s))] with p h0 hIndexJ hp hl hσ
  have l1 : 1 ≤ (d.T.lam p.1 : ℝ) := le_of_max_le_right h0
  have hSigmaNonneg : 0 ≤ d.σ p := Real.sqrt_nonneg _
  have hs : d.σ p ≤ (d.s + 1) * d.T.lam p.1 := (div_le_iff₀ (by linarith)).1 hσ.le
  calc (C * d.σ p) ^ 3 ≤ (|C| * d.σ p) ^ 3 :=
        (le_abs_self _).trans_eq (by rw [abs_pow, abs_mul, abs_of_nonneg hSigmaNonneg])
    _ ≤ ((d.T.lam p.1 : ℝ) * d.T.lam p.1) ^ 3 :=
        pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hSigmaNonneg)
        ((mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans (by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_of_max_le_left h0) (by positivity))) 3
    _ ≤ (d.T.lam p.1 : ℝ) ^ 20 := by
      rw [← pow_two, ← pow_mul]; exact pow_le_pow_right₀ l1 (by norm_num)
    _ ≤ (R.J p.1 ^ (20⁻¹ : ℝ)) ^ 20 := by rw [← one_div]; gcongr
    _ = R.J p.1 := Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
    _ ≤ R.J p.1 ^ 10 := le_self_pow₀ hIndexJ (by norm_num)
    _ ≤ _ := (R.mem_coefficient_window_iff hp hIndexJ).2.1

theorem ex :
    ∀ᶠ p in R.indexedPrimeFilter, X p.2 (d.T.A.res p.2) R.n (d.T.ζ p) (d.σ p ^ 2) ∧
      Uniform2 fun ω α => d.E p α ω := by
  filter_upwards [d.S.exact, d.hat.1,
    R.tendsto_fst_primesFilter.eventually (d.T.tendstoKappa.eventually (lt_mem_nhds d.T.growth)),
    d.tendsto_lam_atTop.eventually_gt_atTop 0] with p h e k l
  rw [σ, Real.sq_sqrt ((div_pos_iff_of_pos_right (by positivity)).1 k).le]
  exact ⟨h, e⟩

def shearedGrading : LatticeModel X R τ where
  𝔏 := d.T.LimitLattice
  val := d.val
  Tight := d.IsFlatAt
  finiteIndex := d.finiteIndex
  val_inv _ _ _ _ hy h := by simp only [val, d.point_to_model_eq_zero_family hy fun β => .inl (h β)]
  corner := d.gridCorner
  val_mem_tight := d.val_mem_tight
  supMemTight _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.class_sup _ _, (h.sup_inf_and_defect_eq_zero (d.top hz) h').1⟩
  infMemTight _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.class_inf _ _, (h.sup_inf_and_defect_eq_zero (d.top hz) h').2.1⟩
  tight_zero := d.tight_zero
  rel_bound _ _ := d.rel_bound
  finiteIndex_triangle _ _ := d.finiteIndex_triangle
  supMono _ _ _ := d.supMono
  inf_bound _ _ _ := d.inf_bound
  con _ _ _ := d.localPairing
  hFiniteEstimate u g _ ω γ U K hu hd hz hω _ _ := d.hFiniteEstimate u g ω γ U K hu hd hz hω
  W := d.T.A.res
  ζ := d.T.ζ
  σ := d.σ
  E := d.E
  ex := d.ex
  hundred_le_lam := d.hundred_le_lam
  small := d.small
  red _ _ hx hx' := by
    obtain ⟨V, hV, h⟩ := d.exists_lattice_expr_representative hx
    obtain ⟨V', hV', h'⟩ := d.exists_lattice_expr_representative hx'
    exact hV ▸ hV' ▸ h.tendsto_rel h'

end Data2

theorem witt_geometry_of_adapted_places {X : ExponentVector} (h : ∀ R : GrowthScale, 0 < R.n → Nonempty (IsAdapted2 X R)) :
    ModelsExist X := by
  intro R τ hn hτ
  have hτ' l : 0 < τ l ∧ τ l < 2 := ⟨(hτ l).1, (hτ l).2.1⟩
  obtain ⟨Z, hZ⟩ := exists_joint_box_law R hτ'
  obtain ⟨E, hE⟩ := R.exists_residue_witness hZ.1 hZ.prime_power_equidistribution
  exact ⟨(Data2.mk (h R hn).some hn hτ' Z hZ E hE).shearedGrading⟩

end AuxiliaryTheory.CoordinateModels
