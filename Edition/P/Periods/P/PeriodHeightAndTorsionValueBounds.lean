/- Reading edition
Use height transfer and bounded periods to obtain effective trace duality and a
bound for equivariant polarizations. After rescaling, the torsion values have a
common field of definition and satisfy uniform bounds.
-/

import P.Periods.E.EffectivePolarizedMatrixEstimates

namespace PeriodLatticeRealization.Witnesses

section
open Transcendence.K Matrix Module Height

theorem exists_computable_log_height_bound : ∀ (g h k M n : ℕ) (L : Type) [Field L] [NumberField L]
    (z : AlgebraicThetaPoint g M L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k + M ≤ n → k ≠ 0 → M ≠ 0 → finrank ℚ L ≤ n → CellAssignment W →
      HasBoundedThetaHeight n W → HasPolarizedPeriodMaps z.Ω W k → logHeight z.y ≤ heightBound15 n := by
  unfold heightBound15
  rintro g h k M n L _ _ z W hn k₀ hM hL hW ⟨L', _, i', w, κ, e, -, hw⟩ s
  obtain ⟨r, hr, c, c₀, hc⟩ := s.exists_proportional_theta_vectors k₀ hM z.siegelProof hW
  obtain ⟨μ, μ₀, hμ⟩ := z.hMatchesClass
  have M₀ : 2 * M * k * k ≠ 0 := by positivity
  have two : 2 ∣ 2 * M * k * k := ⟨M * k * k, by ring⟩
  have ne : κ • (i' ∘ w) ≠ 0 := fun q => theta_values_ne_zero_of_even hW (M := 8) (by decide) (by decide) (funext fun b => by
    rw [theta_level_eight_eq_phase_mul_constant hW, e, q, Pi.zero_apply, mul_zero])
  have hLeftNe := left_ne_zero_of_smul ne
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  have key := logHeight_ratio_bound_of_theta_relations (δ := LayeredIndex (Fin h) 2) (ε := LayeredIndex (Fin g) (2 * k)) z.i i' (y := z.y) (w := w)
    (fun q => ne (by ext; simp [q])) (θ := κ⁻¹ • thetaNullValue (2 * M * k * k) W)
    (smul_ne_zero (inv_ne_zero hLeftNe) (theta_values_ne_zero_of_even hW (even_iff_two_dvd.2 two) M₀)) (m := 2 ^ h) (n := r)
    (by positivity) (c := κ⁻¹ ^ r * (c * μ)) (by positivity) (fun b => by
      obtain ⟨u, s, t, hu, q⟩ := exists_quartic_theta_relation hW M₀ two b
      refine ⟨u, s, t, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, e, Function.comp_apply] at q ⊢
      rw [mul_pow, mul_left_comm, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by field_simp) fun b => by
      obtain ⟨u, s, hu, q⟩ := hc b
      refine ⟨u, s, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, hμ, Function.comp_apply, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] at q ⊢
      rw [mul_assoc, mul_assoc, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => mul_left_comm ..
  have low : logHeight w / finrank ℚ L' ≤ n :=
    (div_le_self (logHeight_nonneg w) (Nat.one_le_cast.2 finrank_pos)).trans
      ((Real.log_le_self (mulHeight_pos w).le).trans hw)
  have card (a m b : ℕ) (ha : a ≤ n) (hm : m ≤ b) (hb : 0 < b) : Fintype.card (LayeredIndex (Fin a) m) ≤ b ^ n * b ^ n := by
    have := (Nat.pow_le_pow_left hm a).trans (Nat.pow_le_pow_right hb ha)
    simpa using Nat.mul_le_mul this this
  have := logHeight_nonneg w
  rw [div_le_iff₀' (Nat.cast_pos.2 finrank_pos)] at key
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul n, Nat.cast_add]
  refine key.trans ?_
  gcongr
  exacts [card _ _ _ (by omega) (by omega) (by omega), by omega, card _ _ _ (by omega) le_rfl two_pos]

theorem effective_theta_height_transfer : ∀ (g h k n : ℕ) (L : AbelianVarietyGalois.ComplexSubfield) [NumberField L]
    (z : AlgebraicThetaPoint g 8 L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k ≤ n → k ≠ 0 → finrank ℚ L ≤ n → CellAssignment W →
    HasBoundedThetaHeight n W → HasPolarizedPeriodMaps z.Ω W k → HasBoundedThetaHeight (thetaLocusComplexityBound n) z.Ω := by
  have bound := exists_computable_log_height_bound
  unfold thetaLocusComplexityBound
  generalize heightBound15 = H at bound ⊢
  rintro g h k n L _ z W hn k₀ hL hW ⟨L', _, i', w, κ, e, d, hw⟩ s
  exact z.bounded_theta_height_of_log_height (by decide) dvd_rfl (hL.trans le_add_self) ((bound g h k 8 (n + 8) L z W (by omega) k₀ (by decide)
    (hL.trans le_self_add) hW ⟨L', ‹_›, i', w, κ, e, d.trans le_self_add, hw.trans (Nat.cast_le.2 le_self_add)⟩
      s).trans (Nat.cast_le.2 le_self_add))

end

variable {β n S : ℕ}

open Matrix in
def GeneratedByShort (β n S : ℕ) : Prop := ForBoundedPeriodLattices β n fun {g} Λ => ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
  IsSiegelLatticeEmbedding Λ Ω ∧ HasBoundedThetaHeight S Ω ∧ IsComplexStructure (periodMatrix Ω) j ∧ GeneratedBySmallTrace j (-J _ ℤ) S

section
open Matrix NumberField Module FieldOfDefinitionBounds AbelianVarietyArithmetic diagonalEqualizer diagonalEqualizer.stepFiber Jacobian2

theorem isPolarizedBound_of_level {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : UniformThetaHeightBound M C) (level : ∀ g, twiceFactorialPeriodBound g ∣ M g) {E : ℕ}
    (p : aggregateLevelHeightBound M C β ≤ E) : GeneratedByShort β n (searchBound β n E) := by
  have s {f : ℕ → ℕ} {i k : ℕ} (o : i ≤ k) : f i ≤ ∑ i ∈ .range (k + 1), f i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 o)
  have hm := fun g (o : g ≤ 32 * β) => s (f := M) o
  simp only [aggregateLevelHeightBound, searchBound] at p ⊢
  generalize ∑ g ∈ .range (32 * β + 1), M g = m at hm p
  generalize hD : torsionFieldDegreeBound (levelThirtyTwoDegreeBound β + m) = D at p
  have q := fun g (o : g ≤ 32 * β) => ((s o).trans le_add_self).trans p
  have hc := fun g o d (o' : d ≤ D) => ((s o').trans le_add_self).trans (q g o)
  have he := fun g o => le_self_add.trans (q g o)
  have hE : D ≤ E := le_self_add.trans p
  have τ : selfPowerBound D ≤ selfPowerBound E := by
    have : D ^ D ≤ E ^ E := E.eq_zero_or_pos.elim (fun o => by rw [o, show D = 0 by omega])
      fun o => (Nat.pow_le_pow_left hE _).trans (Nat.pow_le_pow_right o hE)
    unfold selfPowerBound
    generalize D ^ D = u, E ^ E = v at this ⊢
    gcongr
  generalize y : selfPowerBound E * _ = Y
  clear p
  intro K _ A σ U t u hb hA hK good x
  have g₁ : 8 * AbelianVarietyGalois.dim A ≤ 32 * β := by omega
  have g₄ : 8 * AbelianVarietyGalois.dim A * 4 ≤ 32 * β := by omega
  obtain ⟨Ω, factor, own, k⟩ := exists_period_data_with_field_bounds β n K A σ U t u hb hA hK good x
  obtain ⟨j, remaining_condition, pr⟩ := exists_polarized_complex_structure factor.1
  refine ⟨Ω, j, factor, ?_, remaining_condition, ?_⟩
  · obtain ⟨M₀, hNormOne10, θ⟩ := h (8 * AbelianVarietyGalois.dim A)
    obtain ⟨L, _, z, rfl, deg, additional_joint_input_proof⟩ := own _ (levelThirtyTwoDegreeBound β + m) M₀ hNormOne10
      (le_add_right (le_add_left (by omega))) (le_add_left (hm _ g₁))
    rw [hD] at deg additional_joint_input_proof
    have le : n ≤ torsionLevelBound β n := le_add_right le_add_self
    exact (z.bounded_theta_height_of_log_height M₀ hNormOne10 (le_add_left (deg.trans hE)) (θ.logHeight_le_of_integral_bounded z (hc _ g₁ _ deg)
      (additional_joint_input_proof.trans (Nat.cast_le.2 (by rw [← y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, hNormOne10, θ⟩ := h (8 * AbelianVarietyGalois.dim A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (exists_bounded_theta_coordinate_field (b := levelThirtyTwoDegreeBound β + m) M₀ hNormOne10 le_self_add
    (le_add_left (hm _ g₄)))
  refine (generatedBySmallTrace_of_finite _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr
    (remaining_condition.power2.polarization_bound_of_theta_heights (H := 3 ^ (E * (1 + Y) + E)) M₀ hNormOne10 (level _) (le_add_right ?_)
      fun V ⟨hV, N, hN, localShiftPoint⟩ => ?_)).mono le_self_add
  · rw [thetaHeightPigeonholeBound, ← boundedListsTotalLength]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (he _ g₄))
  obtain ⟨L, _, z, rfl, deg, additional_joint_input_proof⟩ := p V ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hV fun z => by
      rw [localShiftPoint, ← mem_fourfold_period_lattice_iff, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  rw [hD] at deg additional_joint_input_proof
  exact ⟨L, ‹_›, z, rfl, (le_add_left (deg.trans hE)).trans (Nat.lt_pow_self (by decide)).le,
    mul_height_le_three_pow_of_log_height (θ.logHeight_le_of_integral_bounded z (hc _ g₄ _ deg)
      (additional_joint_input_proof.trans (Nat.cast_le.2 (by rw [← y]; gcongr))))⟩

theorem GeneratedByShort.auxiliary_bound_of_effective_height (s : GeneratedByShort β n S) (k : ℕ) :
    ForBoundedPeriodLattices β n fun Λ => ∀ Ω, IsPeriodLatticeCommensurable Λ Ω k.factorial → HasBoundedThetaHeight (compositeThetaBound β S k) Ω := by
  obtain ⟨f, q⟩ := And.intro effective_polarized_period_comparison effective_theta_height_transfer
  unfold compositeThetaBound
  generalize adjustedCurvePointCountBound = F, thetaLocusComplexityBound = Q at f q ⊢
  intro K _ A σ U t u hb hA hK good x Ω ⟨hBase, N, hN, ker, exp⟩
  obtain ⟨W, j, factor, low, remaining_condition, span⟩ := s K A σ U t u hb hA hK good x
  have inside := f _ _ (S + 16 * β + k) _ W j Ω (by omega) factor remaining_condition (span.mono (by omega))
    ⟨hBase, N, hN, ker, fun v hv => by
      obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left k (S + 16 * β))
      rw [ha, mul_nsmul]
      exact nsmul_mem (exp v hv) a⟩
  have k₀ := k.factorial_ne_zero
  obtain ⟨T, out, -⟩ := exists_effective_form K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := period_data_of_normalized_exp (A := model5 A) (g := AbelianVarietyGalois.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ hBase hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := exists_bounded_field_of_residues (n := β + 8 + k.factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.toLevelStructure k₀ r)
    (by omega) k₀ le_add_self fun _ => B.hasCompatibleGaloisLift k₀ r
  exact eq ▸ q _ _ _ _ L z W (le_add_left (by omega)) (Nat.factorial_ne_zero _)
    (le_add_right (le_add_right (le_add_right deg))) factor.1 (low.mono (le_add_right le_add_self)) (eq.symm ▸ inside)

end

section
open Matrix AbelianVarietyGalois
open private IsPrincipalPolarization.hasTraceDuality_transfer IsSiegelLatticeEmbedding.hasTraceDuality_transfer IsogenousToSiegelLattice.exists_polarization_sq_exponent from P.Periods.T.TraceDualityAndPolarizationTransfer

theorem GeneratedByShort.trace_duality_and_polarization (s : GeneratedByShort β n S) {t : ℕ} (ht : S + 16 * β ≤ t) : HoldsForBoundedFields β n fun F =>
    HasTraceDuality F.complex (sumOfFactorialBounds t).factorial ∧
      ∃ E, IsPolarizationForm F.complex E (sumOfFactorialBounds t).factorial := by
  unfold sumOfFactorialBounds
  intro K _ A e g F hb hd hK good
  have dim := F.dim_eq
  subst dim
  obtain ⟨Ω, j, fac, -, remaining_condition, span⟩ := s K A _ _ _ _ hb hd hK good F.uniformization2
  obtain ⟨j', hOmegaEq13, pr⟩ := exists_polarized_complex_structure fac.1
  obtain rfl : j = j' := remaining_condition.real_matrix_eq_of_mul_eq (remaining_condition.1.trans hOmegaEq13.1.symm)
  have card : Fintype.card (Fin (8 * AbelianVarietyGalois.dim A) ⊕ Fin (8 * AbelianVarietyGalois.dim A)) ≤ t := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  replace span : GeneratedBySmallTrace j (-J _ ℤ) t := fun T hT => (span T hT).imp fun _ h =>
    ⟨h.1, AddSubgroup.closure_mono (fun _ => And.imp_right (·.trans (Nat.cast_le.2 (by omega)))) h.2⟩
  exact ⟨(IsSiegelLatticeEmbedding.hasTraceDuality_transfer fac F.periodLattice4 F.kernel remaining_condition (IsPrincipalPolarization.hasTraceDuality_transfer pr card span)).of_dvd3
    (Nat.factorial_dvd_factorial (Nat.le_add_right _ _)), (IsogenousToSiegelLattice.exists_polarization_sq_exponent
      (fac.exists_bounded_period_realization remaining_condition (Nat.factorial_ne_zero _) (idempotent_bounded _ j _ _ card pr span))
      (Nat.factorial_ne_zero _) F.periodLattice4 F.kernel).imp
      fun E h => h.of_dvd3 (Nat.dvd_factorial (by positivity) (Nat.le_add_left _ _))⟩

theorem GeneratedByShort.exists_polarization2 (s : GeneratedByShort β n S) : HoldsForBoundedFields β n fun F => ∀ χ, IsCyclotomicCharacter χ →
    ∃ P, IsPolarizationForm F.complex P (dimensionAdjustedFactorialBound β S).factorial ∧ ∀ s, ScalesPolarization (F.law s) (χ s) P P := by
  intro K _ A e g F hb hg hK good χ hχ
  obtain ⟨hd, E, hE⟩ := s.trace_duality_and_polarization le_rfl K A e g F hb hg hK good
  unfold dimensionAdjustedFactorialBound
  generalize sumOfFactorialBounds _ = H at hd hE ⊢
  have hdvd : H.factorial ∣ (H + 2 * β).factorial := Nat.factorial_dvd_factorial (Nat.le_add_right _ _)
  exact exists_bounded_equivariant_pol _ _ F.complex F.law χ E _ (by simp; omega) (hd.of_dvd3 hdvd) (hE.of_dvd3 hdvd)
    (polarized_period_galois_compat K A e g F χ hχ E _ hE) fun s a ha => (galois_descent_of_period_matrices K A A e g F F a ha).1 s

end

open FieldOfDefinitionBounds AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix Module diagonalEqualizer diagonalEqualizer.stepFiber NumberField Height

theorem GeneratedByShort.exists_bounded_split_torsion_values (s : GeneratedByShort β n S) (t : ℕ) : HoldsForBoundedFields β n fun {_ _ _ g} F =>
    ∀ k M (X : ThetaCoverData g k _ _), M ≠ 0 → M ≤ t → 16 * k ∣ M → F.IsUniformizedBy X → ∃ c ω : ℂ, c ≠ 0 ∧
      X.IsAdmissible15 M (enumerationBound2 β n S t) ω ∧ ∀ b, X.AlgebraicBounded M (enumerationBound2 β n S t) (c • X.val_translate b) ∧
        ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, X.map (M • x) = 0 → σ (c * X.val_translate b x) = c * X.val_translate b x := by
  obtain ⟨h, q⟩ := And.intro (s.auxiliary_bound_of_effective_height t) exists_computable_log_height_bound
  simp only [enumerationBound2]
  generalize compositeThetaBound β S t = H, heightBound15 = Q at h q ⊢
  generalize hD : (((16 * t) ^ 2) ^ (2 * β)).factorial * β + (16 * t) ^ 2 = D
  generalize b : D + _ + _ + (H + _) = B
  clear s
  intro K _ A e g F hb hg hK good k M X M₀ hM0 d c
  obtain ⟨L', _, hFirstCurve, hSecondCurve, fix⟩ := F.exists_bounded_field_of_torsion_fixed c (N := (16 * M) ^ 2) (D := D) (by positivity) hb hg
    (by rw [← hD]; gcongr) hK good
  obtain rfl := F.dim_eq
  obtain ⟨N, hN, map⟩ := c.1
  have kt : k ≤ t := (Nat.le_of_dvd M₀.bot_lt ((dvd_mul_left _ _).trans d)).trans hM0
  have hNormOne10 : 8 ∣ M := .trans (.mul_right (by decide) _) d
  have hOmegaEq13 (m : symplecticIndex (AbelianVarietyGalois.dim A) → ℤ) :
      remaining_condition X.Ω (localShiftPoint (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    simp [fromCols_mulVec, Transcendence.K.remaining_condition]
    rfl
  have ker (z) (o : F.exp (N *ᵥ z) = 0) :
      ∃ m : symplecticIndex (AbelianVarietyGalois.dim A) → ℤ, z = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    obtain ⟨P, hP⟩ := X.siegelProof.exists_differential_equiv_rat
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, (congrFun hP _).trans (hOmegaEq13 (Sum.elim l.1 l.2))⟩
  have exp (m : symplecticIndex (AbelianVarietyGalois.dim A) → ℤ) : k • F.exp (N *ᵥ fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0 := by
    rw [← hOmegaEq13, ← map, ← map_nsmul, X.exponent]
  have low := h K A _ _ _ _ hb hg hK good F.uniformization2 X.Ω ⟨X.siegelProof, N, hN, fun z o => (ker z o).imp fun _ => Eq.symm, by
    rintro _ ⟨m, rfl⟩
    obtain ⟨a, ha⟩ := Nat.dvd_factorial X.ne_zero.bot_lt kt
    rw [ha, mul_nsmul]
    exact nsmul_mem (show _ ∈ F.exp.ker from (F.exp.map_nsmul _ _).trans (exp m)) a⟩
  obtain ⟨_, out, size⟩ := exists_effective_form K n
  obtain ⟨e', ε, _, _, Y, ρ, hRho, eq', -, r⟩ := period_data_of_normalized_exp (A := model5 A) (g := AbelianVarietyGalois.dim A) (u := F.exp) rfl
    ⟨F.uniformization2.1, F.uniformization2.2, F.uniformization2.3, F.uniformization2.4⟩ X.siegelProof hN X.ne_zero ker exp
  obtain ⟨L, _, z, eq, deg, additional_joint_input_proof⟩ := exists_bounded_field_of_residues (n := β + t) (le_add_right hb) (le_add_right hg) M₀
    (le_add_left hM0) hNormOne10 (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (hRho.toLevelStructure X.ne_zero r)
    (by omega) X.ne_zero (le_add_left kt) fun _ => hRho.hasCompatibleGaloisLift X.ne_zero r
  replace additional_joint_input_proof := natAbs_le_three_pow_of_log_bound hK size additional_joint_input_proof
  replace eq := eq.trans eq'
  have hFinMod := eq' ▸ Y.hFinMod
  generalize 3 ^ (selfPowerBound D * _) = x₁, 3 ^ (selfPowerBound _ * _) = x₂, torsionFieldDegreeBound _ = x₃ at b deg additional_joint_input_proof hSecondCurve
  have hL : finrank ℚ L ≤ B := deg.trans (by omega)
  have ht := q _ _ 1 M B L z _ (by omega) one_ne_zero M₀ hL z.siegelProof (eq ▸ low.mono (by omega)) (period_comparison_refl _)
  obtain ⟨ω, l₁, o₁, f₁⟩ := exists_bounded_field_separator z.i hL (additional_joint_input_proof.trans (by omega))
  obtain ⟨ω', l₂, o₂, f₂⟩ := exists_bounded_field_separator (B := B) (e.comp (algebraMap L' AlgNumbers)) (hFirstCurve.trans (by omega))
    (hSecondCurve.trans (by omega))
  obtain ⟨s, hs, o, f⟩ := exists_bounded_orbit_separator o₁ o₂
  obtain ⟨b₀, n₀⟩ := Function.ne_iff.1 (theta_values_ne_zero_of_even X.siegelProof (even_iff_two_dvd.2 (.trans (by decide) hNormOne10)) M₀)
  have val := fun a x => X.exists_normalized_translate_height_le M₀ d z eq b₀ a (x := x)
  refine ⟨(thetaNullValue M X.Ω b₀)⁻¹, ω + s * ω', inv_ne_zero n₀, ⟨(l₁.add ((height_bound_nat_cast s).mul l₂)).mono ?_,
    (Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans (o.trans (Nat.cast_le.2 (by omega))),
    fun σ u => fix σ (f₂ _ (f _ u).2)⟩, fun a => ⟨⟨fun m x m₀ hx => ?_, fun x hx => ?_⟩, fun σ u x hx => ?_⟩⟩
  · exact_mod_cast (by omega)
  · exact X.isAlgebraic_translate_div_thetaNull M₀ d hFinMod n₀ a m₀ hx
  · obtain ⟨y, v, l⟩ := val a x hx
    exact ⟨L, _, _, z.i, y, v.symm, (l.trans ht).trans ((Nat.cast_le.2 le_add_self).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 finrank_pos)))⟩
  · obtain ⟨y, v, -⟩ := val a x hx
    rw [v, f₁ σ (f σ u).1]

end PeriodLatticeRealization.Witnesses
