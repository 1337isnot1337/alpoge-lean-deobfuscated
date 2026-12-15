/- Reading edition
Constructs enlarged and fixed period data over number fields with bounded degree and
discriminant and derives a logarithmic height estimate from a level height bound.
-/

import P.ExplicitBounds.T.ThetaCoordinatesSeparateTorsion
import P.Periods.P.PolarizedPeriodMapsAndThetaProducts
import P.Periods.B.BoundedPeriodKernelPredicate
import P.Periods.S.SymplecticPeriodNormalForm
import P.Periods.T.ThetaHeightBoundsAndLatticeRealization
import P.ExplicitBounds.E.EightfoldPeriodAndHeightTransfer

section

open ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.EffectiveBounds ArithBounds.FieldOfDefinitionBounds
namespace PeriodLatticeRealization

open Matrix NumberField Module

theorem period_comparison_refl {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) : HasPolarizedPeriodMaps Ω Ω 1 :=
  ⟨1, le_rfl, fun _ => 1, fun _ => 1, fun _ => by simp, by simp⟩

end PeriodLatticeRealization

end

section

open ArithBounds ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.EffectiveBounds ArithBounds.importedTwoVarietyStatement ArithBounds.CoordinateBoundParameters
    ArithBounds.FieldOfDefinitionBounds
namespace PeriodLatticeRealization

theorem HasBoundedThetaHeight.mono {g H H' : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : HasBoundedThetaHeight H Ω) (le : H ≤ H') :
    HasBoundedThetaHeight H' Ω :=
  have ⟨L, _, i, y, κ, e, d, k⟩ := h
  ⟨L, ‹_›, i, y, κ, e, d.trans le, k.trans (Nat.cast_le.2 le)⟩

section
open Matrix Module NumberField

theorem exists_lattice_of_torsion_fixity {K L : AlgebraicIntermediateField} [NumberField K] [NumberField L] {e ε g D n}
    (Y : AlgebraicThetaModel K e ε (Fin g)) (le : K ≤ L)
    (fix : ∀ γ : absoluteFixingGroup L, FixesTorsion2 Y.Φ (restrict2 le γ) 32) (hL : finrank ℚ L ≤ n ∧
      (discr L).natAbs ≤ n) (hg : g ≤ D)
    (hD : finrank ℚ L ≤ D)
    (exists_poly_derivation_extends : ∀ (w : IndexSet L) (E : PadicEmbeddingAbove w) (γ : absoluteFixingGroup L), n < E.p →
      IsResiduePowerAction E.e 1 γ.1 → ∀ m, ¬ E.p ∣ m →
      FixesTorsion2 Y.Φ (restrict2 le γ) m) {P : ∀ {g}, AddSubgroup (Fin g → ℂ) →
        Prop} (hP : ForBoundedPeriodLattices D n P) :
    ∃ Λ, P Λ ∧ ComplexLinearlyEquivalent Λ (periodLattice3 Y.Ω) := by
  obtain ⟨B, c, v, ρ, b₁, -, inj, b₂, b₃⟩ :=
    LevelBounds.exists_level_four_theta_model (Φ := Y.Φ.comp (restrict2 le)) Y.hFinMod fun γ a _ o => by
    obtain ⟨c, q⟩ := HasJacobianPowerIdentity.galois_theta_four_proportional Y (fix γ) o
    obtain ⟨s, -, hs⟩ := LevelBounds.holomorphic_theta_four_proportional Y.hFinMod a
    refine ⟨c, fun c0 =>
      (LevelBounds.theta_parametrization_of_theta_data Y.hFinMod).ne _ (hs.trans (smul_eq_zero_of_right _ (funext fun b =>
        ?_))), funext q⟩
    have := q b
    rw [c0, zero_mul, map_eq_zero] at this
    exact (congrArg e this).trans e.map_zero
  obtain rfl : dimension2 B = g :=
    (b₁.dimension_eq_complex_finrank (LevelBounds.theta_parametrization_of_theta_data Y.hFinMod)).trans (by simp)
  obtain ⟨a⟩ := uniformization_chart_exists L B
  obtain ⟨r, hr⟩ := a.exp (e.comp (algebraMap L RationalAlgebraicClosure))
  obtain ⟨T, hT⟩ := b₁.exists_linear_equiv_from_exp (LevelBounds.theta_parametrization_of_theta_data Y.hFinMod) hr
  refine ⟨r.ker, hP L ⟨B.X, B.grp, B.proper, B.integral⟩ _ a.U a.t r hD hg hL (fun w E lt γ ⟨F,
    h⟩ m R o y => ?_)
    ⟨hr.1, hr.2, hr.3, hr.4⟩, T.toLinearEquiv, fun y => ?_⟩
  · let F' : PadicEmbeddingAbove w := ⟨F.p, F.e, F.above⟩
    have nd : ¬ F.p ∣ m := fun c => o ((F'.factor_membership_iff_prime_dvd _).2 (Int.natCast_dvd_natCast.2 c))
    have eq : F.p = E.p :=
      (Nat.prime_dvd_prime_iff_eq F.prime.out E.prime.out).1 (Int.natCast_dvd_natCast.1
      ((F'.factor_membership_iff_prime_dvd _).1 ((PadicEmbeddingAbove.factor_membership_iff_prime_dvd ⟨E.p, E.e, E.above⟩ _).2 dvd_rfl)))
    obtain ⟨s, hs⟩ :=
      b₂ R (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, Nat.pos_of_ne_zero fun c => nd (c ▸ dvd_zero _),
      y⟩)
    subst hs
    refine (b₃ γ s).symm.trans (congrArg ρ (exists_poly_derivation_extends w F' γ (lt.trans_eq eq.symm) h _ nd s (inj ?_)))
    rw [map_nsmul, map_zero]
    exact y
  rw [AddMonoidHom.mem_ker, hT, ← AddMonoidHom.mem_ker, b₁.ker]
  exact ⟨fun ⟨m, o⟩ => ⟨(m ∘ .inl, m ∘ .inr), .trans (by
    simp [fromCols_mulVec, periodMap]; rfl) o⟩,
    fun ⟨m, o⟩ => ⟨Sum.elim m.1 m.2, .trans (by simp [fromCols_mulVec, periodMap]; rfl) o⟩⟩

theorem exists_period_data_with_field_bounds (b n : ℕ) : ForBoundedPeriodLattices b n fun {g} Λ => ∃ Ω : Matrix (Fin (8 * g)) _ ℂ,
    IsSiegelLatticeEmbedding Λ Ω ∧
    (∀ M c, M ≠ 0 → 8 ∣ M → b ≤ c → M ≤ c →
      ∃ (L : AlgebraicIntermediateField) (_ : NumberField L) (z : AlgebraicThetaPoint (8 * g) M L), z.Ω = Ω ∧
      finrank ℚ L ≤ FieldOfDefinitionBounds.extensionDegreeBound c ∧
        Real.log |(discr L : ℝ)| ≤ (FieldOfDefinitionBounds.discrExponentBound (FieldOfDefinitionBounds.extensionDegreeBound c) *
          (n * n.factorial + n + 1) : ℕ)) ∧
    ∀ P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop, ForBoundedPeriodLattices (levelThirtyTwoDegreeBound b) (degreeTowerHeightBound b n) P →
      ∃ Λ', P Λ' ∧ ComplexLinearlyEquivalent Λ' (periodLattice3 (fourfoldBlockDiagonal Ω)) := by
  intro K _ A σ U t u hb hA hK good x
  obtain ⟨e, rfl⟩ : ∃ e : RationalAlgebraicClosure →+* ℂ, e.comp (algebraMap K RationalAlgebraicClosure) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ RationalAlgebraicClosure := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K RationalAlgebraicClosure := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : RationalAlgebraicClosure →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := HasJacobianPowerIdentity.exists_algebraic_exp_pi_i_lift e
  obtain ⟨_, _, X, π, k⟩ :=
    LevelBounds.exists_compatible_torsion_model (g := dimension6 A) (LevelBounds.toVariety4 A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, hmLeZ, hSqLeZ, hTwoPowLe5⟩ :=
    LevelBounds.exists_split_eightfold_period_family (n := Fin (8 * dimension6 A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, Q, p₁, p₂, p₃⟩ :=
    LevelBounds.period_realization_of_split_maps k z.sg z₂ z₃ hSqLeZ hmLeZ hTwoPowLe5 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  have : DiscreteTopology u.ker :=
    (uniformization_kernel_is_lattice K (LevelBounds.toVariety4 A) U t _ u ⟨x.1, x.2, x.3, x.4⟩).1
  have left_independent_input_proof : Countable u.ker := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  have exists_complement_lift : Q * N = 1 := mul_eq_one_of_sub_mem_countable (Λ := u.ker) left_independent_input_proof fun v =>
    (u.map_sub _ _).trans (sub_eq_zero.2 (p₁ v))
  refine ⟨W, ⟨z.sg, N, Q, exists_complement_lift, fun _ ⟨m, o⟩ => o ▸ p₂ m,
    fun v => (p₃ v).trans (exists_congr fun _ => eq_comm)⟩, fun M c M₀ hAuxBound hc hM => ?_, fun P hP =>
      ?_⟩
  · obtain ⟨S, out, size⟩ := exists_coprime_block_fixed_points K n
    obtain ⟨L, _, y, e, deg, additional_joint_input_proof⟩ :=
      level_bounds_of_period_model_transport (hb.trans hc) (hA.trans hc) M₀ hM hAuxBound
      (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) z (by omega) one_ne_zero (by
        omega)
      fun γ a b => z₁ γ ⟨b, a⟩
    exact ⟨L, inferInstance, y, e, deg, additional_joint_input_proof.trans (discr_degree_bound hK size).2⟩
  obtain ⟨φ', z', ignoreExtra⟩ := exists_fourfold_level_extension z
  have hBase4 : ε (1 / 8) ^ 16 = 1 := e.injective (by
    rw [map_pow, hε, map_one, expPiI, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, hSecondRow, hFixOne⟩ := FieldOfDefinitionBounds.exists_bounded_extension_root_of_unity (K := K) (by norm_num) hBase4
  have hAuxBound : (8 : ℕ) ≠ 0 := by norm_num
  have h32 : (32 : ℕ) ≠ 0 := by norm_num
  have fin := finite_geometric_torsion2 geometric_division_and_torsion
    (LevelBounds.toVariety4 A) hAuxBound
  obtain ⟨K₂, _, le₂, logGap, hFixTwo⟩ := FieldOfDefinitionBounds.exists_torsion_field_of_bounded_degree
    ((DistribMulAction.toAddMonoidEnd (absoluteFixingGroup K) (AlgebraicPoints2 (LevelBounds.toVariety4 A))).comp
      (restrict2 le₁)) fin
    ((geometric_division_and_torsion _ (LevelBounds.toVariety4 A) _ hAuxBound).2.le.trans
      (Nat.pow_le_pow_right hAuxBound.bot_lt (Nat.mul_le_mul_left 2 hA)))
    ((exists_finite_fixer_of_finite_set fin).imp fun S k γ => k (restrict2 le₁ γ))
  obtain ⟨Y, hOmegaPos, hY⟩ := exists_model_preserving_torsion_fixing z' (le₁.trans le₂) fun γ =>
    ignoreExtra _ (z₁ _ ⟨(hFixTwo (restrict2 le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩)
  obtain ⟨L, _, hScaleBound2, hLSpec2, hFixThree⟩ :=
    FieldOfDefinitionBounds.exists_torsion_field_of_bounded_degree Y.Φ (torsion_finite_and_ncard_le h32).1
    ((torsion_finite_and_ncard_le h32).2.trans
    (Nat.pow_le_pow_right h32.bot_lt (show _ ≤ 2 * (32 * b) by omega))) (Y.mollify.cont _ h32)
  have deg : finrank ℚ L ≤ levelThirtyTwoDegreeBound b := (hLSpec2.trans (Nat.mul_le_mul_left _ (logGap.trans
    (Nat.mul_le_mul_left _ (hSecondRow.trans (Nat.mul_le_mul_right _ hb)))))).trans le_self_add
  have hundred_le_lam : 32 * b + 2 ≤ levelThirtyTwoDegreeBound b := le_add_self
  have activeTorusProduct {w : IndexSet K} (E : PadicEmbeddingAbove w) (lt : n < E.p) {γ : absoluteFixingGroup K}
    (h : IsResiduePowerAction E.e 1 γ.1) (a : ℕ) (R : AlgebraicPoints2 (LevelBounds.toVariety4 A))
      (c : ¬ E.p ∣ a) : a • R = 0 → γ • R = R :=
        good w ⟨E.p, E.e, E.above⟩ lt γ ⟨⟨E.p, E.e, E.above⟩, h⟩ a R
    fun d => c (Int.natCast_dvd_natCast.1 ((E.factor_membership_iff_prime_dvd _).1 d))
  obtain ⟨S, s₁, s₂⟩ := exists_coprime_block_fixed_points K n
  have additional_joint_input_proof := log_discr_tower_le deg S fun w hw hf γ ⟨F, h⟩ => by
    let E : PadicEmbeddingAbove w := ⟨F.p, F.e, F.above⟩
    have odd (j : ℕ) : ¬ E.p ∣ 2 ^ j :=
      fun c => hf ((E.factor_membership_iff_prime_dvd _).2 (Int.natCast_dvd_natCast.2
      ((E.prime.out.dvd_of_dvd_pow c).trans (Nat.dvd_factorial two_pos (by omega)))))
    have h₁ := hFixOne γ (inertia_fixes_root_of_unity2 E (fun d =>
      odd 4 (Int.natCast_dvd_natCast.1 ((E.factor_membership_iff_prime_dvd _).1 d))) h hBase4)
    have h₂ := (hFixTwo ⟨γ.1, h₁⟩).2 fun R => activeTorusProduct E (s₁ w hw F) h _ R (odd 3)
    exact (hFixThree ⟨γ.1, h₂⟩).2 (hY ⟨γ.1, h₂⟩ _ E.prime.out (activeTorusProduct E (s₁ w hw F) h) _ (odd 5))
  exact hOmegaPos ▸ exists_lattice_of_torsion_fixity Y hScaleBound2 (fun γ => (hFixThree (restrict2 hScaleBound2 γ)).1 γ.2)
    ⟨le_add_right (le_add_right deg),
    le_add_left (natAbs_le_three_pow_of_log_bound hK s₂ additional_joint_input_proof)⟩ (le_trans (by omega) hundred_le_lam) deg (fun w E γ lt h =>
      hY (restrict2 hScaleBound2 γ) _ E.prime.out
        (activeTorusProduct (w := IndexSet.primeOfPadicEmbedding (E.e.comp (algebraMap K RationalAlgebraicClosure))) ⟨E.p, E.e, fun _ =>
        Iff.rfl⟩
        (lt_of_le_of_lt (le_add_right le_add_self) lt) h)) hP

end

open Matrix NumberField Module

theorem exists_bounded_theta_coordinate_field {a n b M : ℕ} (hM : M ≠ 0) (hAuxBound : 8 ∣ M) (hn : a ≤ b) (hb : M ≤ b) :
    ForBoundedPeriodLattices a n fun {g} Λ => ∀ (W : Matrix (Fin g) (Fin g) ℂ) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g →
      ℂ)),
      IsPeriodMatrix W → (∀ z, z ∈ periodLattice3 W ↔ T z ∈ Λ) →
        ∃ (L : AlgebraicIntermediateField) (_ : NumberField L) (z : AlgebraicThetaPoint g M L), z.Ω = W ∧
        finrank ℚ L ≤ FieldOfDefinitionBounds.extensionDegreeBound b ∧
          Real.log |(discr L : ℝ)| ≤ (FieldOfDefinitionBounds.discrExponentBound (FieldOfDefinitionBounds.extensionDegreeBound b) *
            (n * n.factorial + n + 1) : ℕ) := by
  rintro K _ A σ U t u ha hA hK good x W T hW localShiftPoint
  obtain ⟨S, out, size⟩ := exists_coprime_block_fixed_points K n
  obtain ⟨e, ε, _, _, X, ρ, k, rfl, -, q⟩ :=
    LevelBounds.period_uniformization_of_kernel_data (A := LevelBounds.toVariety4 A) (g := dimension6 A)
    (u := u)
    (N := LinearMap.toMatrix' T.toLinearMap) rfl ⟨x.1, x.2, x.3, x.4⟩ hW
    (by rw [LinearMap.det_toMatrix']; exact T.isUnit_det'.ne_zero) one_ne_zero
    (fun z o => ((localShiftPoint z).2 (by rwa [LinearMap.toMatrix'_mulVec] at o)).imp fun _ => Eq.symm)
    fun a => by rw [one_smul, LinearMap.toMatrix'_mulVec]; exact (localShiftPoint _).1 ⟨a, rfl⟩
  obtain ⟨L, _, y, e, deg, additional_joint_input_proof⟩ :=
    level_bounds_of_period_model_transport (ha.trans hn) (hA.trans hn) hM hb hAuxBound
    (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i)
      (k.identity_period_family one_ne_zero q) (by omega) one_ne_zero
    (by omega) fun _ => k.identity_level_eight_action_lift one_ne_zero q
  exact ⟨L, inferInstance, y, e, deg, additional_joint_input_proof.trans (discr_degree_bound hK size).2⟩

theorem ThetaHeightBound2.logHeight_le_of_integral_bounded {g M c D Y : ℕ} {C : ℕ → ℕ} (h : ThetaHeightBound2 g M C) {L : AlgebraicIntermediateField}
    [NumberField L]
    (z : AlgebraicThetaPoint g M L) (hc : C (finrank ℚ L) ≤ c) (additional_joint_input_proof : Real.log |(discr L : ℝ)| ≤ Y) :
    Height.logHeight z.y ≤ (c * (1 + Y) + D : ℕ) := by
  have : 0 ≤ Real.log |(discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  push_cast
  refine (h L z).trans (le_add_of_le_of_nonneg ?_ D.cast_nonneg)
  gcongr

end PeriodLatticeRealization

end
