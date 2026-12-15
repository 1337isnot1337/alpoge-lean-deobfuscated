/- Reading edition
Constructs Hermitian data for Galois actions on theta coordinates and derives graph
conditions for pairs of compatible certificate realizations.
-/

import P.Periods.A.AbelianVarietyRealizationOfCertificates
import P.Periods.S.SymplecticEquivalenceOfThetaPeriods

section

open ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.ThetaUniformization ArithBounds.importedTwoVarietyStatement ArithBounds.CoordinateBoundParameters
namespace PeriodLatticeRealization

section
open Matrix

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : AlgebraicIntermediateField} {e : RationalAlgebraicClosure →+* ℂ}
    {C : Type} [AddCommGroup C]
  {j : RealCoordinatePair (Fin g) →+ C} {σ : RingAut ℂ} {φ : pointwiseFixingSubgroup (e '' K) →* Module.End ℤ C}

private theorem exists_galois_hermitian_theta_data (h : QuadraticPackingNormalForm.ThetaAction Ω j φ) (hσ : ∀ z ∈ K,
    σ (e z) = e z) :
    ∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (RealCoordinatePair (Fin g)))
      (u : RealCoordinatePair (Fin g) → BoundedCoordinatePair (Fin g) 4 → ℂ),
      H.IsHermitian ∧ (∀ a b, B a b = (hermitianPairing H (periodMap Ω a) (periodMap Ω b)).im) ∧
        Continuous u ∧
      (∀ l, j l = 0 → ∀ a, u (a + l) =
        Complex.exp (Real.pi * (hermitianPairing H (periodMap Ω a) (periodMap Ω l) + hermitianPairing
          H (periodMap Ω l) (periodMap Ω l) / 2)) • u a) ∧
      (∀ a a', φ ⟨σ, QuadraticPackingNormalForm.mem_fixing_group_of_fixes_image hσ⟩ (j a) = j a' → ∃ c : ℂ,
        (fun b => σ (thetaCoordinates 4 Ω a b)) = c • u a') ∧ QuadraticPackingNormalForm.RespectsTorsionPairing j φ B σ := by
  classical
  obtain ⟨P, hP⟩ := h.sg.exists_period_map_equiv
  obtain ⟨m, m0, hm⟩ := h.ker.2
  let Λ : AddSubgroup (Fin g → ℂ) := j.ker.map P.toLinearEquiv.toLinearMap.toAddMonoidHom
  have lt : IsFullLattice Λ := by
    refine ⟨discreteTopology_iff_isOpen_singleton_zero.2 ?_, eq_top_iff.2 fun z _ => ?_⟩
    · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
        (P.symm.continuous.comp (continuous_subtype_val (p := (· ∈ Λ)))) using 1
      ext ⟨_, a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := exists_int_pair_of_mem_lattice (h.ker.1 ha)
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Function.comp_apply, mem_ball_zero_iff,
        Subtype.ext_iff]
      change P (integerToRealPair l) = 0 ↔ ‖P.symm (P (integerToRealPair l))‖ < 1
      rw [P.symm_apply_apply, map_eq_zero_iff P P.injective]
      refine ⟨fun e => by simp [e], fun e => ?_⟩
      have k : ∀ x : ℤ, ‖(x : ℝ)‖ < 1 → (x : ℝ) = 0 := fun x hx => by
        rw [Real.norm_eq_abs] at hx
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hx)
      exact Prod.ext (funext fun i =>
        k _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e))
        (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e))
    · obtain ⟨a, rfl⟩ := P.surjective z
      rw [← (standardPairBasis g).sum_repr a, map_sum]
      refine sum_mem fun i _ => ?_
      rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 m0 : (m : ℝ) ≠ 0) (standardPairBasis g i), map_smul,
        map_smul,
        Nat.cast_smul_eq_nsmul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, hm _ (standard_pair_basis_mem_lattice i), rfl⟩))
  let G : AddSubgroup ((Fin g → ℂ) × RealCoordinatePair (Fin g)) :=
    ((φ ⟨σ, QuadraticPackingNormalForm.mem_fixing_group_of_fixes_image hσ⟩).toAddMonoidHom.comp
      (j.comp (AddMonoidHom.snd _ _))).eqLocus
      (j.comp (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _)))
  have combinedGeneratorSystem {z a} :
    (z, a) ∈ G ↔ φ ⟨σ, QuadraticPackingNormalForm.mem_fixing_group_of_fixes_image hσ⟩ (j a) = j (P.symm z) := Iff.rfl
  have cg : QuadraticPackingNormalForm.ThetaCorrespondence Ω σ Λ j.ker G := ⟨h.sg, lt, h.ker,
    fun z => (QuadraticPackingNormalForm.exists_action_lift_and_preimage h hσ (P.symm z)).2.imp fun _ k => k.2,
    fun a => (QuadraticPackingNormalForm.exists_action_lift_and_preimage h hσ a).1.elim fun a' k => ⟨P a', combinedGeneratorSystem.2 (by
      rw [P.symm_apply_apply, k.2])⟩,
    fun z => by
      rw [combinedGeneratorSystem, map_zero, map_zero]
      exact ⟨fun k => ⟨_, k.symm, P.apply_symm_apply z⟩, by
        rintro ⟨l, hl, rfl⟩
        exact (hl.symm.trans (congrArg j (P.symm_apply_apply l).symm))⟩,
    fun a => by rw [combinedGeneratorSystem, map_zero, map_zero,
      map_eq_zero_iff _ (QuadraticPackingNormalForm.action_injective2 _)]; rfl,
    fun x => (h.holomorphic ⟨σ, QuadraticPackingNormalForm.mem_fixing_group_of_fixes_image hσ⟩ x).imp fun q k =>
      k.mono fun z k => ⟨k.1, fun a c =>
      k.2 a _ c (hP ▸ P.apply_symm_apply z)⟩⟩
  obtain ⟨H, ϑ, atomEval, hFirstProduct, hSecondProduct, hDeltaLe4⟩ := cg.exists_theta_function_and_linear_lifts
  let A : LinearMap.BilinForm ℝ (RealCoordinatePair (Fin g)) :=
    LinearMap.mk₂ ℝ (fun a b => (hermitianPairing H (P a) (P b)).im)
    (fun _ _ _ => by simp [hermitianPairing, mulVec_add]) (fun _ _ _ => by
      simp [hermitianPairing, mulVec_smul])
    (fun _ _ _ => by simp [hermitianPairing]) fun _ _ _ => by simp [hermitianPairing]
  have t0 : ϑ ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := hSecondProduct 0 0 G.zero_mem
    exact (theta_four_addition_law h.sg).ne 0 (funext fun b => by
      simpa [z] using congrFun hc b)
  have int : QuadraticPackingNormalForm.IsIntegralOnKernel j A :=
    fun a ha b hb => (IsThetaFunction.posSemidef_integral_and_invariant atomEval lt t0).2.1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  refine ⟨H, A, ϑ ∘ P, atomEval.polynomial_matrix_degree_bounds, fun a b => hP ▸ rfl, atomEval.diff.continuous.comp P.continuous,
    fun l hl a => (congrArg ϑ (map_add P a l)).trans (hP ▸ hFirstProduct (P l) ⟨l, hl, rfl⟩ (P a)),
    fun a a' k => hSecondProduct _ a (combinedGeneratorSystem.2 (by rw [P.symm_apply_apply, k])),
      QuadraticPackingNormalForm.respects_pairing_of_linear_lifts hσ int fun n n0 => ?_⟩
  obtain ⟨U, d, hU⟩ := hDeltaLe4 n n0
  have p (x) : P ((P.symm.toLinearEquiv.toLinearMap ∘ₗ U) x) = U x := P.apply_symm_apply _
  exact ⟨P.symm.toLinearEquiv.toLinearMap ∘ₗ U, fun a ha =>
    ⟨⟨QuadraticPackingNormalForm.mem_fixing_group_of_fixes_image hσ, (hU a ha).1⟩, fun b hb =>
    ((hU a ha).2.2 b hb).trans (by rw [← p a, ← p b]; rfl)⟩⟩

private theorem scaled_symplectic_of_theta_periods (h : QuadraticPackingNormalForm.ThetaAction Ω j φ) (hσ : ∀ z ∈ K,
    σ (e z) = e z) {w : RealCoordinatePair (Fin g) → BoundedCoordinatePair (Fin g) 4 → ℂ}
    (hw : Continuous w) (period : ∀ l, j l = 0 → ∀ a,
      w (a + 4 • l) = expPiI (16 * symplecticPairing3 a (4 • l)) • w a)
    (k : ∀ a a', φ ⟨σ, QuadraticPackingNormalForm.mem_fixing_group_of_fixes_image hσ⟩ (j a) = j a' → ∃ c : ℂ,
      (fun b => σ (thetaCoordinates 4 Ω (4 • a) b)) = c • w (4 • a')) :
    QuadraticPackingNormalForm.RespectsTorsionPairing j φ (scaledSymplecticForm g) σ := by
  obtain ⟨H, B, u, polynomial_matrix_degree_bounds, hB, hu, q₁, q₂, pair⟩ := exists_galois_hermitian_theta_data h hσ
  obtain ⟨P, hP⟩ := h.sg.exists_period_map_equiv
  obtain ⟨m, m₀, hm⟩ := h.ker.2
  have factor (a') : w a' ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ u a' = c • w a' := by
    obtain ⟨a', rfl⟩ : ∃ x, 4 • x = a' := ⟨_, nsmul_inv_cast_smul four_ne_zero a'⟩
    obtain ⟨a, _, ha⟩ := (QuadraticPackingNormalForm.exists_action_lift_and_preimage h hσ a').2
    obtain ⟨c, hc⟩ := k a a' ha
    obtain ⟨d, hd⟩ := q₂ (4 • a) (4 • a') (by rw [map_nsmul, map_nsmul, map_nsmul, ha])
    generalize 4 • a = a at hc hd
    have ne : (fun b => σ (thetaCoordinates 4 Ω a b)) ≠ 0 := fun z =>
      h.sg.theta_coordinates_ne_zero (by decide) four_ne_zero a (funext fun b => by
        simpa using congrFun z b)
    have d₀ := left_ne_zero_of_smul (hd ▸ ne)
    exact ⟨right_ne_zero_of_smul (hc ▸ ne), d⁻¹ * c,
      mul_ne_zero (inv_ne_zero d₀) (left_ne_zero_of_smul (hc ▸ ne)),
      by rw [mul_smul, ← hc, hd, inv_smul_smul₀ d₀]⟩
  choose ne c c₀ hc using factor
  let β (l a : RealCoordinatePair (Fin g)) : ℂ :=
    Real.pi * (hermitianPairing H (periodMap Ω a) (periodMap Ω l) + hermitianPairing H
    (periodMap Ω l) (periodMap Ω l) / 2) -
    Real.pi * Complex.I * (16 * symplecticPairing3 a l)
  have hβ (l) : Continuous (β l) := by
    simp only [β, symplecticPairing3, hermitianPairing, ← hP]
    fun_prop
  have mult {l} (hl : j l = 0) (a) : c (a + 4 • l) = Complex.exp (β (4 • l) a) * c a := by
    have e := hc (a + 4 • l)
    rw [q₁ _ (by rw [map_nsmul, hl, smul_zero]), period l hl, hc, smul_smul, smul_smul] at e
    rw [Complex.exp_sub, div_mul_eq_mul_div, eq_div_iff (Complex.exp_ne_zero _)]
    exact (smul_left_injective ℂ (ne _) e).symm
  refine bilinForm_ext_scaled_basis (A := B) (A' :=
    scaledSymplecticForm g) (mul_ne_zero four_ne_zero m₀) (fun i i' => ?_) ▸ pair
  have key := exp_multiplier_increments_commute (continuous_of_smul_eq_nonzero hu hw ne hc) c₀ (hβ _) (hβ _)
    (mult (hm _ (standard_pair_basis_mem_lattice i')))
    (mult (hm _ (standard_pair_basis_mem_lattice i)))
  rw [mul_smul, mul_smul, hB]
  generalize 4 • m • standardPairBasis g i = x at key
  generalize 4 • m • standardPairBasis g i' = y at key
  have zero (a : RealCoordinatePair (Fin g)) :
    symplecticPairing3 0 a = 0 ∧ hermitianPairing H (periodMap Ω 0) (periodMap Ω a) = 0 :=
    ⟨by simp [symplecticPairing3], by simp [← hP, hermitianPairing]⟩
  simp only [β, zero, symplectic_skew (a := y) (b := x),
    pairing_swap_eq_conj polynomial_matrix_degree_bounds (periodMap Ω x) (periodMap Ω y)] at key
  replace key := congrArg Complex.im key
  refine mul_left_cancel₀ Real.pi_ne_zero ?_
  change _ = Real.pi * (16 * symplecticPairing3 x y)
  simp at key
  linarith

end

open Matrix

variable {K : AlgebraicIntermediateField2} [NumberField K] {A B : AbelianVariety5 K} {e : AlgebraicClosureRat →+* ℂ}
    {g q k m m' : ℕ} {F : UniformizationData A e g}
  {F' : UniformizationData B e g} {Y : ThetaEmbeddedCover g q m (Points4 A (e.comp (algebraMap K AlgebraicClosureRat)))
    (pointwiseFixingSubgroup2 (e '' K))}
  {Y' : ThetaEmbeddedCover g q m' (Points4 B (e.comp (algebraMap K AlgebraicClosureRat))) (pointwiseFixingSubgroup2 (e '' K))}

theorem UniformizationData.InvariantHomogeneousSystem.galois_action_preserves_form_up_to_mul (h : F.InvariantHomogeneousSystem Y) {N T E χ}
    (map : ∀ a, Y.cover.map a = F.exp (N *ᵥ periodMap Y.cover.Ω a))
      (form : F.IsForm2 Y.cover.Ω N T E) (hχ : IsCyclotomicCharacter χ)
    (s : absoluteFixingGroup2 K) : ScalesPolarization (F.law s) (χ s) E E := by
  obtain ⟨⟨N', hN', map'⟩, mor⟩ := h
  have t : LevelBounds.IsPeriodUniformization (LevelBounds.toVariety4 A) Y.cover.Ω Y.cover.map :=
    ⟨F.dim_eq, Y.cover.siegelProof,
    ⟨fun a z => mem_lattice_iff_eq_int_pair.2 (Y.cover.integral a z), q, Y.cover.ne_zero, fun l hl =>
      (mem_lattice_iff_eq_int_pair.1 hl).elim fun l' k => k ▸ Y.cover.exponent l'⟩, _, F.parameter,
        F.exp, N',
    ⟨F.expCompat.1, F.expCompat.2, F.expCompat.3, F.expCompat.4⟩, hN', map'⟩
  obtain ⟨φ, ga, hPhiExt, key⟩ := exists_galois_rep_on_sections t
  obtain ⟨σ, hσ⟩ := exists_complex_aut_extending_field_aut e s.1
  have fix : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, s.2 z hz]
  choose L hL using fun b : BoundedCoordinatePair (Fin g) 4 =>
    Y.invariant_system_of_spanning_sections.exists_linear_combination_of_translate (t := boundedToRealPair b) fun y hy => by
    obtain ⟨l, rfl⟩ := Y.cover.integral y hy
    rw [torsion_point_eq_inv_smul_lattice, smul_smul, symplectic_smul_left,
      symplectic_lattice_pair]
    generalize (integerRepresentatives b).1 ⬝ᵥ l.2 - (integerRepresentatives b).2 ⬝ᵥ l.1 = n
    exact ⟨4 * n, by push_cast; ring⟩
  have pair := scaled_symplectic_of_theta_periods ga fix (w := fun a b => ∑ i, σ (L b i) * Y.ψ i (4 • a))
    (continuous_pi fun b => continuous_finsetSum _ fun i _ => continuous_const.mul
      ((Y.invariant_system_of_spanning_sections.isTheta i).1.continuous2.comp (continuous_nsmul 4)))
    (fun l hl a => funext fun b => by
      rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, ← congrFun ((Y.invariant_system_of_spanning_sections.isTheta i).2 l hl) (4 • a), twisted_translate,
        ← mul_assoc (expPiI _), ← exp_pi_i_add,
        smul_add, smul_smul, symplectic_pairing_nsmul_left, symplectic_pairing_nsmul_right,
          symplectic_pairing_nsmul_right, symplectic_skew (a := l),
        exp_pi_i_eq_of_add_two_int (t := 0) 0 (by push_cast; ring), exp_pi_i_zero, one_mul]
      rfl)
    fun a a' ha => by
      obtain ⟨c, hc⟩ :=
        Y.conjugate ⟨σ, QuadraticPackingNormalForm.mem_fixing_group_of_fixes_image fix⟩ a a'
        (.trans (Points4.ext ((mor _ _).trans (hPhiExt _ _).symm)) ha)
      refine ⟨c, funext fun b => ?_⟩
      rw [thetaCoordinates, hL, Nat.cast_smul_eq_nsmul, smul_smul, smul_smul, dotProduct, map_sum,
        Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_mul, mul_left_comm]
        exact congrArg _ (hc i)
  refine cyclotomic_compat_of_lift_congruences fun n => (pairing_transport_matrix_congruence (T := T.toLinearMap) hχ hσ
    (fun x => (map _).trans (congrArg F.exp (form.linear x))) form.form (fun x y => ?_)
    (key σ ⟨s.1, s.2⟩ _ hσ pair) n).imp fun _ h => h.2
  rw [show (16 • E).map ((↑) : ℤ → ℝ) = (16 : ℝ) • E.map (↑) from ext fun a b =>
    Int.cast_mul 16 (E a b), smul_mulVec,
    dotProduct_smul, ← form.form]
  rfl

end PeriodLatticeRealization

end

section

open ArithBounds.IsArithmeticSubgroup ArithBounds.importedTwoVarietyStatement ArithBounds.CoordinateBoundParameters
namespace PeriodLatticeRealization

open Matrix MvPolynomial ThetaEmbeddedCover

variable {K : AlgebraicIntermediateField2} {e : AlgebraicClosureRat →+* ℂ} {g q k m m' d n n' : ℕ} {C C' : Type} [AddCommGroup C]
    [AddCommGroup C']
  {Y : ThetaEmbeddedCover g q m C (pointwiseFixingSubgroup2 (e '' K))} {Y' : ThetaEmbeddedCover g q m' C'
    (pointwiseFixingSubgroup2 (e '' K))} {c : HasCertificate g k m}
  {c' : HasCertificate g k m'}

theorem HasCertificate.IsCertificateCorrespondence.symm {S} (h : c.IsCertificateCorrespondence c' K q d S) :
    c'.IsCertificateCorrespondence c K q d (Prod.swap ⁻¹' S) := by
  obtain ⟨⟨p, hp, z₁, z₂⟩, double, bounded_images_form_sublattice, forward, backward⟩ := h
  refine ⟨⟨p.swap, hp, z₂, z₁⟩, fun p hp => ?_, fun s p hp => ?_, backward, forward⟩
  · obtain ⟨p', hp', u, v⟩ := double _ hp
    exact ⟨p'.swap, hp', v, u⟩
  · obtain ⟨p', hp', u, v⟩ := bounded_images_form_sublattice s _ hp
    exact ⟨p'.swap, hp', v, u⟩

private theorem certificate_point_eq_scaled_shift (l : CertificatePoint g k) :
    certificatePoint l = ((16 * certificateDenominator g k : ℕ) : ℝ)⁻¹ • integerToRealPair (integerRepresentatives l) := by
  rw [certificatePoint, torsion_of_smooth_case, smul_smul, Nat.cast_mul, mul_inv, Nat.cast_ofNat]

private theorem certificatePoint_eq_zero {l : CertificatePoint g k} (h : integerRepresentatives l = 0) :
    certificatePoint l = 0 := by
  rw [certificate_point_eq_scaled_shift, h, lattice_cast_zero, smul_zero]

private theorem map_certificatePoint_double (k₀ : k ≠ 0) (hq : q ∣ k) {l l' : CertificatePoint g k}
    (h : ∃ t, integerRepresentatives l' = 2 • (integerRepresentatives l + (8 * k * certificateDenominator g k) • t)) :
    Y.cover.map (certificatePoint l') = 2 • Y.cover.map (certificatePoint l) := by
  obtain ⟨t, h⟩ := h
  rw [cover_certificate_point_of_congr k₀ hq (x := 2 • integerRepresentatives l) (t := t) (by
    rw [h, smul_add, smul_smul]; congr 2; ring), ← map_nsmul,
    certificate_point_eq_scaled_shift, smul_comm 2, show integerToRealPair (2 • integerRepresentatives l) = 2 • integerToRealPair
      (integerRepresentatives l) from map_nsmul (integralPairHom g) 2 _]

private theorem action_map_certificatePoint (t : Y.RealizesCertificateValues e c) {σ : pointwiseFixingSubgroup2 (e '' K)}
    {s : RingAut AlgebraicClosureRat}
    (hs : ∀ x, σ.1 (e x) = e (s x)) {l l' : CertificatePoint g k} (h : c.AffineCompatible s l l') :
    Y.action σ (Y.cover.map (certificatePoint l)) = Y.cover.map (certificatePoint l') :=
  action_eq_iff_proportional.2 ((exists_scalar_iff_cross_mul_eq (point_coordinates_ne_zero _)).2 fun i j => by
    simp only [t.includePointVariables, hs, ← map_mul, h i j])

private theorem isDense_of_divisible_points {R : ℕ} (k₀ : k ≠ 0) (dvd : q * q * R.factorial ∣ k) {S : Set C}
    (h : ∀ l : CertificatePoint g k, (∃ t, integerRepresentatives l = q • t) → Y.cover.map (certificatePoint l) ∈ S) :
      Y.IsDense R S := by
  intro r hr Q hQ zero a
  have hq : q ∣ k := (dvd_mul_of_dvd_left (dvd_mul_right q q) _).trans dvd
  have M₀ : certificateDenominator g k ≠ 0 := by
    unfold certificateDenominator relationDegree2
    positivity
  have := NeZero.mk (mul_ne_zero (mul_ne_zero (by decide : 16 ≠ 0) k₀) M₀)
  obtain ⟨u, hu⟩ := dvd
  have hM : certificateDenominator g k = q * (16 * q * R.factorial * (u * relationDegree2 g (16 * k))) := by
    rw [certificateDenominator]
    nth_rw 1 [hu]
    ring
  suffices (fun x => eval (Y.ψ · x) Q) = 0 from congrFun this (16 • a)
  by_contra F₀
  obtain ⟨l, hl⟩ := (IsSection2.eval (w := 1) (x := fun x i => Y.ψ i x)
    (fun i => (Y.invariant_system_of_spanning_sections.isTheta i).isSection2) hQ).exists_nonzero_factorial_grid_eval Y.cover.siegelProof
      (Even.mul_right (by decide) q)
    (right_ne_zero_of_mul (hM ▸ M₀)) (dvd_mul_right _ _) hr F₀
  obtain ⟨b, hb⟩ := exists_residue_translation (m := 16 * k * certificateDenominator g k) (q • l)
  obtain ⟨l', hl'⟩ := hb 0
  have hb : integerRepresentatives b = q • l + (16 * k * certificateDenominator g k) • (-l') := by
    rw [zero_add b, show integerRepresentatives (0 : CertificatePoint g k) = 0 by
      ext <;> simp [integerRepresentatives], zero_add, natCast_zsmul] at hl'
    rw [hl', smul_neg, add_neg_cancel_right]
  have := zero _ (cover_certificate_point_of_congr (Y := Y) k₀ hq hb ▸ h b (hq.elim fun v hWitness =>
    ⟨l + (16 * v * certificateDenominator g k) • (-l'), by
    rw [hb, smul_add, smul_smul]
    nth_rw 1 [hWitness]
    congr 2
    ring⟩))
  refine hl (Eq.trans ?_ this)
  have q₀ : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Y.cover.ne_zero
  congr 2
  funext i
  rw [includePointVariables, show integerToRealPair (q • l) = q • integerToRealPair l from map_nsmul (integralPairHom g) q l,
    ← Nat.cast_smul_eq_nsmul ℝ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, torsion_of_smooth_case, hM]
  congr 2
  push_cast
  field_simp

theorem HasCertificate.IsCertificateCorrespondence.certificate_correspondence_image {S} (h : c.IsCertificateCorrespondence c' K q d S) (v : c.IsStandard K n)
    (dvd : q * q * (densityDegreeBound g q d).factorial ∣ k) (t : Y.RealizesCertificateValues e c) (t' : Y'.RealizesCertificateValues e c') :
    Y.IsGraph Y' d ((fun p => (Y.cover.map (certificatePoint p.1),
      Y'.cover.map (certificatePoint p.2))) '' S) := by
  have hq : q ∣ k := (dvd_mul_of_dvd_left (dvd_mul_right q q) _).trans dvd
  obtain ⟨⟨o, ho, z₁, z₂⟩, double, bounded_images_form_sublattice, ⟨exists_bounded_coeffs_det_ne_zero, G, ⟨i₀, G₀⟩, hG⟩, -⟩ := h
  refine ⟨⟨o, ho, by simp [certificatePoint_eq_zero, z₁, z₂]⟩, ?_, fun σ => ?_,
    isDense_of_divisible_points v.ne_zero dvd fun l hl => ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨p', hp', u, w⟩ := double p hp
    exact ⟨p', hp', Prod.ext (map_certificatePoint_double v.ne_zero hq u)
      (map_certificatePoint_double v.ne_zero hq w)⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨s, hs⟩ := exists_fixing_group_elem_of_complex_aut e (K := K) (σ := σ.1) fun x hx => σ.2 _ ⟨x, hx, rfl⟩
    obtain ⟨p', hp', u, w⟩ := bounded_images_form_sublattice ⟨s.1, s.2⟩ p hp
    exact ⟨p', hp', Prod.ext (action_map_certificatePoint t hs u).symm (action_map_certificatePoint t' hs w).symm⟩
  · obtain ⟨l', hl'⟩ := exists_bounded_coeffs_det_ne_zero l hl
    exact ⟨_, ⟨_, hl', rfl⟩, rfl⟩
  choose Q hQ value using fun i => exists_homogeneous_of_weighted_sum fun μ => e (G i μ)
  have table (l i) :
    eval (Y.includePointVariables (certificatePoint l)) (Q i) = e (∑ μ, G i μ * ∏ t, c.value (μ t) l) := by
    simp only [value, t.includePointVariables, map_sum, map_mul, map_prod]
  refine ⟨Q, hQ, ⟨i₀, ?_⟩, ?_⟩
  · rw [← certificatePoint_eq_zero z₁, table]
    simpa only [(v.zero _ z₁).1, map_ne_zero] using G₀
  rintro a a' ⟨p, hp, q⟩
  obtain ⟨κ, hκ⟩ := cover_eq_iff_proportional.1 (Prod.ext_iff.1 q).1.symm
  obtain ⟨κ', hκ'⟩ := cover_eq_iff_proportional.1 (Prod.ext_iff.1 q).2
  obtain ⟨u, hu⟩ := (exists_scalar_iff_cross_mul_eq (x := fun i => eval (Y.includePointVariables (certificatePoint p.1)) (Q i))
    (Y'.point_coordinates_ne_zero (certificatePoint p.2))).2 fun i j => by
      simp only [table, t'.includePointVariables, ← map_mul, hG p hp i j]
  refine ⟨κ ^ d * (u * κ'), fun i => ?_⟩
  rw [show Y.includePointVariables a = _ from _root_.funext hκ, eval_scale_of_homogeneous (hQ i), hu, hκ']
  ring

end PeriodLatticeRealization

end
