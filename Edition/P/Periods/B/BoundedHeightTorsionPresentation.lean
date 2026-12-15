/- Reading edition
Produces from a homogeneous polynomial relation among theta-type functions a relation with
number field coefficients of bounded logarithmic height, and derives bounded projective
presentations of abelian varieties from torsion value data.
-/

import P.Periods.I.ImportedModelExistence

section

open ArithBounds.CoordinateBoundParameters
namespace PeriodLatticeRealization

open MvPolynomial Height Module

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)}
    {X : PeriodRepresentation g k C Γ}
  {F F' F'' G G' : RealCoordinatePair (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → RealCoordinatePair (Fin g) →
    ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

theorem PeriodRepresentation.InvariantHomogeneousSystem.exists_bounded_height_relation [Fintype ι] [DecidableEq ι] (s : X.InvariantHomogeneousSystem ψ) {r : ℕ}
    (M₀ : M ≠ 0) (hM : 16 * k * r * k ∣ M) (h : X.IsSplitAlong M B ω) (low : ∀ i,
      X.HasBoundedTorsionValues M B' (ψ i)) {K : Type} [Field K]
    [NumberField K] (e : K →+* ℂ) (fixed : ∀ z, IsAlgebraic ℚ z → (∀ σ : Γ, σ.1 z = z) →
      z ∈ e.range)
    {Q : MvPolynomial ι ℂ} (hQ : Q.IsHomogeneous r) (zero : ∀ x, eval (fun i => ψ i x) Q = 0)
      {y : ι → ℂ}
    (ne : eval y Q ≠ 0) : ∃ v : (Fin r → ι) → K, (∀ x, ∑ μ, e (v μ) * ∏ j, ψ (μ j) x = 0) ∧
      ∑ μ, e (v μ) * ∏ j, y (μ j) ≠ 0 ∧ ∀ μ,
        logHeight₁ (v μ) ≤ ((Fintype.card ι ^ r) ^ 2 * (power_sum_membership_of_lifts B (r * B') + 1) * finrank ℚ K :
          ℕ) := by
  obtain ⟨w, rfl⟩ := LocalPoleEquationProperties.homogeneous_expansion2 r Q hQ
  simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at zero ne
  obtain ⟨n, hn, a, ha⟩ := exists_invariant_orbit_sums_spanning h.orbit
  let T := {x // X.map (M • x) = 0}
  let row : T → (Fin r → ι) → ℂ := fun x μ => ∏ j, ψ (μ j) x
  have conj : ∀ (σ : Γ) (x : T), ∃ x' : T, ∀ μ, σ.1 (row x μ) = row x' μ := fun σ x => by
    obtain ⟨x', h₁, h₂⟩ := PeriodRepresentation.exists_preimage_of_support_in_range σ⁻¹ M₀ x.2
    refine ⟨⟨x', h₁⟩, fun μ => (map_prod _ _ _).trans (Finset.prod_congr rfl fun j _ => ?_)⟩
    rw [h₂ _ _ (s.isLatticeTheta_conjugate_self _ _)]
    exact σ.1.apply_symm_apply _
  have traces :=
    fun x : T => ha ((Fin r → ι) → ℂ) (fun σ => σ.1.toAddMonoidHom.compLeft _) (fun _ _ _ => rfl)
    (fun σ c v => funext fun μ => map_mul σ.1 c (v μ)) (row x) fun σ hσ => funext fun μ =>
      (map_prod σ.1 _ _).trans (Finset.prod_congr rfl fun j _ =>
        ((s.isLatticeTheta_conjugate_self σ _).eval_eq_of_fixed_torsion M₀ (h.fixed σ hσ) x.2).symm)
  let t : T × Fin n → (Fin r → ι) → ℂ := fun l μ => ∑ j, (a j).1 ω ^ (l.2 : ℕ) * (a j).1 (row l.1 μ)
  have ht : ∀ l, t l = ∑ j, (a j).1 ω ^ (l.2 : ℕ) • (a j).1.toAddMonoidHom.compLeft _ (row l.1) :=
    fun l =>
    funext fun μ => by rw [Finset.sum_apply]; rfl
  have hInSet : ∀ l μ, IsFiniteInf (power_sum_membership_of_lifts B (r * B')) (t l μ) := fun l μ =>
    IsFiniteInf.trace hn (l.2.2.le.trans hn) (fun j => h.low.map _) fun j =>
      (Nat.cast_mul (α := ℝ) r B' ▸ IsFiniteInf.abelianProd fun i => (low (μ i)).low _ l.1.2).map _
  choose ρ hρ using fun l μ => fixed (t l μ) (hInSet l μ).algebraic_over_x_of_curve_generators fun σ => by
    have := congrFun ((traces l.1).1 l.2 σ) μ
    rwa [← ht l] at this
  obtain ⟨v, h₁, h₂, ⟨μ₀, h₃⟩, h₄⟩ := LocalPoleEquationProperties.exists_bounded_kernel_separator e ρ (by positivity)
    (fun l => log_height_le_of_coord_bounds (i := e) fun μ => hρ l μ ▸ hInSet l μ) (fun μ => ∏ j,
      y (μ j)) w (fun l => by
      choose x hx using fun j => conj (a j) l.1
      simp only [hρ, t, hx, Finset.mul_sum, mul_left_comm (w _)]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum, zero, mul_zero]) ne
  refine ⟨v, fun x => ?_, h₂, fun μ => ?_⟩
  · have hom : (∑ μ, MvPolynomial.C (e (v μ)) * ∏ j,
      MvPolynomial.X (μ j) : MvPolynomial ι ℂ).IsHomogeneous r :=
      IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
        simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ =>
          isHomogeneous_X ℂ (μ j)) _
    have sec := IsSection2.eval (w := 1) (x := fun x i => ψ i x) (fun i =>
      (s.isTheta i).isSection2) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    refine congrFun (PeriodRepresentation.section_eq_zero_of_torsion_vanishing sec M₀ hM fun x hx => ?_) x
    let L : ((Fin r → ι) → ℂ) →ₗ[ℂ] ℂ := Fintype.linearCombination ℂ fun μ => e (v μ)
    have : row ⟨x, hx⟩ ∈ LinearMap.ker L := Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      have := congrArg e (h₁ (⟨x, hx⟩, i))
      simp only [map_sum, map_mul, hρ, map_zero] at this
      refine (congrArg L (ht (⟨x, hx⟩, i))).symm.trans ?_
      rw [← this, Fintype.linearCombination_apply]
      exact Finset.sum_congr rfl fun μ _ => mul_comm _ _) (traces ⟨x, hx⟩).2
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at this
    exact (Finset.sum_congr rfl fun μ _ => mul_comm _ _).trans this
  · have e₁ : ![v μ, 1] = v ∘ ![μ, μ₀] := by
      ext i
      fin_cases i <;> simp [h₃]
    rw [logHeight₁_eq_logHeight, e₁]
    refine ((logHeight_comp_le _ _).trans h₄).trans_eq ?_
    rw [Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring

end PeriodLatticeRealization

end

section

open ArithBounds ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.importedTwoVarietyStatement
namespace PeriodLatticeRealization

open Height Module

theorem theta_dimension_bound_mono {g b N : ℕ} (N₀ : N ≠ 0) (h : g ≤ b) :
    relationDegree2 g N ≤ relationDegree2 b N :=
  Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _).trans
    (Nat.pow_le_pow_right (by positivity) h))

variable {K : AlgebraicIntermediateField2} [NumberField K]

theorem mem_embedding_range_of_fixed (e : AlgebraicClosureRat →+* ℂ) {z : ℂ} (hz : IsAlgebraic ℚ z)
    (h : ∀ σ : pointwiseFixingSubgroup2 (e '' K), σ.1 z = z) : z ∈ (e.comp (algebraMap K AlgebraicClosureRat)).range := by
  obtain ⟨w, rfl⟩ := importedTwoVarietyStatement.exists_preimage_of_is_algebraic e hz
  refine ⟨⟨w, mem_of_fixed_by_all fun γ => ?_⟩, rfl⟩
  obtain ⟨σ, hσ⟩ := exists_complex_aut_lifting_aut e γ.1
  exact e.injective ((hσ w).symm.trans (h ⟨σ, by
    rintro _ ⟨x, hx, rfl⟩
    rw [hσ, γ.2 x hx]⟩))

theorem UniformizationData.IsAffinePairCover.bounded_presentation_of_torsion_values (frames : AdelicRepresentationExists) (linear : TateIsogenyStatement)
    {A : AbelianVariety5 K} {e : AlgebraicClosureRat →+* ℂ}
    {g k b n B : ℕ} {F : UniformizationData A e g} {X : PeriodRepresentation g k _ _} (cover : F.IsAffinePairCover X) (hg : g ≤ b)
    (hK : finrank ℚ K ≤ n) {c ω : ℂ} (c₀ : c ≠ 0) (h : X.IsSplitAlong (presentationTorsionLevel g k) B ω)
    (low : ∀ b, X.HasBoundedTorsionValues (presentationTorsionLevel g k) B (c • X.val_translate b) ∧ ∀ σ : RingAut ℂ, σ ω = ω →
      ∀ x, X.map (presentationTorsionLevel g k • x) = 0 → σ (c * X.val_translate b x) = c * X.val_translate b x) :
    HasBoundedProjectivePresentation (expTower8 b n k B) (logHeight₁ · ≤ expTower8 b n k B) A := by
  have k₀ := X.ne_zero
  have M₀ : presentationTorsionLevel g k ≠ 0 := by
    unfold presentationTorsionLevel relationDegree2
    positivity
  obtain ⟨m, hm, ψ, s, hψ⟩ :=
    PeriodRepresentation.exists_bounded_invariant_system M₀ (Nat.mul_dvd_mul_right (dvd_mul_right _ _) k) h c₀
    (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨f, Λ, model⟩ := s.exists_importedModel
  obtain ⟨A', ch, iso, origin, points⟩ :=
    exists_nearby_uniform_residue frames linear cover s model fun i => (hψ i).hAlgebraic2
  have zero : X.map (presentationTorsionLevel g k • 0) = 0 := by simp
  choose o ho using fun i =>
    mem_embedding_range_of_fixed (K := K) e ((hψ i).low 0 zero).algebraic_over_x_of_curve_generators fun σ => by
    simpa using s.isLatticeTheta_conjugate_self σ i 1 0 0 one_ne_zero (by simp) (by simp)
  replace hm : m ≤ (16 * k) ^ (2 * b) * B :=
    hm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hr := theta_dimension_bound_mono (N := 16 * k) (by omega) hg
  have value (v : (Fin (relationDegree2 g (16 * k)) → Fin m) → K) (y : Fin m → AlgebraicClosureRat) :
      e (∑ μ, (v μ : AlgebraicClosureRat) * ∏ j, y (μ j)) = ∑ μ, e.comp (algebraMap K AlgebraicClosureRat) (v μ) * ∏ j,
        (e ∘ y) (μ j) := by simp
  refine HasBoundedProjectivePresentation.of_isomorphic ⟨m, by unfold expTower8; omega, relationDegree2 g (16 * k),
    by unfold expTower8; omega, ch, o, {v | (∀ x, ∑ μ, e.comp (algebraMap K AlgebraicClosureRat) (v μ) * ∏ j,
      ψ (μ j) x = 0) ∧
      ∀ μ, logHeight₁ (v μ) ≤ expTower8 b n k B}, origin _ (funext ho), fun i => ?_, fun _ hWitness =>
        hWitness.2,
    fun y => (points y).trans (and_congr_right fun y₀ => ⟨?_, fun hy => by_contra fun off =>
      ?_⟩)⟩ iso
  · refine (IsFiniteInf.log_height_one_le_log_height (ho i ▸ (hψ i).low 0 zero)).trans ?_
    have := Nat.mul_le_mul_left (power_sum_membership_of_lifts B B) hK
    rw [← Nat.cast_mul, Nat.cast_le, expTower8]
    omega
  · rintro ⟨z, a, hz⟩ v hWitness
    obtain ⟨P, hP⟩ := X.siegelProof.exists_period_map_equiv
    obtain ⟨x, rfl⟩ := P.surjective z
    obtain ⟨d, -, hd⟩ := model.value x
    rw [hP, hd, smul_smul] at hz
    generalize a * d = t at hz
    refine e.injective ((value v y).trans ?_)
    simp only [hz, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm _ (∏ _j, t),
      map_zero,
      ← Finset.mul_sum, hWitness.1, mul_zero]
  · obtain ⟨Q, hQ, Q₀, Q₁⟩ := model.exists_homogeneous_chart_numerator s (y := e ∘ y)
      (fun h0 => y₀ (funext fun i => e.injective ((congrFun h0 i).trans (map_zero e).symm))) fun z a
        hz => off ⟨z, a, hz⟩
    obtain ⟨v, v₀, v₁, hWitness⟩ := s.exists_bounded_height_relation M₀ dvd_rfl h hψ (e.comp (algebraMap K AlgebraicClosureRat))
      (fun _ => mem_embedding_range_of_fixed e) hQ Q₀ Q₁
    refine v₁ ((value v y).symm.trans ((map_eq_zero e).2 (hy v ⟨v₀, fun μ =>
      (hWitness μ).trans (Nat.cast_le.2 ?_)⟩)))
    rw [Fintype.card_fin, expTower8, add_assoc, add_assoc, add_assoc]
    refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ 2) ?_) hK) le_self_add
    · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hr)
    · unfold power_sum_membership_of_lifts
      gcongr

end PeriodLatticeRealization

end
