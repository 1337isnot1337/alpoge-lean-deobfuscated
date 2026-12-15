/- Reading edition
Expresses frame determinants as determinants of first-order jet matrices, tracks how they
change under chart substitutions and scaling, and deduces that frame nonvanishing is
preserved by the symplectic action.
-/

module
public import P.AbelianHeights.T.ThetaStructureRoadmapStatements

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex Filter Topology

section Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def jetMatrix (F : Option ι → (ι → ℂ) → ℂ) :
    Matrix (Option ι) (Option ι) ℂ :=
  Matrix.of fun s t => t.elim (F s 0) fun p =>
    fderiv ℂ (F s) 0 (Pi.single p 1) / (2 * Real.pi * I)

private def chartJacobianMatrix (Φ : (ι → ℂ) → ι → ℂ) : Matrix (Option ι) (Option ι) ℂ :=
  Matrix.of fun q p => q.elim (p.elim 1 fun _ => 0) fun q =>
    p.elim 0 fun p => fderiv ℂ Φ 0 (Pi.single p 1) q

private def scalarJetMatrix (S : (ι → ℂ) → ℂ) : Matrix (Option ι) (Option ι) ℂ :=
  Matrix.of fun q p => q.elim (p.elim (S 0) fun p => fderiv ℂ S 0 (Pi.single p 1) /
    (2 * Real.pi * I)) fun q => p.elim 0 fun p => if q = p then S 0 else 0

private lemma eq_sum_smul_single_one (v : ι → ℂ) : v = ∑ q, v q • (Pi.single q 1 : ι → ℂ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma jetMatrix_mul_jacobian {G : Option ι → (ι → ℂ) → ℂ} {Φ : (ι → ℂ) → ι → ℂ}
    (hPhiZero11 : Φ 0 = 0) (hΦ : DifferentiableAt ℂ Φ 0) (hG : ∀ s, DifferentiableAt ℂ (G s) 0) :
    jetMatrix G * chartJacobianMatrix Φ = jetMatrix fun s => G s ∘ Φ := by
  ext s t
  cases t with
  | none => simp [jetMatrix, chartJacobianMatrix, Matrix.mul_apply, Fintype.sum_option, hPhiZero11]
  | some p =>
    have hDiffAt3 : DifferentiableAt ℂ (G s) (Φ 0) := by rw [hPhiZero11]; exact hG s
    simp only [jetMatrix, chartJacobianMatrix, Matrix.mul_apply, Fintype.sum_option,
      Matrix.of_apply, Option.elim_none, Option.elim_some, mul_zero, zero_add,
      fderiv_comp 0 hDiffAt3 hΦ, ContinuousLinearMap.comp_apply, hPhiZero11]
    conv_rhs => rw [eq_sum_smul_single_one (fderiv ℂ Φ 0 (Pi.single p 1))]
    rw [map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, smul_eq_mul]
    ring

private lemma jetMatrix_scaled_eq_mul {F : Option ι → (ι → ℂ) → ℂ} {S : (ι → ℂ) → ℂ}
    (κ : Option ι → ℂ) (hF : ∀ s, DifferentiableAt ℂ (F s) 0) (hS : DifferentiableAt ℂ S 0) :
    jetMatrix (fun s t => S t * κ s * F s t) =
      diagonal κ * (jetMatrix F * scalarJetMatrix S) := by
  ext s t
  rw [diagonal_mul]
  cases t with
  | none =>
    simp [jetMatrix, scalarJetMatrix, Matrix.mul_apply, Fintype.sum_option]
    ring
  | some p =>
    have hd : HasFDerivAt (fun t => S t * κ s * F s t)
        ((S 0 * κ s) • fderiv ℂ (F s) 0 + F s 0 • κ s • fderiv ℂ S 0) 0 :=
      (hS.hasFDerivAt.mul_const (κ s)).mul (hF s).hasFDerivAt
    simp only [jetMatrix, scalarJetMatrix, Matrix.mul_apply, Fintype.sum_option,
      Matrix.of_apply, Option.elim_none, Option.elim_some, hd.fderiv,
      _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring

private lemma det_scalarJetMatrix (S : (ι → ℂ) → ℂ) :
    (scalarJetMatrix S).det = S 0 ^ Fintype.card ι * S 0 := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} ι)]
  have hReindexEq : reindex (Equiv.optionEquivSumPUnit.{0} ι) (Equiv.optionEquivSumPUnit.{0} ι)
      (scalarJetMatrix S) = fromBlocks (diagonal fun _ => S 0) 0
        (Matrix.of fun (_ : Unit) p => fderiv ℂ S 0 (Pi.single p 1) / (2 * Real.pi * I))
        (Matrix.of fun (_ : Unit) (_ : Unit) => S 0) := by
    ext (i | i) (j | j) <;> simp [scalarJetMatrix, diagonal_apply]
  rw [hReindexEq, det_fromBlocks_zero₁₂, det_diagonal, det_unique]
  simp

private lemma det_jet_change_of_variables {F G : Option ι → (ι → ℂ) → ℂ}
    {Φ : (ι → ℂ) → ι → ℂ} {S : (ι → ℂ) → ℂ} (κ : Option ι → ℂ) (hPhiZero11 : Φ 0 = 0)
    (hΦ : DifferentiableAt ℂ Φ 0) (hG : ∀ s, DifferentiableAt ℂ (G s) 0)
    (hF : ∀ s, DifferentiableAt ℂ (F s) 0) (hS : DifferentiableAt ℂ S 0)
    (heq : ∀ s, (fun t => G s (Φ t)) =ᶠ[𝓝 0] fun t => S t * κ s * F s t) :
    (jetMatrix G).det * (chartJacobianMatrix Φ).det =
      (∏ s, κ s) * (jetMatrix F).det * (S 0 ^ Fintype.card ι * S 0) := by
  have hDetEq : jetMatrix (fun s => G s ∘ Φ) =
      jetMatrix (fun s t => S t * κ s * F s t) := by
    ext s t
    cases t with
    | none => simp [jetMatrix, (heq s).eq_of_nhds]
    | some p =>
      have := (heq s).fderiv_eq (𝕜 := ℂ)
      simp only [jetMatrix, Matrix.of_apply, Option.elim_some]
      rw [show (G s ∘ Φ) = fun t => G s (Φ t) from rfl, this]
  rw [← det_mul, jetMatrix_mul_jacobian hPhiZero11 hΦ hG, hDetEq, jetMatrix_scaled_eq_mul κ hF hS,
    det_mul, det_mul, det_diagonal, det_scalarJetMatrix, mul_assoc]

end Algebra

variable {g : ℕ}

private lemma perturbedPeriod_zero (τ : Matrix (Fin g) (Fin g) ℂ) : perturbedPeriod τ 0 = τ := by
  simp [perturbedPeriod]

private lemma perturbedPeriod_single (σ : Matrix (Fin g) (Fin g) ℂ) (p : SymmetricIndex g)
    (t : ℂ) : perturbedPeriod σ (t • Pi.single p 1) = σ + t • symmetricDirection p := by
  simp [perturbedPeriod, Pi.single_apply, ite_smul, Finset.sum_ite_eq']

private lemma normalized_theta_derivative_eq_fderiv_div3 {M : ℕ} {σ : Matrix (Fin g) (Fin g) ℂ}
    {c : ThetaCharacteristic g M} (p : SymmetricIndex g)
    (hd : DifferentiableAt ℂ (fun t => thetaConstant M (perturbedPeriod σ t) c) 0) :
    normalizedThetaDerivative M σ c p = fderiv ℂ (fun t => thetaConstant M (perturbedPeriod σ t) c) 0
      (Pi.single p 1) / (2 * Real.pi * I) := by
  unfold normalizedThetaDerivative
  have hFunEq : (fun t : ℂ => thetaConstant M (σ + t • symmetricDirection p) c) =
      (fun t => thetaConstant M (perturbedPeriod σ t) c) ∘
        fun t : ℂ => t • (Pi.single p 1 : SymmetricIndex g → ℂ) := by
    funext t
    simp [perturbedPeriod_single]
  have hHasDeriv : HasDerivAt (fun t : ℂ => t • (Pi.single p 1 : SymmetricIndex g → ℂ))
      (Pi.single p 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p 1 : SymmetricIndex g → ℂ)
  rw [hFunEq, (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hHasDeriv (by simp)).deriv]

private lemma frameDet_eq_jetMatrix_det {M : ℕ} (σ : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M)
    (hd : ∀ s, DifferentiableAt ℂ (fun t => thetaConstant M (perturbedPeriod σ t) (f s)) 0) :
    thetaFrameDeterminant M σ f =
      (jetMatrix fun s t => thetaConstant M (perturbedPeriod σ t) (f s)).det := by
  unfold thetaFrameDeterminant
  congr 1
  ext s t
  cases t with
  | none => simp [jetMatrix, perturbedPeriod_zero]
  | some p => simp [jetMatrix, normalized_theta_derivative_eq_fderiv_div3 p (hd s)]


private def symmetricDirectionCoefficients (X : Matrix (Fin g) (Fin g) ℂ) : SymmetricIndex g → ℂ :=
  fun p => if p.1.1 = p.1.2 then X p.1.1 p.1.2 / 2 else X p.1.1 p.1.2

private lemma symmetric_direction_apply (p : SymmetricIndex g) (i j : Fin g) :
    symmetricDirection p i j =
      (if p.1.1 = i ∧ p.1.2 = j then 1 else 0) + (if p.1.2 = i ∧ p.1.1 = j then 1 else 0) := by
  simp [symmetricDirection, Matrix.single_apply]

private lemma perturbedPeriod_symmetricCoords (σ X : Matrix (Fin g) (Fin g) ℂ) (hX : X.IsSymm) :
    perturbedPeriod σ (symmetricDirectionCoefficients X) = σ + X := by
  ext i j
  simp only [perturbedPeriod, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    symmetric_direction_apply, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
  congr 1
  have hsub : ∀ p q : SymmetricIndex g, p.1.1 = q.1.1 → p.1.2 = q.1.2 → p = q :=
    fun p q h1 h2 => Subtype.ext (Prod.ext h1 h2)
  rcases lt_trichotomy i j with h | rfl | h
  · have h0 : ∀ p : SymmetricIndex g, (if p.1.2 = i ∧ p.1.1 = j then symmetricDirectionCoefficients X p else 0) = 0 := by
      intro p
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      have hp := p.2
      rw [h1, h2] at hp
      exact absurd hp (not_le.2 h)
    rw [Finset.sum_eq_single ⟨(i, j), h.le⟩, Finset.sum_eq_zero fun p _ => h0 p]
    · simp [symmetricDirectionCoefficients, h.ne]
    · rintro p - hp
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (hsub _ ⟨(i, j), h.le⟩ h1 h2) hp
    · simp
  · rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩, Finset.sum_eq_single (f := fun p : SymmetricIndex g =>
      if p.1.2 = i ∧ p.1.1 = i then symmetricDirectionCoefficients X p else 0) ⟨(i, i), le_rfl⟩]
    · simp [symmetricDirectionCoefficients]
    · rintro p - hp
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (hsub _ ⟨(i, i), le_rfl⟩ h2 h1) hp
    · simp
    · rintro p - hp
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (hsub _ ⟨(i, i), le_rfl⟩ h1 h2) hp
    · simp
  · have h0 : ∀ p : SymmetricIndex g, (if p.1.1 = i ∧ p.1.2 = j then symmetricDirectionCoefficients X p else 0) = 0 := by
      intro p
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      have hp := p.2
      rw [h1, h2] at hp
      exact absurd hp (not_le.2 h)
    rw [Finset.sum_eq_zero fun p _ => h0 p, Finset.sum_eq_single ⟨(j, i), h.le⟩]
    · simp [symmetricDirectionCoefficients, h.ne, hX.apply i j]
    · rintro p - hp
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (hsub _ ⟨(j, i), h.le⟩ h2 h1) hp
    · simp

section Entries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}

private lemma differentiableAt_mul_entry {P Q : E → Matrix (Fin g) (Fin g) ℂ}
    (hP : ∀ i j, DifferentiableAt ℂ (fun t => P t i j) x)
    (hQ : ∀ i j, DifferentiableAt ℂ (fun t => Q t i j) x) (i j : Fin g) :
    DifferentiableAt ℂ (fun t => (P t * Q t) i j) x := by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ => (hP i k).mul (hQ k j)

private lemma differentiable_at_det_of_entries {P : E → Matrix (Fin g) (Fin g) ℂ}
    (hP : ∀ i j, DifferentiableAt ℂ (fun t => P t i j) x) :
    DifferentiableAt ℂ (fun t => (P t).det) x := by
  simp only [Matrix.det_apply']
  exact DifferentiableAt.fun_sum fun σ _ =>
    (HasFDerivAt.finsetProd (u := Finset.univ) (g := fun i t => P t (σ i) i)
      fun i _ => (hP (σ i) i).hasFDerivAt).differentiableAt.const_mul _

private lemma differentiable_at_inv_entry {P : E → Matrix (Fin g) (Fin g) ℂ}
    (hP : ∀ i j, DifferentiableAt ℂ (fun t => P t i j) x) (h0 : (P x).det ≠ 0) (i j : Fin g) :
    DifferentiableAt ℂ (fun t => (P t)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine ((differentiable_at_det_of_entries hP).inv h0).mul (differentiable_at_det_of_entries fun k l => ?_)
  by_cases hk : k = j
  · simp [Matrix.updateRow_apply, hk]
  · simpa [Matrix.updateRow_apply, hk] using hP k l

private lemma differentiableAt_affine_entry {P : E → Matrix (Fin g) (Fin g) ℂ}
    (K L : Matrix (Fin g) (Fin g) ℂ) (hP : ∀ i j, DifferentiableAt ℂ (fun t => P t i j) x)
    (i j : Fin g) : DifferentiableAt ℂ (fun t => (K * P t + L) i j) x := by
  simp only [Matrix.add_apply]
  exact (differentiableAt_mul_entry (P := fun _ => K) (fun _ _ => differentiableAt_const _) hP i
    j).add_const (L i j)

end Entries

private lemma differentiableAt_perturbedPeriod_entry (τ : Matrix (Fin g) (Fin g) ℂ)
    (t₀ : SymmetricIndex g → ℂ) (i j : Fin g) :
    DifferentiableAt ℂ (fun t => perturbedPeriod τ t i j) t₀ := by
  simp only [perturbedPeriod, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact (differentiableAt_const _).add
    (DifferentiableAt.fun_sum fun p _ => (differentiableAt_apply p t₀).mul_const _)

private lemma differentiableAt_symplecticAction_entry
    (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (h0 : (symplecticDenominator γ τ).det ≠ 0) (i j : Fin g) :
    DifferentiableAt ℂ (fun t => symplecticAction2 γ (perturbedPeriod τ t) i j) 0 := by
  have hC := differentiableAt_perturbedPeriod_entry τ (0 : SymmetricIndex g → ℂ)
  unfold symplecticAction2 symplecticNumerator symplecticDenominator
  refine differentiableAt_mul_entry (differentiableAt_affine_entry _ _ hC)
    (differentiable_at_inv_entry (differentiableAt_affine_entry _ _ hC) ?_) i j
  simpa [perturbedPeriod_zero, symplecticDenominator] using h0

private def actionChartMap (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (t : SymmetricIndex g → ℂ) : SymmetricIndex g → ℂ :=
  symmetricDirectionCoefficients (symplecticAction2 γ (perturbedPeriod τ t) - symplecticAction2 γ τ)

private lemma actionChartMap_zero (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : actionChartMap γ τ 0 = 0 := by
  ext p
  simp [actionChartMap, symmetricDirectionCoefficients, perturbedPeriod_zero]

private lemma differentiableAt_actionChartMap (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (h0 : (symplecticDenominator γ τ).det ≠ 0) :
    DifferentiableAt ℂ (actionChartMap γ τ) 0 := by
  refine differentiableAt_pi.2 fun p => ?_
  have hE := differentiableAt_symplecticAction_entry γ τ h0 p.1.1 p.1.2
  by_cases hp : p.1.1 = p.1.2
  · simp only [actionChartMap, symmetricDirectionCoefficients, hp, ↓reduceIte, Matrix.sub_apply] at hE ⊢
    simp only [div_eq_mul_inv]
    exact (hE.sub_const _).mul_const _
  · simp only [actionChartMap, symmetricDirectionCoefficients, hp, ↓reduceIte, Matrix.sub_apply]
    exact hE.sub_const _

private lemma differentiableAt_theta_perturbed (hS : thetaConstantLocalSmoothness) {M : ℕ}
    {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : sourceSiegel σ) (c : ThetaCharacteristic g M) :
    DifferentiableAt ℂ (fun t => thetaConstant M (perturbedPeriod σ t) c) 0 := by
  obtain ⟨ε, hε, -, hd⟩ := hS g M σ hσ
  exact ((hd c).contDiffAt (Metric.ball_mem_nhds 0 hε)).differentiableAt one_ne_zero

theorem frame_nonvanishing_invariance_proof : frameInvarianceReduction := by
  intro hMatrixInput hInputAux hHomogeneousAux g M hM γ hγ τ hτ ⟨f, hf⟩
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨f, by rwa [Subsingleton.elim (symplecticAction2 γ τ) τ]⟩
  obtain ⟨π, ζ, hζ, -, hθ⟩ := hInputAux g M hM γ hγ
  have hMPos : 0 < M := ((f none).1 ⟨0, hg⟩).pos
  have hZetaNe : ∀ c, ζ c ≠ 0 := fun c h => by
    have := hζ c
    rw [h, zero_pow (by positivity)] at this
    exact zero_ne_one this
  have hPerturb : ∀ τ', sourceSiegel τ' → ∃ s : ℂ, s ≠ 0 ∧ ∀ c,
      thetaConstant M (symplecticAction2 γ τ') (π c) = s * ζ c * thetaConstant M τ' c := by
    intro τ' hτ'
    obtain ⟨s, A, N, hs, -, h⟩ := hθ τ' hτ'
    exact ⟨s, hs, fun c => by simpa [thetaConstant] using h 0 c⟩
  obtain ⟨hden, hMatrixSpec, -⟩ := hMatrixInput g γ hγ τ hτ
  obtain ⟨ε, hε, hEpsBall, -⟩ := hHomogeneousAux g M τ hτ
  set Φ := actionChartMap γ τ with hPhiDef
  set F : Option (SymmetricIndex g) → (SymmetricIndex g → ℂ) → ℂ :=
    fun s t => thetaConstant M (perturbedPeriod τ t) (f s) with hFDef
  set G : Option (SymmetricIndex g) → (SymmetricIndex g → ℂ) → ℂ :=
    fun s u => thetaConstant M (perturbedPeriod (symplecticAction2 γ τ) u) ((π ∘ f) s) with hGEq2
  have hF : ∀ s, DifferentiableAt ℂ (F s) 0 :=
    fun s => differentiableAt_theta_perturbed hHomogeneousAux hτ (f s)
  have hG : ∀ s, DifferentiableAt ℂ (G s) 0 :=
    fun s => differentiableAt_theta_perturbed hHomogeneousAux hMatrixSpec (π (f s))
  have hPhiZero11 : Φ 0 = 0 := actionChartMap_zero γ τ
  have hΦ : DifferentiableAt ℂ Φ 0 := differentiableAt_actionChartMap γ τ hden.ne_zero
  have hEventuallyMem : ∀ᶠ t in 𝓝 (0 : SymmetricIndex g → ℂ), sourceSiegel (perturbedPeriod τ t) :=
    Metric.eventually_nhds_iff.2 ⟨ε, hε, fun t ht => hEpsBall t (by simpa using ht)⟩
  have hEventuallyComm : ∀ᶠ t in 𝓝 (0 : SymmetricIndex g → ℂ),
      perturbedPeriod (symplecticAction2 γ τ) (Φ t) = symplecticAction2 γ (perturbedPeriod τ t) := by
    filter_upwards [hEventuallyMem] with t ht
    rw [hPhiDef, actionChartMap, perturbedPeriod_symmetricCoords _ _
      (((hMatrixInput g γ hγ _ ht).2.1.1).sub hMatrixSpec.1), add_sub_cancel]
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, thetaConstant M τ (f s₀) ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (det_eq_zero_of_column_eq_zero none fun s => by simp [h s])
  have hF0 : F s₀ 0 ≠ 0 := by simpa [hFDef, perturbedPeriod_zero] using hs₀
  have hEventuallyNe : ∀ᶠ t in 𝓝 (0 : SymmetricIndex g → ℂ), F s₀ t ≠ 0 :=
    (hF s₀).continuousAt.eventually_ne hF0
  set S : (SymmetricIndex g → ℂ) → ℂ := fun t => G s₀ (Φ t) * (ζ (f s₀) * F s₀ t)⁻¹ with hS4
  have hDiffAt3 : DifferentiableAt ℂ (G s₀) (Φ 0) := by rw [hPhiZero11]; exact hG s₀
  have hS : DifferentiableAt ℂ S 0 := by
    show DifferentiableAt ℂ (fun t => G s₀ (Φ t) * (ζ (f s₀) * F s₀ t)⁻¹) 0
    exact (DifferentiableAt.comp (x := 0) hDiffAt3 hΦ).mul
      (((hF s₀).const_mul _).inv (mul_ne_zero (hZetaNe _) hF0))
  have heq : ∀ s, (fun t => G s (Φ t)) =ᶠ[𝓝 0] fun t => S t * ζ (f s) * F s t := by
    intro s
    filter_upwards [hEventuallyMem, hEventuallyComm, hEventuallyNe] with t ht hc hNonzero
    obtain ⟨σ, -, hσ⟩ := hPerturb _ ht
    simp only [hGEq2, hS4, hFDef, hc, Function.comp_apply, hσ] at hNonzero ⊢
    field_simp [hZetaNe (f s₀)]
  have hS0 : S 0 ≠ 0 := by
    obtain ⟨σ, hSigmaMem, hσ⟩ := hPerturb τ hτ
    simp only [hS4, hGEq2, hFDef, hPhiZero11, perturbedPeriod_zero, Function.comp_apply, hσ] at hF0 ⊢
    simp [hSigmaMem, hZetaNe (f s₀), hF0]
  have key := det_jet_change_of_variables (fun s => ζ (f s)) hPhiZero11 hΦ hG hF hS heq
  refine ⟨π ∘ f, fun h => ?_⟩
  rw [frameDet_eq_jetMatrix_det _ _ hG] at h
  rw [← frameDet_eq_jetMatrix_det _ _ hF] at key
  rw [h, zero_mul] at key
  refine mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun s _ => hZetaNe _) hf)
    (mul_ne_zero (pow_ne_zero _ hS0) hS0) key.symm

end ArithmeticCore.AbelianHeights2
