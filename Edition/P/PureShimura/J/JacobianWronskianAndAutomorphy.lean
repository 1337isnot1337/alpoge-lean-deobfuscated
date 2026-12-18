/- Reading edition
Computes Jacobian and Wronskian determinants via row scaling, expresses logarithmic matrix
derivatives through relation coefficients invariant under symmetries, and tracks
automorphy weights to produce frame charts.
-/

import P.PureShimura.T.ThetaCoordinateDominanceBounds
import P.MixedShimura.A.AlgebraicFieldsAndLogDerivatives
import P.PureShimura.S.StructureConstantAdjointAlgebra
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FunctionalTranscendence
open Matrix Complex Filter Topology Metric Siegel2.AnalyticUniformization MixedShimura2.AnalyticUniformization
open Siegel2 (NonzeroScalarProportional HasTranscendenceDegreeAtMost)
open PureShimura2.EntrywiseAnalyticAt (domainActionMatrix)

theorem rescaleUnit {κ : Type} [Fintype κ] {Ω : Set (κ → ℂ)} (op : IsOpen Ω) {𝓗 : Subalgebra ℂ ((κ → ℂ) → ℂ)}
    (hAnalytic2 : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F Ω) (shiftDerivation : ∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗) {h : (κ → ℂ) → ℂ} (hh : h ∈ 𝓗) :
    ∃ 𝓠 : Subalgebra ℂ ((κ → ℂ) → ℂ), 𝓗 ≤ 𝓠 ∧ (∀ φ ∈ 𝓠, (∀ v ∈ Ω, h v ≠ 0 → AnalyticAt ℂ φ v) ∧
      (∀ z, (fun v => fderiv ℂ φ v z) ∈ 𝓠) ∧ ∃ e : ℕ, ∃ F ∈ 𝓗, ∀ v ∈ Ω, h v ≠ 0 → φ v * h v ^ e = F v) ∧
      ∀ φ : (κ → ℂ) → ℂ, ∀ ψ ∈ 𝓠, (∀ v ∈ Ω, h v ≠ 0 → φ v * ψ v = h v) → (fun v => (φ v)⁻¹) ∈ 𝓠 := by
  refine ⟨{ carrier := {φ | ∃ e : ℕ, ∃ F ∈ 𝓗, ∀ v ∈ Ω, h v ≠ 0 → φ v * h v ^ e = F v}
            mul_mem' := fun ⟨e, F, a, b⟩ ⟨e', F', a', b'⟩ => ⟨e + e', _, mul_mem a a', fun v x y => by
              rw [Pi.mul_apply, Pi.mul_apply, ← b v x y, ← b' v x y]; ring⟩
            add_mem' := fun ⟨e, F, a, b⟩ ⟨e', F', a', b'⟩ => ⟨e + e', _, add_mem (mul_mem a (pow_mem hh e'))
              (mul_mem a' (pow_mem hh e)), fun v x y => by
                simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, ← b v x y, ← b' v x y]; ring⟩
            algebraMap_mem' := fun c => ⟨0, _, 𝓗.algebraMap_mem c, fun v _ _ => by simp⟩ },
    fun F a => ⟨0, F, a, fun v _ _ => by simp⟩, fun φ ⟨e, F, a, b⟩ => ?_, fun φ ψ ⟨e, F, a, b⟩ k =>
      ⟨e + 1, F, a, fun v x y => by
        rw [← b v x y, pow_succ', ← mul_assoc]
        nth_rewrite 1 [← k v x y]
        rw [inv_mul_cancel_left₀ (left_ne_zero_of_mul (k v x y ▸ y))]⟩⟩
  have ev : ∀ v ∈ Ω, h v ≠ 0 → ∀ᶠ y in 𝓝 v, y ∈ Ω ∧ h y ≠ 0 := fun v x y =>
    Filter.Eventually.and (op.mem_nhds x) ((hAnalytic2 h hh v x).continuousAt.eventually_ne y)
  have a1 : ∀ v ∈ Ω, h v ≠ 0 → AnalyticAt ℂ φ v := fun v x y =>
    ((hAnalytic2 F a v x).div ((hAnalytic2 h hh v x).pow e) (pow_ne_zero e y)).congr ((ev v x y).mono fun u z =>
      (eq_div_of_mul_eq (pow_ne_zero e z.2) (b u z.1 z.2)).symm)
  refine ⟨a1, fun z => ⟨e + e, _, sub_mem (mul_mem (shiftDerivation F a z) (pow_mem hh e)) (mul_mem a (shiftDerivation _ (pow_mem hh e) z)),
    fun v x y => ?_⟩, e, F, a, b⟩
  have : F =ᶠ[𝓝 v] φ * h ^ e := (ev v x y).mono fun u z => (b u z.1 z.2).symm
  simp only [Pi.sub_apply, Pi.mul_apply, this.fderiv_eq, ← b v x y, fderiv_mul (a1 v x y).differentiableAt
    (hAnalytic2 _ (pow_mem hh e) v x).differentiableAt, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Pi.pow_apply]
  ring
theorem entrywise_inv_mem_of_det_inv {X n : Type} [Fintype n] [DecidableEq n] {𝓜 : Subalgebra ℂ (X → ℂ)} {f : X → Matrix n n ℂ} (h : EntrywiseMem 𝓜 f)
    (d : (fun v => (f v).det⁻¹) ∈ 𝓜) : EntrywiseMem 𝓜 fun v => (f v)⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact h.adjoin_eq_ev.smul d
theorem det_row_scaling_eq_pow_mul {N : ℕ} (t : ℂ) (x d : Fin N → ℂ) (J : Matrix (Fin N) (Fin N) ℂ) {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (h0 : W 0 = Fin.cons t d) (h : ∀ k, W k.succ = Fin.cons (x k * t) fun p => t * J k p + x k * d p) :
    W.det = t ^ (N + 1) * J.det := by
  rw [det_eq_of_forall_row_eq_smul_add_const (B := of (Fin.cons (Fin.cons t d) fun k => Fin.cons 0 ((t • J) k)))
    (Fin.cons 0 x) 0 rfl fun i j => by
      refine Fin.cases ?_ (fun k => ?_) i
      · simp [h0]
      · refine Fin.cases ?_ (fun p => ?_) j <;> simp [h], det_succ_column_zero, Fin.sum_univ_succ,
    Finset.sum_eq_zero fun k _ => by simp, pow_succ', mul_assoc t, show t ^ N * J.det = (t • J).det by simp]
  simp only [Fin.val_zero, pow_zero, one_mul, add_zero]
  rfl
theorem projector_complement_vanishing {D : Datum2} (ch : N.BoundedFrobeniusPrime) (aut : N.domainAutomorphismProperties) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) :
    (1 - D.bracket2 D.y₀) * D.e2 (-D.co D.y₀ y) * D.bracket2 y = 0 := by
  obtain ⟨a1, a2, -⟩ := ((ch D).1 _ HasBoundedAnnihilatingPolynomial.basePoint_mem).2 y hy
  have i := HasBoundedAnnihilatingPolynomial.e2_neg_mul_self D.mem (a1 ▸ HasBoundedAnnihilatingPolynomial.adjoint_holoProj_eigen D.mem _ : D.complexAdjoint D.y₀ *ᵥ D.co D.y₀ y = -I • D.co D.y₀ y)
  have g := ((aut D).1 _ (((aut D).2.2 _ HasBoundedAnnihilatingPolynomial.basePoint_mem).2.1 _ a1)).2 (permutationTags D.y₀)
  refine Matrix.ext_of_mulVec_single fun k => ?_
  have e := HasBoundedAnnihilatingPolynomial.adjoint_antiholoProj_eigen (HasBoundedAnnihilatingPolynomial.mem_periodPoints_of_mem_domain hy) (Pi.single k 1)
  have z := HasBoundedAnnihilatingPolynomial.w0 (E := (D.complexAdjoint y).mulVecLin) (W := (ad D.L ℂ (permutationTags y - D.e2 (D.co D.y₀ y) *ᵥ permutationTags D.y₀)).mulVecLin) I_mul_I
    (HasBoundedAnnihilatingPolynomial.ResidueVector (HasBoundedAnnihilatingPolynomial.mem_periodPoints_of_mem_domain hy)) (HasBoundedAnnihilatingPolynomial.shift (a2.2 ▸ HasBoundedAnnihilatingPolynomial.adjoint_antiholoProj_eigen (HasBoundedAnnihilatingPolynomial.mem_periodPoints_of_mem_domain hy) _)) e
  rw [mulVecLin_apply, L.ad_sub, sub_mulVec, sub_eq_zero] at z
  rw [← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, zero_mulVec, HasBoundedAnnihilatingPolynomial.positive_proj_eq_self_of_eigen_I (y := D.y₀), sub_self]
  rw [← mulVec_smul, ← e, show D.complexAdjoint y *ᵥ _ = _ from z, mulVec_mulVec _ (D.complexAdjoint _), mulVec_mulVec _ (D.e2 _), Datum2.complexAdjoint,
    ← mul_one (ad D.L ℂ (_ *ᵥ _)), ← mul_eq_one_comm.1 i, ← mul_assoc (ad _ _ _), ← g, ← mul_assoc, ← mul_assoc, i, one_mul]

def base_scale_input {N : ℕ} (x : Fin N → (Fin N → ℂ) → ℂ) (v : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  of fun k p => fderiv ℂ (x k) v (Pi.single p 1)
theorem fderiv_eq_jacobian_mulVec {N : ℕ} (x : Fin N → (Fin N → ℂ) → ℂ) (v w : Fin N → ℂ) (k : Fin N) : fderiv ℂ (x k) v w = (base_scale_input x v *ᵥ w) k := by
  conv_lhs => rw [pi_eq_sum_univ' w, map_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
section
variable {N n : ℕ} (x : Fin N → (Fin N → ℂ) → ℂ) (G : (Fin N → ℂ) → SquareMatrix n ℂ)
def coordinateDerivativeMatrix (k : Fin N) (v : Fin N → ℂ) : SquareMatrix n ℂ := ∑ p, (base_scale_input x v)⁻¹ p k • ((G v)⁻¹ * hNoPrimeFactor ℂ G v (Pi.single p 1))
variable {x G} {v : Fin N → ℂ}
theorem matrixDeriv_relation_decomposition (h : IsUnit (base_scale_input x v).det) (h' : IsUnit (G v).det) (w : Fin N → ℂ) :
    hNoPrimeFactor ℂ G v w = G v * ∑ k, (base_scale_input x v *ᵥ w) k • coordinateDerivativeMatrix x G k v := by
  simp only [coordinateDerivativeMatrix, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Finset.mul_sum]
  conv_lhs => rw [pi_eq_sum_univ' w, matrixDeriv_sum_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_smul, mul_smul_comm, mul_nonsing_inv_cancel_left _ _ h']
  congr 1
  conv_lhs => rw [← one_mulVec w, ← nonsing_inv_mul _ h, ← mulVec_mulVec]
  generalize base_scale_input x v *ᵥ w = u
  simp only [mulVec, dotProduct, mul_comm]
theorem relationCoeff_invariant_under_map {s : (Fin N → ℂ) → Fin N → ℂ} {z : SquareMatrix n ℂ} (frame_matrix_derivative : DifferentiableAt ℂ s v)
    (h : ∀ u, u = v ∨ u = s v → IsUnit (base_scale_input x u).det ∧ IsUnit (G u).det ∧ (∀ k, AnalyticAt ℂ (x k) u) ∧
      ∀ i l, AnalyticAt ℂ (fun y => G y i l) u) (e : ∀ᶠ y in 𝓝 v, G (s y) = z * G y ∧ ∀ k, x k y = x k (s y)) (k : Fin N) :
    coordinateDerivativeMatrix x G k (s v) = coordinateDerivativeMatrix x G k v := by
  obtain ⟨a1, a2, -, hLast⟩ := h v (.inl rfl)
  obtain ⟨b1, b2, first_index_card_le_two_pow_T, hPart8⟩ := h _ (.inr rfl)
  have e2 : ∀ w, base_scale_input x (s v) *ᵥ fderiv ℂ s v w = base_scale_input x v *ᵥ w := fun w => funext fun l => by
    have : x l =ᶠ[𝓝 v] x l ∘ s := e.mono fun y hy => hy.2 l
    rw [← fderiv_eq_jacobian_mulVec, ← fderiv_eq_jacobian_mulVec, this.fderiv_eq, fderiv_comp v (first_index_card_le_two_pow_T l).differentiableAt frame_matrix_derivative]
    rfl
  have hDerivEq := matrixDeriv_relation_decomposition b1 b2 (fderiv ℂ s v ((base_scale_input x v)⁻¹ *ᵥ Pi.single k 1))
  rw [← matrixFderiv_comp (fun i l => (hPart8 i l).differentiableAt) frame_matrix_derivative, matrixDeriv_congr_eventually (e.mono fun _ hy => hy.1), matrixDeriv_const_mul _ hLast,
    matrixDeriv_relation_decomposition a1 a2, e2, ← mul_assoc, ← e.self_of_nhds.1, mulVec_mulVec, mul_nonsing_inv _ a1, one_mulVec] at hDerivEq
  simpa [Pi.single_apply] using (((isUnit_iff_isUnit_det _).2 b2).mul_left_cancel hDerivEq).symm
theorem quotient_algebra_memberships {Ω : Set (Fin N → ℂ)} {𝓠 : Subalgebra ℂ ((Fin N → ℂ) → ℂ)} {h t detFun2 : (Fin N → ℂ) → ℂ} {j k' : ℕ}
    {T : Fin N → (Fin N → ℂ) → ℂ} (hDerivClosed : ∀ φ ∈ 𝓠, ∀ z, (fun v => fderiv ℂ φ v z) ∈ 𝓠)
    (hInvariant16 : ∀ φ : (Fin N → ℂ) → ℂ, ∀ ψ ∈ 𝓠, (∀ v ∈ Ω, h v ≠ 0 → φ v * ψ v = h v) → (fun v => (φ v)⁻¹) ∈ 𝓠) (m0 : t ∈ 𝓠)
    (hTMem15 : ∀ k, T k ∈ 𝓠) (mG : EntrywiseMem 𝓠 G) (rho_inv_mul_rho : detFun2 ∈ 𝓠) (hhEq : ∀ v, h v = (G v).det ^ 2 * t v * detFun2 v ^ (k' + 1))
    (hDetEq12 : ∀ v ∈ Ω, t v ≠ 0 → detFun2 v = t v ^ (N + 1) * (base_scale_input (fun k y => T k y / t y) v).det) :
    (∀ k, (fun y => T k y / t y) ∈ 𝓠) ∧ (EntrywiseMem 𝓠 fun v => (t v ^ j)⁻¹ • G v) ∧
      ∀ k, EntrywiseMem 𝓠 (coordinateDerivativeMatrix (fun k y => T k y / t y) (fun v => (t v ^ j)⁻¹ • G v) k) := by
  have n1 : ∀ v, h v ≠ 0 → t v ≠ 0 := fun v n => right_ne_zero_of_mul (left_ne_zero_of_mul (hhEq v ▸ n))
  have m1 := mG.det
  have base_ad_cube_mul_vec := hInvariant16 t _ (mul_mem (pow_mem m1 2) (pow_mem rho_inv_mul_rho (k' + 1))) fun v _ _ => by
    simp only [hhEq, Pi.mul_apply, Pi.pow_apply]; ring
  have hPowSmul : EntrywiseMem 𝓠 fun v => (t v ^ j)⁻¹ • G v := by
    simp only [← inv_pow]
    exact EntrywiseMem.smul (pow_mem base_ad_cube_mul_vec j) mG
  have hMemQ2 := entrywise_inv_mem_of_det_inv hPowSmul (hInvariant16 _ _ (mul_mem (pow_mem (pow_mem m0 j) n) (mul_mem (mul_mem m1 m0) (pow_mem rho_inv_mul_rho (k' + 1))))
    fun v _ z => by
      have := n1 v z
      simp only [hhEq, Pi.mul_apply, Pi.pow_apply, det_smul, Fintype.card_fin, inv_pow]
      clear * - this
      field_simp)
  have hQuotMem : ∀ k, (fun y => T k y / t y) ∈ 𝓠 := fun k => by
    simp only [div_eq_mul_inv]
    exact mul_mem (hTMem15 k) base_ad_cube_mul_vec
  have hMemQ := entrywise_inv_mem_of_det_inv (f := base_scale_input fun k y => T k y / t y) (fun k p => hDerivClosed _ (hQuotMem k) _) (hInvariant16 _ _ (mul_mem (pow_mem m0 (N + 1))
    (mul_mem (mul_mem (pow_mem m1 2) m0) (pow_mem rho_inv_mul_rho k'))) fun v hWitness z => by
      simp only [hhEq, Pi.mul_apply, Pi.pow_apply]
      rw [← mul_assoc, mul_comm (det _), ← hDetEq12 v hWitness (n1 v z)]; ring)
  refine ⟨hQuotMem, hPowSmul, fun k i l => ?_⟩
  simp only [coordinateDerivativeMatrix, Matrix.sum_apply]
  exact finset_sum_mem _ fun p => EntrywiseMem.smul (hMemQ p k) (hMemQ2.mul fun i l => hDerivClosed _ (hPowSmul i l) _) i l
theorem det_jacobian_eq_pow_mul {t : (Fin N → ℂ) → ℂ} {T : Fin N → (Fin N → ℂ) → ℂ} (a0 : AnalyticAt ℂ t v) (a : ∀ k, AnalyticAt ℂ (T k) v)
    (z : t v ≠ 0) {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (h0 : W 0 = Fin.cons (t v) fun p => fderiv ℂ t v (Pi.single p 1))
    (h : ∀ k, W k.succ = Fin.cons (T k v) fun p => fderiv ℂ (T k) v (Pi.single p 1)) :
    W.det = t v ^ (N + 1) * (base_scale_input (fun k y => T k y / t y) v).det := by
  refine det_row_scaling_eq_pow_mul _ (fun k => T k v / t v) _ _ h0 fun k => ?_
  have : T k =ᶠ[𝓝 v] t * fun y => T k y / t y := (a0.continuousAt.eventually_ne z).mono
    fun y hy => (mul_div_cancel₀ _ hy).symm
  rw [h, div_mul_cancel₀ _ z, this.fderiv_eq, fderiv_mul a0.differentiableAt ((a k).fun_div a0 z).differentiableAt]
  rfl
end

variable {D : Datum2} {c : ThetaCoordinateChange D} {M : ℕ} (a : D.level2 M → (Fin c.N → ℂ) → Fin c.N → ℂ) (𝓗 : Subalgebra ℂ ((Fin c.N → ℂ) → ℂ))
def IsAutomorphicOfWeight (w : ℕ) (F : (Fin c.N → ℂ) → ℂ) : Prop := F ∈ 𝓗 ∧ ∀ γ, ∀ v ∈ c.Ω, F (a γ v) = D.idx5 (domainActionMatrix D γ.1) (c.pt v) ^ w * F v
variable {a 𝓗} {w w' : ℕ} {F F' : (Fin c.N → ℂ) → ℂ}
theorem IsAutomorphicOfWeight.mul (x : IsAutomorphicOfWeight a 𝓗 w F) (y : IsAutomorphicOfWeight a 𝓗 w' F') : IsAutomorphicOfWeight a 𝓗 (w + w') (F * F') :=
  ⟨mul_mem x.1 y.1, fun γ v hWitness => by rw [Pi.mul_apply, Pi.mul_apply, x.2 γ v hWitness, y.2 γ v hWitness]; ring⟩
theorem IsAutomorphicOfWeight.pow (x : IsAutomorphicOfWeight a 𝓗 w F) (e : ℕ) : IsAutomorphicOfWeight a 𝓗 (w * e) (F ^ e) :=
  ⟨pow_mem x.1 e, fun γ v hWitness => by rw [Pi.pow_apply, Pi.pow_apply, x.2 γ v hWitness, mul_pow, pow_mul]⟩
theorem IsAutomorphicOfWeight.det {G : (Fin c.N → ℂ) → SquareMatrix D.n ℂ} (m : EntrywiseMem 𝓗 G)
    (e : ∀ γ, ∀ v ∈ c.Ω, G (a γ v) = D.idx5 (domainActionMatrix D γ.1) (c.pt v) ^ w • (domainActionMatrix D γ.1 * G v)) :
    IsAutomorphicOfWeight a 𝓗 (w * (D.n * 2)) ((fun v => (G v).det) ^ 2) := ⟨pow_mem m.det 2, fun γ v hWitness => by
  have : (domainActionMatrix D γ.1).det ^ 2 = 1 := by
    rw [domainActionMatrix, ← Int.cast_det, ← Int.cast_pow, Int.isUnit_sq (Matrix.isUnits_det_units _), Int.cast_one]
  rw [Pi.pow_apply, Pi.pow_apply, e γ v hWitness, det_smul, det_mul, Fintype.card_fin, mul_pow, mul_pow, this, one_mul, ← pow_mul,
    ← pow_mul]⟩
theorem IsAutomorphicOfWeight.mul_left_of_invariant_quotient {h φ : (Fin c.N → ℂ) → ℂ} {e : ℕ} (x : IsAutomorphicOfWeight a 𝓗 w h) (m : F ∈ 𝓗) (b : ∀ v ∈ c.Ω, h v ≠ 0 → φ v * h v ^ e = F v)
    (i : ∀ γ, ∀ v ∈ c.Ω, h v ≠ 0 → a γ v ∈ c.Ω ∧ h (a γ v) ≠ 0 ∧ φ (a γ v) = φ v) : IsAutomorphicOfWeight a 𝓗 (w * (e + 1)) (F * h) :=
  ⟨mul_mem m x.1, fun γ v hWitness => by
    rw [Pi.mul_apply, Pi.mul_apply]
    by_cases n : h v = 0
    · rw [x.2 γ v hWitness, n, mul_zero, mul_zero, mul_zero, mul_zero]
    · obtain ⟨hGammaMem, hWitness2, hEvalEq⟩ := i γ v hWitness n
      rw [← b v hWitness n, ← b _ hGammaMem hWitness2, hEvalEq, x.2 γ v hWitness, pow_mul]
      ring⟩

theorem pre (hFrame33 : EntrywiseAnalyticAt.existsEquivariantMatrixForm) (hFinMod : DefiningMatrixHeightBound) (bounded_wronskian_power_expansion : BoundedWronskianPowerExpansion) {ρ WeightControlled AdmissibleSubspaceSequence} (hWeightCtrl : IsCompatibleChartData c M a ρ WeightControlled AdmissibleSubspaceSequence)
    (h₁ : ∀ γ, ∀ v ∈ c.Ω, a γ v ∈ c.Ω ∧ AnalyticAt ℂ (a γ) v) {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} {𝒯} (hM : 0 < M)
    (h3 : 3 ∣ M) (hB : D.Base M θ 𝒯) (c₀ : κ) (f : Fin c.N → κ) {v1} (hv1 : v1 ∈ c.Ω) :
    ∃ (G : (Fin c.N → ℂ) → SquareMatrix D.n ℂ) (μ h : (Fin c.N → ℂ) → ℂ), matrixAnalyticOn ℂ G c.Ω ∧ AnalyticOnNhd ℂ μ c.Ω ∧ AnalyticOnNhd ℂ h c.Ω ∧
      (∀ v ∈ c.Ω, (1 - D.bracket2 (c.pt v)) * G v * D.bracket2 D.y₀ = 0 ∧ ∀ γ, ∃ s : ℂ, s ≠ 0 ∧ G (a γ v) = s • (domainActionMatrix D γ.1 * G v)) ∧
      (θ (c.pt v1) c₀ ≠ 0 → IsUnit (base_scale_input (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v1).det → h v1 ≠ 0) ∧
      (∀ v ∈ c.Ω, h v ≠ 0 → (μ v ≠ 0 ∧ (G v).det ≠ 0) ∧ IsUnit (base_scale_input (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det ∧
        IsUnit ((μ v)⁻¹ • G v).det) ∧ ∀ k i l, ∃ Q Q' : MvPolynomial κ ℂ, ∀ v ∈ c.Ω, h v ≠ 0 →
        AnalyticAt ℂ (fun y => coordinateDerivativeMatrix (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) (fun v => (μ v)⁻¹ • G v) k y i l) v ∧
        MvPolynomial.eval (Siegel2.F.embed2 θ c₀ (c.pt v)) Q' ≠ 0 ∧
        coordinateDerivativeMatrix (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) (fun v => (μ v)⁻¹ • G v) k v i l =
          MvPolynomial.eval (Siegel2.F.embed2 θ c₀ (c.pt v)) Q * (MvPolynomial.eval (Siegel2.F.embed2 θ c₀ (c.pt v)) Q')⁻¹ := by
  obtain ⟨𝓗, hH, shiftDerivation, -, hPeriodModelAux⟩ := hFinMod D c
  have hPointMem := fun v hWitness => (c.bij.1 v hWitness).1
  have hAnalytic2 : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F c.Ω := fun F h =>
    ((hPeriodModelAux _).1 ((hH F).1 h).1).congr c.op.1 fun v hWitness => congrArg F (c.bij.1 v hWitness).2
  have up : ∀ φ ∈ D.polynomialGrowthFunctions, (fun v => φ (c.pt v)) ∈ 𝓗 := fun φ h =>
    (hH _).2 (mem_polynomialGrowth_of_eqOn h fun y hy => congrArg φ (c.bij.2 y hy).2.1)
  have f1 : ∀ {w φ}, D.IsAutomorphicForm M w φ → IsAutomorphicOfWeight a 𝓗 w fun v => φ (c.pt v) := fun {_ φ} h => ⟨up _ h.1, fun γ v hWitness =>
    (congrArg φ (hWeightCtrl.point2 γ hWitness)).trans (h.2 _ γ.2 _ (hPointMem v hWitness))⟩
  obtain ⟨k₀, hWeightCondition, full⟩ := hB.full
  have f2 : ∀ {w F}, IsAutomorphicOfWeight a 𝓗 (k₀ * w) F → ∃ Q : MvPolynomial κ ℂ, ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 →
      F v = θ (c.pt v) c₀ ^ w * MvPolynomial.eval (Siegel2.F.embed2 θ c₀ (c.pt v)) Q := fun {w F} x => by
    obtain ⟨Q, hDerivClosed, hInvariant16⟩ := (full w fun y => F (c.cd y)).1 ⟨(hH F).1 x.1, fun γ hγ y hy => by
      have := x.2 ⟨γ, hγ⟩ _ (c.bij.2 y hy).1
      rwa [(hWeightCtrl.1 _ _).1, (c.bij.2 y hy).2.1] at this⟩
    refine ⟨Q, fun v hWitness n => ?_⟩
    rw [← MixedShimura2.AnalyticUniformization.toFiltration_smul2 hDerivClosed, ← congrArg F (c.bij.1 v hWitness).2, hInvariant16 _ (hPointMem v hWitness)]
    exact congrArg (MvPolynomial.eval · Q) (funext fun k => (mul_div_cancel₀ _ n).symm)
  have hThetaWeight : ∀ k, D.IsAutomorphicForm M k₀ fun y => θ y k := fun k => mul_one k₀ ▸ (full 1 _).2
    ⟨.X k, MvPolynomial.isHomogeneous_X ℂ k, fun y _ => (MvPolynomial.eval_X k).symm⟩
  have hThetaTransform : ∀ k γ, ∀ v ∈ c.Ω, θ (c.pt (a γ v)) k = D.idx5 (domainActionMatrix D γ.1) (c.pt v) ^ k₀ * θ (c.pt v) k := fun k => (f1 (hThetaWeight k)).2
  have hThetaRegularity := fun k => (f1 (hThetaWeight k)).1
  have hMatrixPointMapNeZero : ∀ γ : D.level2 M, ∀ v ∈ c.Ω, D.idx5 (domainActionMatrix D γ.1) (c.pt v) ≠ 0 := fun γ v hWitness z => hB.model.ne _ (hPointMem _ (h₁ γ v hWitness).1)
    (funext fun k => (hThetaTransform k γ v hWitness).trans (by rw [z, zero_pow hWeightCondition.ne', zero_mul]; rfl))
  obtain ⟨j, hIndexProp, g1, g2, hBaseFormAux⟩ := ((tendsto_id.const_mul_atTop' hWeightCondition).eventually (hFrame33 D M hM h3 _ (hPointMem _ hv1))).exists
  have hBaseFormTransform : ∀ γ, ∀ v ∈ c.Ω, hIndexProp (c.pt (a γ v)) = D.idx5 (domainActionMatrix D γ.1) (c.pt v) ^ (k₀ * j) • (domainActionMatrix D γ.1 * hIndexProp (c.pt v)) :=
    fun γ v hWitness => (congrArg hIndexProp (hWeightCtrl.point2 γ hWitness)).trans ((hBaseFormAux _ (hPointMem v hWitness)).2 _ γ.2)
  have mG : EntrywiseMem 𝓗 fun v => hIndexProp (c.pt v) := fun i l => up _ (g1 i l)
  obtain ⟨detFun2, hAuxForm, hDetEq12⟩ : ∃ detFun2, IsAutomorphicOfWeight a 𝓗 ((c.N + 1) * k₀ + 1) detFun2 ∧ ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 →
      detFun2 v = θ (c.pt v) c₀ ^ (c.N + 1) * (base_scale_input (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det :=
    ⟨_, f1 (bounded_wronskian_power_expansion D c M k₀ (fun i y => θ y (Fin.cons (α := fun _ => κ) c₀ f i)) fun i => hThetaWeight _), fun v hWitness n => by
      rw [(c.bij.1 v hWitness).2]
      exact det_jacobian_eq_pow_mul (hAnalytic2 _ (hThetaRegularity c₀) v hWitness) (fun k => hAnalytic2 _ (hThetaRegularity (f k)) v hWitness) n rfl fun _ => rfl⟩
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hWeightCondition.ne'
  obtain ⟨h, w, hWeightedForm, hhEq⟩ : ∃ h w, IsAutomorphicOfWeight a 𝓗 ((k' + 1) * w) h ∧
      ∀ v, h v = (hIndexProp (c.pt v)).det ^ 2 * θ (c.pt v) c₀ * detFun2 v ^ (k' + 1) :=
    ⟨_, j * (D.n * 2) + 1 + ((c.N + 1) * (k' + 1) + 1), cast (congrArg (IsAutomorphicOfWeight a 𝓗 · _) (by ring))
      (((IsAutomorphicOfWeight.det mG hBaseFormTransform).mul (f1 (hThetaWeight c₀))).mul (hAuxForm.pow (k' + 1))), fun _ => rfl⟩
  clear f1 hThetaWeight full hH hPeriodModelAux up hFrame33 hFinMod bounded_wronskian_power_expansion
  obtain ⟨𝓠, le, hDerivClosed, hInvariant16⟩ := rescaleUnit c.op.1 hAnalytic2 shiftDerivation hWeightedForm.1
  obtain ⟨m1, rho_inv_mul_rho, base_ad_cube_mul_vec⟩ := quotient_algebra_memberships (j := j) (G := fun v => hIndexProp (c.pt v)) (fun φ x => (hDerivClosed φ x).2.1) hInvariant16 (le (hThetaRegularity c₀))
    (fun k => le (hThetaRegularity (f k))) (fun i l => le (mG i l)) (le hAuxForm.1) hhEq hDetEq12
  have n1 : ∀ v, h v ≠ 0 → θ (c.pt v) c₀ ≠ 0 := fun v n => right_ne_zero_of_mul (left_ne_zero_of_mul (hhEq v ▸ n))
  have hThetaPowAndDetNeZero : ∀ v ∈ c.Ω, h v ≠ 0 → (θ (c.pt v) c₀ ^ j ≠ 0 ∧ (hIndexProp (c.pt v)).det ≠ 0) ∧
      IsUnit (base_scale_input (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det ∧
      IsUnit ((θ (c.pt v) c₀ ^ j)⁻¹ • hIndexProp (c.pt v)).det := fun v hWitness n => by
    have x := pow_ne_zero j (n1 v n)
    have y := n1 v n
    rw [hhEq, hDetEq12 v hWitness y] at n
    have z := (pow_ne_zero_iff two_ne_zero).1 (left_ne_zero_of_mul (left_ne_zero_of_mul n))
    exact ⟨⟨x, z⟩, (right_ne_zero_of_mul ((pow_ne_zero_iff k'.succ_ne_zero).1 (right_ne_zero_of_mul n))).isUnit,
      ((det_smul _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero x)) z)).isUnit⟩
  refine ⟨fun v => hIndexProp (c.pt v), fun v => θ (c.pt v) c₀ ^ j, h, fun i l => hAnalytic2 _ (mG i l), hAnalytic2 _ (pow_mem (hThetaRegularity c₀) j), hAnalytic2 _ hWeightedForm.1,
    fun v hWitness => ⟨(hBaseFormAux _ (hPointMem v hWitness)).1, fun γ => ⟨_, pow_ne_zero _ (hMatrixPointMapNeZero γ v hWitness), hBaseFormTransform γ v hWitness⟩⟩, fun x y => ?_, hThetaPowAndDetNeZero, fun k i l => ?_⟩
  · rw [hhEq, hDetEq12 v1 hv1 x]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ g2) x) (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ x) y.ne_zero))
  obtain ⟨a1, -, e, F, mF, hFSpec⟩ := hDerivClosed _ (base_ad_cube_mul_vec k i l)
  obtain ⟨Q', p2⟩ := f2 (mul_assoc (k' + 1) w (e + 1) ▸ hWeightedForm.pow (e + 1))
  obtain ⟨Q, p1⟩ := f2 (mul_assoc (k' + 1) w (e + 1) ▸ hWeightedForm.mul_left_of_invariant_quotient mF hFSpec fun γ v hWitness n => by
    have n' : h (a γ v) ≠ 0 := (hWeightedForm.2 γ v hWitness).trans_ne (mul_ne_zero (pow_ne_zero _ (hMatrixPointMapNeZero γ v hWitness)) n)
    have k := fun u hu z => And.intro (hThetaPowAndDetNeZero u hu z).2.1 (And.intro (hThetaPowAndDetNeZero u hu z).2.2
      (And.intro (fun k => (hDerivClosed _ (m1 k)).1 u hu z) fun i l => (hDerivClosed _ (rho_inv_mul_rho i l)).1 u hu z))
    refine ⟨(h₁ γ v hWitness).1, n', congrFun (congrFun (relationCoeff_invariant_under_map (z := domainActionMatrix D γ.1) (h₁ γ v hWitness).2.differentiableAt
      (by rintro _ (rfl | rfl); exacts [k _ hWitness n, k _ (h₁ γ v hWitness).1 n'])
      (mem_of_superset (c.op.1.mem_nhds hWitness) fun y hy => ⟨?_, fun k => ?_⟩) _) i) l⟩
    · have := pow_ne_zero ((k' + 1) * j) (hMatrixPointMapNeZero γ y hy)
      beta_reduce
      rw [hBaseFormTransform γ y hy, hThetaTransform c₀ γ y hy, mul_pow, ← pow_mul, mul_smul_comm, smul_smul, _root_.mul_inv_rev,
        inv_mul_cancel_right₀ this]
    · beta_reduce
      rw [hThetaTransform _ γ y hy, hThetaTransform _ γ y hy, mul_div_mul_left _ _ (pow_ne_zero _ (hMatrixPointMapNeZero γ y hy))])
  refine ⟨Q, Q', fun v hWitness n => ?_⟩
  have nz := right_ne_zero_of_mul ((p2 v hWitness (n1 v n)).symm.trans_ne (pow_ne_zero (e + 1) n))
  refine ⟨a1 v hWitness n, nz, (eq_mul_inv_iff_mul_eq₀ nz).2 (mul_left_cancel₀ (pow_ne_zero (w * (e + 1)) (n1 v n)) ?_)⟩
  rw [← p1 v hWitness (n1 v n), mul_left_comm, ← p2 v hWitness (n1 v n), Pi.mul_apply, Pi.pow_apply, ← hFSpec v hWitness n, pow_succ, mul_assoc]

theorem frame_chart_exists : FrameChartFromInputs := by
  intro _ _ n0 ch aut hFrame33 hFinMod bounded_wronskian_power_expansion hAux D c M a ρ WeightControlled AdmissibleSubspaceSequence h₁ h₂ hWeightCtrl κ _ θ 𝒯 U P c₀ f hM h3 hB hP hU v1 hv1 inj
  have sub : ∀ v ∈ U.Ω, v ∈ c.Ω := U.boundary_condition_of_approx 1 (one_mem _)
  obtain ⟨G, μ, h, a1, a2, a3, b1, b2, first_index_card_le_two_pow_T, hPart8⟩ := pre hFrame33 hFinMod bounded_wronskian_power_expansion hWeightCtrl
    (fun γ v hWitness => ⟨((h₁ v hWitness).2 γ).1, ((h₁ v hWitness).2 γ).2.1⟩) hM h3 hB c₀ f (sub _ hv1)
  have hCoordFderiv : ∀ v ∈ U.Ω, ∀ k w, fderiv ℂ (fun y => U.x y (some (f k))) v w =
      (base_scale_input (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v *ᵥ w) k := fun v hWitness k w =>
    (DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (mem_of_superset (U.isOpen.mem_nhds hWitness)
      fun y hy => (hU y hy).2 (f k))) w).trans (fderiv_eq_jacobian_mulVec (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v w k)
  have hFderivInjectiveIff : ∀ v ∈ U.Ω, Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v) ↔
      IsUnit (base_scale_input (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det := fun v hWitness => by
    rw [fderiv_pi fun p => (analyticAt_pi_iff.1 (U.hAnalytic2 v hWitness) _).differentiableAt, ← isUnit_iff_isUnit_det,
      ← mulVec_injective_iff_isUnit]
    exact iff_of_eq (congrArg _ (funext fun w => funext fun k => hCoordFderiv v hWitness k w))
  have al : ∀ l, isAlgebraicOver {v ∈ U.Ω | h v ≠ 0} (fun v p => U.x v (some (f p))) fun v => U.x v l := fun l =>
    (hAux _ _ U P (fun p => some (f p)) hP l).imp fun _ z => ⟨z.1, fun v hWitness => z.2 v hWitness.1⟩
  refine ⟨⟨G, μ, fun p => some (f p), {v ∈ U.Ω | h v ≠ 0}, _, fun i l => (a1 i l).mono sub, fun γ _ v hWitness => ?_,
    fun v hWitness => ?_, isOpen_iff_mem_nhds.2 fun v hWitness => Filter.Eventually.and (U.isOpen.mem_nhds hWitness.1)
      ((a3 v (sub v hWitness.1)).continuousAt.eventually_ne hWitness.2), ⟨hv1, b2 (hU _ hv1).1 ((hFderivInjectiveIff _ hv1).1 inj)⟩, fun _ hWitness => hWitness.1,
    fun v hWitness => (hFderivInjectiveIff v hWitness.1).2 (first_index_card_le_two_pow_T v (sub v hWitness.1) hWitness.2).2.1, fun v hWitness => a2 v (sub v hWitness.1),
    fun v hWitness => (first_index_card_le_two_pow_T v (sub v hWitness.1) hWitness.2).1, fun k i l v hWitness => (hPart8 k i l).elim fun _ x => x.elim fun _ y =>
      (y v (sub v hWitness.1) hWitness.2).1, fun v hWitness z => (matrixDeriv_relation_decomposition (first_index_card_le_two_pow_T v (sub v hWitness.1) hWitness.2).2.1 (first_index_card_le_two_pow_T v (sub v hWitness.1) hWitness.2).2.2 z).trans
        (congrArg _ (Finset.sum_congr rfl fun k _ => congrArg (· • _) (hCoordFderiv v hWitness.1 k z).symm)), al, fun k i l => ?_⟩, rfl⟩
  · rw [act_of_mem γ (sub v hWitness)]
    exact ((b1 v (sub v hWitness)).2 γ).imp fun s x => ⟨x.1, x.2.trans
      (congrArg (fun z : SquareMatrix D.n ℤ => s • (z.map (Int.cast : ℤ → ℂ) * G v)) (hWeightCtrl.1 γ v).2.symm)⟩
  · have e := (b1 v (sub v hWitness)).1
    have hWitness := sub v hWitness
    change (1 - D.bracket2 D.y₀) * AdmissibleSubspaceSequence.map (MvPolynomial.eval v) * G v * D.bracket2 D.y₀ = 0
    rw [mul_assoc, sub_mul, one_mul, sub_eq_zero] at e
    rw [(hWeightCtrl.2 v).2, ← c.co hWitness, mul_assoc, e, ← mul_assoc, projector_complement_vanishing ch aut (c.bij.1 v hWitness).1, zero_mul]
  · obtain ⟨Q, Q', p⟩ := hPart8 k i l
    obtain ⟨r1, -, r2, hR2Spec, -⟩ := n0 _ _ {v ∈ U.Ω | h v ≠ 0} fun v p => U.x v (some (f p))
    have ar : ∀ k, isAlgebraicOver {v ∈ U.Ω | h v ≠ 0} (fun v p => U.x v (some (f p))) fun v => Siegel2.F.embed2 θ c₀ (c.pt v) k := fun k =>
      (al (some k)).imp fun _ z => ⟨z.1, fun v hWitness => (congrArg _ ((hU v hWitness.1).2 k).symm).trans (z.2 v hWitness)⟩
    exact (r2 _ _ (r1 _ _ Q ar) (hR2Spec _ (r1 _ _ Q' ar) fun v hWitness => (p v (sub v hWitness.1) hWitness.2).2.1)).2.imp fun R z =>
      ⟨z.1, fun v hWitness => (congrArg _ (p v (sub v hWitness.1) hWitness.2).2.2).trans (z.2 v hWitness)⟩
end PureShimura2.FunctionalTranscendence
