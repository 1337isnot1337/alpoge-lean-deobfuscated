/- Reading edition
Shows real-analytic matrix maps stay analytic under holomorphic and linear composition
with chain-rule formulas, flattens matrices linearly, and derives representation and
invariant projection statements from supplied inputs.
-/

import Mathlib
import P.MixedShimura.H.HeisenbergCocycleReductionStatements
import P.MixedShimura.H.HermitianTraceFormsAndSecondDerivatives
import P.Siegel.S.SymmetricCoordinatesAndMatrixCalculus
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization

theorem local_algebraicity : ConstancyFromCoverInputs := by
  intro hLocalInput G d e _ _ h S Γ hc hconn φ han hz p hp
  obtain ⟨r, hr, 𝓑, -, hB, hs⟩ := hc.loc p.1 (hc.mem p hp).1
  obtain ⟨-, -, σ, hσ, -⟩ := hs p hp (mem_ball_self hr)
  obtain ⟨h1, h2⟩ := hB σ hσ
  have hd : ∀ w ∈ ball p.1 r, DifferentiableAt ℝ (fun y => φ (y, σ y)) w := fun w hw =>
    (AnalyticAt.comp (f := fun y => (y, σ y)) (han _ (h2 w hw))
      (analyticAt_id.prod (h1 w hw).restrictScalars)).differentiableAt
  have h0 : Set.EqOn (fderiv ℝ fun y => φ (y, σ y)) 0 (ball p.1 r) := fun w hw => ContinuousLinearMap.ext fun z => by
    have hl : AnalyticAt ℂ (fun t : ℂ => w + t • z) 0 := by fun_prop
    have e0 : w + (0 : ℂ) • z = w := by simp
    have hw' : w + (0 : ℂ) • z ∈ ball p.1 r := by rwa [e0]
    have h3 := hz (fun t => (w + t • z, σ (w + t • z))) (hl.prod (AnalyticAt.comp_of_eq (h1 w hw) hl e0))
      ((hl.continuousAt.eventually (isOpen_ball.mem_nhds hw')).mono fun t ht => h2 _ ht)
    have h4 : HasFDerivAt (fun t : ℂ => w + t • z) (((ContinuousLinearMap.id ℂ ℂ).smulRight z).restrictScalars ℝ) 0 :=
      (((hasFDerivAt_id (𝕜 := ℂ) (0 : ℂ)).smul_const z).const_add w).restrictScalars ℝ
    have h5 := (HasFDerivAt.comp (f := fun t : ℂ => w + t • z) 0 (hd _ hw').hasFDerivAt h4).fderiv
    rw [show (fun t : ℂ => φ (w + t • z, σ (w + t • z))) = (fun y => φ (y, σ y)) ∘ fun t : ℂ => w + t • z from rfl,
      h5] at h3
    simpa using h3
  have key := hLocalInput G d e h S Γ hc hconn (fun q => ((φ q - φ (p.1, σ p.1) : ℝ) : ℂ))
    (fun q hq => (ofRealCLM.analyticAt _).comp ((han q hq).sub analyticAt_const))
    ⟨p.1, σ, (h1 _ (mem_ball_self hr)).continuousAt, Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw =>
      ⟨h2 w hw, by
        rw [isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
          (fun w hw => (hd w hw).differentiableWithinAt) h0 hw (mem_ball_self hr), sub_self, ofReal_zero]⟩⟩
  intro q hq
  rw [sub_eq_zero.1 (ofReal_eq_zero.1 (key p hp)), sub_eq_zero.1 (ofReal_eq_zero.1 (key q hq))]

section
variable {E E' m n m' n' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']

theorem analytic_comp_holomorphic {f : E → Matrix m n ℝ} {s : Set E} (hf : matrixAnalyticOn ℝ f s) {β : E' → E} {u : E'} (hβ : AnalyticAt ℂ β u)
    (hu : β u ∈ s) : matrixAnalyticOn ℝ (fun t => f (β t)) {u} := fun i j _ hx =>
  hx ▸ AnalyticAt.comp (f := β) (hf i j _ hu) hβ.restrictScalars

theorem deriv_comp_holomorphic {f : E → Matrix m n ℝ} {s : Set E} (hf : matrixAnalyticOn ℝ f s) {β : ℂ → E} {u : ℂ} (hβ : AnalyticAt ℂ β u)
    (hu : β u ∈ s) (w : ℂ) : hNoPrimeFactor ℝ (fun t => f (β t)) u w = hNoPrimeFactor ℝ f (β u) (fderiv ℂ β u w) ∧
      hNoPrimeFactor ℝ (fun t => f (β t)) u (I * w) = hNoPrimeFactor ℝ f (β u) (I • fderiv ℂ β u w) := by
  have h := fun w => matrixFderiv_comp (fun i j => (hf i j _ hu).differentiableAt) (hβ.differentiableAt.restrictScalars ℝ) w
  rw [hβ.differentiableAt.fderiv_restrictScalars ℝ] at h
  exact ⟨h w, by rw [← map_smul]; exact h _⟩

theorem analytic_linear_map_comp [Fintype m] [Fintype n] (T : Matrix m n ℝ →ₗ[ℝ] Matrix m' n' ℝ) {f : E → Matrix m n ℝ} {s : Set E}
    (hf : matrixAnalyticOn ℝ f s) : matrixAnalyticOn ℝ (fun x => T (f x)) s ∧ ∀ x ∈ s, ∀ w, hNoPrimeFactor ℝ (fun x => T (f x)) x w = T (hNoPrimeFactor ℝ f x w) :=
  ⟨fun i j x hx => analyticAt_linearFunctional_comp ((entryLinearMap ℝ ℝ i j).comp T) fun a b => hf a b x hx, fun x hx w => by
    ext i j
    exact fderiv_linearFunctional_comp ((entryLinearMap ℝ ℝ i j).comp T) (fun a b => (hf a b x hx).differentiableAt) w⟩
end

theorem pr_analyticAt {G g : ℕ} {d e : Type} [Fintype d] [Fintype e] {S : Set (ParameterFiberPair G d e)} {Γ : Subgroup (SubFamily G)}
    (X : PeriodicAnalyticData S Γ g) {q : ParameterFiberPair G d e} (hq : q ∈ S) : AnalyticAt ℂ (fun q : ParameterFiberPair G d e => X.pr q.2.1) q :=
  AnalyticAt.comp (f := fun q : ParameterFiberPair G d e => q.2.1) (X.hAnalytic2 q hq).1 (analyticAt_fst.comp analyticAt_snd)

theorem representation_projection_from_inputs : RepresentationProjectionFromInputs := by
  intro u1 _ hLinearInput hRangeInput hAuxBound2 hMapInput G d e _ _ h S Γ hc hconn g X p _ _ R K hK
  let Λ : Submodule ℤ (p → ℤ) := (K.restrictScalars ℤ).comap ((Int.castAddHom ℚ).toIntLinearMap.compLeft p)
  have hΛ : ∀ b, b ∈ Λ ↔ (fun i => (b i : ℚ)) ∈ K := fun _ => Iff.rfl
  have hst : ∀ γ : Γ, ∀ b ∈ Λ, R.ρ (X.π γ) *ᵥ b ∈ Λ := fun γ b hb => by
    rw [hΛ]
    convert hK γ _ ((hΛ b).1 hb) using 1
    funext i
    simp [mulVec, dotProduct]
  obtain ⟨r, B, hB, hinj, hC⟩ := hRangeInput p Λ
  set B' := B.map (Int.cast : ℤ → ℝ) with hB'
  have hcol : ∀ j, (fun i => B i j) ∈ Λ := fun j => (hB _).2 ⟨Pi.single j 1, by rw [mulVec_single_one]; rfl⟩
  have hLatticeMemRange : ∀ b ∈ Λ, (fun i => (b i : ℝ)) ∈ LinearMap.range B'.mulVecLin := fun b hb => by
    obtain ⟨k, rfl⟩ := (hB b).1 hb
    refine ⟨fun j => (k j : ℝ), funext fun i => ?_⟩
    simp [hB', mulVec, dotProduct]
  have hRealSpanEq : Submodule.span ℝ ((fun (x : p → ℚ) i => (x i : ℝ)) '' (K : Set (p → ℚ))) =
      LinearMap.range B'.mulVecLin := by
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨⟨n, hn⟩, h1⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
      choose b hb using h1
      have hb' : ∀ i, (b i : ℚ) = n * x i := fun i => by simpa using hb i
      have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hn)
      have := (LinearMap.range B'.mulVecLin).smul_mem (n : ℝ)⁻¹
        (hLatticeMemRange b ((hΛ b).2 (by rw [funext hb']; exact K.smul_mem (n : ℚ) hx)))
      refine Set.mem_of_eq_of_mem (funext fun i => ?_) this
      have h2 : (b i : ℝ) = n * x i := by exact_mod_cast hb' i
      simp [h2, hn']
    · rw [range_mulVecLin]
      refine Submodule.span_mono ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨_, (hΛ _).1 (hcol j), funext fun i => by simp [hB']⟩
  let L : Submodule ℝ (MatrixFamily g ℝ) := (LinearMap.range (mulLeftLinearMap (Fin r) ℝ B')).comap
    ((mulRightLinearMap p ℝ B').comp R.rep2)
  have hL : ∀ q ∈ S, ∀ q' ∈ S, imagPartMatrix (X.pr q.2.1) - imagPartMatrix (X.pr q'.2.1) ∈ L := fun q hq q' hq' => by
    choose c hc' using fun j => Submodule.span_le.2 (Set.image_subset_iff.2 hLatticeMemRange)
      (hAuxBound2 G d e h S Γ hc hconn g X p R Λ hst q hq q' hq' _ (hcol j))
    exact ⟨of fun k j => c j k, by ext i j; exact congrFun (hc' j) i⟩
  have aH : matrixAnalyticOn ℝ (fun v => evalAtMatrix R.Hp (imagPartMatrix v)) (heightSubmodule g) := fun i j v hWitness =>
    AnalyticAt.aeval_mvPolynomial (f := fun v (x : hNLeMul3 g × hNLeMul3 g) => imagPartMatrix v x.1 x.2)
      (fun x => (hLinearInput g).2.1 x.1 x.2 v hWitness) (R.Hp i j)
  let M : Point3 g → Matrix (Fin r) p ℝ := fun v => B'ᵀ * evalAtMatrix R.Hp (imagPartMatrix v)
  let Ψ : Point3 g → Matrix (Fin r) p ℝ := fun v => (M v * B')⁻¹ * M v
  obtain ⟨leftFactor, hLinearAux5⟩ := analytic_linear_map_comp (mulLeftLinearMap p ℝ B'ᵀ) aH
  obtain ⟨aG, hRightFactor⟩ := analytic_linear_map_comp (mulRightLinearMap (Fin r) ℝ B') (f := M) leftFactor
  have hG : ∀ v ∈ heightSubmodule g, (M v * B').PosDef := fun v hWitness => (R.pos v hWitness).conjTranspose_mul_mul_same hinj
  have hu : ∀ v ∈ heightSubmodule g, IsUnit (M v * B').det := fun v hWitness => (hG v hWitness).det_pos.ne'.isUnit
  have hPsiRegular : matrixAnalyticOn ℝ Ψ (heightSubmodule g) := ((u1 ℝ _ _).1 _ _ _ _ M
    (((u1 ℝ _ _).2.2 _ (fun v => M v * B') aG).2.2 fun v hWitness => (hu v hWitness).ne_zero) leftFactor).1
  have hPsiVanishes : ∀ v ∈ heightSubmodule g, ∀ w, hNoPrimeFactor ℝ imagPartMatrix v (I • w) ∈ L → hNoPrimeFactor ℝ Ψ v w = 0 := by
    rintro v hWitness w ⟨C, hC'⟩
    have ev := (hLinearInput g).1.mem_nhds hWitness
    have h1 : hNoPrimeFactor ℝ M v w = Cᵀ * M v := by
      have h2 : (hNoPrimeFactor ℝ (fun v => evalAtMatrix R.Hp (imagPartMatrix v)) v w)ᵀ = hNoPrimeFactor ℝ (fun v => evalAtMatrix R.Hp (imagPartMatrix v)) v w :=
        matrixDeriv_congr_eventually (f := fun v => (evalAtMatrix R.Hp (imagPartMatrix v))ᵀ) (Filter.mem_of_superset ev fun y hy => (R.pos y hy).1.eq) w
      have h3 : B' * C = R.rep2 (hNoPrimeFactor ℝ imagPartMatrix v (I • w)) * B' := hC'
      refine (hLinearAux5 v hWitness w).trans ?_
      rw [mulLeftLinearMap_apply, ← h2, R.shiftDerivation v hWitness, transpose_mul, ← Matrix.mul_assoc, ← transpose_mul, ← h3,
        transpose_mul, show (evalAtMatrix R.Hp (imagPartMatrix v))ᵀ = _ from (R.pos v hWitness).1.eq, Matrix.mul_assoc]
    have h4 : ∀ y ∈ heightSubmodule g, M y * B' * Ψ y = M y := fun y hy => mul_nonsing_inv_cancel_left _ _ (hu y hy)
    have h5 := ((u1 ℝ _ _).1 _ _ _ (fun v => M v * B') Ψ aG hPsiRegular).2 v hWitness w
    rw [matrixDeriv_congr_eventually (f' := M) (Filter.mem_of_superset ev h4), show hNoPrimeFactor ℝ (fun v => M v * B') v w = _ from hRightFactor v hWitness w, h1,
      mulRightLinearMap_apply, Matrix.mul_assoc Cᵀ, Matrix.mul_assoc Cᵀ, h4 v hWitness, left_eq_add] at h5
    rw [← nonsing_inv_mul_cancel_left _ (hNoPrimeFactor ℝ Ψ v w) (hu v hWitness), h5, Matrix.mul_zero]
  obtain ⟨q0, hQZeroMem⟩ := hconn.nonempty
  have hΨ : ∀ q ∈ S, Ψ (X.pr q0.2.1) = Ψ (X.pr q.2.1) := fun q hq => by
    ext i j
    refine hMapInput G d e h S Γ hc hconn.isPreconnected (fun q => Ψ (X.pr q.2.1) i j)
      (fun q hq => analytic_comp_holomorphic hPsiRegular (pr_analyticAt X hq) (X.hAnalytic2 q hq).2 i j q rfl) (fun β hβ hS => ?_) q0 hQZeroMem q hq
    have h0 := hS.self_of_nhds
    have hτ : AnalyticAt ℂ (fun t => X.pr (β t).2.1) 0 := AnalyticAt.comp (f := β) (pr_analyticAt X h0) hβ
    have h1 := matrixDeriv_mem_of_eventually_sub_mem L (fun i j => (analytic_comp_holomorphic (hLinearInput g).2.1 hτ (X.hAnalytic2 _ h0).2 i j 0 rfl).differentiableAt) _
      (hS.mono fun t ht => hL _ ht _ h0) (I * 1)
    rw [(deriv_comp_holomorphic (hLinearInput g).2.1 hτ (X.hAnalytic2 _ h0).2 1).2] at h1
    exact congrFun (congrFun ((deriv_comp_holomorphic hPsiRegular hτ (X.hAnalytic2 _ h0).2 1).1.trans (hPsiVanishes _ (X.hAnalytic2 _ h0).2 _ h1)) i) j
  have hPsiMulB : Ψ (X.pr q0.2.1) * B' = 1 := by
    rw [Matrix.mul_assoc]
    exact nonsing_inv_mul _ (hu _ (X.hAnalytic2 _ hQZeroMem).2)
  have hsy : ∀ q ∈ S, (evalAtMatrix R.Hp (imagPartMatrix (X.pr q.2.1)) * (B' * Ψ (X.pr q0.2.1))).IsSymm := fun q hq => by
    have h1 : (evalAtMatrix R.Hp (imagPartMatrix (X.pr q.2.1)))ᵀ = _ := (R.pos _ (X.hAnalytic2 q hq).2).1.eq
    have h2 : ((M (X.pr q.2.1) * B')⁻¹)ᵀ = _ := (hG _ (X.hAnalytic2 q hq).2).inv.1.eq
    rw [hΨ q hq, IsSymm]
    simp only [Ψ, transpose_mul, h2]
    simp only [M, transpose_mul, transpose_transpose, h1, Matrix.mul_assoc]
  generalize Ψ (X.pr q0.2.1) = ψ at hPsiMulB hsy
  have hfix : ∀ (k : Type) (C : Matrix (Fin r) k ℝ), B' * ψ * (B' * C) = B' * C := fun k C => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ψ, hPsiMulB, Matrix.one_mul]
  have hz : ∀ γ δ : Γ, γ * δ = 1 → R.ρ (X.π γ) * R.ρ (X.π δ) = 1 := fun γ δ e => by
    rw [← map_mul, ← map_mul, e, map_one, map_one]
  have hρ : ∀ γ : Γ, B' * ψ * (frameZeroSet (R.ρ (X.π γ)) * (B' * ψ)) = frameZeroSet (R.ρ (X.π γ)) * (B' * ψ) := fun γ => by
    obtain ⟨C, h1, -⟩ := hC _ _ (hz γ γ⁻¹ (mul_inv_cancel γ)) fun b hb => ⟨hst γ b hb, hst γ⁻¹ b hb⟩
    have h2 := congrArg (fun A => A.map (Int.castRingHom ℝ)) h1
    simp only [Matrix.map_mul] at h2
    rw [← Matrix.mul_assoc (frameZeroSet _), show frameZeroSet (R.ρ (X.π γ)) * B' = B' * frameZeroSet C from h2, Matrix.mul_assoc B' (frameZeroSet C) ψ, hfix]
  refine ⟨B' * ψ, hfix _ ψ, fun y => ?_, hsy, fun γ => ?_⟩
  · rw [hRealSpanEq]
    refine ⟨fun hy => ⟨ψ *ᵥ y, (mulVec_mulVec _ _ _).trans hy⟩, ?_⟩
    rintro ⟨c, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc, hPsiMulB, Matrix.mul_one]
  · have h1 := (hsy q0 hQZeroMem).eq
    have h2 := (hsy _ (hc.exists_stabilize_of_monotone γ.1 γ.2 q0 hQZeroMem)).eq
    have h3 := R.pos _ (X.hAnalytic2 _ (hc.exists_stabilize_of_monotone γ.1 γ.2 q0 hQZeroMem)).2
    have h4 : (frameZeroSet _)ᵀ * _ * frameZeroSet _ = _ := R.inv (X.π γ) _ (X.hAnalytic2 _ hQZeroMem).2
    have h5 : frameZeroSet (R.ρ (X.π γ)) * frameZeroSet (R.ρ (X.π γ⁻¹)) = 1 := by
      have := congrArg (fun A => A.map (Int.castRingHom ℝ)) (hz γ γ⁻¹ (mul_inv_cancel γ))
      simp only [Matrix.map_mul] at this
      exact this.trans (Matrix.map_one _ (map_zero _) (map_one _))
    have hRhoInvTranspose := congrArg transpose (hρ γ⁻¹)
    have h7 := congrArg transpose h5
    have hPsiFixed := hfix _ ψ
    rw [← X.stab γ q0 hQZeroMem] at h4
    rw [transpose_mul, show (evalAtMatrix R.Hp _)ᵀ = _ from (R.pos _ (X.hAnalytic2 _ hQZeroMem).2).1.eq] at h1
    rw [transpose_mul, show (evalAtMatrix R.Hp _)ᵀ = _ from h3.1.eq] at h2
    rw [← hρ γ]
    refine (((isUnit_iff_isUnit_det _).2 h3.det_pos.ne'.isUnit).mul_right_inj).1 ?_
    simp only [actFiber] at h2 ⊢
    generalize B' * ψ = P, frameZeroSet (R.ρ (X.π γ)) = ρ, frameZeroSet (R.ρ (X.π γ⁻¹)) = σ, evalAtMatrix R.Hp (imagPartMatrix (X.pr q0.2.1)) = H,
      evalAtMatrix R.Hp (imagPartMatrix (X.pr (act5 γ.1 q0.2.1))) = H' at *
    simp only [transpose_mul, transpose_one] at hRhoInvTranspose h7
    have hIntertwining : H' * (P * ρ) = Pᵀ * σᵀ * (H * P) := by
      rw [← h1, ← Matrix.mul_assoc _ Pᵀ, hRhoInvTranspose, ← h4, ← Matrix.mul_assoc, ← h2]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc σᵀ, h7, Matrix.one_mul]
    rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc H' _ P, hIntertwining]
    simp only [Matrix.mul_assoc, hPsiFixed]

def matrixFlattenEquiv (R m n : Type) [CommRing R] : Matrix m n R ≃ₗ[R] (m × n → R) where
  toFun x i := x i.1 i.2
  invFun y := of fun i j => y (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem blockDiagonal_mulVec_flatten2 {R m n : Type} [CommRing R] [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m m R)
    (x : Matrix m n R) : (blockDiagonal fun _ : n => A) *ᵥ matrixFlattenEquiv R m n x = matrixFlattenEquiv R m n (A * x) := by
  funext y
  show ∑ z, _ = ∑ j, _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [blockDiagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

theorem invariant_projection_from_inputs : InvariantProjectionFromInputs := by
  intro hWitness ht hAuxInput G g r d e _ _ h S Γ hc hconn X K hK
  obtain ⟨⟨R, r1, -, hRSpec⟩, -⟩ := hWitness g
  obtain ⟨Z, hZSpec, -, hZRho⟩ := (ht g _ (Fin r) R).2
  have hRhoBlockDiag : ∀ (k : Type) [CommRing k] γ, (Z.ρ γ).map (Int.cast : ℤ → k) = blockDiagonal fun _ => repMatrix k γ :=
    fun k _ γ => by rw [hZSpec, r1, blockDiagonal_map _ _ Int.cast_zero]; rfl
  obtain ⟨P, p1, p2, hPBound, hPSpec⟩ := hAuxInput G d e h S Γ hc hconn g X.toPeriodicAnalyticData _ Z (K.map (matrixFlattenEquiv ℚ _ _).toLinearMap) (by
    rintro γ _ ⟨x, hx, rfl⟩
    exact ⟨_, hK γ x hx, by rw [hRhoBlockDiag]; exact (blockDiagonal_mulVec_flatten2 _ _).symm⟩)
  have hm : ∀ x, P *ᵥ matrixFlattenEquiv ℝ _ _ x = matrixFlattenEquiv ℝ _ _ x ↔ x ∈ baseChangeSubmodule ℝ K := fun x => by
    rw [p2, Submodule.map_coe, Set.image_image, baseChangeSubmodule, ← Submodule.apply_mem_span_image_iff_mem_span
      (f := (matrixFlattenEquiv ℝ _ _).toLinearMap) (matrixFlattenEquiv ℝ _ _).injective, Set.image_image]
    rfl
  have hn : ∀ (H : MatrixFamily g ℝ) (x y : IsPowerProductForm g r ℝ),
      hodgeTracePairing H x y = matrixFlattenEquiv ℝ _ _ x ⬝ᵥ (blockDiagonal fun _ => H) *ᵥ matrixFlattenEquiv ℝ _ _ y := fun H x y => by
    rw [blockDiagonal_mulVec_flatten2, hodgeTracePairing, Matrix.mul_assoc, dotProduct, Fintype.sum_prod_type_right]
    rfl
  let T := (matrixFlattenEquiv ℝ (hNLeMul3 g) (Fin r)).symm.toLinearMap ∘ₗ P.mulVecLin ∘ₗ (matrixFlattenEquiv ℝ (hNLeMul3 g) (Fin r)).toLinearMap
  have hT : ∀ x, matrixFlattenEquiv ℝ _ _ (T x) = P *ᵥ matrixFlattenEquiv ℝ _ _ x := fun _ => rfl
  refine ⟨T, fun x => (hm _).1 (by rw [hT, mulVec_mulVec, p1]),
    fun x hx => (matrixFlattenEquiv ℝ _ _).injective ((hT x).trans ((hm x).2 hx)), fun γ x => (matrixFlattenEquiv ℝ _ _).injective ?_,
    fun p hp x y => ?_⟩
  · rw [hT, ← blockDiagonal_mulVec_flatten2, ← blockDiagonal_mulVec_flatten2, hT, mulVec_mulVec, mulVec_mulVec, ← hRhoBlockDiag]
    exact congrArg (· *ᵥ _) (hPSpec γ)
  · have h1 := (hPBound p hp).eq
    rw [transpose_mul, show (evalAtMatrix Z.Hp _)ᵀ = _ from (Z.pos _ (X.hAnalytic2 p hp).2).1.eq, hZRho, hRSpec] at h1
    rw [hn, hn, hT, hT, mulVec_mulVec, ← h1, ← mulVec_mulVec, dotProduct_mulVec _ Pᵀ, vecMul_transpose]

end MixedShimura2.AnalyticUniformization
