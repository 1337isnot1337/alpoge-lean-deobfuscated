/- Reading edition
Transfers the property that a form vanishes on the images of coordinate axes from one
power-compatible parametrization to a lifted parametrization under an invariant
automorphism.
-/

import P.AdditionalResults.D.DiagonalSymmetryOfPowerParametrizations
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace SupplementaryConditions.TailControl
open MvPolynomial IntermediateField ArithmeticBackground Matrix SupplementaryConditions.TraceForms
open SupplementaryConditions.W (coeffMap5 mapAut_up_comm isMember_mapAut eval_comp_mapAut eval_pullback baseChange11 map_form_and_totalDegree)
noncomputable section
variable {κ K W : Type} [Field κ] [IsAlgClosed κ] [CharZero κ] [Field K] [IsAlgClosed K] [CharZero K] [Field W]
  [IsAlgClosed W] [CharZero W] [Algebra κ K] [Algebra K W] [Algebra κ W] [IsScalarTower κ K W]
  {f g : HomogeneousSelfMap κ 2} {b m m' e : ℕ} {ι ι' : Fin 3 → ArithmeticCompatibleForms K 1} {q q' : ArithmeticCompatibleForms K 2} {t : Fin 2 → W} {x x' : Fin 3 → W}

def VanishesToOrder (J : (Fin 2 → W) → Fin 3 → W) (H : ArithmeticCompatibleForms κ 2) : Prop := ∀ s i, s i = 0 → aeval (J s) H = 0
set_option maxHeartbeats 800000 in
theorem exists_lift_parametrization (I : ParametrizationQuotientProperty) (B : CurveParamFacts) (d2 : 2 ≤ f.d) (p : pairConsistencyIndicator m ι q) (w : HasBoundedPullbacks f b ι) (p' : pairConsistencyIndicator m' ι' q') (l : ℕ) (e0 : 0 < e)
    (k : ∀ s : Fin 2 → W, (f.pow l).map_mem2 (point2 ι s) = point2 ι' (s ^ e)) (ht : AlgebraicIndependent K t) {u : Fin 2 → W}
    (hu : u ^ e = t) (θ : W →ₐ[κ] W) (bi : Function.Bijective θ)
    (d : coeffMap5 θ (map (algebraMap K W) q) ∣ up W (f.pow l) (map (algebraMap K W) q))
    (hx : (f.pow l).map_mem2 (θ ∘ point2 ι t) = point2 ι t) : ∃ j : Fin 3 → ArithmeticCompatibleForms W 1, (∀ s : Fin 2 → W, (f.pow l).map_mem2 (point2 j s) = point2 ι (s ^ e)) ∧
      point2 j u = θ ∘ point2 ι t ∧ ∀ H : ArithmeticCompatibleForms κ 2, VanishesToOrder (W := W) (point2 j) H ↔ VanishesToOrder (W := W) (point2 ι) H := by
  obtain ⟨β, hβ⟩ : ∃ β, β = (θ : W →+* W).comp (algebraMap K W) := ⟨_, rfl⟩
  have hMapCompat : ∀ (ι : Fin 3 → ArithmeticCompatibleForms K 1) (s : Fin 2 → W), point2 (fun i => map β (ι i)) (θ ∘ s) = θ ∘ point2 ι s := fun ι s =>
    funext fun i => (eval_map _ _ _).trans (hβ ▸ (eval₂_comp_left (θ : W →+* W) _ s _).symm)
  have sj : ∀ s : Fin 2 → W, ∃ s', θ ∘ s' = s := bi.2.comp_left
  have hPowComp : ∀ s : Fin 2 → W, θ ∘ (s ^ e) = (θ ∘ s) ^ e := fun s => funext fun i => map_pow θ (s i) e
  have hEvalBind : ∀ (F : Fin 3 → ArithmeticCompatibleForms W 1) (G : ArithmeticCompatibleForms W 2) x, eval x (bind₁ F G) = eval (point2 F x) G := fun F G x => aeval_bind₁ x F G
  have P0 := (B K m ι q p).2.2.2.1 W
  have hMapPrime : pairConsistencyIndicator m' (fun i => map β (ι' i)) (map β q') := by
    have := (B K m' ι' q' p').2.2.2.1
    exact @this W _ _ β.toAlgebra
  have z : bind₁ (fun i => map β (ι' i)) (map (algebraMap K W) q) = 0 := MvPolynomial.funext fun s => by
    obtain ⟨s, rfl⟩ := sj s
    obtain ⟨r, rfl⟩ := exists_root_of_pow_eq e0 s
    obtain ⟨c, d⟩ := d
    rw [hEvalBind, hMapCompat, ← k, ← map_comp_algHom, ← eval_pullback, d, map_mul, eval_comp_mapAut, on p, map_zero, map_zero, zero_mul]
  have as := hMapPrime.prime.associated_of_dvd P0.prime (((B W _ _ _ hMapPrime).1 _ (form_and_totalDegree P0).1).1 z)
  obtain rfl : m' = m := (form_and_totalDegree hMapPrime).2.symm.trans ((le_antisymm (totalDegree_le_of_dvd_of_isDomain as.dvd P0.prime.ne_zero)
    (totalDegree_le_of_dvd_of_isDomain as.symm.dvd hMapPrime.prime.ne_zero)).trans (form_and_totalDegree P0).2)
  obtain ⟨M, M0, hM⟩ := (B W _ _ _ P0).2.2.1 _ ⟨⟨hMapPrime.hom.1, P0.hom.2⟩, hMapPrime.nz, P0.prime, z⟩
  simp only [param_map] at hM
  obtain ⟨n, ζ, hZetaTransfer, hζ⟩ := exists_root_of_unity_symmetry d2 w l e0 k
  obtain ⟨π, μ, hμ⟩ := mono I B w ht M0 (z := θ ∘ Pi.mulSingle 0 ζ) (fun c => hZetaTransfer (by simpa using bi.1 c)) n fun s => by
    obtain ⟨s, rfl⟩ := sj s
    rw [← hM, ← hM, hMapCompat, map_comp_algHom, ← hζ 0, ← map_comp_algHom, ← hMapCompat]
    exact congrArg (fun y => (f.pow n).map_mem2 (point2 _ y)) (funext fun i => (map_mul θ (Pi.mulSingle (M := fun _ => W) 0 ζ i) (s i)).symm)
  have k' : ∀ s : Fin 2 → W, (f.pow l).map_mem2 (point2 (fun i => map β (ι i)) s) = point2 ι (M *ᵥ s ^ e) := fun s => by
    obtain ⟨s, rfl⟩ := sj s
    rw [hMapCompat, map_comp_algHom, k, ← hMapCompat, hM, hPowComp]
  rw [← hMapCompat, k'] at hx
  obtain ⟨Δ, hDeltaNonzero, hΔ⟩ := inj (W := W) I B p
  have t0 : ∀ i, t i ≠ 0 := ht.ne_zero
  have u0 : ∀ i, u i ≠ 0 := fun i c => t0 i (by rw [← hu, Pi.pow_apply, c, zero_pow e0.ne'])
  obtain ⟨c, hc⟩ : ∃ c : W, M *ᵥ (θ ∘ t) ^ e = c • t := ⟨_ / t 0, funext (Fin.forall_fin_two.2
    ⟨(div_mul_cancel₀ _ (t0 0)).symm, by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, hΔ _ _ (mt (ht.eq_zero_of_aeval_eq_zero _) hDeltaNonzero) hx,
        mul_div_cancel_right₀ _ (t0 0)]⟩)⟩
  obtain ⟨i, hi⟩ := not_forall.1 fun c => t0 0 (congrFun (P0.nz t c) 0)
  have c1 : c ^ m' = 1 := mul_right_cancel₀ (b := point2 ι t i) (fun c => hi ((congrFun (param_map ι t) i).trans c))
    ((congrFun ((param_smul p.hom.1 c t).symm.trans (by rw [← hc, hx])) i).trans (one_mul _).symm)
  obtain ⟨a, ha⟩ : ∃ a : Fin 2 → W, ∀ i, a i * u (π.symm i) = θ (t i) := ⟨_, fun i => div_mul_cancel₀ _ (u0 _)⟩
  have a0 : ∀ i, a i ≠ 0 := fun i => left_ne_zero_of_mul ((ha i).trans_ne ((map_ne_zero θ).2 (t0 i)))
  have pj : ∀ s : Fin 2 → W, point2 (fun i => bind₁ (fun k => C (a k) * X (π.symm k)) (map β (ι i))) s
      = point2 (fun i => map β (ι i)) fun k => a k * s (π.symm k) := fun s => funext fun i =>
    (aeval_bind₁ s _ _).trans (by simp only [map_mul, aeval_X, aeval_C]; rfl)
  have hAevalThetaIff : ∀ (y : Fin 3 → W) (H : ArithmeticCompatibleForms κ 2), aeval (θ ∘ y) H = 0 ↔ aeval y H = 0 := fun y H =>
    (comp_aeval_apply y θ H).congr_left.symm.trans (map_eq_zero θ)
  refine ⟨_, fun s => ?_, (pj u).trans ((congrArg _ (funext ha)).trans (hMapCompat ι t)), fun H => ⟨fun h s i z => ?_, fun h s i z => ?_⟩⟩
  · rw [pj, k', ← one_smul W (point2 ι (s ^ e)), ← c1, ← param_smul p.hom.1]
    refine congrArg _ (funext fun i => mul_right_cancel₀ (t0 i) ?_)
    have := congrFun hc i
    rw [hμ, Pi.pow_apply, Function.comp_apply, ← ha, π.symm_apply_apply, mul_pow, show u i ^ e = t i from congrFun hu i,
      Pi.smul_apply, smul_eq_mul] at this
    rw [hμ, Pi.pow_apply, π.symm_apply_apply, mul_pow, Pi.smul_apply, smul_eq_mul, Pi.pow_apply]
    linear_combination s i ^ e * this
  · have := h (fun k => θ (s (π k)) / a (π k)) (π.symm i) (by simp [z])
    rw [pj] at this
    simp only [π.apply_symm_apply, mul_div_cancel₀ _ (a0 _)] at this
    exact (hAevalThetaIff _ H).1 ((congrArg (aeval · H) (hMapCompat ι s)).symm.trans this)
  · obtain ⟨s', e'⟩ := sj fun k => a k * s (π.symm k)
    rw [pj, ← e', hMapCompat, hAevalThetaIff]
    exact h s' (π i) (by simpa [z] using congrFun e' (π i))

end
end SupplementaryConditions.TailControl
