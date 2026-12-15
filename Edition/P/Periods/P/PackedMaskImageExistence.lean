/- Reading edition
Collects lemmas about embedding sections through an inverse matrix pair, lattice
translation factors and common conjugate points, used to produce packed mask images and
recover torsion differences.
-/

import P.Periods.A.ArithmeticThetaSystemHomomorphisms
import P.Periods.C.ConcreteEstimateInterfaces

namespace PeriodLatticeRealization.ConcreteEstimates.ExistsPackedMaskImage

open Transcendence.K Torsion5 Matrix ArithmeticThetaSystem

variable {g k m q q' : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : ArithmeticThetaSystem g k Γ} {σ : Γ}
  {ψ ψ' : Fin m → V (Fin g) → ℂ} {f : (Fin g → ℂ) → Fin m → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {D C : Matrix (Fin m) (Fin m) ℂ} {ι : Type} [Fintype ι] {Φ Φ' : ι → V (Fin g) → ℂ}

theorem surjective2 (X : ArithmeticThetaSystem g k Γ) (z : Fin g → ℂ) : ∃ x, remaining_condition X.Ω x = z := by
  obtain ⟨R, hR⟩ := X.siegelProof.exists_differential_equiv_rat
  exact ⟨R.symm z, by rw [← hR]; exact R.apply_symm_apply z⟩

theorem map_sub2 (X : ArithmeticThetaSystem g k Γ) (x y : V (Fin g)) : remaining_condition X.Ω (x - y) = remaining_condition X.Ω x - remaining_condition X.Ω y := by
  obtain ⟨R, hR⟩ := X.siegelProof.exists_differential_equiv_rat
  rw [← hR, map_sub]

theorem matrix_inverse_on_image (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (remaining_condition X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) (hC : ∀ x, (ψ · x) = C *ᵥ (ψ' · x)) (z : Fin g → ℂ) :
    C *ᵥ (D *ᵥ f z) = f z := by
  obtain ⟨x, rfl⟩ := surjective2 X z
  obtain ⟨κ, hKappaNe6, e⟩ := hκ x
  have := hC x
  rw [hD, e, mulVec_smul, mulVec_smul] at this
  exact (smul_right_injective _ hKappaNe6 this).symm

theorem lattice_translate_factor (q : ℕ) {l : RatCharSpace (Fin g)} (hl : l ∈ X.lattice) (x : V (Fin g)) :
    ∃ e : ℂ, e ≠ 0 ∧ ∀ F, IsLatticeSection X.Ω X.lattice q F → F (x + withTensor l) = e * F x := by
  refine ⟨(ex ((q : ℝ) * sym (withTensor l) x))⁻¹, inv_ne_zero (ex_ne_zero2 _), fun F h => ?_⟩
  have := congrFun (h.2 l hl) x
  rw [translateWitt] at this
  rw [← this, ← mul_assoc, inv_mul_cancel₀ (ex_ne_zero2 _), one_mul]

omit [Fintype ι] in
theorem exists_common_conjugate_point (hψ' : ∀ j, IsLatticeSection X.Ω X.lattice q (ψ' j))
    (hConjPsi : ∀ j, ConjugateOnRationalClasses σ.1 (X.action σ) (ψ j) (ψ' j)) (hPhiPrimeSection : ∀ i, IsLatticeSection X.Ω X.lattice q' (Φ' i))
    (hConjPhi : ∀ i, ConjugateOnRationalClasses σ.1 (X.action σ) (Φ i) (Φ' i)) (a : RatCharSpace (Fin g)) :
    ∃ a', (∀ j, σ.1 (ψ j (withTensor a)) = ψ' j (withTensor a')) ∧ ∀ i, σ.1 (Φ i (withTensor a)) = Φ' i (withTensor a') := by
  obtain ⟨n, n₀, ha⟩ := X.exists_nsmul_mem a
  obtain ⟨a', h⟩ := X.exists_labelSymmetry σ (n := 2 * n) (by positivity) a
  exact ⟨a', fun j => conj_eval_of_section (hψ' j) (hConjPsi j) n₀ ha h, fun i => conj_eval_of_section (hPhiPrimeSection i) (hConjPhi i) n₀ ha h⟩

omit [Fintype ι] in
theorem exists_scalar_proportional (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (remaining_condition X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) {φ : ι → (Fin g → ℂ) → ℂ}
    (hCond11 : ∀ i a, Φ' i a = ex (((q' : ℝ) : ℂ) * (hcLe2 a.1 ⬝ᵥ remaining_condition X.Ω a)) * φ i (remaining_condition X.Ω a)) (x : V (Fin g)) :
    ∃ s : ℂ, s ≠ 0 ∧ (fun p : Fin m × ι => ψ' p.1 x * Φ' p.2 x) =
      s • fun p => (D *ᵥ f (remaining_condition X.Ω x)) p.1 * φ p.2 (remaining_condition X.Ω x) := by
  obtain ⟨κ, hKappaNe6, e⟩ := hκ x
  refine ⟨κ * ex (((q' : ℝ) : ℂ) * (hcLe2 x.1 ⬝ᵥ remaining_condition X.Ω x)), mul_ne_zero hKappaNe6 (ex_ne_zero2 _), funext fun p => ?_⟩
  have h₁ : ψ' p.1 x = κ * (D *ᵥ f (remaining_condition X.Ω x)) p.1 := by
    have := congrFun (hD x) p.1
    rw [e, mulVec_smul] at this
    exact this
  rw [Pi.smul_apply, h₁, hCond11, smul_eq_mul]
  ring

theorem cone2 (E : IsProjectiveLatticeEmbedding f Λ) (hΛ : ∀ a, remaining_condition X.Ω a ∈ Λ ↔ a ∈ X.periodLattice3)
    (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (remaining_condition X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) (hC : ∀ x, (ψ · x) = C *ᵥ (ψ' · x))
    (hψ' : ∀ j, IsLatticeSection X.Ω X.lattice q (ψ' j)) (hPhiPrimeSection : ∀ i, IsLatticeSection X.Ω X.lattice q' (Φ' i))
    (ne' : ∀ x, ∃ i, Φ' i x ≠ 0) {φ : ι → (Fin g → ℂ) → ℂ} (hφ : ∀ i, Differentiable ℂ (φ i))
    (hCond11 : ∀ i a, Φ' i a = ex (((q' : ℝ) : ℂ) * (hcLe2 a.1 ⬝ᵥ remaining_condition X.Ω a)) * φ i (remaining_condition X.Ω a)) :
    Cone Set.univ fun z (p : Fin m × ι) => (D *ᵥ f z) p.1 * φ p.2 z := by
  obtain ⟨R, hR⟩ := X.siegelProof.exists_differential_equiv_rat
  have hRightInv (z : Fin g → ℂ) : remaining_condition X.Ω (R.symm z) = z := by rw [← hR]; exact R.apply_symm_apply z
  have hDBound := matrix_inverse_on_image hκ hD hC
  let dMap : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) := LinearMap.toContinuousLinearMap D.mulVecLin
  let cMap : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) := LinearMap.toContinuousLinearMap C.mulVecLin
  have hDApply2 (v) : dMap v = D *ᵥ v := by simp [dMap]
  have hCApply3 (v) : cMap v = C *ᵥ v := by simp [cMap]
  have hMulVecDeriv (u) : HasFDerivAt (fun z => D *ᵥ f z) (dMap.comp (fderiv ℂ f u)) u := by
    have := dMap.hasFDerivAt.comp u (E.differentiable u).hasFDerivAt
    simpa only [Function.comp_def, hDApply2] using this
  have hDfDiff : Differentiable ℂ fun z => D *ᵥ f z := fun u => (hMulVecDeriv u).differentiableAt
  have hProdDiff : Differentiable ℂ fun z (p : Fin m × ι) => (D *ᵥ f z) p.1 * φ p.2 z :=
    differentiable_pi.2 fun p => (differentiable_pi.1 hDfDiff p.1).mul (hφ p.2)
  have hMulVecNeZero2 (z) : D *ᵥ f z ≠ 0 := fun o => E.ne_zero z (by rw [← hDBound z, o, mulVec_zero])
  have φ₀ (z) : ∃ i, φ i z ≠ 0 := by
    obtain ⟨i, hi⟩ := ne' (R.symm z)
    refine ⟨i, fun o => hi ?_⟩
    rw [hCond11, hRightInv, o, mul_zero]
  refine ⟨isOpen_univ, isPreconnected_univ, analyticOnNhd_of_differentiableOn2 isOpen_univ hProdDiff.differentiableOn,
    fun z _ o => ?_, ?_, fun u _ t c ht => ?_⟩
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 (hMulVecNeZero2 z)
    obtain ⟨i, hi⟩ := φ₀ z
    exact mul_ne_zero hj hi (congrFun o (j, i))
  · obtain ⟨K, hK, cover⟩ := E.compact
    refine ⟨K, hK, Set.subset_univ _, fun z _ => ?_⟩
    obtain ⟨w, hw, hzw⟩ := cover z
    have mem : R.symm z - R.symm w ∈ X.periodLattice3 := (hΛ _).1 (by rwa [map_sub2, hRightInv, hRightInv])
    obtain ⟨l, hl, el⟩ := ArithmeticThetaSystem.mem_periodLattice_iff5.1 mem
    have hSymmEq : R.symm z = R.symm w + withTensor l := by rw [el]; abel
    obtain ⟨e₁, -, h₁⟩ := lattice_translate_factor q hl (R.symm w)
    obtain ⟨e₂, -, h₂⟩ := lattice_translate_factor q' hl (R.symm w)
    obtain ⟨s, s₀, hs⟩ := exists_scalar_proportional hκ hD hCond11 (R.symm z)
    obtain ⟨t, -, ht⟩ := exists_scalar_proportional hκ hD hCond11 (R.symm w)
    rw [hRightInv] at hs ht
    refine ⟨w, hw, s⁻¹ * (e₁ * e₂) * t, funext fun p => ?_⟩
    have a₁ := congrFun hs p
    have a₂ := congrFun ht p
    simp only [Pi.smul_apply, smul_eq_mul] at a₁ a₂ ⊢
    rw [hSymmEq, h₁ _ (hψ' _), h₂ _ (hPhiPrimeSection _)] at a₁
    have a₃ : (D *ᵥ f z) p.1 * φ p.2 z = s⁻¹ * (e₁ * ψ' p.1 (R.symm w) * (e₂ * Φ' p.2 (R.symm w))) := by
      rw [a₁, inv_mul_cancel_left₀ s₀]
    rw [a₃]
    linear_combination (s⁻¹ * e₁ * e₂) * a₂
  · obtain ⟨i₀, hi₀⟩ := φ₀ u
    have d₁ : HasFDerivAt (fun z (p : Fin m × ι) => (D *ᵥ f z) p.1 * φ p.2 z) (fderiv ℂ _ u) u :=
      (hProdDiff u).hasFDerivAt
    have key (j) : (D *ᵥ fderiv ℂ f u t) j * φ i₀ u + (D *ᵥ f u) j * fderiv ℂ (φ i₀) u t =
        c * ((D *ᵥ f u) j * φ i₀ u) := by
      have a := hasFDerivAt_pi'.1 d₁ (j, i₀)
      have b := ((ContinuousLinearMap.proj j).hasFDerivAt.comp u (hMulVecDeriv u)).mul ((hφ i₀) u).hasFDerivAt
      have := congrArg (· t) (a.unique b)
      have h := congrFun ht (j, i₀)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, _root_.add_apply,
        _root_.smul_apply, smul_eq_mul, hDApply2, Function.comp_apply] at this
      simp only [Pi.smul_apply, smul_eq_mul] at h
      rw [this] at h
      linear_combination h
    have e : D *ᵥ fderiv ℂ f u t = ((c * φ i₀ u - fderiv ℂ (φ i₀) u t) / φ i₀ u) • D *ᵥ f u := by
      funext j
      have := key j
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination this
    have d₂ : HasFDerivAt f (cMap.comp (dMap.comp (fderiv ℂ f u))) u := by
      have := cMap.hasFDerivAt.comp u (hMulVecDeriv u)
      simpa only [Function.comp_def, hCApply3, hDBound] using this
    refine E.hNondegenerate16 u t ((c * φ i₀ u - fderiv ℂ (φ i₀) u t) / φ i₀ u) ?_
    rw [(E.differentiable u).hasFDerivAt.unique d₂]
    simp only [ContinuousLinearMap.comp_apply, hCApply3, hDApply2, e, mulVec_smul, hDBound]

theorem exists_nonvanishing_point (E : IsProjectiveLatticeEmbedding f Λ) (hΛ : ∀ a, remaining_condition X.Ω a ∈ Λ ↔ a ∈ X.periodLattice3)
    (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (remaining_condition X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) (hC : ∀ x, (ψ · x) = C *ᵥ (ψ' · x))
    (hψ : ∀ j, IsLatticeSection X.Ω X.lattice q (ψ j)) (hψ' : ∀ j, IsLatticeSection X.Ω X.lattice q (ψ' j))
    (hConjPsi : ∀ j, ConjugateOnRationalClasses σ.1 (X.action σ) (ψ j) (ψ' j))
    (hΦ : ∀ i, IsLatticeSection X.Ω X.lattice q' (Φ i)) (hPhiPrimeSection : ∀ i, IsLatticeSection X.Ω X.lattice q' (Φ' i))
    (hConjPhi : ∀ i, ConjugateOnRationalClasses σ.1 (X.action σ) (Φ i) (Φ' i)) (ne' : ∀ x, ∃ i, Φ' i x ≠ 0) (a : V (Fin g)) :
    ∃ u c, ∀ j i, σ.1 (ψ j a * Φ i a) = c * (ψ' j u * Φ' i u) := by
  choose φ hφ hCond11 using fun i => (hPhiPrimeSection i).1
  have K := cone2 E hΛ hκ hD hC hψ' hPhiPrimeSection ne' hφ hCond11
  by_cases v₀ : (fun p : Fin m × ι => σ.1 (ψ p.1 a * Φ p.2 a)) = 0
  · exact ⟨0, 0, fun j i => by simpa using congrFun v₀ (j, i)⟩
  obtain ⟨z, -, c, hc⟩ := K.exists_defining_polynomials v₀ fun P hP => by
    let H : V (Fin g) → ℂ := fun x =>
      MvPolynomial.eval (fun p : Fin m × ι => ψ p.1 x * Φ p.2 x) (P.map (σ.1.symm : ℂ →+* ℂ))
    have key (x) : σ.1 (H x) = MvPolynomial.eval (fun p : Fin m × ι => σ.1 (ψ p.1 x * Φ p.2 x)) P := by
      have e : (σ.1 : ℂ →+* ℂ).comp (σ.1.symm : ℂ →+* ℂ) = RingHom.id ℂ := by ext; simp
      have := MvPolynomial.hom_eval₂ P (σ.1.symm : ℂ →+* ℂ) (σ.1 : ℂ →+* ℂ)
        (fun p : Fin m × ι => ψ p.1 x * Φ p.2 x)
      rw [e] at this
      simpa [H, MvPolynomial.eval_map] using this
    have Hc : Continuous H := (MvPolynomial.continuous_eval _).comp
      (continuous_pi fun p => (hψ p.1).1.continuous2.mul (hΦ p.2).1.continuous2)
    have H₀ : H = 0 := Hc.ext_on dense_isRat continuous_zero fun x hx => (exists_rational_eq hx).elim fun b e => by
      rw [← e]
      obtain ⟨b', h₁, h₂⟩ := exists_common_conjugate_point hψ' hConjPsi hPhiPrimeSection hConjPhi b
      obtain ⟨s, -, hs⟩ := exists_scalar_proportional hκ hD hCond11 (withTensor b')
      refine σ.1.injective ?_
      rw [key, Pi.zero_apply, map_zero]
      have : (fun p : Fin m × ι => σ.1 (ψ p.1 (withTensor b) * Φ p.2 (withTensor b))) =
          s • fun p => (D *ᵥ f (remaining_condition X.Ω (withTensor b'))) p.1 * φ p.2 (remaining_condition X.Ω (withTensor b')) := by
        rw [← hs]
        funext p
        rw [map_mul, h₁, h₂]
      rw [this]
      exact hP _ trivial s
    have := key a
    rw [H₀, Pi.zero_apply, map_zero] at this
    exact this.symm
  obtain ⟨u, rfl⟩ := surjective2 X z
  obtain ⟨s, s₀, hs⟩ := exists_scalar_proportional hκ hD hCond11 u
  refine ⟨u, c * s⁻¹, fun j i => ?_⟩
  have e₁ := congrFun hc (j, i)
  have e₂ := congrFun hs (j, i)
  simp only [Pi.smul_apply, smul_eq_mul] at e₁ e₂
  rw [e₁, e₂]
  field_simp

theorem sub_mem_period_of_proportional (E : IsProjectiveLatticeEmbedding f Λ) (hΛ : ∀ a, remaining_condition X.Ω a ∈ Λ ↔ a ∈ X.periodLattice3)
    (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (remaining_condition X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) (hC : ∀ x, (ψ · x) = C *ᵥ (ψ' · x)) {u u' : V (Fin g)} {c c' : ℂ}
    (c₀ : c ≠ 0) (h : c • (ψ' · u) = c' • (ψ' · u')) : u - u' ∈ X.periodLattice3 := by
  obtain ⟨κ, hKappaNe6, e⟩ := hκ u
  obtain ⟨κ', -, e'⟩ := hκ u'
  have := congrArg (C *ᵥ ·) h
  simp only [hD, e, e', mulVec_smul, matrix_inverse_on_image hκ hD hC] at this
  rw [smul_smul, smul_smul] at this
  refine (hΛ _).1 ?_
  rw [map_sub2]
  refine (E.fibre _ _).1 ⟨(c * κ)⁻¹ * (c' * κ'), ?_⟩
  rw [mul_smul, ← this, ← mul_smul, inv_mul_cancel₀ (mul_ne_zero c₀ hKappaNe6), one_smul]

end PeriodLatticeRealization.ConcreteEstimates.ExistsPackedMaskImage
