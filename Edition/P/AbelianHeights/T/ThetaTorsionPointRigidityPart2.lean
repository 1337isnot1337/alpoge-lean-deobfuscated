/- Reading edition
Combines theta projective invariance, even-level theta nonvanishing, and lifting and
injectivity hypotheses to show that matching torsion points between two period matrices
forces a global correspondence of points.
-/

module
public import P.AbelianHeights.T.ThetaLevelStepInterfacesPart2

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix MvPolynomial FaltingsHeightBounds

private lemma eval_smul_of_is_homogeneous14 {σ : Type*} {G : MvPolynomial σ ℂ} {k : ℕ}
    (hG : G.IsHomogeneous k) (κ : ℂ) (v : σ → ℂ) :
    eval (κ • v) G = κ ^ k * eval v G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hSupportSum : ∑ i ∈ d.support, d i = k := by
    have := hG (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hSupportSum]
  ring

private lemma weierstrass_point_nat_scale {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (c : ℕ)
    (p q : Fin g → ℤ) :
    periodVector2 τ (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j) =
      (c : ℂ) • periodVector2 τ p q := by
  unfold periodVector2
  have hp : (fun j => (((c : ℤ) * p j : ℤ) : ℂ)) = (c : ℂ) • fun j => (p j : ℂ) := by
    funext j; simp
  have hq : (fun j => (((c : ℤ) * q j : ℤ) : ℂ)) = (c : ℂ) • fun j => (q j : ℂ) := by
    funext j; simp
  rw [hp, hq, Matrix.mulVec_smul, smul_add]

private lemma torsion_point_eq_mul_level {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) {m c : ℕ}
    (hc : 0 < c) (p q : Fin g → ℤ) :
    scaledPeriodVector τ m p q =
      scaledPeriodVector τ (m * c) (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j) := by
  unfold scaledPeriodVector
  rw [weierstrass_point_nat_scale, smul_smul]
  congr 1
  have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  push_cast
  field_simp

private lemma torsion_match_extends_of_dvd (hV : EvenLevelThetaNonvanishing) {k : ℕ → ℕ}
    {m : ℕ → ℕ → ℕ → ℕ} (hk : HomogeneousDegreeSeparates k) (hm : TorsionVanishingLevel m)
    {g M : ℕ} (hM : 0 < M) (hmM : m g 2 (k g) ∣ M) : TorsionEquivExtends g M := by
  intro τ τ' hτ hτ' hAllZ z
  have hDvd := (hk g).2
  have hLevel := (hm g 2 (k g) two_pos (dvd_refl 2) (hk g).1).2
  obtain ⟨c, rfl⟩ := hmM
  have hc : 0 < c := Nat.pos_of_mul_pos_left hM
  have hy := hV g 2 τ z two_pos (dvd_refl 2) hτ
  obtain ⟨z', κ, hz'⟩ := hDvd τ' hτ' (thetaVector 2 τ z) hy fun G hG hGProp => by
    refine hLevel τ G hτ hG (fun p q => ?_) z
    rw [torsion_point_eq_mul_level τ hc p q]
    obtain ⟨μ, hμ, heq⟩ := hAllZ (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j)
    have h0 := hGProp (scaledPeriodVector τ' (m g 2 (k g) * c) (fun j => (c : ℤ) * p j)
      fun j => (c : ℤ) * q j)
    rw [heq, eval_smul_of_is_homogeneous14 hG] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hμ)
  have hκ : κ ≠ 0 := by
    rintro rfl
    exact hy (by simpa using hz')
  exact ⟨z', κ⁻¹, inv_ne_zero hκ, by rw [hz', smul_smul, inv_mul_cancel₀ hκ, one_smul]⟩

private lemma translation_relation_of_extension (hB : ThetaTorsionProjectiveInvariance)
    (holoLift : ProjectiveEqualityIsAffine) (hInj : thetaLevelTwoEquivTranslate)
    (hIndexJ : AffineTorsionGivesCongruenceSymplectic) {g M : ℕ} (hRelation46 : TorsionEquivExtends g M)
    (hM : 0 < M) (h2 : 2 ∣ M) : ThetaEquivSymplecticCongruent g M := by
  intro τ τ' hτ hτ' hAllZ
  have hBPair := fun p q => hB g 2 M τ τ' p q hM h2 hτ.1 hτ'.1 hAllZ
  obtain ⟨R, b, hF'⟩ := holoLift g τ τ' hτ hτ' (hRelation46 τ τ' hτ hτ' hBPair)
  have hTranslate : ∀ p q, ∃ p' q' : Fin g → ℤ, R *ᵥ scaledPeriodVector τ M p q + b =
      scaledPeriodVector τ' M p q + ((2 : ℕ) : ℂ) • periodVector2 τ' p' q' := by
    intro p q
    obtain ⟨κ₁, hκ₁, e₁⟩ := hF' (scaledPeriodVector τ M p q)
    obtain ⟨κ₂, hκ₂, e₂⟩ := hBPair p q
    rw [Nat.cast_ofNat]
    refine hInj g τ' _ _ hτ' ⟨κ₁ / κ₂, div_ne_zero hκ₁ hκ₂, ?_⟩
    rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hκ₂]
  exact hIndexJ g M τ τ' R b hM h2 hτ hτ' hF' hTranslate

theorem theta_torsion_rigidity : PointwiseEquivFromTransform := by
  intro hB hV holoLift hInj hIndexJ hC k m K hk hm hK g M hM hMPos hKM τ₁ τ₂ h₁ h₂ hAllZ z
  have hTwoDvd : 2 ∣ M := dvd_trans (dvd_mul_right 2 _) hMPos
  have hmM : m g 2 (k g) ∣ M := dvd_trans (dvd_mul_left _ 2) hMPos
  have hCong := translation_relation_of_extension hB holoLift hInj hIndexJ
    (torsion_match_extends_of_dvd hV hk hm hM hmM) hM hTwoDvd
  obtain ⟨γ, hγ, hcong, hτ⟩ := hCong τ₁ τ₂ h₁ h₂ hAllZ
  obtain ⟨ε, hEpsPos, hEpsSpec⟩ := (hK g 2 le_rfl).2 M hM hKM hTwoDvd γ hγ hcong
  obtain ⟨A, h, hh, hθ⟩ := hEpsSpec τ₁ h₁
  obtain ⟨κ, hκ, hKappaSpec⟩ := hAllZ
  subst hτ
  have key : ∀ c, h 0 * ε c = κ := by
    intro c
    obtain ⟨c', hcFirst, hcSecond⟩ := hC g M τ₁ c hM hTwoDvd h₁
    have e₁ := congrFun hKappaSpec c'
    have e₂ := hθ 0 c'
    rw [mulVec_zero] at e₂
    simp only [thetaConstant, Pi.smul_apply, smul_eq_mul] at e₁ hcSecond
    rw [hEpsPos c c' hcFirst]
    apply mul_right_cancel₀ hcSecond
    rw [← e₁, e₂]
  refine ⟨A *ᵥ z, h z * (κ / h 0), mul_ne_zero (hh z) (div_ne_zero hκ (hh 0)), ?_⟩
  funext c
  simp only [thetaVector, Pi.smul_apply, smul_eq_mul]
  rw [hθ z c, ← key c]
  field_simp [hh 0]

end ArithmeticCore.AbelianHeights2
