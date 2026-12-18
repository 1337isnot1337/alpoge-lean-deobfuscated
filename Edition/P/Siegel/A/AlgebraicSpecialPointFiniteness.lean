/- Reading edition
Combines automorphism facts with degree bounds on coordinate ratios to show that, under
the stated special-set hypotheses, algebraic non-special points in closed sets yield only
finitely many special sets.
-/

import Mathlib
import P.Siegel.A.AbstractAtypicalIntersectionFramework
set_option autoImplicit false

namespace Siegel2.F

variable {κ : Type}

private theorem proportional_refl3 (x : κ → ℂ) : NonzeroScalarProportional x x := ⟨1, one_ne_zero, (one_smul ℂ x).symm⟩

private theorem proj_equiv_of_equiv_chain {a b y z : κ → ℂ} (hy : NonzeroScalarProportional a y) (hz : NonzeroScalarProportional b z) (hyz : NonzeroScalarProportional y z) :
    NonzeroScalarProportional a b := by
  obtain ⟨s, hs, rfl⟩ := hy
  obtain ⟨t, ht, rfl⟩ := hz
  obtain ⟨u, hu, h⟩ := hyz
  refine ⟨t⁻¹ * u * s, by simp [hs, ht, hu], funext fun c => ?_⟩
  have hc := congrFun h c
  simp only [Pi.smul_apply, smul_eq_mul] at hc ⊢
  calc b c = t⁻¹ * (t * b c) := by field_simp
    _ = t⁻¹ * u * s * a c := by rw [hc]; ring

private theorem degreeAtMost_of_proj_equiv {E : Subfield ℂ} {d : ℕ} {x y : κ → ℂ} (h : BoundedAlgebraicDegree E d x) (hp : NonzeroScalarProportional x y) :
    BoundedAlgebraicDegree E d y := by
  obtain ⟨L, hL, hr, hx⟩ := h
  obtain ⟨s, hs, rfl⟩ := hp
  refine ⟨L, hL, hr, fun c₀ c => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_div_mul_left _ _ hs]
  exact hx c₀ c

private theorem boundedDegreeRatios_mono {E : Subfield ℂ} {d D : ℕ} {x : κ → ℂ} (h : BoundedAlgebraicDegree E d x) (hdLeD : d ≤ D) :
    BoundedAlgebraicDegree E D x := by
  obtain ⟨L, hL, hr, hx⟩ := h
  exact ⟨L, hL, hr.trans hdLeD, hx⟩

private theorem exists_degree_bound_of_power_ineq (C : ℝ) (c k : ℕ) : ∃ D : ℕ, ∀ d : ℕ,
    (d : ℝ) ≤ C * ((c * d ^ k + 1 : ℕ) : ℝ) ^ (1 / (2 * (k : ℝ) + 2)) → d ≤ D := by
  refine ⟨⌈max C 1 ^ (2 * k + 2) * (c + 1)⌉₊, fun d hd => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hdNonneg
  · exact Nat.zero_le _
  set T : ℝ := ((c * d ^ k + 1 : ℕ) : ℝ) with hTDef
  set y : ℝ := T ^ (1 / (2 * (k : ℝ) + 2)) with hyDef2
  have hT : 0 ≤ T := Nat.cast_nonneg _
  have hy0 : 0 ≤ y := Real.rpow_nonneg hT _
  have hyT : y ^ (2 * k + 2) = T := by
    rw [hyDef2, ← Real.rpow_natCast, ← Real.rpow_mul hT]
    have hk : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have : 1 / (2 * (k : ℝ) + 2) * ((2 * k + 2 : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp
    rw [this, Real.rpow_one]
  have hOneLeCastD : (1 : ℝ) ≤ d := by exact_mod_cast hdNonneg
  have hM : (0 : ℝ) ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
  have h1 : (d : ℝ) ≤ max C 1 * y := hd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hy0)
  have h2 : (d : ℝ) ^ (2 * k + 2) ≤ max C 1 ^ (2 * k + 2) * T := by
    rw [← hyT, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 _
  have hdk : (1 : ℝ) ≤ (d : ℝ) ^ k := one_le_pow₀ hOneLeCastD
  have hTLePower : T ≤ ((c : ℝ) + 1) * (d : ℝ) ^ k := by
    rw [hTDef]
    push_cast
    nlinarith
  have h3 : (d : ℝ) ^ k * (d : ℝ) ^ (k + 2) ≤ (d : ℝ) ^ k * (max C 1 ^ (2 * k + 2) * ((c : ℝ) + 1)) := by
    rw [← pow_add, show k + (k + 2) = 2 * k + 2 by ring]
    calc (d : ℝ) ^ (2 * k + 2) ≤ max C 1 ^ (2 * k + 2) * T := h2
      _ ≤ max C 1 ^ (2 * k + 2) * (((c : ℝ) + 1) * (d : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hTLePower (by positivity)
      _ = (d : ℝ) ^ k * (max C 1 ^ (2 * k + 2) * ((c : ℝ) + 1)) := by ring
  have h4 : (d : ℝ) ^ (k + 2) ≤ max C 1 ^ (2 * k + 2) * ((c : ℝ) + 1) :=
    le_of_mul_le_mul_left h3 (by positivity)
  have h5 : (d : ℝ) ≤ (d : ℝ) ^ (k + 2) := le_self_pow₀ hOneLeCastD (by omega)
  exact_mod_cast (h5.trans h4).trans (Nat.le_ceil _)

private theorem closed_forms_of_closed_definedOver {A : Type} {X : Set A} {θ : A → κ → ℂ} {K : Set ℂ} {V : Set A}
    (hV : Closed2 X (formsOver θ K) V) : Closed2 X (coordForm θ) V ∧ V ⊆ X := by
  obtain ⟨T, hT, rfl⟩ := hV
  refine ⟨⟨T, fun f hf => ?_, rfl⟩, fun τ hτ => hτ.1⟩
  obtain ⟨k, P, hP, -, rfl⟩ := hT hf
  exact ⟨k, P, hP, fun _ => Set.mem_univ _, rfl⟩

end Siegel2.F

theorem Siegel2.F.special_algebraic_points_finite : Siegel2.F.GaloisTransitivity → Siegel2.F.hErrorNonneg2 → Siegel2.F.hFirstProduct2 := by
  classical
  intro hTower hPowLe A κ _ X θ 𝒯 specialSet sp hKernelTestBounds ζ hM hS hO E hE hζ hCx V hV
  obtain ⟨c, k, hCk⟩ := hCx
  obtain ⟨hVAux, hVBound⟩ := Siegel2.F.closed_forms_of_closed_definedOver hV
  obtain ⟨C, hC⟩ := hO V hVAux (1 / (2 * (k : ℝ) + 2)) (by positivity)
  obtain ⟨D, hD⟩ := Siegel2.F.exists_degree_bound_of_power_ineq C c k
  refine ((Set.finite_le_nat (c * D ^ k)).biUnion fun N _ => hS.fin N).subset ?_
  rintro _ ⟨p, hpV, halg, hnj, rfl⟩
  have hpX := hVBound hpV
  obtain ⟨d, σ, hSigmaMem, hSigmaSpec, hpd, hOrbitSpec⟩ := (hTower E hE).2.2 κ (θ p) (hM.ne p hpX) halg
  have hconj : ∀ i, ∃ q, Siegel2.F.GaloisRelated X θ (σ i) p q ∧
      Siegel2.F.dim X (Siegel2.F.coordForm θ) (sp q) = Siegel2.F.dim X (Siegel2.F.coordForm θ) (sp p) :=
    fun i => hS.is_galois_of_algebraic_alg_closed (σ i) (hSigmaMem i ζ hζ) p hpX
  choose q hq hCoordinateSpec using hconj
  have hqV : ∀ i, q i ∈ V ∧ ¬ Siegel2.F.IsOptimalAt X θ sp V (q i) := by
    intro i
    have hσ := ((hPowLe A κ X θ 𝒯 specialSet sp hKernelTestBounds ζ hM hS).2.2 (σ i) (hSigmaMem i ζ hζ)).2 p (q i) (hq i)
    obtain ⟨hmem, hImageSpec⟩ := (hσ.2 (E : Set ℂ) (hSigmaMem i)).2 V hV
    exact ⟨hmem.1 hpV, fun h => hnj (hImageSpec h)⟩
  have hExistsSizeBound : ∀ i, ∃ N ≤ c * d ^ k, hKernelTestBounds (sp (q i)) N := fun i =>
    hCk d (q i) (hq i).2.1 (Siegel2.F.degreeAtMost_of_proj_equiv (hSigmaSpec i) (hq i).2.2)
  have hinj : ∀ i j, Siegel2.NonzeroScalarProportional (θ (q i)) (θ (q j)) → i = j := fun i j h =>
    hOrbitSpec i j (Siegel2.F.proj_equiv_of_equiv_chain (hq i).2.2 (hq j).2.2 h)
  have hInjQ : Function.Injective q := fun i j h => hinj i j (by rw [h]; exact Siegel2.F.proportional_refl3 _)
  have hcard : (Finset.univ.image q).card = d := by
    rw [Finset.card_image_of_injective _ hInjQ, Finset.card_univ, Fintype.card_fin]
  have hdLeD : d ≤ D := by
    apply hD d
    by_contra hlt
    have hImagePointSpec : ∀ p' ∈ Finset.univ.image q, p' ∈ V ∧
        Siegel2.F.dim X (Siegel2.F.coordForm θ) (sp p') = Siegel2.F.dim X (Siegel2.F.coordForm θ) (sp p) ∧
        ∃ N ≤ c * d ^ k + 1, hKernelTestBounds (sp p') N := by
      intro p' hp'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨N, hN, hcx⟩ := hExistsSizeBound i
      exact ⟨(hqV i).1, hCoordinateSpec i, N, hN.trans (Nat.le_succ _), hcx⟩
    have hImagePairSpec : ∀ p' ∈ Finset.univ.image q, ∀ p'' ∈ Finset.univ.image q,
        Siegel2.NonzeroScalarProportional (θ p') (θ p'') → p' = p'' := by
      intro p' hp' p'' hp'' hPairCondition
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp''
      rw [hinj i j hPairCondition]
    obtain ⟨p', hp', hj⟩ := hC (Siegel2.F.dim X (Siegel2.F.coordForm θ) (sp p)) (c * d ^ k + 1) (Finset.univ.image q)
      (Nat.le_add_left 1 _) hImagePointSpec hImagePairSpec (by rw [hcard]; exact lt_of_not_ge hlt)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp'
    exact (hqV i).2 hj
  obtain ⟨N, hN, hcx⟩ := hCk D p hpX (Siegel2.F.boundedDegreeRatios_mono hpd hdLeD)
  exact Set.mem_biUnion hN ⟨(hS.least p hpX).1.1, hcx⟩
