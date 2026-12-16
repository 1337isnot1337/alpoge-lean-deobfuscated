/- Reading edition
Derives the Galois bounded finiteness statement from automorphism extension properties of
ℂ and an independence principle, using projective equivalence and degree monotonicity of
support conditions.
-/

import Mathlib
import P.MixedShimura.O.OptimalSubvarietyFinitenessStatements

set_option autoImplicit false

namespace MixedShimura2.GaloisFinitenessProof

variable {κ : Type}

private theorem proportional_refl2 (x : κ → ℂ) : Siegel2.NonzeroScalarProportional x x := ⟨1, one_ne_zero, (one_smul ℂ x).symm⟩

private theorem proportional_of_chain {a b y z : κ → ℂ} (hy : Siegel2.NonzeroScalarProportional a y) (hz : Siegel2.NonzeroScalarProportional b z)
    (hyz : Siegel2.NonzeroScalarProportional y z) : Siegel2.NonzeroScalarProportional a b := by
  obtain ⟨s, hs, rfl⟩ := hy
  obtain ⟨t, ht, rfl⟩ := hz
  obtain ⟨u, hu, h⟩ := hyz
  refine ⟨t⁻¹ * u * s, by simp [hs, ht, hu], funext fun c => ?_⟩
  have hc := congrFun h c
  simp only [Pi.smul_apply, smul_eq_mul] at hc ⊢
  calc b c = t⁻¹ * (t * b c) := by field_simp
    _ = t⁻¹ * u * s * a c := by rw [hc]; ring

private theorem of_proportional2 {E : Subfield ℂ} {d : ℕ} {x y : κ → ℂ} (h : Siegel2.F.BoundedAlgebraicDegree E d x)
    (hp : Siegel2.NonzeroScalarProportional x y) : Siegel2.F.BoundedAlgebraicDegree E d y := by
  obtain ⟨L, hL, hr, hx⟩ := h
  obtain ⟨s, hs, rfl⟩ := hp
  refine ⟨L, hL, hr, fun c₀ c => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_div_mul_left _ _ hs]
  exact hx c₀ c

private theorem mono_degree2 {E : Subfield ℂ} {d D : ℕ} {x : κ → ℂ} (h : Siegel2.F.BoundedAlgebraicDegree E d x)
    (hDLe21 : d ≤ D) : Siegel2.F.BoundedAlgebraicDegree E D x := by
  obtain ⟨L, hL, hr, hx⟩ := h
  exact ⟨L, hL, hr.trans hDLe21, hx⟩

private theorem exists_bound_of_le_root (C : ℝ) (c k : ℕ) : ∃ D : ℕ, ∀ d : ℕ,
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
  have h3 : (d : ℝ) ^ k * (d : ℝ) ^ (k + 2) ≤
      (d : ℝ) ^ k * (max C 1 ^ (2 * k + 2) * ((c : ℝ) + 1)) := by
    rw [← pow_add, show k + (k + 2) = 2 * k + 2 by ring]
    calc (d : ℝ) ^ (2 * k + 2) ≤ max C 1 ^ (2 * k + 2) * T := h2
      _ ≤ max C 1 ^ (2 * k + 2) * (((c : ℝ) + 1) * (d : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hTLePower (by positivity)
      _ = (d : ℝ) ^ k * (max C 1 ^ (2 * k + 2) * ((c : ℝ) + 1)) := by ring
  have h4 : (d : ℝ) ^ (k + 2) ≤ max C 1 ^ (2 * k + 2) * ((c : ℝ) + 1) :=
    le_of_mul_le_mul_left h3 (by positivity)
  have h5 : (d : ℝ) ≤ (d : ℝ) ^ (k + 2) := le_self_pow₀ hOneLeCastD (by omega)
  exact_mod_cast (h5.trans h4).trans (Nat.le_ceil _)

private theorem closed_coordForm_of_closed {A : Type} {X : Set A} {θ : A → κ → ℂ} {K : Set ℂ} {V : Set A}
    (hV : Siegel2.F.Closed2 X (Siegel2.F.formsOver θ K) V) : Siegel2.F.Closed2 X (Siegel2.F.coordForm θ) V ∧ V ⊆ X := by
  obtain ⟨T, hT, rfl⟩ := hV
  refine ⟨⟨T, fun f hf => ?_, rfl⟩, fun τ hτ => hτ.1⟩
  obtain ⟨k, P, hP, -, rfl⟩ := hT hf
  exact ⟨k, P, hP, fun _ => Set.mem_univ _, rfl⟩

theorem galois_bounded_finiteness : Siegel2.F.GaloisTransitivity → Siegel2.F.hErrorNonneg2 → MixedShimura2.GaloisBoundedFinitenessStatement := by
  classical
  intro hTower3 hAux47 A κ _ X θ 𝒯 setPredicate sp sizePredicate ζ hM hS hO E hE hζ V hV c k
  obtain ⟨hVSpec, hVCondition⟩ := closed_coordForm_of_closed hV
  obtain ⟨C, hC⟩ := hO V hVSpec (1 / (2 * (k : ℝ) + 2)) (by positivity)
  obtain ⟨D, hD⟩ := exists_bound_of_le_root C c k
  refine ((Set.finite_le_nat (c * D ^ k)).biUnion fun N _ => hS.fin N).subset ?_
  rintro _ ⟨p, hpV, halg, hnj, rfl, hcx⟩
  have hpX := hVCondition hpV
  obtain ⟨d, σ, hSigmaMem, hSigmaSpec, hpd, hOrbitSpec⟩ := (hTower3 E hE).2.2 κ (θ p) (hM.ne p hpX) halg
  have hconj : ∀ i, ∃ q, Siegel2.F.GaloisRelated X θ (σ i) p q ∧
      Siegel2.F.dim X (Siegel2.F.coordForm θ) (sp q) = Siegel2.F.dim X (Siegel2.F.coordForm θ) (sp p) :=
    fun i => hS.is_galois_of_algebraic_alg_closed (σ i) (hSigmaMem i ζ hζ) p hpX
  choose q hq hCoordinateSpec using hconj
  have hqV : ∀ i, q i ∈ V ∧ ¬ Siegel2.F.IsOptimalAt X θ sp V (q i) := by
    intro i
    have hσ := ((hAux47 A κ X θ 𝒯 setPredicate sp sizePredicate ζ hM hS).2.2 (σ i) (hSigmaMem i ζ hζ)).2 p (q i) (hq i)
    obtain ⟨hmem, hImageSpec⟩ := (hσ.2 (E : Set ℂ) (hSigmaMem i)).2 V hV
    exact ⟨hmem.1 hpV, fun h => hnj (hImageSpec h)⟩
  have hExistsSizeBound : ∀ i, ∃ N ≤ c * d ^ k, sizePredicate (sp (q i)) N := fun i =>
    ⟨c * d ^ k, le_rfl, hcx (σ i) (hSigmaMem i) (q i) (hq i) d (of_proportional2 (hSigmaSpec i) (hq i).2.2)⟩
  have hinj : ∀ i j, Siegel2.NonzeroScalarProportional (θ (q i)) (θ (q j)) → i = j := fun i j h =>
    hOrbitSpec i j (proportional_of_chain (hq i).2.2 (hq j).2.2 h)
  have hQInjective : Function.Injective q := fun i j h => hinj i j (by rw [h]; exact proportional_refl2 _)
  have hcard : (Finset.univ.image q).card = d := by
    rw [Finset.card_image_of_injective _ hQInjective, Finset.card_univ, Fintype.card_fin]
  have hDLe21 : d ≤ D := by
    apply hD d
    by_contra hlt
    have hImagePointSpec : ∀ p' ∈ Finset.univ.image q, p' ∈ V ∧
        Siegel2.F.dim X (Siegel2.F.coordForm θ) (sp p') = Siegel2.F.dim X (Siegel2.F.coordForm θ) (sp p) ∧
        ∃ N ≤ c * d ^ k + 1, sizePredicate (sp p') N := by
      intro p' hp'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨N, hN, hSizePredicate⟩ := hExistsSizeBound i
      exact ⟨(hqV i).1, hCoordinateSpec i, N, hN.trans (Nat.le_succ _), hSizePredicate⟩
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
  have hpc : Siegel2.F.GaloisRelated X θ (RingEquiv.refl ℂ) p p := ⟨hpX, hpX, proportional_refl2 (θ p)⟩
  have hKernelP : sizePredicate (sp p) (c * D ^ k) :=
    hcx (RingEquiv.refl ℂ) (fun _ _ => rfl) p hpc D (mono_degree2 hpd hDLe21)
  exact Set.mem_biUnion (show c * D ^ k ∈ {i | i ≤ c * D ^ k} from Set.mem_setOf_eq ▸ le_refl (c * D ^ k))
    ⟨(hS.least p hpX).1.1, hKernelP⟩

theorem galois_finiteness_from_parts : Siegel2.F.GaloisTransitivity → Siegel2.F.hErrorNonneg2 → MixedShimura2.LocalSetupExists → MixedShimura2.AnalyticCoverDimensionBound → MixedShimura2.hLambdaR → MixedShimura2.TaggedLimitProperty → MixedShimura2.DerivationFromBoundedRelations → MixedShimura2.RankLocusEquationsStatement →
    MixedShimura2.GaloisBoundedFinitenessStatement := fun hTower3 hAux47 _ _ _ _ _ _ => galois_bounded_finiteness hTower3 hAux47

end MixedShimura2.GaloisFinitenessProof
