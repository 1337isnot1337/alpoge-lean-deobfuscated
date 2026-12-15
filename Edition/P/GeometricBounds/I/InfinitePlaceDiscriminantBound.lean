/- Reading edition
Bounds the discriminant of a scaled smooth plane curve at an infinite place, combining
coefficient height estimates with complex branch differential bounds after transporting
Laurent series data along ring maps.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.InfinitePlaceDiscriminantBound
open Genus2

section Map

variable {R S : Type} [CommRing R] [CommRing S]

private def laurentMap3 (φ : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun f := f.map φ
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul (f := (φ : R →ₙ+* S))
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

private lemma laurentMap_coeff2 (φ : R →+* S) (f : R⸨X⸩) (n : ℤ) : (laurentMap3 φ f).coeff n = φ (f.coeff n) := rfl

private lemma map_laurent_C (φ : R →+* S) (r : R) : laurentMap3 φ (HahnSeries.C r) = HahnSeries.C (φ r) :=
  HahnSeries.map_C r φ

private lemma coeff_derivative4 (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = (n + 1) • f.coeff (n + 1) := by
  have := LaurentSeries.derivative_iterate_coeff (R := R) 1 f n
  simp only [Function.iterate_one] at this
  rw [this]
  simp

private lemma algebraMap_eq_C3 (r : R) : algebraMap R R⸨X⸩ r = HahnSeries.C r := by
  rw [HahnSeries.algebraMap_apply']
  simp

private lemma map_laurent_derivative (φ : R →+* S) (f : R⸨X⸩) :
    laurentMap3 φ (LaurentSeries.derivative R f) = LaurentSeries.derivative S (laurentMap3 φ f) := by
  ext n
  simp only [laurentMap_coeff2, coeff_derivative4, map_zsmul]

private lemma laurentMap_aeval2 {σ : Type} (φ : R →+* S) (Y : σ → R⸨X⸩) (P : MvPolynomial σ R) :
    laurentMap3 φ (aeval Y P) = aeval (fun i => laurentMap3 φ (Y i)) (map φ P) := by
  rw [aeval_def, aeval_def, eval₂_map, eval₂_comp_left]
  congr 1
  ext r : 1
  simp only [RingHom.comp_apply, algebraMap_eq_C3, map_laurent_C]

private lemma map_laurent_injective {K L : Type} [Field K] [Field L] (φ : K →+* L) : Function.Injective (laurentMap3 φ) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  ext n
  have := congrArg (fun g : L⸨X⸩ => g.coeff n) hf
  simpa [laurentMap_coeff2] using this

private lemma cross_product_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (u w : Fin 3 → A) :
    crossProduct (fun i => f (u i)) (fun i => f (w i)) = fun i => f (crossProduct u w i) := by
  ext i; fin_cases i <;> simp [cross_apply]

end Map

theorem discriminant_place_bound_of_branch {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ) (hΔ : IsPlaneDiscriminant δ Δ)
    (gb : DiscriminantCoeffBound) (inf : ComplexBranchDifferentialBound) {E : Type} [Field E] [NumberField E] (v : InfinitePlace E)
    (G : CoordDual E) (hG : G.IsHomogeneous δ) (hs : DefinesSmoothPlaneCurve G) (a : E) (ha0 : a ≠ 0)
    (ha : ∀ m, v (a * G.coeff m) ≤ 1) (x : Fin 3 → E) (hx : x ≠ 0) (X' : Fin 3 → E⸨X⸩) (ρ' c y z : E⸨X⸩)
    (n : ℕ) (H H' : CoordDual E) (hb : IsLaurentParametrization2 G x X' ρ') (hy1 : IsMonicPole (2 * genus2 δ) y)
    (hzPole : IsMonicPole (2 * genus2 δ + 1) z) (hy : SupportedIn {t | v t ≤ 1} y) (hz : SupportedIn {t | v t ≤ 1} z)
    (hc : c ≠ 0) (hAdjoinMem11 : ∀ j, c * X' j ∈ Algebra.adjoin E {y, z}) (hH : H.IsHomogeneous n)
    (hOneLeH3 : H'.IsHomogeneous n) (hNonzero : aeval X' H' ≠ 0) (heq : y * aeval X' H' = z * aeval X' H) :
    v (coeffInvariant Δ (C a * G)) ≤ 2 ^ (3 * δ) ^ 5 ∧
      ((⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a) ^ 2 * v (coeffInvariant Δ (C a * G)) ≤
        (10 ^ 4 * δ) ^ 2 * 2 ^ (3 * δ) ^ 7 := by
  set φ : E →+* ℂ := v.embedding
  have hNormEmbed : ∀ t, v t = ‖φ t‖ := fun t => (InfinitePlace.norm_embedding_eq v t).symm
  set Φ := laurentMap3 φ with hΦ
  have hPhiC : ∀ r, Φ (HahnSeries.C r) = HahnSeries.C (φ r) := map_laurent_C φ
  have hPhiCoeff : ∀ (f : E⸨X⸩) k, (Φ f).coeff k = φ (f.coeff k) := laurentMap_coeff2 φ
  have hPhiAeval : ∀ (Y : Fin 3 → E⸨X⸩) (P : CoordDual E), Φ (aeval Y P) = aeval (fun i => Φ (Y i)) (map φ P) :=
    laurentMap_aeval2 φ
  have hPhiDeriv : ∀ f, Φ (LaurentSeries.derivative E f) = LaurentSeries.derivative ℂ (Φ f) := map_laurent_derivative φ
  have hPhiInj : Function.Injective Φ := map_laurent_injective φ
  set Gc : CoordDual ℂ := map φ (C a * G)
  have hGcHomog : Gc.IsHomogeneous δ := by
    exact (hG.C_mul a).map φ
  have hCoeffNormLe : ∀ m, ‖Gc.coeff m‖ ≤ 1 := by
    intro m
    simp only [Gc, coeff_map, coeff_C_mul]
    rw [← hNormEmbed]; exact ha m
  have hValueEq : coeffInvariant Δ Gc = φ (coeffInvariant Δ (C a * G)) := by
    unfold coeffInvariant
    simp only [Gc, coeff_map]
    rw [aeval_def, aeval_def, eval₂_comp_left]
    congr 1
    exact RingHom.ext_int _ _
  have hValueNorm : v (coeffInvariant Δ (C a * G)) = ‖coeffInvariant Δ Gc‖ := by rw [hValueEq, hNormEmbed]
  refine ⟨?_, ?_⟩
  · rw [hValueNorm]; exact (gb δ Δ hδ hΔ Gc 0 hGcHomog hCoeffNormLe).1
  have hφa : φ a ≠ 0 := (map_ne_zero φ).2 ha0
  have hGcProp : DefinesSmoothPlaneCurve Gc := by
    intro L _ ρ w h0 hpd
    have hRhoPhiNeZero : (ρ.comp φ) a ≠ 0 := by simpa using (map_ne_zero ρ).2 hφa
    apply hs L (ρ.comp φ) w
    · simp only [Gc, eval₂_map, eval₂_mul, eval₂_C] at h0
      exact (mul_eq_zero.mp h0).resolve_left hRhoPhiNeZero
    · intro i
      have := hpd i
      simp only [Gc, pderiv_map, pderiv_C_mul, eval₂_map, eval₂_mul, eval₂_C] at this
      exact (mul_eq_zero.mp this).resolve_left hRhoPhiNeZero
  set mappedX : Fin 3 → ℂ⸨X⸩ := fun i => Φ (X' i) with hCoordNondeg
  set mappedRho : ℂ⸨X⸩ := HahnSeries.C (φ a)⁻¹ * Φ ρ' with hCoe
  have hDerivSubst : ∀ i, evalGradient Gc mappedX i = HahnSeries.C (φ a) * Φ (evalGradient G X' i) := by
    intro i
    have : evalGradient Gc mappedX i = Φ (aeval X' (pderiv i (C a * G))) := by
      simp only [evalGradient, Gc, pderiv_map, mappedX]; rw [hPhiAeval]
    rw [this, pderiv_C_mul]
    simp only [map_mul, aeval_C, algebraMap_eq_C3, hPhiC]
    rfl
  have hbc : IsLaurentParametrization2 Gc (φ ∘ x) mappedX mappedRho := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hb
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Gc, mappedX]
      rw [← hPhiAeval, map_mul, aeval_C, h1, mul_zero, map_zero]
    · intro i
      refine ⟨?_, fun n hn => ?_⟩
      · simp [mappedX, hPhiCoeff, (h2 i).1]
      · simp [mappedX, hPhiCoeff, (h2 i).2 n hn]
    · intro n hn
      simp [mappedRho, HahnSeries.C_mul_eq_smul, hPhiCoeff, h3 n hn]
    · simp only [mappedRho, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero (inv_ne_zero hφa) ((map_ne_zero φ).2 h4.ne_zero))
    · have hd : (fun i => LaurentSeries.derivative ℂ (mappedX i)) =
          fun i => Φ (LaurentSeries.derivative E (X' i)) := by
        funext i; simp only [mappedX]; rw [hPhiDeriv]
      rw [hd, hCoordNondeg, cross_product_map]
      funext i
      have := congrFun h5 i
      simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [this, hDerivSubst, map_mul]
      have hC : HahnSeries.C (φ a)⁻¹ * HahnSeries.C (φ a) = (1 : ℂ⸨X⸩) := by
        rw [← map_mul, inv_mul_cancel₀ hφa, map_one]
      linear_combination (-(Φ ρ' * Φ (evalGradient G X' i))) * hC
  have hxc : (φ ∘ x) ≠ 0 := by
    intro h; apply hx; funext i
    have := congrFun h i
    simpa using this
  have hyc : IsMonicPole (2 * genus2 δ) (Φ y) :=
    ⟨by rw [hPhiCoeff, hy1.1, map_one], fun n hn => by rw [hPhiCoeff, hy1.2 n hn, map_zero]⟩
  have hMonicPole : IsMonicPole (2 * genus2 δ + 1) (Φ z) :=
    ⟨by rw [hPhiCoeff, hzPole.1, map_one], fun n hn => by rw [hPhiCoeff, hzPole.2 n hn, map_zero]⟩
  have hySupported : SupportedIn {w : ℂ | ‖w‖ ≤ 1} (Φ y) := fun k => by
    show ‖(Φ y).coeff k‖ ≤ 1
    rw [hPhiCoeff, ← hNormEmbed]; exact hy k
  have hzSupported : SupportedIn {w : ℂ | ‖w‖ ≤ 1} (Φ z) := fun k => by
    show ‖(Φ z).coeff k‖ ≤ 1
    rw [hPhiCoeff, ← hNormEmbed]; exact hz k
  have hcc : Φ c ≠ 0 := fun h => hc (hPhiInj (by rw [h, map_zero]))
  have hadj : ∀ f ∈ Algebra.adjoin E ({y, z} : Set E⸨X⸩),
      Φ f ∈ Algebra.adjoin ℂ ({Φ y, Φ z} : Set ℂ⸨X⸩) := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      rcases hf with rfl | rfl
      · exact Algebra.subset_adjoin (by simp)
      · exact Algebra.subset_adjoin (by simp)
    | algebraMap e =>
      rw [algebraMap_eq_C3, map_laurent_C, ← algebraMap_eq_C3]
      exact Subalgebra.algebraMap_mem _ _
    | add f g _ _ hf hg => rw [map_add]; exact add_mem hf hg
    | mul f g _ _ hf hg => rw [map_mul]; exact mul_mem hf hg
  have hMulMem : ∀ j, Φ c * mappedX j ∈ Algebra.adjoin ℂ ({Φ y, Φ z} : Set ℂ⸨X⸩) := fun j => by
    simp only [mappedX]; rw [← map_mul]; exact hadj _ (hAdjoinMem11 j)
  have hMapEvalNe2 : aeval mappedX (map φ H') ≠ 0 := by
    simp only [mappedX]; rw [← hPhiAeval]
    intro h; exact hNonzero (hPhiInj (by rw [h, map_zero]))
  have hRelation : Φ y * aeval mappedX (map φ H') = Φ z * aeval mappedX (map φ H) := by
    simp only [mappedX]; rw [← hPhiAeval, ← hPhiAeval, ← map_mul, ← map_mul, heq]
  have hPowPos : (0 : ℝ) < 2 ^ (3 * δ) ^ 7 := by positivity
  set m := Real.sqrt (‖coeffInvariant Δ Gc‖ / 2 ^ (3 * δ) ^ 7)
  have hm : ∀ w : Fin 3 → ℂ, ‖w‖ = 1 → eval w Gc = 0 → m ≤ ‖evalGradient Gc w‖ := by
    intro w hw h0
    have := (gb δ Δ hδ hΔ Gc w hGcHomog hCoeffNormLe).2 hw h0
    calc m ≤ Real.sqrt (‖evalGradient Gc w‖ ^ 2) :=
          Real.sqrt_le_sqrt ((div_le_iff₀ hPowPos).2 (by rw [mul_comm]; exact this))
      _ = ‖evalGradient Gc w‖ := Real.sqrt_sq (norm_nonneg _)
  have key := inf δ (2 * genus2 δ) n Gc (map φ H) (map φ H') (φ ∘ x) mappedX mappedRho (Φ c) (Φ y) (Φ z) m hδ hGcHomog hGcProp hxc
    hbc hyc hMonicPole hySupported hzSupported hcc hMulMem (hH.map φ) (hOneLeH3.map φ) hMapEvalNe2 hRelation hm
  have hS : 0 ≤ ⨆ i, v (x i) := Real.iSup_nonneg fun i => by rw [hNormEmbed]; exact norm_nonneg _
  have hnx : ‖φ ∘ x‖ = ⨆ i, v (x i) := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg hS).2 fun i => ?_
      rw [Function.comp_apply, ← hNormEmbed]
      exact le_ciSup (f := fun i => v (x i)) (Finite.bddAbove_range _) i
    · refine ciSup_le fun i => ?_
      rw [hNormEmbed]; exact norm_le_pi_norm (φ ∘ x) i
  have hCoeffNorm : ‖mappedRho.coeff 0‖ = v (ρ'.coeff 0) / v a := by
    simp only [mappedRho, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, hPhiCoeff, norm_mul,
      norm_inv, hNormEmbed]
    ring
  rw [hnx, hCoeffNorm] at key
  rw [hValueNorm]
  have hA : 0 ≤ (⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a := by
    have h1 : 0 ≤ v (ρ'.coeff 0) := by rw [hNormEmbed]; exact norm_nonneg _
    have h2 : 0 ≤ v a := by rw [hNormEmbed]; exact norm_nonneg _
    exact div_nonneg (mul_nonneg (pow_nonneg hS _) h1) h2
  have hSupBound : (⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a * m ≤ 10 ^ 4 * δ := by
    rw [mul_div_assoc]; exact key
  have hsq := pow_le_pow_left₀ (mul_nonneg hA (Real.sqrt_nonneg _)) hSupBound 2
  rw [mul_pow, Real.sq_sqrt (div_nonneg (norm_nonneg _) hPowPos.le)] at hsq
  calc ((⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a) ^ 2 * ‖coeffInvariant Δ Gc‖
      = ((⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a) ^ 2 * (‖coeffInvariant Δ Gc‖ / (2 : ℝ) ^ (3 * δ) ^ 7) *
          (2 : ℝ) ^ (3 * δ) ^ 7 := by field_simp
    _ ≤ ((10 : ℝ) ^ 4 * δ) ^ 2 * (2 : ℝ) ^ (3 * δ) ^ 7 := by gcongr

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.InfinitePlaceDiscriminantBound
