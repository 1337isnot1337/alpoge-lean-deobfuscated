/- Reading edition
Characterizes Laurent expansions of pluriforms regular away from specified valuations
using products of derivatives, local denominator clearing and separation of valuation
rings.
-/

import P.Curves.S.SectionHeightDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData



namespace polar_expansion_of_regularity
open MilnorWood2 KaehlerDifferential PiTensorProduct
open scoped LaurentSeries TensorProduct

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem smul_mem_pluriforms_on {m : ℕ} (W : ValuationSubring K) {w : K} (hw : w ∈ W) {ω : ⨂[K]^m Ω[K⁄F]}
    (h : ω ∈ pluriformsOn2 F m (W : Set K)) : w • ω ∈ pluriformsOn2 F m (W : Set K) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    rw [smul_smul]
    exact Submodule.subset_span ⟨w * c, mul_mem hw hc, u, hu, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ a hx

theorem smul_power_D_mem_pluriforms_on_top (m : ℕ) (t s : K) :
    s • power2 F m (D F K t) ∈ pluriformsOn2 F m ((⊤ : ValuationSubring K) : Set K) :=
  Submodule.subset_span
    ⟨s, ValuationSubring.mem_top _, fun _ => t, fun _ => ValuationSubring.mem_top _, rfl⟩

theorem inv_mem_of_valuation_eq_one2 (W : ValuationSubring K) {x : K} (h : W.valuation x = 1) : x⁻¹ ∈ W := by
  rw [← W.valuation_le_one_iff, map_inv₀, h, inv_one]

theorem valuation_eq_one_of_mem_and_inv_mem (W : ValuationSubring K) {x : K} (hx : x ∈ W) (hx' : x⁻¹ ∈ W)
    (h0 : x ≠ 0) :
    W.valuation x = 1 :=
  (W.valuation_eq_one_iff ⟨x, hx⟩).1
    (isUnit_iff_exists_inv.2 ⟨⟨x⁻¹, hx'⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩)

theorem valuation_algebraMap_eq_one4 (W : ValuationSubring K) (hW : Over F W) {a : F} (ha : a ≠ 0) :
    W.valuation (algebraMap F K a) = 1 :=
  valuation_eq_one_of_mem_and_inv_mem W (hW a) (by rw [← map_inv₀]; exact hW a⁻¹) (by simpa using ha)

theorem order_algebra_map_nonneg (a : F) : 0 ≤ (algebraMap F F⸨X⸩ a).order := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.order_C]

end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

abbrev S (j : K →ₐ[F] F⸨X⸩) (m : ℕ) : Submodule (regularOff2 j) F⸨X⸩ :=
  Submodule.span (regularOff2 j) (Set.range fun a : Fin m → regularOff2 j =>
    ∏ i, LaurentSeries.derivative F (a i).1)

theorem prod_mem_derivative_product_span (j : K →ₐ[F] F⸨X⸩) : ∀ (m : ℕ) (ζ : Fin m → F⸨X⸩),
    (∀ i, ζ i ∈ Submodule.span (regularOff2 j)
      (Set.range fun a : regularOff2 j => LaurentSeries.derivative F a.1)) → ∏ i, ζ i ∈ S j m
  | 0, ζ, _ => Submodule.subset_span ⟨Fin.elim0, by simp⟩
  | m + 1, ζ, h => by
    rw [Fin.prod_univ_succ]
    have h1 := Submodule.mul_mem_mul (h 0) (prod_mem_derivative_product_span j m (fun i => ζ i.succ) fun i => h i.succ)
    rw [Submodule.span_mul_span] at h1
    refine Submodule.span_le.2 ?_ h1
    rintro _ ⟨x, ⟨a, rfl⟩, y, ⟨b, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨Fin.cons a b, by simp [Fin.prod_univ_succ]⟩

theorem exists_regular_pluriform_of_span (j : K →ₐ[F] F⸨X⸩) (t : K) (m : ℕ) (R : Subalgebra F K)
    (hR : ∀ c : regularOff2 j, ∃ f ∈ R, j f = c.1)
    (hsep : ∀ u : K, ∃ d : K, D F K u = d • D F K t)
    (hch : ∀ u d : K, D F K u = d • D F K t →
      LaurentSeries.derivative F (j u) = j d * LaurentSeries.derivative F (j t))
    (hTensorSmul : ∀ d : Fin m → K, (tprod K fun i => d i • D F K t) = (∏ i, d i) • power2 F m (D F K t))
    (W : ValuationSubring K) (hRSubset : (R : Set K) ⊆ W) :
    ∀ ζ ∈ S j m, ∃ g, ζ = j g * LaurentSeries.derivative F (j t) ^ m ∧
      g • power2 F m (D F K t) ∈ pluriformsOn2 F m (W : Set K) := by
  intro ζ hζ
  induction hζ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    choose f hf hFEq17 using fun i => hR (a i)
    choose d hd using fun i => hsep (f i)
    refine ⟨∏ i, d i, ?_, ?_⟩
    · calc ∏ i, LaurentSeries.derivative F (a i).1
          = ∏ i, (j (d i) * LaurentSeries.derivative F (j t)) :=
            Finset.prod_congr rfl fun i _ => by rw [← hFEq17 i]; exact hch _ _ (hd i)
        _ = _ := by
          rw [Finset.prod_mul_distrib, map_prod, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
    · rw [← hTensorSmul d]
      have : (fun i => d i • D F K t) = fun i => D F K (f i) := funext fun i => (hd i).symm
      rw [this]
      exact Submodule.subset_span ⟨1, W.one_mem, f, fun i => hRSubset (hf i), (one_smul _ _).symm⟩
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨g1, rfl, h1⟩ := hx
    obtain ⟨g2, rfl, h2⟩ := hy
    exact ⟨g1 + g2, by rw [map_add, add_mul], by rw [add_smul]; exact add_mem h1 h2⟩
  | smul c x _ hx =>
    obtain ⟨g, rfl, h⟩ := hx
    obtain ⟨f, hf, hFEq17⟩ := hR c
    refine ⟨f * g, ?_, ?_⟩
    · rw [Subalgebra.smul_def, smul_eq_mul, ← hFEq17, map_mul, mul_assoc]
    · rw [mul_smul]; exact smul_mem_pluriforms_on W (hRSubset hf) h

end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem exists_unit_mul_mem_derivative_span (j : K →ₐ[F] F⸨X⸩) (t : K) (m : ℕ) (R : Subalgebra F K)
    (hRA : ∀ f ∈ R, j f ∈ regularOff2 j)
    (hsep : ∀ u : K, ∃ d : K, D F K u = d • D F K t)
    (hinj : ∀ d d' : K, d • D F K t = d' • D F K t → d = d')
    (hch : ∀ u d : K, D F K u = d • D F K t →
      LaurentSeries.derivative F (j u) = j d * LaurentSeries.derivative F (j t))
    (hTensorSmul : ∀ d : Fin m → K, (tprod K fun i => d i • D F K t) = (∏ i, d i) • power2 F m (D F K t))
    (hbij : Function.Bijective fun s : K => s • power2 F m (D F K t))
    (W : ValuationSubring K)
    (hloc : ∀ f ∈ W, ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R) (s : K)
    (hs : s • power2 F m (D F K t) ∈ pluriformsOn2 F m (W : Set K)) :
    ∃ b ∈ R, W.valuation b = 1 ∧
      j b * (j s * LaurentSeries.derivative F (j t) ^ m) ∈ S j m := by
  set dt := LaurentSeries.derivative F (j t)
  set e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton K _ (power2 F m (D F K t))) hbij
  have he : ∀ g : K, e.symm (g • power2 F m (D F K t)) = g := fun g => e.symm_apply_apply g
  suffices key : ∀ ω ∈ pluriformsOn2 F m (W : Set K), ∃ b ∈ R, W.valuation b = 1 ∧
      j (b * e.symm ω) * dt ^ m ∈ S j m by
    obtain ⟨b, hb, hWitness, h⟩ := key _ hs
    rw [he, map_mul, mul_assoc] at h
    exact ⟨b, hb, hWitness, h⟩
  intro ω hω
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    obtain ⟨sc, hScMem, hscv, hScMul⟩ := hloc c hc
    choose localElem hPathMem2 hsuv hPathMul using fun i => hloc (u i) (hu i)
    have hProdMem : (∏ i, localElem i) ∈ R := Subalgebra.prod_mem R fun i _ => hPathMem2 i
    set prodB := sc * ∏ i, localElem i with hBNeZero5
    have hProdBMem : prodB ∈ R := R.mul_mem hScMem hProdMem
    have hValOne : W.valuation prodB = 1 := by
      rw [hBNeZero5, map_mul, map_prod, hscv, one_mul]
      exact Finset.prod_eq_one fun i _ => hsuv i
    have hProdCMem : prodB * c ∈ R := by
      rw [hBNeZero5, mul_right_comm]; exact R.mul_mem hScMul hProdMem
    have hProdUMem : ∀ i, prodB * u i ∈ R := by
      intro i
      rw [hBNeZero5, ← Finset.mul_prod_erase Finset.univ localElem (Finset.mem_univ i)]
      have : sc * (localElem i * ∏ k ∈ Finset.univ.erase i, localElem k) * u i =
          (localElem i * u i) * (sc * ∏ k ∈ Finset.univ.erase i, localElem k) := by ring
      rw [this]
      exact R.mul_mem (hPathMul i) (R.mul_mem hScMem (Subalgebra.prod_mem R fun k _ => hPathMem2 k))
    choose d hd using fun i => hsep (u i)
    obtain ⟨e0, he0⟩ := hsep prodB
    choose sepElem hSepSpec using fun i => hsep (prodB * u i)
    have hrel : ∀ i, prodB ^ 2 * d i = prodB * sepElem i - prodB * u i * e0 := by
      intro i
      have h1 : D F K (prodB * u i) = (prodB * d i + u i * e0) • D F K t := by
        rw [Derivation.leibniz, hd i, he0, smul_smul, smul_smul, ← add_smul]
      have := hinj _ _ ((hSepSpec i).symm.trans h1)
      rw [this]; ring
    have hx : e.symm (c • tprod K fun i => D F K (u i)) = c * ∏ i, d i := by
      have : (c • tprod K fun i => D F K (u i)) = (c * ∏ i, d i) • power2 F m (D F K t) := by
        simp_rw [hd]; rw [hTensorSmul, smul_smul]
      rw [this, he]
    refine ⟨prodB * prodB ^ (2 * m), R.mul_mem hProdBMem (R.pow_mem hProdBMem _), by
      rw [map_mul, map_pow, hValOne, one_pow, one_mul], ?_⟩
    rw [hx]
    have hfac : ∀ i, j (prodB ^ 2 * d i) * dt ∈ Submodule.span (regularOff2 j)
        (Set.range fun a : regularOff2 j => LaurentSeries.derivative F a.1) := by
      intro i
      have : j (prodB ^ 2 * d i) * dt =
          (⟨j prodB, hRA _ hProdBMem⟩ : regularOff2 j) • LaurentSeries.derivative F (j (prodB * u i)) -
          (⟨j (prodB * u i), hRA _ (hProdUMem i)⟩ : regularOff2 j) • LaurentSeries.derivative F (j prodB) := by
        rw [hrel, Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul,
          hch _ _ (hSepSpec i), hch _ _ he0]
        simp only [map_sub, map_mul]; ring
      rw [this]
      exact sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, hRA _ (hProdUMem i)⟩, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, hRA _ hProdBMem⟩, rfl⟩))
    have hFactor := prod_mem_derivative_product_span j m _ hfac
    have : j (prodB * prodB ^ (2 * m) * (c * ∏ i, d i)) * dt ^ m =
        (⟨j (prodB * c), hRA _ hProdCMem⟩ : regularOff2 j) • ∏ i : Fin m, j (prodB ^ 2 * d i) * dt := by
      rw [Subalgebra.smul_def, smul_eq_mul]
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        map_mul, map_pow, map_prod]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ hFactor
  | zero => exact ⟨1, R.one_mem, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨bLeft, hb1, hv1, h1⟩ := hx
    obtain ⟨bRight, hb2, hValB2EqOne, h2⟩ := hy
    refine ⟨bLeft * bRight, R.mul_mem hb1 hb2, by rw [map_mul, hv1, hValB2EqOne, one_mul], ?_⟩
    have : j (bLeft * bRight * e.symm (x + y)) * dt ^ m =
        (⟨j bRight, hRA _ hb2⟩ : regularOff2 j) • (j (bLeft * e.symm x) * dt ^ m) +
        (⟨j bLeft, hRA _ hb1⟩ : regularOff2 j) • (j (bRight * e.symm y) * dt ^ m) := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_add]
      simp only [map_mul, map_add]; ring
    rw [this]
    exact add_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
  | smul a x _ hx =>
    obtain ⟨b, hb, hWitness, h⟩ := hx
    refine ⟨b, hb, hWitness, ?_⟩
    have h1 : e.symm (a • x) = algebraMap F K a * e.symm x := by
      rw [← algebraMap_smul K a x, map_smul, smul_eq_mul]
    have h2 : j (b * e.symm (a • x)) * dt ^ m =
        (algebraMap F (regularOff2 j) a) • (j (b * e.symm x) * dt ^ m) := by
      rw [h1, Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_algebraMap]
      simp only [map_mul, AlgHom.commutes]; ring
    rw [h2]
    exact Submodule.smul_mem _ _ h

end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem exists_ker_element_unit_at_valuation (R : Subalgebra F K) (W P' : ValuationSubring K) (κ : R →ₐ[F] F)
    (hOverP : Over F P') (hP' : ∀ f : R, P'.valuation ((f : K) - algebraMap F K (κ f)) < 1)
    (hPNeTop2 : P' ≠ ⊤) (hloc : ∀ f ∈ W, ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R)
    (hLocalSpec14 : IsCoatom W) (hNonzero : W ≠ P') : ∃ f : R, κ f = 0 ∧ W.valuation (f : K) = 1 := by
  by_contra hcon
  push Not at hcon
  apply hNonzero
  have hRMem13 : ∀ f : R, (f : K) ∈ P' := fun f => by
    have h := hP' f
    have h1 : (f : K) - algebraMap F K (κ f) ∈ P' := (P'.valuation_le_one_iff _).1 h.le
    simpa using add_mem h1 (hOverP (κ f))
  have hle : W ≤ P' := by
    intro g hg
    obtain ⟨b, hBMem16, hbv, hbg⟩ := hloc g hg
    have ha : κ ⟨b, hBMem16⟩ ≠ 0 := fun h0 => hcon ⟨b, hBMem16⟩ h0 hbv
    have hav := valuation_algebraMap_eq_one4 P' hOverP ha
    have hValBEqOne : P'.valuation b = 1 := by
      have h := hP' ⟨b, hBMem16⟩
      rw [← hav] at h
      have := Valuation.map_add_eq_of_lt_right P'.valuation h
      simpa [hav] using this
    have hBNeZero5 : b ≠ 0 := by rintro rfl; simp at hbv
    have : g = (b * g) * b⁻¹ := by field_simp
    rw [this]
    exact mul_mem (hRMem13 ⟨_, hbg⟩) (inv_mem_of_valuation_eq_one2 P' hValBEqOne)
  exact ((hLocalSpec14.le_iff.1 hle).resolve_left hPNeTop2).symm

end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]
open IsDedekindDomain

theorem mem_iff_exists_regular_pluriform_expansion (j : K →ₐ[F] F⸨X⸩) (t : K) (m : ℕ) (R : Subalgebra F K)
    [IsDedekindDomain R] [IsFractionRing R K]
    (hR : ∀ f, f ∈ R ↔ ArithmeticCore.MilnorWood2.Field.IsRegularAwayFromCenter j f)
    (hA : ∀ y, y ∈ regularOff2 j ↔ ∃ f, ArithmeticCore.MilnorWood2.Field.IsRegularAwayFromCenter j f ∧ j f = y)
    (hOverP : ∀ W : ValuationSubring K, (R : Set K) ⊆ W →
      (∀ f ∈ W, ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R) ∧ (W ≠ ⊤ → IsCoatom W))
    (hy : ∃ y, ArithmeticCore.MilnorWood2.Field.IsRegularAwayFromCenter j y ∧ (j y).order < 0)
    (hMaximal18 : ∀ W : ValuationSubring K, Over F W → (∀ y ∈ W, 0 ≤ (j y).order) →
      ∀ y, 0 ≤ (j y).order → y ∈ W)
    (hExistsVal : ∃ valSubring7 : ValuationSubring K, Over F valSubring7 ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ valSubring7)
    (hsep : ∀ u : K, ∃ d : K, D F K u = d • D F K t)
    (hinj : ∀ d d' : K, d • D F K t = d' • D F K t → d = d')
    (hch : ∀ u d : K, D F K u = d • D F K t →
      LaurentSeries.derivative F (j u) = j d * LaurentSeries.derivative F (j t))
    (hdt : LaurentSeries.derivative F (j t) ≠ 0)
    (hTensorSmul : ∀ d : Fin m → K, (tprod K fun i => d i • D F K t) = (∏ i, d i) • power2 F m (D F K t))
    (hbij : Function.Bijective fun s : K => s • power2 F m (D F K t))
    (hreg : ∀ s : K, s • power2 F m (D F K t) ∈ pluriformsOn2 F m {f | 0 ≤ (j f).order} ↔
      ∀ n < 0, (j s * LaurentSeries.derivative F (j t) ^ m).coeff n = 0)
    (n : ℕ) (χ : Fin n → regularOff2 j →ₐ[F] F) (P : Fin n → ValuationSubring K)
    (hP : ∀ i, Over F (P i) ∧ ∀ f (c : regularOff2 j), j f = c.1 →
      (P i).valuation (f - algebraMap F K (χ i c)) < 1) (η : F⸨X⸩) :
    IsPolarForm2 m χ η ↔ ∃ s, η = j s * LaurentSeries.derivative F (j t) ^ m ∧
      ∀ W ∉ Set.range P, Over F W → s • power2 F m (D F K t) ∈ pluriformsOn2 F m (W : Set K) := by
  set dt := LaurentSeries.derivative F (j t)
  have hRA : ∀ f ∈ R, j f ∈ regularOff2 j := fun f hf => (hA _).2 ⟨f, (hR f).1 hf, rfl⟩
  have hsurj : ∀ c : regularOff2 j, ∃ f ∈ R, j f = c.1 := fun c => by
    obtain ⟨f, hf, h⟩ := (hA c.1).1 c.2
    exact ⟨f, (hR f).2 hf, h⟩
  let ι : R →ₐ[F] regularOff2 j := (j.comp R.val).codRestrict (regularOff2 j) fun f => hRA f f.2
  have hι : ∀ f : R, ((ι f : regularOff2 j) : F⸨X⸩) = j f := fun f => rfl
  let κ : Fin n → R →ₐ[F] F := fun i => (χ i).comp ι
  have hApproxLtOne : ∀ i (f : R), (P i).valuation ((f : K) - algebraMap F K (κ i f)) < 1 :=
    fun i f => (hP i).2 f (ι f) rfl
  have hRMem13 : ∀ i (f : R), (f : K) ∈ P i := fun i f => by
    have h1 : (f : K) - algebraMap F K (κ i f) ∈ P i :=
      ((P i).valuation_le_one_iff _).1 (hApproxLtOne i f).le
    simpa using add_mem h1 ((hP i).1 (κ i f))
  obtain ⟨y, hAdapted2, hyBound8⟩ := hy
  have hyR : y ∈ R := (hR y).2 hAdapted2
  have hyc : ∀ a : F, y - algebraMap F K a ≠ 0 := fun a h => by
    rw [sub_eq_zero] at h
    have := order_algebra_map_nonneg (F := F) a
    rw [← AlgHom.commutes j a, ← h] at this
    exact absurd hyBound8 (not_lt.2 this)
  have hPNeTop : ∀ i, P i ≠ ⊤ := fun i h => by
    have h1 := hApproxLtOne i ⟨y, hyR⟩
    rw [h] at h1
    have h2 : (⊤ : ValuationSubring K).valuation (y - algebraMap F K (κ i ⟨y, hyR⟩)) = 1 :=
      valuation_eq_one_of_mem_and_inv_mem _ (ValuationSubring.mem_top _) (ValuationSubring.mem_top _) (hyc _)
    exact absurd h2 (ne_of_lt h1)
  have hjInjective : Function.Injective j := j.toRingHom.injective
  have hCoeProd : ∀ x : Fin n → R, ((∏ i, x i : R) : K) = ∏ i, (x i : K) :=
    fun x => map_prod R.val x Finset.univ
  constructor
  · rintro ⟨hNotMemVal, N, hN⟩
    let prodElem : R := ∏ i, (⟨y, hyR⟩ - algebraMap F R (κ i ⟨y, hyR⟩))
    have hChiProdZero : ∀ i, χ i (ι prodElem) = 0 := fun i => by
      show κ i prodElem = 0
      simp only [prodElem, map_prod, map_sub, AlgHom.commutes]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Algebra.algebraMap_self])
    have hProdNeZero : (prodElem : K) ≠ 0 := by
      change ((∏ i, (⟨y, hyR⟩ - algebraMap F R (κ i ⟨y, hyR⟩)) : R) : K) ≠ 0
      rw [hCoeProd]
      exact Finset.prod_ne_zero_iff.2 fun i _ => by simpa using hyc (κ i ⟨y, hyR⟩)
    obtain ⟨g, hg, -⟩ :=
      exists_regular_pluriform_of_span j t m R hsurj hsep hch hTensorSmul ⊤ (fun _ _ => ValuationSubring.mem_top _)
      _ (hN (ι prodElem) hChiProdZero)
    rw [hι] at hg
    have hjProdNeZero : j (prodElem : K) ≠ 0 := (map_ne_zero_iff _ hjInjective).2 hProdNeZero
    have hη : η = j (g / (prodElem : K) ^ N) * dt ^ m := by
      rw [map_div₀, map_pow, div_mul_eq_mul_div, ← hg]
      field_simp
    refine ⟨g / (prodElem : K) ^ N, hη, fun W hNotRange2 hOver15 => ?_⟩
    set s := g / (prodElem : K) ^ N
    by_cases hneg : ∃ z ∈ W, (j z).order < 0
    · have hRSubset : (R : Set K) ⊆ W := fun f hf => (hR f).1 hf W hOver15 hneg
      by_cases hWTop2 : W = ⊤
      · subst hWTop2; exact smul_power_D_mem_pluriforms_on_top m t s
      obtain ⟨hloc, hLocalSpec14⟩ := hOverP W hRSubset
      have hExistsKernelUnit : ∀ i, ∃ f : R, κ i f = 0 ∧ W.valuation (f : K) = 1 := fun i =>
        exists_ker_element_unit_at_valuation R W (P i) (κ i) (hP i).1 (hApproxLtOne i) (hPNeTop i) hloc (hLocalSpec14 hWTop2)
          (fun h => hNotRange2 ⟨i, h.symm⟩)
      choose unitElem hStageNeZero hStageFst using hExistsKernelUnit
      let f : R := ∏ i, unitElem i
      have hf1 : W.valuation (f : K) = 1 := by
        change W.valuation ((∏ i, unitElem i : R) : K) = 1
        rw [hCoeProd, map_prod]
        exact Finset.prod_eq_one fun i _ => hStageFst i
      have hChiFZero : ∀ i, χ i (ι f) = 0 := fun i => by
        show κ i f = 0
        simp only [f, map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (hStageNeZero i)
      obtain ⟨g', hg', hgProp⟩ := exists_regular_pluriform_of_span j t m R hsurj hsep hch hTensorSmul W hRSubset _ (hN (ι f) hChiFZero)
      rw [hι, hη, ← mul_assoc, ← map_pow, ← map_mul] at hg'
      have hgEq : g' = (f : K) ^ N * s :=
        hjInjective (mul_right_cancel₀ (pow_ne_zero _ hdt) hg'.symm)
      have hfNeZero : (f : K) ≠ 0 := by intro h; rw [h] at hf1; simp at hf1
      have hs : s • power2 F m (D F K t) = ((f : K) ^ N)⁻¹ • (g' • power2 F m (D F K t)) := by
        rw [hgEq, smul_smul, inv_mul_cancel_left₀ (pow_ne_zero _ hfNeZero)]
      rw [hs]
      refine smul_mem_pluriforms_on W (inv_mem_of_valuation_eq_one2 W ?_) hgProp
      rw [map_pow, hf1, one_pow]
    · push Not at hneg
      have hWSetEq : (W : Set K) = {f | 0 ≤ (j f).order} :=
        Set.ext fun f => ⟨fun h => hneg f h, fun h => hMaximal18 W hOver15 hneg f h⟩
      rw [hWSetEq, hreg]
      rw [← hη]
      exact hNotMemVal
  · rintro ⟨s, rfl, hs⟩
    obtain ⟨valSubring7, hStdSpec, hMaximal18⟩ := hExistsVal
    have hNotRange : valSubring7 ∉ Set.range P := by
      rintro ⟨i, hi⟩
      have := hRMem13 i ⟨y, hyR⟩
      rw [hi, ← hMaximal18] at this
      exact absurd hyBound8 (not_lt.2 this)
    have hStdEq : (valSubring7 : Set K) = {f | 0 ≤ (j f).order} := Set.ext fun f => (hMaximal18 f).symm
    have hNotMemVal := hs valSubring7 hNotRange hStdSpec
    rw [hStdEq, hreg] at hNotMemVal
    refine ⟨hNotMemVal, ?_⟩
    let I : Ideal R :=
      { carrier := {f | j (f : K) * (j s * dt ^ m) ∈ S j m}
        add_mem' := fun {a b} ha hb => by
          show j ((a + b : R) : K) * (j s * dt ^ m) ∈ S j m
          rw [Subalgebra.coe_add, map_add, add_mul]; exact add_mem ha hb
        zero_mem' := by
          show j ((0 : R) : K) * (j s * dt ^ m) ∈ S j m
          rw [Subalgebra.coe_zero, map_zero, zero_mul]; exact zero_mem _
        smul_mem' := fun c x hx => by
          show j ((c * x : R) : K) * (j s * dt ^ m) ∈ S j m
          have := Submodule.smul_mem (S j m) (ι c) hx
          rw [Subalgebra.smul_def, smul_eq_mul, hι] at this
          rw [Subalgebra.coe_mul, map_mul, mul_assoc]; exact this }
    have hlocal : ∀ W : ValuationSubring K, (R : Set K) ⊆ W → W ∉ Set.range P →
        ∃ b ∈ R, W.valuation b = 1 ∧ j b * (j s * dt ^ m) ∈ S j m := fun W hRSubset hNotRange2 =>
      exists_unit_mul_mem_derivative_span j t m R hRA hsep hinj hch hTensorSmul hbij W (hOverP W hRSubset).1 s
        (hs W hNotRange2 fun c => hRSubset (R.algebraMap_mem c))
    have hI0 : I ≠ ⊥ := by
      obtain ⟨b, hBMem16, hbv, hb⟩ := hlocal ⊤ (fun _ _ => ValuationSubring.mem_top _)
        (fun ⟨i, hi⟩ => hPNeTop i hi)
      intro h
      have hbMemI : (⟨b, hBMem16⟩ : R) ∈ I := hb
      rw [h, Ideal.mem_bot] at hbMemI
      have : b = 0 := congrArg Subtype.val hbMemI
      rw [this, map_zero] at hbv
      exact zero_ne_one hbv
    have hq : (∏ i, RingHom.ker (κ i)) ≤ I.radical := by
      rw [Ideal.radical_eq_sInf]
      refine le_sInf fun J ⟨hIJ, hJProp⟩ => ?_
      by_cases hJBot : J = ⊥
      · exact absurd (eq_bot_iff.2 (hJBot ▸ hIJ)) hI0
      let v : HeightOneSpectrum R := ⟨J, hJProp, hJBot⟩
      let valSubring := (v.valuation K).valuationSubring
      have hSubShift : (R : Set K) ⊆ valSubring := fun x hx =>
        (Valuation.mem_valuationSubring_iff _ _).2 (v.valuation_le_one (K := K) ⟨x, hx⟩)
      have hequiv := Valuation.isEquiv_valuation_valuationSubring (v.valuation K)
      have hJ1 : ∀ x : R, valSubring.valuation (x : K) < 1 → x ∈ J := fun x hx => by
        change x ∈ v.asIdeal
        rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := K)]
        refine lt_of_le_of_ne (v.valuation_le_one (K := K) x) fun h1 => ?_
        have := (hequiv.eq_one_iff_eq_one).1 h1
        exact absurd this (ne_of_lt hx)
      have hJ2 : ∀ x : R, valSubring.valuation (x : K) = 1 → x ∉ J := fun x hx => by
        change x ∉ v.asIdeal
        rw [← HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K)]
        exact (hequiv.eq_one_iff_eq_one).2 hx
      by_cases hShiftRange2 : valSubring ∈ Set.range P
      · obtain ⟨i, hi⟩ := hShiftRange2
        refine (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i))).trans
          fun x hx => hJ1 x ?_
        have h := hApproxLtOne i x
        rw [RingHom.mem_ker.1 hx, map_zero, sub_zero, hi] at h
        exact h
      · obtain ⟨b, hBMem16, hbv, hb⟩ := hlocal valSubring hSubShift hShiftRange2
        exact absurd (hIJ (show (⟨b, hBMem16⟩ : R) ∈ I from hb)) (hJ2 ⟨b, hBMem16⟩ hbv)
    obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hq (IsNoetherian.noetherian _)
    refine ⟨n * N, fun c hc => ?_⟩
    obtain ⟨f, hfR, hFEq17⟩ := hsurj c
    have hfc : ι ⟨f, hfR⟩ = c := Subtype.ext hFEq17
    have hmem : (⟨f, hfR⟩ : R) ^ n ∈ ∏ i, RingHom.ker (κ i) := by
      have := Ideal.prod_mem_prod (s := Finset.univ) (I := fun i => RingHom.ker (κ i))
        (x := fun _ => (⟨f, hfR⟩ : R)) fun i _ => by
          rw [RingHom.mem_ker]; show χ i (ι ⟨f, hfR⟩) = 0; rw [hfc]; exact hc i
      simpa using this
    have h := hN (Ideal.pow_mem_pow hmem N)
    change j (((⟨f, hfR⟩ : R) ^ n) ^ N : R) * (j s * dt ^ m) ∈ S j m at h
    rw [← pow_mul, SubmonoidClass.coe_pow, map_pow, hFEq17] at h
    exact h

end

end polar_expansion_of_regularity

theorem polar_expansion_of_regularity : PolarExpansionOfRegularity := by
  intro hG hPow hInput _ hRA F K _ _ _ _ hK j t m hz ht hm n χ P hP η
  have hFieldProp : IsOneVariableFunctionField F K := hK.1
  obtain ⟨hfin, -, hGSpec14⟩ := hG.hExtension12 F K hFieldProp
  have hGoodT : IsSeparatingTranscendental F t := by
    refine ⟨ht, ?_⟩
    have := hfin t ht
    have : Algebra.IsAlgebraic (IntermediateField.adjoin F {t}) K :=
      Algebra.IsAlgebraic.of_finite _ _
    infer_instance
  have hTApp := hGSpec14 t hGoodT
  obtain ⟨hbij, hTensorSmul⟩ := hPow F K hFieldProp t m hGoodT
  obtain ⟨hdt, hch⟩ := hInput F K hK j t m hz ht hm
  have hreg := hRA F K hK j t m hz ht hm
  have hgen : MilnorWood2.HasRiemannRochGenus F K (Module.finrank F (regularFormsAtAllValuationRings F K)) :=
    ((hG.hArithmeticData2 F K).1 _).2 ⟨hK, rfl⟩
  obtain ⟨hA, hMaximal18⟩ := hG.place_properties F K _ j hgen hz
  obtain ⟨y, hAdapted2, hyBound8⟩ := hG.closureBound F K _ j hgen hz
  have hyTranscendental : Transcendental F y := by
    intro halg
    obtain ⟨c, hc⟩ := hK.2 y halg
    have := polar_expansion_of_regularity.order_algebra_map_nonneg (F := F) c
    rw [← AlgHom.commutes j c, hc] at this
    exact absurd hyBound8 (not_lt.2 this)
  obtain ⟨hcov, hCovSpec, -⟩ := hG.hGeneratorData2 F K hFieldProp y hyTranscendental
  have hCovProp := hcov.1.isDedekind
  have hfr := hcov.1.fraction
  have hSubringProp := hG.hNormalize4 K (ArithmeticCore.SmoothCurveData.integralClosureAdjoin F y).toSubring hCovProp hfr
  have hyR : y ∈ ArithmeticCore.SmoothCurveData.integralClosureAdjoin F y := by
    show y ∈ integralClosure (Algebra.adjoin F {y}) K
    exact (integralClosure (Algebra.adjoin F {y}) K).algebraMap_mem
      (⟨y, Algebra.subset_adjoin (Set.mem_singleton y)⟩ : Algebra.adjoin F {y})
  have hR : ∀ f, f ∈ ArithmeticCore.SmoothCurveData.integralClosureAdjoin F y ↔ ArithmeticCore.MilnorWood2.Field.IsRegularAwayFromCenter j f := by
    intro f
    constructor
    · intro hf Q hQF hQAdapt
      exact (hCovSpec Q hQF).2 (hAdapted2 Q hQF hQAdapt) hf
    · intro hf
      refine hSubringProp.1 _ le_rfl f fun W hW => ?_
      have hOver15 : Over F W := fun c => hW ((ArithmeticCore.SmoothCurveData.integralClosureAdjoin F y).algebraMap_mem c)
      by_cases hneg : ∃ z ∈ W, (j z).order < 0
      · exact hf W hOver15 hneg
      · push Not at hneg
        exact absurd hyBound8 (not_lt.2 (hneg y (hW hyR)))
  obtain ⟨valSubring7, hStdMem, hStdProp⟩ := (hG.hDegreeBound18 F K).2 j
  exact polar_expansion_of_regularity.mem_iff_exists_regular_pluriform_expansion j t m (ArithmeticCore.SmoothCurveData.integralClosureAdjoin F y) hR hA
    (fun W hRSubset => ⟨(hSubringProp.2.2 W hRSubset).1, fun h => ((hSubringProp.2.2 W hRSubset).2 h).2⟩)
    ⟨y, hAdapted2, hyBound8⟩ hMaximal18 ⟨valSubring7, hStdMem.1, hStdProp⟩
    (fun u => (hTApp.2 (KaehlerDifferential.D F K u)).imp fun d h => h.symm)
    (fun d d' h => hTApp.1 h)
    (fun u d h => (hch u d).1 h) hdt hTensorSmul hbij hreg n χ P hP η

end ArithmeticCore.SmoothCurveData
