/- Reading edition
Defines the subring where two embeddings nearly agree, shows it absorbs generated
elements, collects composition rules for Gauss conditions, and deduces a height bound for
differences of points.
-/

module
public import P.AbelianHeights.R.ReductionStepStatementsPart2

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open Dual
open scoped NNReal

namespace PointDifferenceCriterion

def closeAgreementSubring {A Ψ : Type} [CommRing A] [Field Ψ] (W : Valuation Ψ ℝ≥0) (σ τ : A →+* Ψ) (I : Set ℝ≥0)
    (hI : IsLowerSet I) (h0 : 0 ∈ I) (hmax : ∀ r ∈ I, ∀ r' ∈ I, max r r' ∈ I) : Subring A where
  carrier := {a | W (σ a) ≤ 1 ∧ W (τ a) ≤ 1 ∧ W (σ a - τ a) ∈ I}
  mul_mem' := by
    intro a b ⟨ha, ha', hd⟩ ⟨hb, hb', he⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [map_mul, map_mul]; exact mul_le_one' ha hb
    · rw [map_mul, map_mul]; exact mul_le_one' ha' hb'
    · refine hI ?_ (hmax _ he _ hd)
      rw [map_mul, map_mul, show σ a * σ b - τ a * τ b = σ a * (σ b - τ b) + (σ a - τ a) * τ b by ring]
      refine (Valuation.map_add _ _ _).trans (max_le_max ?_ ?_)
      · rw [map_mul]; exact mul_le_of_le_one_left zero_le ha
      · rw [map_mul]; exact mul_le_of_le_one_right zero_le hb'
  one_mem' := ⟨by simp, by simp, by simpa using h0⟩
  add_mem' := by
    intro a b ⟨ha, ha', hd⟩ ⟨hb, hb', he⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [map_add]; exact Valuation.map_add_le _ ha hb
    · rw [map_add]; exact Valuation.map_add_le _ ha' hb'
    · refine hI ?_ (hmax _ hd _ he)
      rw [map_add, map_add, show σ a + σ b - (τ a + τ b) = (σ a - τ a) + (σ b - τ b) by ring]
      exact Valuation.map_add _ _ _
  zero_mem' := ⟨by simp, by simp, by simpa using h0⟩
  neg_mem' := by
    intro a ⟨ha, ha', hd⟩
    refine ⟨by rwa [map_neg, Valuation.map_neg], by rwa [map_neg, Valuation.map_neg], ?_⟩
    rwa [map_neg, map_neg, show -σ a - -τ a = -(σ a - τ a) by ring, Valuation.map_neg]

theorem close_agreement_of_generators {A Ψ : Type} [Field A] [Algebra AlgebraicNumbers3 A] [Field Ψ] {W : Valuation Ψ ℝ≥0}
    {σ τ : A →+* Ψ} {I : Set ℝ≥0} (hI : IsLowerSet I) (h0 : 0 ∈ I) (hmax : ∀ r ∈ I, ∀ r' ∈ I, max r r' ∈ I)
    (h1 : ∀ r ∈ I, r < 1) {S : Set A} (hF : IsDenominatorBounded (W.comap τ) Set.univ S)
    (hS : ∀ a ∈ S, W (σ a) ≤ 1 ∧ W (τ a) ≤ 1 ∧ W (σ a - τ a) ∈ I) {x : A} (hx : W (τ x) ≤ 1) :
    W (σ x) ≤ 1 ∧ W (τ x) ≤ 1 ∧ W (σ x - τ x) ∈ I := by
  have mem : ∀ y ∈ Subring.closure S, W (σ y) ≤ 1 ∧ W (τ y) ≤ 1 ∧ W (σ y - τ y) ∈ I := fun y hy =>
    (Subring.closure_le (t := closeAgreementSubring W σ τ I hI h0 hmax)).2 hS hy
  obtain ⟨a, ha, b, hb, hb1, hab⟩ := hF x (Set.mem_univ x) (by rwa [Valuation.comap_apply])
  rw [Valuation.comap_apply] at hb1
  obtain ⟨hAMem, -, hWA⟩ := mem a ha
  obtain ⟨-, -, hWB⟩ := mem b hb
  have hWSigmaB : W (σ b) = 1 := by
    rw [show σ b = (σ b - τ b) + τ b by ring, Valuation.map_add_eq_of_lt_right, hb1]
    rw [hb1]; exact h1 _ hWB
  have hσ : σ x * σ b = σ a := by rw [← map_mul, hab]
  have hτ : τ x * τ b = τ a := by rw [← map_mul, hab]
  refine ⟨?_, hx, hI ?_ (hmax _ hWB _ hWA)⟩
  · have := congrArg W hσ
    rw [map_mul, hWSigmaB, mul_one] at this
    exact this ▸ hAMem
  · have e : (σ x - τ x) * (σ b * τ b) = σ a * (τ b - σ b) + (σ a - τ a) * σ b := by
      rw [← hσ, ← hτ]; ring
    have := congrArg W e
    rw [map_mul, map_mul, hWSigmaB, hb1, mul_one, mul_one] at this
    rw [this]
    refine (Valuation.map_add _ _ _).trans (max_le_max ?_ ?_)
    · rw [map_mul, Valuation.map_sub_swap]; exact mul_le_of_le_one_left zero_le hAMem
    · rw [map_mul, hWSigmaB, mul_one]

theorem gridBoundary_comp {F E Ω Ψ : Type} [Field F] [Field E] [Field Ω] [Field Ψ] [Algebra AlgebraicNumbers3 F] [Algebra AlgebraicNumbers3 E]
    [Algebra AlgebraicNumbers3 Ω] [Algebra AlgebraicNumbers3 Ψ] {s : FinitePlace5} {W : Valuation Ψ ℝ≥0} {e : Ω →ₐ[AlgebraicNumbers3] Ψ} {b : E →ₐ[AlgebraicNumbers3] Ψ}
    (h : PreservesOrthonormality s W e b) (k : F →ₐ[AlgebraicNumbers3] Ω) : PreservesOrthonormality s W (e.comp k) b := by
  intro n x hx y
  exact h n (k ∘ x) (fun c => by simpa [map_sum, map_smul] using hx c) y

theorem gaussProduct_of_comp {F E Φ Ψ : Type} [Field F] [Field E] [Field Φ] [Field Ψ] [Algebra AlgebraicNumbers3 F] [Algebra AlgebraicNumbers3 E]
    [Algebra AlgebraicNumbers3 Φ] [Algebra AlgebraicNumbers3 Ψ] {s : FinitePlace5} {W : Valuation Ψ ℝ≥0} (l : Φ →ₐ[AlgebraicNumbers3] Ψ) {a : F →ₐ[AlgebraicNumbers3] Φ}
    {b : E →ₐ[AlgebraicNumbers3] Φ} (h : PreservesOrthonormality s W (l.comp a) (l.comp b)) : PreservesOrthonormality s (segmentPoint W l) a b := by
  intro n x hx y
  simpa [map_sum, map_mul] using h n x (fun c => by simpa [map_sum, map_smul] using hx c) y

theorem isNormalized_comap {Φ Ψ : Type} [Field Φ] [Field Ψ] [Algebra AlgebraicNumbers3 Φ] [Algebra AlgebraicNumbers3 Ψ] {s : FinitePlace5}
    {W : Valuation Ψ ℝ≥0} (hW : isValueCompatible s W) (l : Φ →ₐ[AlgebraicNumbers3] Ψ) : isValueCompatible s (segmentPoint W l) :=
  ⟨fun c => by simpa using hW.1 c, fun x => by simpa using hW.2 (l x)⟩

theorem comap_comap_comp {F Φ Ψ : Type} [Field F] [Field Φ] [Field Ψ] [Algebra AlgebraicNumbers3 F] [Algebra AlgebraicNumbers3 Φ] [Algebra AlgebraicNumbers3 Ψ]
    (W : Valuation Ψ ℝ≥0) (l : Φ →ₐ[AlgebraicNumbers3] Ψ) (a : F →ₐ[AlgebraicNumbers3] Φ) : segmentPoint (segmentPoint W l) a = segmentPoint W (l.comp a) :=
  Valuation.ext fun _ => rfl

end PointDifferenceCriterion

open PointDifferenceCriterion in
public theorem frame_statement_holds2 : FrameStatement := by
  intro _ hP hC hL hR _ hE hTPrep hTRpow F _ _ G s g Ω _ _ w₀ u u' x hw₀ hu' hcu hcx hcong H
  obtain ⟨T, hT⟩ := id hcx
  obtain ⟨Ψ, _, _, b', e, hbe⟩ := (hP F Ω).1 g T hT.frame.basis
  obtain ⟨W, hW, hWExt, hWEq, hVanish⟩ := hE F Ω Ψ b' e s g x w₀ hbe hcx hw₀
  have hWComp : ∀ y, W (e y) = w₀ y := fun y => by rw [← hWEq]; rfl
  have hu'' : ∀ f, w₀ (u' f) = w₀ (u f) := fun f => DFunLike.congr_fun hu' f
  have hSOnW : PreservesOrthonormality s W e b' := (hL F Ω Ψ b' e s W hW hVanish).1
  have hSegComp : ∀ k : F →ₐ[AlgebraicNumbers3] Ω, segmentPoint W (e.comp k) = segmentPoint w₀ k := fun k =>
    Valuation.ext fun f => hWComp (k f)
  obtain ⟨τ₁, hTau1Frame, hTau1Base, pt₁⟩ := hTRpow F G s g T Ω Ψ b' e u hT.frame.basis hbe
  obtain ⟨τ₂, hTau2Frame, -, pt₂⟩ := hTRpow F G s g T Ω Ψ b' e u' hT.frame.basis hbe
  obtain ⟨c, hc⟩ : ∃ c, c = (τ₁ : Ψ →ₐ[AlgebraicNumbers3] Ψ).comp b' := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : Ψ ≃ₐ[AlgebraicNumbers3] Ψ, τ = τ₁.symm.trans τ₂ := ⟨_, rfl⟩
  rw [← hc] at hTau1Base pt₁
  have hTauComp : (τ : Ψ →ₐ[AlgebraicNumbers3] Ψ).comp c = (τ₂ : Ψ →ₐ[AlgebraicNumbers3] Ψ).comp b' := by
    ext f; subst hτ hc; simp
  have fix : ∀ y, τ (e y) = e y := fun y => by
    have h : τ₁.symm (e y) = e y := τ₁.symm_apply_eq.2 (hTau1Frame y).symm
    rw [hτ, AlgEquiv.trans_apply, h, hTau2Frame]
  obtain ⟨Φ, _, _, i₁, i₂, h12⟩ := (hP F F).1 g T hT.frame.basis
  have lift : ∀ k : F →ₐ[AlgebraicNumbers3] Ω, segmentPoint w₀ k = segmentPoint w₀ u →
      ∃ l : Φ →ₐ[AlgebraicNumbers3] Ψ, l.comp i₁ = e.comp k ∧ l.comp i₂ = b' := by
    intro k hk
    have hd := (hL F F Ψ (e.comp k) b' s W hW (gridBoundary_comp hSOnW k)).2.2 g (by rw [hSegComp, hk]; exact hcu)
    exact ((hP F F).2 Ψ (e.comp k) b').2.2 Φ i₁ i₂ h12 hd
  obtain ⟨l, hl₁, hl₂⟩ := lift u rfl
  obtain ⟨l', hl'₁, hl'₂⟩ := lift u' hu'
  obtain ⟨μ, hμ, -⟩ := G.add i₁ i₂ (((hP F F).2 Φ i₁ i₂).2.1.1 h12).1
  have hLComp : l.comp μ = c := G.injective _ _ (by
    rw [← G.map_pt l μ, hμ, map_add, G.map_pt l i₁, G.map_pt l i₂, hl₁, hl₂, pt₁, add_comm])
  have hCompEq5 : l'.comp μ = (τ₂ : Ψ →ₐ[AlgebraicNumbers3] Ψ).comp b' := G.injective _ _ (by
    rw [← G.map_pt l' μ, hμ, map_add, G.map_pt l' i₁, G.map_pt l' i₂, hl'₁, hl'₂, pt₂, add_comm])
  have hBoundary6 : PreservesOrthonormality s (segmentPoint W l) i₁ i₂ := gaussProduct_of_comp l (by rw [hl₁, hl₂]; exact gridBoundary_comp hSOnW u)
  have h₁ : segmentPoint (segmentPoint W l) i₁ = segmentPoint w₀ u := by rw [comap_comap_comp, hl₁, hSegComp]
  have h₂ : segmentPoint (segmentPoint W l) i₂ = x := by rw [comap_comap_comp, hl₂, hWExt]
  obtain ⟨hKeyAux3, hRel⟩ := hR F F Φ i₁ i₂ s (segmentPoint W l) (isNormalized_comap hW l) g h12 (h₁ ▸ hcu) hBoundary6
  obtain ⟨hPlaceAux2, hPlace3⟩ := H Φ i₁ i₂ μ h12 hμ (segmentPoint W l) (hRel (by rw [h₂]; exact hT.place)) hBoundary6 h₁ h₂
  rw [comap_comap_comp, hLComp] at hPlace3
  have hBoundaryW : PreservesOrthonormality s W c e := by
    have := hTPrep F Ω Ψ b' e s W hW g Φ i₁ i₂ μ l u h12 hl₁ hl₂ (by rw [hWExt]; exact hcx)
      (by rw [hLComp]; exact hPlace3) hVanish hPlaceAux2
    rwa [hLComp] at this
  have hΦ : ∀ z, W (l z) ≤ 1 → W (l' z) ≤ 1 ∧ W (l' z - l z) < 1 := by
    intro z hz
    have := close_agreement_of_generators (σ := (l' : Φ →+* Ψ)) (τ := (l : Φ →+* Ψ)) (isLowerSet_Iio 1)
      (show (0 : ℝ≥0) < 1 from zero_lt_one) (fun r hr r' hr' => max_lt hr hr') (fun r hr => hr) hKeyAux3 ?_ hz
    · exact ⟨this.1, this.2.2⟩
    rintro _ (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩)
    · have e₁ : l (i₁ f) = e (u f) := DFunLike.congr_fun hl₁ f
      have e₂ : l' (i₁ f) = e (u' f) := DFunLike.congr_fun hl'₁ f
      have hf' : w₀ (u f) ≤ 1 := by rw [← hWComp, ← e₁]; exact hf
      show W (l' (i₁ f)) ≤ 1 ∧ W (l (i₁ f)) ≤ 1 ∧ W (l' (i₁ f) - l (i₁ f)) < 1
      rw [e₁, e₂, ← map_sub]
      simp only [hWComp, hu'']
      exact ⟨hf', hf', hcong f hf'⟩
    · have e₁ : l (i₂ f) = b' f := DFunLike.congr_fun hl₂ f
      have e₂ : l' (i₂ f) = b' f := DFunLike.congr_fun hl'₂ f
      have hf' : W (b' f) ≤ 1 := by rw [← e₁]; exact hf
      show W (l' (i₂ f)) ≤ 1 ∧ W (l (i₂ f)) ≤ 1 ∧ W (l' (i₂ f) - l (i₂ f)) < 1
      rw [e₁, e₂, sub_self, map_zero]
      exact ⟨hf', hf', zero_lt_one⟩
  obtain ⟨S, hS1, hSupport18⟩ := (hC F s (segmentPoint W c)).2 g hPlace3
  have gen : ∀ f ∈ S, W (τ (c f)) ≤ 1 ∧ W (τ (c f) - c f) < 1 := by
    intro f hf
    have h1 : τ (c f) = l' (μ f) := (DFunLike.congr_fun hTauComp f).trans (DFunLike.congr_fun hCompEq5 f).symm
    have h2 : c f = l (μ f) := (DFunLike.congr_fun hLComp f).symm
    rw [h1, h2]
    exact hΦ (μ f) (by rw [← h2]; exact hS1 f hf)
  obtain ⟨ρ, hRhoDef⟩ : ∃ ρ, ρ = S.sup fun f => W (τ (c f) - c f) := ⟨_, rfl⟩
  have hρ : ρ < 1 := by rw [hRhoDef]; exact (Finset.sup_lt_iff (by simp)).2 fun f hf => (gen f hf).2
  have hFs : ∀ f, W (c f) ≤ 1 → W (τ (c f)) ≤ 1 ∧ W (τ (c f) - c f) ≤ ρ := by
    intro f hf
    have := close_agreement_of_generators (σ := (τ : Ψ →+* Ψ).comp (c : F →+* Ψ)) (τ := (c : F →+* Ψ))
      (I := Set.Iic ρ) (isLowerSet_Iic ρ) (zero_le : (0 : ℝ≥0) ≤ ρ) (fun r hr r' hr' => max_le hr hr')
      (fun r hr => lt_of_le_of_lt hr hρ) hSupport18 ?_ hf
    · exact ⟨this.1, this.2.2⟩
    rintro y (hy | ⟨q, hq, rfl⟩)
    · have hy' : y ∈ S := Finset.mem_coe.1 hy
      show W (τ (c y)) ≤ 1 ∧ W (c y) ≤ 1 ∧ W (τ (c y) - c y) ≤ ρ
      exact ⟨(gen y hy').1, hS1 y hy', by rw [hRhoDef]; exact Finset.le_sup (f := fun f => W (τ (c f) - c f)) hy'⟩
    · show W (τ (c (algebraMap AlgebraicNumbers3 F q))) ≤ 1 ∧ W (c (algebraMap AlgebraicNumbers3 F q)) ≤ 1 ∧
        W (τ (c (algebraMap AlgebraicNumbers3 F q)) - c (algebraMap AlgebraicNumbers3 F q)) ≤ ρ
      rw [c.commutes, τ.commutes, sub_self, map_zero, hW.1 q]
      exact ⟨hq, hq, zero_le⟩
  obtain ⟨hResult6, -⟩ := hR F Ω Ψ c e s W hW g hTau1Base hPlace3 hBoundaryW
  have hΨ : ∀ y, W y ≤ 1 → W (τ y - y) ≤ ρ := by
    intro y hy
    have := close_agreement_of_generators (σ := (τ : Ψ →+* Ψ)) (τ := RingHom.id Ψ) (I := Set.Iic ρ) (isLowerSet_Iic ρ)
      (zero_le : (0 : ℝ≥0) ≤ ρ) (fun r hr r' hr' => max_le hr hr') (fun r hr => lt_of_le_of_lt hr hρ)
      (S := c '' {f | W (c f) ≤ 1} ∪ e '' {y | W (e y) ≤ 1}) (by rw [Valuation.comap_id]; exact hResult6) ?_ hy
    · exact this.2.2
    rintro _ (⟨f, hf, rfl⟩ | ⟨z, hz, rfl⟩)
    · show W (τ (c f)) ≤ 1 ∧ W (c f) ≤ 1 ∧ W (τ (c f) - c f) ≤ ρ
      exact ⟨(hFs f hf).1, hf, (hFs f hf).2⟩
    · show W (τ (e z)) ≤ 1 ∧ W (e z) ≤ 1 ∧ W (τ (e z) - e z) ≤ ρ
      rw [fix, sub_self, map_zero]
      exact ⟨hz, hz, zero_le⟩
  refine ⟨Ψ, inferInstance, inferInstance, W, c, e, τ, ρ, hW, hWEq, hBoundaryW, hPlace3, fix, ?_, hρ, ?_⟩
  · rw [hTauComp, pt₂, pt₁, map_sub, G.map_pt, G.map_pt]; abel
  · intro f
    by_cases hf : f = 0
    · simp [hf]
    obtain ⟨q, hq⟩ := hW.2 f
    have hSvNeZero : s.v q ≠ 0 := by rw [← hq]; exact (Valuation.ne_zero_iff W).2 hf
    have ha0 : algebraMap AlgebraicNumbers3 Ψ q ≠ 0 := fun h0 => hSvNeZero (by rw [← hW.1 q, h0, map_zero])
    obtain ⟨y, hy⟩ : ∃ y, y = f * (algebraMap AlgebraicNumbers3 Ψ q)⁻¹ := ⟨_, rfl⟩
    have hfy : f = y * algebraMap AlgebraicNumbers3 Ψ q := by rw [hy, inv_mul_cancel_right₀ ha0]
    have hy1 : W y ≤ 1 := le_of_eq (by rw [hy, map_mul, map_inv₀, hq, hW.1 q, mul_inv_cancel₀ hSvNeZero])
    calc W (τ f - f) = W (τ y - y) * s.v q := by
          rw [hfy, map_mul, τ.commutes, ← sub_mul, map_mul, hW.1 q]
      _ ≤ ρ * W f := by rw [hq]; exact mul_le_mul_of_nonneg_right (hΨ y hy1) zero_le

end ArithmeticCore.AbelianHeights2.Semistable2
