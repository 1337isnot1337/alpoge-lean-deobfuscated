/- Reading edition
Combines rigidity, denominator bounds and implicit derivative estimates to exclude
specializations whose heights grow arbitrarily large relative to coefficient heights and
number field degrees.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



namespace specialization_height_bound4
open MvPolynomial IntermediateField Height Filter Module

theorem adjoin_eq_top_of_generators {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (M : IntermediateField K Ω)
    (S : Set M) (h : adjoin K (Subtype.val '' S) = M) : adjoin K S = ⊤ :=
  lift_injective M (by rw [lift_adjoin, IntermediateField.lift_top, h])

theorem map_eval_hom_map {ι R S : Type} [CommRing R] [CommRing S] (P : Polynomial (MvPolynomial ι ℤ))
    (W : ι → R) (f : R →+* S) :
    (P.map (eval₂Hom (Int.castRingHom R) W)).map f =
      P.map (eval₂Hom (Int.castRingHom S) fun i => f (W i)) := by
  rw [Polynomial.map_map, comp_eval₂Hom,
    RingHom.ext_int (f.comp (Int.castRingHom R)) (Int.castRingHom S)]

theorem sum_coeff_heights_le_height_sum {E : Type} [Field E] [NumberField E] (G : MvPolynomial (Fin 2) E)
    (s : Finset (Fin 2 →₀ ℕ)) : ∑ m ∈ s, logHeight₁ (G.coeff m) ≤ coefficientHeightSum3 G := by
  classical
  calc ∑ m ∈ s, logHeight₁ (G.coeff m) ≤ ∑ m ∈ s ∪ G.support, logHeight₁ (G.coeff m) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          (fun _ _ _ => zero_le_logHeight₁ _)
    _ = coefficientHeightSum3 G := by
      unfold coefficientHeightSum3
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro m _ hm
      rw [notMem_support_iff.mp hm, logHeight₁_zero]

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

structure errorSubspace (g a : A) (w : B) (n k : ℕ) : Type 1 where
  E : Type
  L : Type
  [instField11 : Field E]
  [instNumberField4 : NumberField E]
  [fL : Field L]
  [instAlgebra8 : Algebra E L]
  t : A →+* E
  ρ : B →+* L
  z : Fin 2 → L
  G : MvPolynomial (Fin 2) E
  tr : Algebra.Transcendental E L
  gen : IsGeneratingFiberMap t ρ
  hw : ρ w ≠ 0
  hg : t g ≠ 0
  pl : IsBoundedPlanePresentation n z G
  hGenusBound4 : (k : ℝ) * (coefficientHeightSum3 G + finrank ℚ E) < logHeight₁ (t a)

attribute [instance] errorSubspace.instField11 errorSubspace.instNumberField4 errorSubspace.fL errorSubspace.instAlgebra8

theorem false_of_error_subspaces_all_scales (hLE : UltraproductExistsAndFunctorial) (hLP : UltraproductPolynomialTransfer) (hTransfer30 : UltraproductGeneratorsTransfer) (hAlgebraicity : DirectionalRigidity)
    (hCommonDenom2 : CommonDenominatorBound2) (hImplicitBound : SpecializedRootHeightBound2) (g a : A) (u w : B) (N n : ℕ)
    (hft : Algebra.FiniteType A B) (hDegEq22 : HasBoundedFiberDegree A u w N) (hRigid3 : FiniteTranscendentalFiberMapsAway B g)
    (hb : ∀ k, Nonempty (errorSubspace g a w n k)) : False := by
  let X : ∀ k, errorSubspace g a w n k := fun k => Classical.choice (hb k)
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  obtain ⟨K, _, e, he⟩ := (hLE 𝒰 (fun k => (X k).E)).1
  obtain ⟨Ω, _, ℓ, hℓ⟩ := (hLE 𝒰 (fun k => (X k).L)).1
  obtain ⟨hK0, ψ, hψ⟩ := (hLE 𝒰 (fun k => (X k).L)).2 (fun k => (X k).E) K Ω e ℓ
    (fun k => algebraMap (X k).E (X k).L) he hℓ
  have : CharZero K := hK0 (fun k => inferInstance)
  let _ : Algebra K Ω := ψ.toAlgebra
  have hCompat : ∀ v, algebraMap K Ω (e v) = ℓ fun k => algebraMap (X k).E (X k).L (v k) := hψ
  obtain ⟨H, hHNeZero, hHDegree, hHBound4, hHLast⟩ := hLP 𝒰 (fun k => (X k).E) (fun k => (X k).L) K Ω e ℓ
    he hℓ hCompat n (fun k => (X k).G) (fun k => ⟨(X k).pl.2.1, (X k).pl.2.2.2⟩)
  obtain ⟨⟨j, hj⟩, hadj⟩ := hTransfer30 𝒰 (fun k => (X k).E) (fun k => (X k).L) K Ω e ℓ he hℓ hCompat
    A B u w N n (fun k => (X k).t) (fun k => (X k).ρ) (fun i k => (X k).z i) (fun k => (X k).G)
    hft hDegEq22 (fun k => ⟨(X k).tr, (X k).gen, (X k).hw, (X k).pl⟩)
  let rhoHom : B →+* Ω := ℓ.comp (RingHom.pi fun k => (X k).ρ)
  let tHom : A →+* K := e.comp (RingHom.pi fun k => (X k).t)
  let M : IntermediateField K Ω := adjoin K (Set.range rhoHom)
  have hMAdjoin : M = adjoin K (Set.range fun i => ℓ fun k => (X k).z i) := hadj
  have hGenMem : ∀ i, (ℓ fun k => (X k).z i) ∈ M := fun i => by
    rw [hMAdjoin]; exact subset_adjoin _ _ ⟨i, rfl⟩
  let gensM : Fin 2 → M := fun i => ⟨_, hGenMem i⟩
  let ρ' : B →+* M := rhoHom.codRestrict M (fun b => subset_adjoin _ _ ⟨b, rfl⟩)
  have hgen : IsGeneratingFiberMap tHom ρ' := by
    refine ⟨RingHom.ext fun x => Subtype.ext ?_, adjoin_eq_top_of_generators M _ ?_⟩
    · have hx := fun k => RingHom.congr_fun (X k).gen.1 x
      show (ℓ fun k => (X k).ρ (algebraMap A B x)) = algebraMap K Ω (e fun k => (X k).t x)
      rw [hCompat]
      congr 1
      funext k
      exact hx k
    · rw [← Set.range_comp]
      rfl
  have hResult : IsBoundedPlanePresentation n gensM H := by
    refine ⟨adjoin_eq_top_of_generators M _ ?_, hHNeZero, ?_, hHDegree⟩
    · rw [← Set.range_comp]
      exact hMAdjoin.symm
    · apply Subtype.val_injective
      have h1 := comp_aeval_apply gensM M.val H
      have h2 := hHLast (fun i k => (X k).z i)
      have h3 : (fun k => aeval (fun i => (X k).z i) (X k).G) = 0 := funext fun k => (X k).pl.2.2.1
      show M.val (aeval gensM H) = M.val 0
      rw [h1, map_zero]
      exact h2.trans (by rw [h3, map_zero])
  have hTranscendental14 : Algebra.Transcendental K M :=
    ⟨⟨gensM j, fun h => hj ((isAlgebraic_algHom_iff M.val Subtype.val_injective).mpr h)⟩⟩
  have hGenNeZero : tHom g ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := ((he.2 _).1 h).exists
    exact (X k).hg hk
  let ι := (↑H.support : Type)
  let W : ι → ∀ k, (X k).E := fun m k => ((X k).G).coeff m.1
  let genVals : ι → K := fun m => e (W m)
  let genField : Subfield K := Subfield.closure (Set.range genVals)
  have hcoeff : ∀ m, H.coeff m ∈ genField := by
    intro m
    by_cases hm : m ∈ H.support
    · rw [hHBound4 m]
      exact Subfield.subset_closure ⟨⟨m, hm⟩, rfl⟩
    · rw [notMem_support_iff.mp hm]
      exact zero_mem _
  have halg := hAlgebraicity A B K M g a tHom ρ' n gensM H genField hRigid3 hTranscendental14 hGenNeZero hgen hResult hcoeff
  obtain ⟨P, hP0, hPEval⟩ := hCommonDenom2 ι K genVals (tHom a) halg
  obtain ⟨c, hc⟩ := hImplicitBound ι P
  let Q := P.map (eval₂Hom (Int.castRingHom (∀ k, (X k).E)) W)
  have hQe : P.map (eval₂Hom (Int.castRingHom K) genVals) = Q.map e := (map_eval_hom_map P W e).symm
  have hQMap : ∀ k, Q.map (Pi.evalRingHom (fun k => (X k).E) k) =
      P.map (eval₂Hom (Int.castRingHom (X k).E) fun m => W m k) := fun k =>
    map_eval_hom_map P W _
  let T : ∀ k, (X k).E := fun k => (X k).t a
  have hRootEventually : ∀ᶠ k in (𝒰 : Filter ℕ),
      (P.map (eval₂Hom (Int.castRingHom (X k).E) fun m => W m k)).IsRoot ((X k).t a) := by
    rw [hQe] at hPEval
    have h0 : e (Q.eval T) = 0 := by
      rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
      exact hPEval
    filter_upwards [(he.2 _).1 h0] with k hk
    rw [← hQMap k, Polynomial.IsRoot, Polynomial.eval_map]
    show Polynomial.eval₂ (Pi.evalRingHom _ k) (Pi.evalRingHom _ k T) Q = 0
    rw [Polynomial.eval₂_at_apply]
    exact hk
  have hnz : ∀ᶠ k in (𝒰 : Filter ℕ),
      P.map (eval₂Hom (Int.castRingHom (X k).E) fun m => W m k) ≠ 0 := by
    rw [hQe] at hP0
    obtain ⟨i, hi⟩ : ∃ i, (Q.map e).coeff i ≠ 0 := by
      by_contra hh
      apply hP0
      ext i
      rw [Polynomial.coeff_zero]
      by_contra h'
      exact hh ⟨i, h'⟩
    rw [Polynomial.coeff_map] at hi
    have hCoeffNonzero : ∀ᶠ k in 𝒰, ¬ Q.coeff i k = 0 :=
      Ultrafilter.eventually_not.mpr fun hh => hi ((he.2 _).2 hh)
    filter_upwards [hCoeffNonzero] with k hk hMapEq70
    apply hk
    have := congrArg (fun p => Polynomial.coeff p i) ((hQMap k).trans hMapEq70)
    simpa [Polynomial.coeff_map] using this
  have hcBound : ∀ᶠ k : ℕ in (𝒰 : Filter ℕ), |c| < (k : ℝ) :=
    Nat.hyperfilter_le_atTop (tendsto_natCast_atTop_atTop.eventually_gt_atTop |c|)
  obtain ⟨k, hRootK, hNonzeroK, hEstK⟩ := (hRootEventually.and (hnz.and hcBound)).exists
  have hb1 := hc (X k).E (fun m => W m k) ((X k).t a) hNonzeroK hRootK
  have hb2 := (X k).hGenusBound4
  have hS : ∑ i : ι, logHeight₁ (W i k) ≤ coefficientHeightSum3 (X k).G := by
    have := sum_coeff_heights_le_height_sum (X k).G H.support
    rwa [← Finset.sum_coe_sort H.support] at this
  have hS0 : 0 ≤ ∑ i : ι, logHeight₁ (W i k) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have hd : (1 : ℝ) ≤ finrank ℚ (X k).E := Nat.one_le_cast.mpr finrank_pos
  have e1 : c * (∑ i : ι, logHeight₁ (W i k) + finrank ℚ (X k).E) ≤
      |c| * (∑ i : ι, logHeight₁ (W i k) + finrank ℚ (X k).E) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)
  have e2 : |c| * (∑ i : ι, logHeight₁ (W i k) + finrank ℚ (X k).E) ≤
      |c| * (coefficientHeightSum3 (X k).G + finrank ℚ (X k).E) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c)
  have hSizeBound : |c| * (coefficientHeightSum3 (X k).G + finrank ℚ (X k).E) <
      k * (coefficientHeightSum3 (X k).G + finrank ℚ (X k).E) :=
    mul_lt_mul_of_pos_right hEstK (by linarith)
  linarith

end

end specialization_height_bound4

theorem specialization_height_bound4 : SpecializationHeightStep := by
  intro _ hLE hLP hTransfer30 hAlgebraicity hCommonDenom2 hImplicitBound A B _ _ _ g a u w N n hft hDegEq22 hRigid3
  by_contra hNonzero
  refine _root_.ArithmeticCore.SmoothCurveData.WeightedCopyFamily.specialization_height_bound4.false_of_error_subspaces_all_scales hLE hLP hTransfer30 hAlgebraicity hCommonDenom2 hImplicitBound
    g a u w N n hft hDegEq22 hRigid3 fun k => ?_
  by_contra hk
  apply hNonzero
  refine ⟨k, fun E L _ _ _ _ t ρ z G hTranscendental14 hgen hw hg hgSize => ?_⟩
  by_contra hlt
  exact hk ⟨⟨E, L, t, ρ, z, G, hTranscendental14, hgen, hw, hg, hgSize, not_le.mp hlt⟩⟩

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
