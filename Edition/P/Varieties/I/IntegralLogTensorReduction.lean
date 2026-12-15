/- Reading edition
Combines coefficient evaluation compatibility, spreading of general-type models to
specializations, and a reduction to algebraically closed bases to derive an integral
logarithmic tensor expansion for general-type generic points.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.S.SpecializationAuxiliaryLemmas
import P.Varieties.H.HomogeneousCoordinateAlgebraIsomorphism
import P.Varieties.L.LogTensorFramesOverClosures
import P.Hypersurfaces.V.ValuationCoefficientsAndHeightConversion
set_option autoImplicit false

noncomputable section
namespace ProjectiveVarieties2.B
open MvPolynomial SmoothHypersurfaces2 Set IntermediateField
namespace EventualFormRepresentation

theorem parameterValue_map3 {N : ℕ} {A B J : Type} [CommRing A] [CommRing B] (f : A →+* B) (G : J → Poly2 N A) (P) : coeffEval2 (quarterMin f G) P = f (coeffEval2 G P) :=
  DFunLike.congr_fun (ringHom_ext' (RingHom.ext_int _ _) fun u => by simp [coeffEval2, quarterMin, coeff_map] : coeffEval2 (quarterMin f G) = f.comp (coeffEval2 G)) P

variable (o : ImportedFoundations) {N n d p : ℕ} {K E Ω R R₀ R' J ι : Type} [Field K] [Field E] [Field Ω] [Field R] [Field R₀] [Field R'] [Fintype J]
include o
theorem up {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) {G : J → Poly2 N A} (h : IsSmoothCanonical n d 0 0 G) : IsSmoothCanonical n d 0 0 (quarterMin ψ G) :=
  ((o.gen N A J G).2.2.2 B ψ).2.2.2 n d 0 0 h

theorem generalType_baseChange [CharZero K] [Algebra K Ω] [Algebra K R] [Algebra Ω R'] {j : R →+* R'} (hCompat58 : IsTrdegPreservingExtension (algebraMap K Ω) j) (f : UniformBounds2.FinitelyGeneratedExtension Ω R')
    (h : GT.GeneralType2 K R) : GT.GeneralType2 Ω R' := by
  let _ := ((algebraMap Ω R').comp (algebraMap K Ω)).toAlgebra
  have : IsScalarTower K Ω R' := .of_algebraMap_eq fun _ => rfl
  exact o.sub K Ω R' R ⟨j, hCompat58.1⟩ h f ⟨fun a => isAlgebraic_algebraMap (⟨a, hCompat58.2.1.ge mem_top⟩ : adjoin Ω (range j))⟩

theorem specializationPoints (sp : Spec) [CharZero E] [IsAlgClosed E] [Algebra E Ω] [Algebra E R₀] [Algebra Ω R'] {j : R₀ →+* R'} (fg : UniformBounds2.FinitelyGeneratedExtension E R₀)
    (hCompat58 : IsTrdegPreservingExtension (algebraMap E Ω) j) {G : J → Poly2 N Ω} (weightedColumnBlocks : IsSmoothCanonical n d 0 0 G) {x : Fin N → R'} {l : Fin N} (xl : x l = 1)
    (top : adjoin Ω (range x) = ⊤) (on : ∀ i, aeval x (G i) = 0) : ∃ T : Set Ω, T.Finite ∧ ∀ (B : Subalgebra E Ω) (G₀ : J → Poly2 N B),
      T ⊆ B → quarterMin (B.val : B →+* Ω) G₀ = G → ∀ σ : B →ₐ[E] E, ∃ x' : Fin N → R₀,
        IsSmoothCanonical n d 0 0 (quarterMin (σ : B →+* E) G₀) ∧ IsGenericProjectivePoint (quarterMin (σ : B →+* E) G₀) x' := by
  obtain ⟨T₁, f1, h1⟩ := sp E Ω R₀ R' j fg hCompat58 (Fin N) Unit x (fun _ => univ) fun _ => image_univ.symm ▸ top
  obtain ⟨T₂, f2, h2⟩ := o.hLocalModel N n d 0 0 Ω J G weightedColumnBlocks
  refine ⟨T₁ ∪ T₂, f1.union f2, ?_⟩
  rintro B G₀ h rfl σ
  obtain ⟨x', a, b⟩ := h1 B σ (subset_union_left.trans h)
  have e : x' l = 1 := by
    have := b (X l - 1) (by rw [eval₂_sub, eval₂_X, eval₂_one, xl, sub_self])
    rwa [eval₂_sub, eval₂_X, eval₂_one, sub_eq_zero] at this
  refine ⟨x', up o _ (h2 B _ G₀ Subtype.val_injective (fun z m => ⟨⟨z, h (.inr m)⟩, rfl⟩) rfl),
    ((o.gen N E J _).1 R₀ _ x').1.2 ⟨Function.ne_iff.2 ⟨l, e.trans_ne one_ne_zero⟩, fun i => (eval₂_map (σ : B →+* E) x' _ (G₀ i)).trans
      (b _ ((eval₂_map (B.val : B →+* Ω) x _ (G₀ i)).symm.trans (on i)))⟩,
    top_unique ((a ()).ge.trans (adjoin.mono _ _ _ ?_))⟩
  rintro _ ⟨i, -, rfl⟩
  exact ⟨i, l, by rw [e, div_one]⟩

theorem eventual_form_representation3 (hCertificates : IntegralityCertificatesExist) (sp : Spec) (hInvariance2 : ParamCountBaseChangeInvariance) (hDomination4 : TranscendenceDescent) (ci : GeneralTypeDerivationIntegrality) (pu : IntegralityFromSpecializations) (gc : DerivationFrameCover) (hIntegrality4 : MultilinearIntegrality)
    [CharZero K] [CharZero Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Algebra K R] [Algebra Ω R'] [Finite ι] [inst : Algebra ℚ Ω]
    (ld : ∀ (O : ValuationSubring Ω) (y : Ω), Over ℚ O → ∃ (q : ℕ) (z : Fin q → K) (c : Fin q → Ω), (∀ i, z i ≠ 0 ∧ c i ∈ O) ∧
      ∀ D : Derivation ℚ Ω Ω, D y / y = ∑ i, c i * (D (algebraMap K Ω (z i)) / algebraMap K Ω (z i)))
    {y : ι → K} {G : J → Poly2 N K} {x : Fin N → R} {j : R →+* R'} (top : adjoin ℚ (range y) = ⊤) (weightedColumnBlocks : IsSmoothCanonical n d 0 0 G) (pt : IsGenericProjectivePoint G x)
    (tr : Algebra.trdeg K R = n) (g : GT.GeneralType2 K R) (hCompat58 : IsTrdegPreservingExtension (algebraMap K Ω) j) {τ : Fin p → K} (p0 : 0 < p)
    (ind : AlgebraicIndependent ℚ τ) (hTranscendence3 : IsAlgebraicOverParams n R' (algebraMap K Ω ∘ τ)) (le : IsMinimalParamCount n p Ω R') :
    ∃ (m : ℕ) (π : (Fin m → Fin p) → Ω), π ≠ 0 ∧ ∀ O : ValuationSubring Ω, Over ℚ (O.comap (algebraMap K Ω)) →
      hasIntegralLogTensorFrame ℚ O {z | (∀ i, y i ∈ O.comap (algebraMap K Ω)) ∧ hasIntegralModel (N - (n + 1)) (O.comap (algebraMap K Ω)) G →
        (O.comap (algebraMap K Ω)).valuation z = 1} τ π := by
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  obtain ⟨E, τ', _, hE, tb, hTauSpec⟩ := exists_algClosed_subfield_transcendenceBasis (τ := algebraMap K Ω ∘ τ) (ind.map' (f := IsScalarTower.toAlgHom ℚ K Ω) (algebraMap K Ω).injective)
  obtain ⟨l₀, n0⟩ := Function.ne_iff.1 pt.1.1
  have t1 := adjoin_range_comp_eq_top2 hCompat58.1 hCompat58.2.1 (Homogenize3.norm2 n0 pt.2)
  have hTrans := hCompat58.2.2.trans tr
  obtain ⟨R₀, _, _, j₀, fg, hAuxInput6, -, g₀⟩ := hDomination4 n p E Ω R' τ' hTrans (hTauSpec.symm ▸ hTranscendence3)
  obtain ⟨T₁, f1, h1⟩ := specializationPoints o sp fg hAuxInput6 (up o (algebraMap K Ω) weightedColumnBlocks) (l := l₀) ((congrArg j (inv_mul_cancel₀ n0)).trans (map_one j)) t1
    fun i => by
      have := congrArg j ((Homogenize3.aeval_smul_of_isHomogeneous22 (weightedColumnBlocks.1 i) (x l₀)⁻¹ x).trans (mul_eq_zero_of_right _ (show aeval x (G i) = 0 from pt.1.2 (G i) (Ideal.subset_span ⟨i, rfl⟩))))
      rw [map_zero, aeval_def, eval₂_comp_left, show j.comp (algebraMap K R) = (algebraMap Ω R').comp (algebraMap K Ω) from
        RingHom.ext hCompat58.1] at this
      exact (eval₂_map (algebraMap K Ω) _ (algebraMap Ω R') (G i)).trans this
  obtain ⟨e⟩ := hCertificates N (N - (n + 1)) d J
  obtain ⟨C, hCFinite, c1, c2⟩ := exists_minimal_coeff_set G
  obtain ⟨T, hT⟩ : ∃ T : Fin e.t → Set K, ∀ l, T l = {coeffEval2 G (e.φ l), (coeffEval2 G (e.φ l))⁻¹} ∪ (range y ∪ C) := ⟨_, fun _ => rfl⟩
  have hTFinite : ∀ l, (T l).Finite := fun l => by
    rw [hT]
    exact (toFinite _).union ((finite_range y).union hCFinite)
  have hAdjoinTop : ∀ l, adjoin ℚ (T l) = ⊤ := fun l => top_unique (top.ge.trans (adjoin.mono _ _ _ fun z m => (hT l).ge (.inr (.inl m))))
  obtain ⟨B, hBSpec, hB, ⟨σ₀⟩⟩ := ring E (f1.union ((hCFinite.union (finite_iUnion hTFinite)).image (algebraMap K Ω)))
  choose G₀ hG using fun i => exists_map_eq_of_coeff_mem_range5 (B.val : B →+* Ω) (quarterMin (algebraMap K Ω) G i)
    fun α => ⟨⟨_, hB (.inr ⟨_, .inl (c1 i α), rfl⟩)⟩, (coeff_map (algebraMap K Ω) (G i) α).symm⟩
  replace hG : quarterMin (B.val : B →+* Ω) G₀ = quarterMin (algebraMap K Ω) G := _root_.funext hG
  obtain ⟨s, hs⟩ : ∃ s : ∀ l, T l → B, ∀ l c, (s l c : Ω) = algebraMap K Ω c :=
    ⟨fun l c => ⟨_, hB (.inr ⟨c, .inr (mem_iUnion.2 ⟨l, c.2⟩), rfl⟩)⟩, fun _ _ => rfl⟩
  choose q P A z D hA hDerivSpec7 using fun l => gc ℚ K (T l) (hTFinite l) (hAdjoinTop l)
  choose D' hD using fun l ν b => ((o.latticeInput ℚ Ω).2.2 K).1 (D l ν b)
  choose r φ hφ using fun l ν =>
    haveI := rescaleUnit (hAdjoinTop l) (hA l ν).2.1
    haveI := (hTFinite l).to_subtype
    pu K Ω p τ E ((congrArg IntermediateField.FG top).mp (fg_adjoin_of_finite (finite_range y))) ind hE (Fin (P l)) (A l ν) (z l ν) (D l ν) (D' l ν) B (T l) (s l) (hA l ν).1 hBSpec
      (hA l ν).2.2.1 (fun b => ((hA l ν).2.2.2 b).2.2) (hD l ν) fun c => ⟨c, (hA l ν).2.1 c.2, (hs l c).symm⟩
  choose x' hx using h1 B G₀ (subset_union_left.trans hB) hG
  obtain ⟨σ, hσ⟩ : ∃ σ : Option (Σ l ν, Fin (r l ν)) → B →ₐ[E] E, ∀ l ν h, σ (some ⟨l, ν, h⟩) = φ l ν h :=
    ⟨fun a => a.elim σ₀ fun u => φ u.1 u.2.1 u.2.2, fun _ _ _ => rfl⟩
  obtain ⟨m, π, hMPos13, core⟩ := ci N n d p E Ω R₀ J _ τ' (fun h => quarterMin (σ h : B →+* E) G₀) (fun h => x' (σ h)) p0 (transcendence_basis_algebra_irrel _ _ tb)
    (hAuxInput6.2.2.symm.trans hTrans) (g₀ (generalType_baseChange o hCompat58 ((congrArg IntermediateField.FG t1).mp (fg_adjoin_of_finite (finite_range _))) g)) ((hInvariance2 E Ω R₀ R' j₀ fg hAuxInput6 n p).1.2 le)
    fun h => hx (σ h)
  have e1 : ∀ a, algebraMap E Ω (τ' a) = algebraMap K Ω (τ a) := congrFun hTauSpec
  have e2 : ∀ i, algebraMap E Ω (one2 τ' i) = algebraMap K Ω (one2 τ i) := fun i => by
    rw [← LogDerivativeFrames.one_algebra_map, ← LogDerivativeFrames.one_algebra_map]
    exact congrArg (one2 · i) hTauSpec
  simp only [e1, e2] at core
  have hOverQ3 : ∀ O : ValuationSubring Ω, Over ℚ (O.comap (algebraMap K Ω)) → Over ℚ O := fun O h a => by
    rw [IsScalarTower.algebraMap_apply ℚ K Ω]
    exact h a
  refine ⟨m, π, hMPos13, fun O hO => ?_⟩
  by_cases h : (∀ i, y i ∈ O.comap (algebraMap K Ω)) ∧ hasIntegralModel (N - (n + 1)) (O.comap (algebraMap K Ω)) G
  · obtain ⟨hCoeffSpec, l, hValUnit3⟩ := (e.good K _ G weightedColumnBlocks.1).1 h.2
    obtain ⟨hValUnit3, hValEq, hUnit⟩ := ValuationCoefficientBounds.valuation_eq_one_iff_unit.1 hValUnit3
    obtain ⟨ν, hν⟩ := hDerivSpec7 l _ hO ((hT l).le.trans (union_subset (pair_subset hValEq hUnit) (union_subset (range_subset_iff.2 h.1) (c2 _ hCoeffSpec))))
    obtain ⟨-, -, a1, a2⟩ := hA l ν
    refine hIntegrality4 K Ω p m _ O _ τ π _ _ ind a1 (fun i => ⟨fun _ => ValuationCoefficientBounds.valuation_eq_one_iff_unit.2 ⟨a1.tb.1.ne_zero i, hν (a2 i).1, hν (a2 i).2.1⟩, hν (a2 i).1⟩)
      fun i I => hφ l ν _ (fun O₂ u hU hUTwo => ?_) O (image_subset_iff.2 hν)
    have cf : ∀ i α, ∃ c, algebraMap E Ω ((quarterMin (φ l ν u : B →+* E) G₀ i).coeff α) = (φ l ν u (s l c) : Ω) := fun i α =>
      ⟨⟨_, (hT l).ge (.inr (.inr (c1 i α)))⟩, congrArg Subtype.val ((coeff_map (φ l ν u : B →+* E) (G₀ i) α).trans (congrArg (φ l ν u) (Subtype.ext
        ((((coeff_map (B.val : B →+* Ω) (G₀ i) α).symm.trans (congrArg (fun H : J → Poly2 N Ω => (H i).coeff α) hG)).trans
          (coeff_map (algebraMap K Ω) (G i) α)).trans (hs l ⟨_, (hT l).ge (.inr (.inr (c1 i α)))⟩).symm))))⟩
    have := (core O₂ (hOverQ3 O₂ fun a => hU ⟨_, (A l ν).algebraMap_mem a, rfl⟩)).2 (some ⟨l, ν, u⟩) (fun t => D' l ν (I t))
    rw [hσ] at this
    simp only [hD] at this
    refine this ((e.good Ω O₂ (quarterMin (algebraMap E Ω) (quarterMin (φ l ν u : B →+* E) G₀)) fun i => ((hx _).1.1 i).map _).2 ⟨fun i α => (cf i α).elim fun c w => ?_, l, ?_⟩)
      (fun t i α => (cf i α).elim fun c w => by rw [w]; exact (hUTwo c).2 (I t)) i
    · exact mem_of_eq_of_mem ((coeff_map (algebraMap E Ω) _ α).trans w) (show _ ∈ (O₂ : Set Ω) from (hUTwo c).1)
    obtain ⟨c, c', d1, d2⟩ : ∃ c c' : T l, c.1 = coeffEval2 G (e.φ l) ∧ c'.1 = (coeffEval2 G (e.φ l))⁻¹ :=
      ⟨⟨_, (hT l).ge (.inl (.inl rfl))⟩, ⟨_, (hT l).ge (.inl (.inr rfl))⟩, rfl, rfl⟩
    have hParamEq : coeffEval2 G₀ (e.φ l) = s l c := Subtype.ext (by
      rw [hs, d1, ← parameterValue_map3, ← hG, parameterValue_map3]
      rfl)
    have hMulOne : s l c * s l c' = 1 := Subtype.ext (by
      rw [Subalgebra.coe_mul, hs, hs, d1, d2, ← map_mul, mul_inv_cancel₀ hValUnit3, map_one]
      rfl)
    have hImgMulOne : (φ l ν u (s l c) : Ω) * φ l ν u (s l c') = 1 :=
      congrArg Subtype.val ((map_mul (φ l ν u) _ _).symm.trans ((congrArg (φ l ν u) hMulOne).trans (map_one (φ l ν u))))
    rw [parameterValue_map3, parameterValue_map3, hParamEq]
    exact ValuationCoefficientBounds.valuation_eq_one_iff_unit.2 ⟨left_ne_zero_of_mul_eq_one hImgMulOne, (hUTwo c).1,
      mem_of_eq_of_mem (inv_eq_of_mul_eq_one_right hImgMulOne) (show _ ∈ (O₂ : Set Ω) from (hUTwo c').1)⟩
  · obtain ⟨⟨v, M, M', v1, v2, v3⟩, -⟩ := core O (hOverQ3 O hO)
    choose q' z c c1 hDistBound25 using fun b => ld O (v b) (hOverQ3 O hO)
    refine PotentialGoodReductionTensor.has_integral_log_tensor_frame_of_data (ι := Σ b, Fin (q' b)) (fun x => z x.1 x.2) (fun b x => if x.1 = b then c x.1 x.2 else 0) M M'
      (fun x => ⟨(c1 x.1 x.2).1, fun u => absurd u h⟩) (fun b x => ?_)
      (fun D b => ((v2 D b).trans (hDistBound25 b D)).trans (LogDerivativeFrames.sum_eq_sigma_sum_of_row c
        (fun b l => D (algebraMap K _ (z b l)) / algebraMap K _ (z b l)) b)) v1 v3
    split_ifs
    · exact (c1 x.1 x.2).2
    · exact O.zero_mem
end EventualFormRepresentation

theorem log_tensor_expansion_of_inputs : ImportedFoundations → IntegralityCertificatesExist → Spec → ParamCountBaseChangeInvariance → TranscendenceDescent → IndependentParamsExist → GeneralTypeDerivationIntegrality → IntegralityFromSpecializations → DerivationFrameCover → MultilinearIntegrality → IntegralLogTensorExpansion := by
  intro o hCertificates sp hInvariance2 hDomination4 hAux ci pu gc hIntegrality4 N n d K R R' J ι _ _ _ _ _ _ _ _ y G x j top weightedColumnBlocks pt tr ge g hCompat58
  obtain ⟨p, τ, ind, hTranscendence3, le⟩ := hAux n K R R' j (Homogenize3.fg_of_adjoin_ratios pt.2) ge tr hCompat58
  rcases Nat.eq_zero_or_pos p with rfl | p0
  · refine ⟨0, 0, τ, fun _ => 1, ind, fun z => one_ne_zero (congrFun z Fin.elim0), hTranscendence3, fun O _ =>
      ⟨0, Fin.elim0, fun a => a.elim0, fun i => i.elim0, fun _ a => a.elim0, fun i I => ?_⟩⟩
    have e : one2 τ i = 1 := Fin.cases (motive := fun i => one2 τ i = 1) rfl (fun a => a.elim0) i
    rw [e, one_mul]
    unfold multilinearContract
    exact sum_mem fun _ _ => mul_mem O.one_mem (prod_mem fun t _ => t.elim0)
  obtain ⟨m, π, hMPos13, h⟩ := EventualFormRepresentation.eventual_form_representation3 o hCertificates sp hInvariance2 hDomination4 ci pu gc hIntegrality4 (inst := AlgebraicClosure.instAlgebra K) (o.valuationResult ℚ K)
    top weightedColumnBlocks pt tr g hCompat58 p0 ind hTranscendence3 le
  obtain ⟨r, f, hFSpec, hn⟩ := o.reductionData ℚ K p m τ π hMPos13
  refine ⟨p, r, τ, f, ind, hFSpec, hTranscendence3, fun O hOverQ3 => hn O _ ?_⟩
  rintro O' rfl
  exact h O' hOverQ3

end ProjectiveVarieties2.B
