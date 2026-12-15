/- Reading edition
Combines the bracket pairing identity with regularity and linearity hypotheses to
establish a conditional result for function families and derivations on a rational germ.
-/

module
public import P.Vojta.W.WeightedSimplexArithmeticClosure
public import P.Vojta.B.BracketFormRadicalSpans

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open ArithmeticCore.V.AbcCriteria ArithmeticCore.V.AtlasAssembly.ContactFrameExistenceReduction ArithmeticCore.V.AtlasAssembly.CutWeightBasics Submodule
open Fintype (card)

theorem assemble_germ_bracket_reduction : ContactFrameExistenceReduction := by
  intro hCS2 hCS hR hL 𝒢 a X L κ μ _ _ f g v
  dsimp only
  intro hv hU hg hStage hinv hg1 hsurj hinj
  classical
  set W := Submodule.span 𝒢.K (Set.range v) with hCast2
  have hsa : 𝒢.s ≤ a := hv.1
  have hALeL : a ≤ L := hv.2.1
  have hX : 2 ≤ X := hv.2.2.1
  have hX1 : 1 ≤ X := by omega
  obtain ⟨i₀, hi₀⟩ := hg1
  have hOneLeA : 1 ≤ a := by
    have := Fintype.card_pos_iff.2 ⟨i₀⟩
    have := hU.1
    omega
  have hCutWeightGe : 20 ≤ endpointCutWeight a 2 := by
    unfold endpointCutWeight
    exact le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 1000 ≤ 1000 * (a + 1)) 2)
  have hCutWeightMul : 20 * endpointCutWeight a 2 ≤ endpointCutWeight a 4 := by
    rw [show 4 = 2 + 2 from rfl, endpoint_cut_weight_add]
    exact Nat.mul_le_mul_right _ hCutWeightGe
  have hCutWeightMono : endpointCutWeight a 1 ≤ endpointCutWeight a 2 := endpoint_cut_weight_mono_right3 a (by norm_num)
  have hCutWeightLe : endpointCutWeight a 0 ≤ endpointCutWeight a 2 := endpoint_cut_weight_mono_right3 a (by norm_num)
  have mono : ∀ {L₁ L₂ : ℕ} {x : 𝒢.K}, L₁ ≤ L₂ → 𝒢.weightedSimplex X L₁ x → 𝒢.weightedSimplex X L₂ x :=
    fun h hx => weighted_simplex_mono hX1 le_rfl h hx
  have hmul : ∀ {L₁ : ℕ} {x y : 𝒢.K}, a ≤ L₁ → 𝒢.weightedSimplex X L₁ x → 𝒢.weightedSimplex X L₁ y →
      𝒢.weightedSimplex X (L₁ + endpointCutWeight a 1) (x * y) := fun h => weighted_simplex_mul2 hR hsa h hX hOneLeA
  have hsub : ∀ {L₁ : ℕ} {x y : 𝒢.K}, a ≤ L₁ → 𝒢.weightedSimplex X L₁ x → 𝒢.weightedSimplex X L₁ y →
      𝒢.weightedSimplex X (L₁ + endpointCutWeight a 1) (x - y) := fun h => weighted_simplex_sub hR hsa h hX hOneLeA
  have hsum : ∀ {L₁ : ℕ} (t : κ → 𝒢.K), a ≤ L₁ → (∀ i, 𝒢.weightedSimplex X L₁ (t i)) →
      𝒢.weightedSimplex X (L₁ + endpointCutWeight a 1) (∑ i, t i) := fun t h ht => weighted_simplex_sum hR hsa h hX hU.1 t ht
  have hDerivSimplex : ∀ (d : Derivation ℚ 𝒢.K 𝒢.K) {x : 𝒢.K}, (∀ j, 𝒢.weightedSimplex X L (d (𝒢.T j))) → 𝒢.weightedSimplex X L x →
      𝒢.weightedSimplex X (L + endpointCutWeight a 2) (d x) := fun d x hd hx =>
    (hR ℚ 𝒢 a X L).2.2.2.2.2.1 x d (locally_realizable_of_level_increase2 hv le_rfl (by omega)) hx hd
  have hInvSimplex : ∀ i, 𝒢.weightedSimplex X (L + 1) (f i)⁻¹ := fun i =>
    ((hR ℚ 𝒢 a X L).2.2.2.2.1 (f i) (locally_realizable_of_level_increase2 hv le_rfl (by omega)) (hU.2 i).1).2
  have expand : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ j, d (𝒢.T j) • 𝒢.D j := (hR ℚ 𝒢 a X L).2.2.1
  have hDSpec : 𝒢.GridBoundary X L 𝒢.D := basis_derivations_bounded hR 𝒢 hX
  have hq : ∀ (d : Derivation ℚ 𝒢.K 𝒢.K) i, 𝒢.weightedSimplex X (L + endpointCutWeight a 2) (d (f i)) →
      𝒢.weightedSimplex X (L + 2 * endpointCutWeight a 2) (d (f i) / f i) := fun d i h => by
    rw [div_eq_mul_inv]
    exact mono (by omega) (hmul (by omega) h (mono (by omega) (hInvSimplex i)))
  have hDerivF2 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ i, 𝒢.weightedSimplex X (L + endpointCutWeight a 2) (d (f i))) →
      𝒢.weightedSimplex X (L + 4 * endpointCutWeight a 2) (logDerivPairing f g d) := fun d h =>
    mono (by omega) (hsum (L₁ := L + 3 * endpointCutWeight a 2) _ (by omega) fun i =>
      mono (by omega) (hmul (L₁ := L + 2 * endpointCutWeight a 2) (by omega) (mono (by omega) (hg i)) (hq d i (h i))))
  have hBracket : ∀ d d' : Derivation ℚ 𝒢.K 𝒢.K, (∀ i, 𝒢.weightedSimplex X (L + endpointCutWeight a 2) (d (f i))) →
      (∀ i, 𝒢.weightedSimplex X (L + endpointCutWeight a 2) (d (g i))) → (∀ i, 𝒢.weightedSimplex X (L + endpointCutWeight a 2) (d' (f i))) →
      (∀ i, 𝒢.weightedSimplex X (L + endpointCutWeight a 2) (d' (g i))) → 𝒢.weightedSimplex X (L + 5 * endpointCutWeight a 2) (logDifferentialPairing f g d d') :=
    fun d d' hDf3 hDdf hDeriv hLeBound =>
    mono (by omega) (hsum (L₁ := L + 4 * endpointCutWeight a 2) _ (by omega) fun i =>
      mono (by omega) (hsub (L₁ := L + 3 * endpointCutWeight a 2) (by omega)
        (mono (by omega) (hmul (L₁ := L + 2 * endpointCutWeight a 2) (by omega) (mono (by omega) (hLeBound i)) (hq d i (hDf3 i))))
        (mono (by omega) (hmul (L₁ := L + 2 * endpointCutWeight a 2) (by omega) (mono (by omega) (hDdf i)) (hq d' i (hDeriv i))))))
  have hDf : ∀ j i, 𝒢.weightedSimplex X (L + endpointCutWeight a 2) (𝒢.D j (f i)) := fun j i => hDerivSimplex _ (hDSpec.2 j) (hU.2 i).1
  have hDg : ∀ j i, 𝒢.weightedSimplex X (L + endpointCutWeight a 2) (𝒢.D j (g i)) := fun j i => hDerivSimplex _ (hDSpec.2 j) (hg i)
  have hvf : ∀ b i, 𝒢.weightedSimplex X (L + endpointCutWeight a 2) (v b (f i)) := fun b i => hDerivSimplex _ (hStage.2 b) (hU.2 i).1
  have hVg : ∀ b i, 𝒢.weightedSimplex X (L + endpointCutWeight a 2) (v b (g i)) := fun b i => hDerivSimplex _ (hStage.2 b) (hg i)
  obtain ⟨nu, u, hVSpec, hVSpan⟩ := ((hL ℚ 𝒢 a X L (locally_realizable_of_level_increase2 hv le_rfl (by omega))).2.2 μ v hStage).2.2 Empty
    (fun m => m.elim) (fun m => m.elim) (fun m => m.elim)
  set V := Sum.elim v u with hVDef
  have hDMem : ∀ j, 𝒢.D j ∈ Submodule.span 𝒢.K (Set.range V) := fun j => (hVSpan (𝒢.D j)).2 fun m => m.elim
  choose cf hcf using fun j => (Submodule.mem_span_range_iff_exists_fun 𝒢.K).1 (hDMem j)
  have hCoefSimplex : ∀ j x, 𝒢.weightedSimplex X (L + 2 * endpointCutWeight a 2) (cf j x) := fun j x => by
    have h := ((hL ℚ 𝒢 a X (L + endpointCutWeight a 2) (locally_realizable_of_level_increase2 hv (by omega) (by omega))).2.2 _ V hVSpec).2.1 (cf j)
      (fun i => by rw [hcf j]; exact mono (by omega) (hDSpec.2 j i)) x
    exact mono (by omega) h
  obtain ⟨bracketCoeff, hBD⟩ : ∃ bracketCoeff : Fin 𝒢.s → μ → 𝒢.K, ∀ j b, bracketCoeff j b = logDifferentialPairing f g (𝒢.D j) (v b) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨sizeTerm, hSizeTerm⟩ : ∃ sizeTerm : Fin nu → Fin 𝒢.s → 𝒢.K, ∀ k j, sizeTerm k j = cf j (.inr k) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨pairCoeffs, hPowers2⟩ : ∃ pairCoeffs : Fin 𝒢.s → 𝒢.K, ∀ j, pairCoeffs j = logDerivPairing f g (𝒢.D j) := ⟨_, fun _ => rfl⟩
  obtain ⟨pairCoeff, hPairCoeff⟩ : ∃ pairCoeff : μ × μ → Fin 𝒢.s → 𝒢.K, ∀ p j,
      pairCoeff p j = bracketCoeff j p.1 * logDerivPairing f g (v p.2) - bracketCoeff j p.2 * logDerivPairing f g (v p.1) := ⟨_, fun _ _ => rfl⟩
  have hSizeSimplex : ∀ k j, 𝒢.weightedSimplex X (L + 7 * endpointCutWeight a 2) (sizeTerm k j) := fun k j => by
    rw [hSizeTerm]; exact mono (by omega) (hCoefSimplex j _)
  have hPowersSimplex : ∀ j, 𝒢.weightedSimplex X (L + 7 * endpointCutWeight a 2) (pairCoeffs j) := fun j => by
    rw [hPowers2]; exact mono (by omega) (hDerivF2 _ (hDf j))
  have hPairSimplex : ∀ p j, 𝒢.weightedSimplex X (L + 7 * endpointCutWeight a 2) (pairCoeff p j) := fun p j => by
    have hB : ∀ b, 𝒢.weightedSimplex X (L + 5 * endpointCutWeight a 2) (bracketCoeff j b) := fun b => by
      rw [hBD]; exact hBracket _ _ (hDf j) (hDg j) (hvf b) (hVg b)
    rw [hPairCoeff]
    exact mono (by omega) (hsub (L₁ := L + 6 * endpointCutWeight a 2) (by omega)
      (mono (by omega) (hmul (L₁ := L + 5 * endpointCutWeight a 2) (by omega) (hB _) (mono (by omega) (hDerivF2 _ (hvf p.2)))))
      (mono (by omega) (hmul (L₁ := L + 5 * endpointCutWeight a 2) (by omega) (hB _) (mono (by omega) (hDerivF2 _ (hvf p.1))))))
  have hDerivExpand : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ x, (∑ j, cf j x * d (𝒢.T j)) • V x := fun d => by
    conv_lhs => rw [expand d]
    simp_rw [← hcf, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have hWMem : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d ∈ W ↔ ∀ k, ∑ j, sizeTerm k j * d (𝒢.T j) = 0 := by
    intro d
    simp only [hSizeTerm]
    constructor
    · intro hW k
      obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).1 hW
      have h0 : ∑ x, ((∑ j, cf j x * d (𝒢.T j)) - Sum.elim e 0 x) • V x = 0 := by
        simp_rw [sub_smul]
        rw [Finset.sum_sub_distrib, ← hDerivExpand d, Fintype.sum_sum_type]
        simp [hVDef, he]
      have := Fintype.linearIndependent_iff.1 hVSpec.1 _ h0 (.inr k)
      simpa [sub_eq_zero] using this
    · intro h
      rw [hDerivExpand d, Fintype.sum_sum_type]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun b _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)) ?_
      simp [h]
  have hPairExpand : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, logDerivPairing f g d = ∑ j, pairCoeffs j * d (𝒢.T j) := by
    intro d
    conv_lhs => rw [expand d]
    rw [← log_deriv_pairing_linear_map_apply, map_sum]
    simp only [map_smul, log_deriv_pairing_linear_map_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [hPowers2, mul_comm]
  have hBracketExpand : ∀ (d : Derivation ℚ 𝒢.K 𝒢.K) b, bracketCorrectionBilinearForm f g d (v b) = ∑ j, bracketCoeff j b * d (𝒢.T j) := by
    intro d b
    conv_lhs => rw [expand d]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, bracket_correction_bilinear_form_apply, hBD, mul_comm]
  have hPairLinear : ∀ e : μ → 𝒢.K, logDerivPairing f g (∑ b, e b • v b) = ∑ b, e b * logDerivPairing f g (v b) := fun e => by
    rw [← log_deriv_pairing_linear_map_apply, map_sum]
    simp only [map_smul, log_deriv_pairing_linear_map_apply, smul_eq_mul]
  obtain ⟨w₀, hW0Mem, hw₀⟩ := hsurj (Pi.single i₀ 1)
  have hPairW0 : logDerivPairing f g w₀ = 1 := by
    simp only [logDerivPairing, hw₀]
    simp [Pi.single_apply, hi₀]
  obtain ⟨a₀, ha₀⟩ : ∃ b, logDerivPairing f g (v b) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).1 hW0Mem
    rw [← he, hPairLinear] at hPairW0
    simp [hcon] at hPairW0
  have ha₀' : logDerivPairingLinearMap2 f g (v a₀) ≠ 0 := by rwa [log_deriv_pairing_linear_map_apply]
  obtain ⟨H, hH⟩ : ∃ H, H = W ⊓ LinearMap.ker (logDerivPairingLinearMap2 f g) := ⟨_, rfl⟩
  have hHDef : H = span 𝒢.K (Set.range v) ⊓ LinearMap.ker (logDerivPairingLinearMap2 f g) := hH
  have hPairZero : ∀ d ∈ H, logDerivPairing f g d = 0 := fun d hd => by
    rw [hH] at hd
    simpa using LinearMap.mem_ker.1 (Submodule.mem_inf.1 hd).2
  have hHMem : ∀ d, d ∈ H ↔ (∀ k, ∑ j, sizeTerm k j * d (𝒢.T j) = 0) ∧ ∑ j, pairCoeffs j * d (𝒢.T j) = 0 := fun d => by
    rw [hH, Submodule.mem_inf, LinearMap.mem_ker, log_deriv_pairing_linear_map_apply, hWMem, hPairExpand]
  have hPairCoeffEq2 : ∀ d b b', ∑ j, pairCoeff (b, b') j * d (𝒢.T j) =
      bracketCorrectionBilinearForm f g d (v b) * logDerivPairing f g (v b') - bracketCorrectionBilinearForm f g d (v b') * logDerivPairing f g (v b) := by
    intro d b b'
    rw [hBracketExpand d b, hBracketExpand d b', Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hPairCoeff]; ring
  have hRadical : ∀ d, (d ∈ H ∧ ∀ x ∈ H, bracketCorrectionBilinearForm f g d x = 0) ↔
      ((∀ k, ∑ j, sizeTerm k j * d (𝒢.T j) = 0) ∧ ∑ j, pairCoeffs j * d (𝒢.T j) = 0) ∧
        ∀ p, ∑ j, pairCoeff p j * d (𝒢.T j) = 0 := by
    intro d
    have hk := orthogonal_inf_ker_iff_cross (bracketCorrectionBilinearForm f g) (logDerivPairingLinearMap2 f g) v ha₀' d
    rw [← hHDef] at hk
    simp only [log_deriv_pairing_linear_map_apply] at hk
    constructor
    · rintro ⟨hd, h⟩
      exact ⟨(hHMem d).1 hd, fun p => by rw [hPairCoeffEq2]; exact hk.1 h p.1 p.2⟩
    · rintro ⟨hd, h⟩
      exact ⟨(hHMem d).2 hd, hk.2 fun b b' => by rw [← hPairCoeffEq2]; exact h (b, b')⟩
  obtain ⟨nR, signedCoordinate, hSignedSpan, hSignedSimplex2⟩ := ((hL ℚ 𝒢 a X (L + 7 * endpointCutWeight a 2)
    (locally_realizable_of_level_increase2 hv (by omega) (by omega))).2.2 (Fin 0) (fun x => x.elim0)
    ⟨linearIndependent_empty_type, fun x => x.elim0⟩).2.2 ((Fin nu ⊕ Unit) ⊕ (μ × μ))
    (Sum.elim (Sum.elim sizeTerm fun _ => pairCoeffs) pairCoeff)
    (by rintro ((k | _) | p) i; exacts [hSizeSimplex k i, hPowersSimplex i, hPairSimplex p i]) (fun _ x => x.elim0)
  have hSpanIff2 : ∀ d, d ∈ span 𝒢.K (Set.range signedCoordinate) ↔ d ∈ H ∧ ∀ x ∈ H, bracketCorrectionBilinearForm f g d x = 0 := by
    have hr : Set.range (Sum.elim (fun x : Fin 0 => x.elim0) signedCoordinate) = Set.range signedCoordinate := by
      rw [Set.Sum.elim_range]
      simp
    intro d
    rw [← hr, hSignedSimplex2, hRadical]
    constructor
    · intro h
      exact ⟨⟨fun k => h (.inl (.inl k)), h (.inl (.inr ()))⟩, fun p => h (.inr p)⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩ ((k | _) | p)
      exacts [h1 k, h2, h3 p]
  have hSignedSimplex : 𝒢.GridBoundary X (L + 8 * endpointCutWeight a 2) signedCoordinate := by
    have := grid_boundary_comp_injective hSignedSpan Sum.inr Sum.inr_injective
    exact ⟨this.1, fun x i => mono (by omega) (this.2 x i)⟩
  have hJointMem : ∀ x, signedCoordinate x ∈ H := fun x => ((hSpanIff2 _).1 (subset_span ⟨x, rfl⟩)).1
  obtain ⟨rank, w, hFamilySpec, hFamilySimplex⟩ := ((hL ℚ 𝒢 a X (L + 8 * endpointCutWeight a 2)
    (locally_realizable_of_level_increase2 hv (by omega) (by omega))).2.2 _ signedCoordinate hSignedSimplex).2.2 (Fin nu ⊕ Unit) (Sum.elim sizeTerm fun _ => pairCoeffs)
    (by rintro (k | _) i; exacts [mono (by omega) (hSizeSimplex k i), mono (by omega) (hPowersSimplex i)])
    (by
      intro m x
      have := (hHMem (signedCoordinate x)).1 (hJointMem x)
      rcases m with k | _
      exacts [this.1 k, this.2])
  have hSpanEq : span 𝒢.K (Set.range (Sum.elim signedCoordinate w)) = H := by
    ext d
    rw [hFamilySimplex, hHMem]
    constructor
    · intro hm
      exact ⟨fun k => hm (.inl k), hm (.inr ())⟩
    · rintro ⟨h1, h2⟩ (k | _)
      exacts [h1 k, h2]
  have hMemH : ∀ x, Sum.elim signedCoordinate w x ∈ H := fun x => hSpanEq ▸ subset_span ⟨x, rfl⟩
  have hPairZero3 : ∀ x, logDerivPairingLinearMap2 f g (Sum.elim signedCoordinate w x) = 0 := fun x => by
    rw [log_deriv_pairing_linear_map_apply]; exact hPairZero _ (hMemH x)
  have hBasisExt := linearIndependent_of_ker_extension (logDerivPairingLinearMap2 f g) (Sum.elim (Sum.elim signedCoordinate w) fun _ : Unit => v a₀)
    hFamilySpec.1 hPairZero3 ha₀'
  have hBasisExtW := span_eq_of_inf_ker (logDerivPairingLinearMap2 f g) W (Sum.elim (Sum.elim signedCoordinate w) fun _ : Unit => v a₀)
    (hSpanEq.trans hH) (subset_span ⟨a₀, rfl⟩ : v a₀ ∈ span 𝒢.K (Set.range v)) ha₀'
  obtain ⟨r₀, c₀, b₀, hr₀, hc₀, hBIndep2, hBSpan2, hBRoot, hBDual, hBBracket, hBNorm, hBPair⟩ :=
    hCS 𝒢.K κ W f g hinv ⟨i₀, hi₀⟩ hsurj hinj
  have hSpanEqH : span 𝒢.K (Set.range (b₀ ∘ Sum.inl)) = H := by
    rw [span_inl_eq_span_inf_ker (logDerivPairingLinearMap2 f g) b₀ (fun x => by rw [log_deriv_pairing_linear_map_apply]; exact hBDual x)
      (by rwa [log_deriv_pairing_linear_map_apply]), hBSpan2, hH]
  have hBracket3 : ∀ x y, x ∈ H → y ∈ H → logDerivPairing f g ⁅x, y⁆ = bracketCorrectionBilinearForm f g x y := fun x y hx hy => by
    rw [bracket_correction_bilinear_form_apply]
    exact hCS2 𝒢.K κ f g x y (hPairZero x hx) (hPairZero y hy)
  have hBInlMem : ∀ y, b₀ (.inl y) ∈ H := fun y => hSpanEqH ▸ subset_span ⟨y, rfl⟩
  have hPairZero2 : ∀ x y, bracketCorrectionBilinearForm f g (b₀ (.inl (.inl x))) (b₀ (.inl y)) = 0 := fun x y =>
    (hBracket3 _ _ (hBInlMem _) (hBInlMem _)).symm.trans (hBNorm x y)
  have hDetNe : (Matrix.of fun c c' => bracketCorrectionBilinearForm f g (b₀ (.inl (.inr c))) (b₀ (.inl (.inr c')))).det ≠ 0 := by
    convert hBPair using 2
    ext c c'
    exact (hBracket3 _ _ (hBInlMem _) (hBInlMem _)).symm
  have hSpanEq2 : span 𝒢.K (Set.range signedCoordinate) = span 𝒢.K (Set.range ((b₀ ∘ Sum.inl) ∘ Sum.inl)) := by
    ext d
    rw [mem_span_inl_iff_radical (bracketCorrectionBilinearForm f g) (b₀ ∘ Sum.inl) hPairZero2 hDetNe d, hSpanEqH, hSpanIff2]
  have hIndepInl : LinearIndependent 𝒢.K (b₀ ∘ Sum.inl) := hBIndep2.comp _ Sum.inl_injective
  have hIndepInl2 : LinearIndependent 𝒢.K ((b₀ ∘ Sum.inl) ∘ Sum.inl) := hIndepInl.comp _ Sum.inl_injective
  have hnR : nR = r₀ := by
    have h1 := finrank_span_eq_card hSignedSimplex.1
    rw [hSpanEq2, finrank_span_eq_card hIndepInl2] at h1
    simpa using h1.symm
  have hRankSum : nR + rank = r₀ + c₀ := by
    have h1 := finrank_span_eq_card hFamilySpec.1
    rw [hSpanEq, ← hSpanEqH, finrank_span_eq_card hIndepInl] at h1
    simpa using h1.symm
  refine ⟨nR, rank, Sum.elim (Sum.elim signedCoordinate w) fun _ => v a₀, ⟨hBasisExt, ?_⟩, hBasisExtW,
    ⟨⟨by omega, by omega⟩, ?_, ?_, ?_, ha₀, ?_, ?_⟩⟩
  · rintro ((x | x) | _) i
    · exact mono (by omega) (hFamilySpec.2 (.inl x) i)
    · exact mono (by omega) (hFamilySpec.2 (.inr x) i)
    · exact mono (by omega) (hStage.2 a₀ i)
  · rw [hBasisExtW]
    exact hinv
  · show IsLieClosed (span 𝒢.K (Set.range signedCoordinate))
    rw [hSpanEq2]
    exact hBRoot
  · intro x
    exact hPairZero _ (hMemH x)
  · intro x y
    show logDerivPairing f g ⁅signedCoordinate x, Sum.elim signedCoordinate w y⁆ = 0
    rw [hBracket3 _ _ (hJointMem x) (hMemH y)]
    exact ((hSpanIff2 _).1 (subset_span ⟨x, rfl⟩)).2 _ (hMemH y)
  · have key := chartMatrix_det_ne_zero (bracketCorrectionBilinearForm f g) (Sum.elim signedCoordinate w) hFamilySpec.1
      (fun d => by rw [Sum.elim_comp_inl, hSpanEq, hSpanIff2]) fun x _ y _ => bracket_correction_bilinear_form_skew f g x y
    convert key using 2
    ext c c'
    exact hBracket3 _ _ (hMemH (.inr c)) (hMemH (.inr c'))

end ArithmeticCore.V.AtlasAssembly
