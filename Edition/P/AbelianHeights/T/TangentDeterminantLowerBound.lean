/- Reading edition
Combines derivation, exchange, Galois, valuation, and ratio inputs to bound a normalized
form value times a power of n below a maximum of derivative determinants.
-/

module
public import P.AbelianHeights.P.PeriodRatioAlgebraicity
public import P.AbelianHeights.C.ComplexAlgebraicClosuresCountability
public import P.AbelianHeights.D.DerivationBoundFromFrame
public import P.AbelianHeights.C.ComplexEmbeddingTranscendenceBases

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
open ArithmeticCore.AbelianHeights2.Neron2 ArithmeticCore.AbelianHeights2.Dual ArithmeticCore.AbelianHeights2.Semistable2 NumberField Polynomial IntermediateField ComplexTranscendence
open scoped NNReal ENNReal
theorem ComplexTranscendence.norm_le_sup_determinants (hk : CountingPrerequisites) (hDerivExt2 : DerivationExtension2) (hExchange : ExchangeData) (hPlaceResidue3 : PlaceResidueProperties)
    (pStep : DescentDataProperties) (hDependent2 : CoordinatesAlgebraicallyDependent) (hDecompose6 : FrameEmbeddingExists) (hAdd : TangentDerivativeBound) [Algebra AlgebraicNumbers3 ℂ]
    {K : Ground2} [NumberField K] {A : AbelianVariety2 K} {L : Ground2} [NumberField L] {W ι : Type} [AddCommGroup W]
    [Fintype ι] {G δ n : ℕ} (𝒞 : ThetaCoverData A L W ι G δ n) {g : ℕ} {φ : A.functionField2} {x : Fin g → A.functionField2}
    {F : Type} [Field F] [Algebra AlgebraicNumbers3 F] {ψ : A.functionField2 →+* F} {s : FinitePlace5}
    (hψ : IsScalarExtensionCompositum (algebraMap K AlgebraicNumbers3) ψ) (hx : IsFiniteTranscendenceBasis2 K x) (hT : IsAdditiveTheta A φ x) (w : Valuation ℂ ℝ≥0)
    (b : W) (χ : A.functionField2 →+* ℂ) (E : Fin G → Derivation AlgebraicNumbers3 ℂ ℂ) (hb : 𝒞.p b (𝒞.f none) ≠ 0)
    (hu : AlgebraicIndependent AlgebraicNumbers3 (coordinateRatio5 𝒞.p 𝒞.f b)) (hχ : RepresentsGenericPoint (𝒞.down b) χ)
    (hw : ∀ c, w (algebraMap AlgebraicNumbers3 ℂ c) = s.v c)
    (hwu : ∀ y, IsAlgebraicOver (coordinateRatio5 𝒞.p 𝒞.f b) y → ∃ c, w y = s.v c)
    (hn : ∀ i, s.v n * w (ratio_const_of_sq_eq 𝒞.p 𝒞.f b i) ≤ 1)
    (hE : ∀ i j, E i (coordinateRatio5 𝒞.p 𝒞.f b j) = if i = j then 1 else 0)
    (v : Valuation F ℝ≥0) (t : ℝ≥0) (hN : isFormNormAt s v (tripleForm AlgebraicNumbers3 (ψ φ) (ψ ∘ x)) t) :
    s.v n ^ (4 * g) * t ≤ Finset.univ.sup fun I : Fin g → Fin G => w (value2 φ x χ (E ∘ I)) := by
  classical
  set u := coordinateRatio5 𝒞.p 𝒞.f b with huDef
  obtain ⟨⟨T, ψ', hCountBound, hCorrForm, hValSpec⟩, -⟩ := (hk.dual_core_package F s v g).2 _ t hN
  have hbase : ∀ (M : IntermediateField AlgebraicNumbers3 ℂ) e, base_proof L e ∈ M := fun M e => M.algebraMap_mem _
  set fieldValue2 : IntermediateField AlgebraicNumbers3 ℂ := adjoin AlgebraicNumbers3 (Set.range fun e : ι × ι => 𝒞.p b e.1 / 𝒞.p b e.2) with hBb
  have hCountable2 : Countable fieldValue2 := countable_adjoin_finite_range _
  have hWittMem : ∀ y ∈ fieldValue2, IsAlgebraicOver u y := algebraic_over_range_of_mem_adjoin 𝒞 hb hu
  have hRatioMem : ∀ i j, 𝒞.p b i / 𝒞.p b j ∈ fieldValue2 := fun i j => subset_adjoin _ _ ⟨(i, j), rfl⟩
  have huMem7 : ∀ i, u i ∈ fieldValue2 := fun i => hRatioMem _ _
  have hChiMem : ∀ y, χ y ∈ fieldValue2 := fun y =>
    ((pStep K A L W ι G δ n 𝒞).1 fieldValue2.toSubfield hCountable2 (fun e => hbase fieldValue2 e)).1 b χ hχ (fun i j => hRatioMem i j) y
  obtain ⟨a, w', hValEq, hValEq11, hValBound⟩ := hDecompose6 F s v g T fieldValue2 w hCountBound hCountable2 hw fun y hy => hwu y (hWittMem y hy)
  set embC : A.functionField2 →+* ℂ := (a : F →+* ℂ).comp ψ with hChiAnalytic
  have hEmbComp : embC.comp (algebraMap K A.functionField2) = base_proof K := by
    rw [hChiAnalytic, RingHom.comp_assoc, hψ.1, ← RingHom.comp_assoc, AlgHom.comp_algebraMap]
  obtain ⟨embC2, hPa, -⟩ := (hk.model_metric_properties K ℂ A (base_proof K)).1 embC hEmbComp
  set c := b - 𝒞.up embC2 with hc
  have hdc : 𝒞.down c = 𝒞.down b - embC2 := by rw [hc, map_sub, 𝒞.down_up]
  set fieldC : IntermediateField AlgebraicNumbers3 ℂ := adjoin AlgebraicNumbers3 (Set.range fun e : ι × ι => 𝒞.p c e.1 / 𝒞.p c e.2) with hBc
  have hRedCountable : Countable fieldC := countable_adjoin_finite_range _
  have hRedRatioMem : ∀ i j, 𝒞.p c i / 𝒞.p c j ∈ fieldC := fun i j => subset_adjoin _ _ ⟨(i, j), rfl⟩
  have hEmbFrame : ∀ y, IsAlgebraicOver (a ∘ T) (embC y) := fun y => algebraic_over_image_of_basis hCountBound.frame.basis a (ψ y)
  obtain ⟨hEmbA, hEmbB⟩ := complex_embedding_transcendence_basis hx embC hEmbComp
  have hIndepSum2 : AlgebraicIndependent AlgebraicNumbers3 (Sum.elim u (a ∘ T)) := algebraicIndependent_sum_elim_of_base hu fieldValue2 huMem7 hValEq
  have hIndepEmb : AlgebraicIndependent fieldValue2 (embC ∘ x) :=
    (hExchange (Fin G) (Fin g) u (a ∘ T) fieldValue2 hIndepSum2).1 hWittMem (Fin g) (embC ∘ x) hEmbA fun j => hEmbFrame (x j)
  have hIndepSumEmb : AlgebraicIndependent AlgebraicNumbers3 (Sum.elim u (embC ∘ x)) := algebraicIndependent_sum_elim_of_base hu fieldValue2 huMem7 hIndepEmb
  have hEvalSpec : ∀ (t : Fin g → ℂ), (∀ y, IsAlgebraicOver t (embC y)) →
      ∀ i, IsAlgebraic (adjoin fieldC (Set.range t)) (u i) := by
    intro t ht i
    have hRedImported := (pStep K A L W ι G δ n 𝒞).1 (algClosureOver fieldC t) (algClosureOver_countable fieldC t)
      fun e => mem_algClosureOver_of_mem_base t (hbase fieldC e)
    have hIndepUp : QuotientClosure 𝒞.p (algClosureOver fieldC t) (𝒞.up embC2) :=
      hRedImported.2.1 embC2 embC hPa fun y => mem_algClosureOver_of_algebraic fieldC (ht y)
    have hcM : QuotientClosure 𝒞.p (algClosureOver fieldC t) c := fun i j => mem_algClosureOver_of_mem_base t (hRedRatioMem i j)
    have hIndepB : QuotientClosure 𝒞.p (algClosureOver fieldC t) b := by
      have h := hRedImported.2.2 _ _ hIndepUp (hRedImported.2.2 _ _ (hRedImported.2.2 _ _ hcM hcM) hcM)
      rwa [show 𝒞.up embC2 - ((c - c) - c) = b by rw [hc]; abel] at h
    exact mem_algClosureOver_iff.1 (hIndepB _ _)
  have hdim : ∀ z : Option (Fin G) → fieldC, ¬AlgebraicIndependent AlgebraicNumbers3 z := hDependent2 W ι 𝒞.p G c 𝒞.dependent
  have hIndepRed : AlgebraicIndependent fieldC (a ∘ T) := (hExchange (Fin G) (Fin g) u (a ∘ T) fieldC hIndepSum2).2 hdim (hEvalSpec _ hEmbFrame)
  have hIndepEmbRed : AlgebraicIndependent fieldC (embC ∘ x) :=
    (hExchange (Fin G) (Fin g) u (embC ∘ x) fieldC hIndepSumEmb).2 hdim (hEvalSpec _ hEmbB)
  have hD : ∀ k : Fin g, ∃ D : Derivation AlgebraicNumbers3 ℂ ℂ, (∀ y ∈ fieldC, D y = 0) ∧
      ∀ j, D ((a ∘ T) j) = if k = j then 1 else 0 := fun k => (hDerivExt2 (Fin g) (a ∘ T)).1 fieldC _ hIndepRed
  choose D hCoeffZero25 hDT using hD
  obtain ⟨hChiMonic2, hChiMonic, hTSpec9⟩ := hT.1 embC2 embC hPa
  have hEmbTComp : hChiMonic2.comp (algebraMap K A.functionField2) = base_proof K := ((hk.model_metric_properties K ℂ A (base_proof K)).2.1 _ _ hChiMonic).1
  have hEmbTFrame : ∀ y, IsAlgebraicOver (a ∘ T) (hChiMonic2 y) := fun y => mem_algClosureOfRange_iff.1 <|
    (adjoin_le_iff.2 (by rintro _ ⟨z, rfl⟩; exact mem_algClosureOfRange_iff.2 (hEmbFrame z))) (hTSpec9 y)
  have hIndepEmbT : AlgebraicIndependent fieldValue2 (hChiMonic2 ∘ x) := (hExchange (Fin G) (Fin g) u (a ∘ T) fieldValue2 hIndepSum2).1 hWittMem (Fin g) (hChiMonic2 ∘ x)
    (complex_embedding_transcendence_basis hx hChiMonic2 hEmbTComp).1 fun j => hEmbTFrame (x j)
  obtain ⟨zeta, hZetaSpec2, -, -⟩ := hT.2 (-embC2) (𝒞.down b) hChiMonic2 χ fieldValue2 hChiMonic hχ hChiMem hIndepEmbT
  have hIsPoint : RepresentsGenericPoint (𝒞.down c) zeta := by rw [hdc, sub_eq_neg_add]; exact hZetaSpec2
  have hPointMem6 : ∀ y, zeta y ∈ fieldC := fun y =>
    ((pStep K A L W ι G δ n 𝒞).1 fieldC.toSubfield hRedCountable (fun e => hbase fieldC e)).1 c zeta hIsPoint (fun i j => hRedRatioMem i j) y
  obtain ⟨ζ, hζ, -, hZetaSpec⟩ := hT.2 embC2 (𝒞.down c) embC zeta fieldC hPa hIsPoint hPointMem6 hIndepEmbRed
  have hZetaEq : ζ = χ := by
    rw [show embC2 + 𝒞.down c = 𝒞.down b by rw [hdc]; abel] at hζ
    exact ((hk.model_metric_properties K ℂ A (base_proof K)).2.1 _ _ hχ).2 ζ hζ
  have hKey := hZetaSpec D fun k y => hCoeffZero25 k _ (hPointMem6 y)
  rw [hZetaEq] at hKey
  have hPairing := ((hPlaceResidue3 AlgebraicNumbers3 F g (ψ φ) (ψ ∘ x) (a : F →+* ℂ) D w' 1).1 fun k e => by simp).1 ψ' T hCorrForm
  have hEvalEq : value2 ψ' T (a : F →+* ℂ) D = a ψ' := by
    have h1 : (Matrix.of fun k j => D k (a (T j))) = 1 := by
      ext k j
      simpa [Matrix.one_apply] using hDT k j
    simp [value2, h1]
  have hValueEq3 : w' (value2 φ x χ D) = t := by
    have h : value2 φ x embC D = a ψ' := hPairing.trans hEvalEq
    rcases hKey with h' | h' <;> rw [h', h] <;> simp [hValEq11, hValSpec]
  have hValNe : s.v n ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 𝒞.ne)
  have hNatCast2 : w' (n : ℂ) = s.v n := by
    rw [← map_natCast (algebraMap AlgebraicNumbers3 ℂ) n, hValBound _ (fieldValue2.algebraMap_mem _), hw]
  have h3 : ∀ i, w' n * w' (𝒞.p b i) ≤ w' (𝒞.p b (𝒞.f none)) := by
    intro i
    have hr : 𝒞.p b i = ratio_const_of_sq_eq 𝒞.p 𝒞.f b i * 𝒞.p b (𝒞.f none) := (div_mul_cancel₀ _ hb).symm
    rw [hr, map_mul, ← mul_assoc, hNatCast2, hValBound (ratio_const_of_sq_eq 𝒞.p 𝒞.f b i) (hRatioMem i _)]
    calc s.v n * w (ratio_const_of_sq_eq 𝒞.p 𝒞.f b i) * w' (𝒞.p b (𝒞.f none)) ≤ 1 * w' (𝒞.p b (𝒞.f none)) := by
          gcongr; exact hn i
      _ = _ := one_mul _
  set fieldValue : Subfield ℂ := (a : F →+* ℂ).fieldRange ⊓ algClosureOver fieldValue2 (a ∘ T) with haBound3
  have hInfCountable : Countable fieldValue := by
    have := algClosureOver_countable fieldValue2 (a ∘ T)
    exact Function.Injective.countable (f := fun z : fieldValue => (⟨z.1, (Subfield.mem_inf.1 z.2).2⟩ : algClosureOver fieldValue2 (a ∘ T)))
      fun z z' h => Subtype.ext (by simpa using congrArg Subtype.val h)
  have hInfImported := ((pStep K A L W ι G δ n 𝒞).1 fieldValue hInfCountable fun e => Subfield.mem_inf.2
    ⟨⟨algebraMap AlgebraicNumbers3 F (algebraMap L AlgebraicNumbers3 e), by simp⟩, mem_algClosureOver_of_mem_base _ (hbase fieldValue2 e)⟩).2.1 embC2 embC hPa
    fun y => Subfield.mem_inf.2 ⟨⟨ψ y, rfl⟩, mem_algClosureOver_of_algebraic fieldValue2 (hEmbFrame y)⟩
  have hsum : 𝒞.up embC2 + c = b := by rw [hc]; abel
  have hPowBound : ∀ k i, w' n ^ 4 * w' (D k (u i)) ≤ 1 := by
    intro k i
    have h := hAdd W ι 𝒞.p n (𝒞.up embC2) c (𝒞.f none) w' (D k) 𝒞.addition_certificate_holds 𝒞.ne (𝒞.prime_cast_ne_zero2 _) (𝒞.prime_cast_ne_zero2 _)
      (fun i j hij => by
        obtain ⟨y, hy⟩ := (Subfield.mem_inf.1 (hInfImported i j)).1
        rw [← hy] at hij ⊢
        refine derivation_bound_of_frame hCountBound.frame a w' hValEq11 (D k) (fun j => ?_) y (by simpa [hValEq11] using hij)
        rw [show a (T j) = (a ∘ T) j from rfl, hDT k j]
        split_ifs <;> simp)
      (fun i j => hCoeffZero25 k _ (hRedRatioMem i j)) (by rw [hsum]; exact h3) (𝒞.f (some i))
    rw [hsum] at h
    exact h
  set β : ℝ≥0 := (s.v n ^ 4)⁻¹ with hβ
  have hcc : ∀ k i, w' (D k (u i)) ≤ β := by
    intro k i
    have h := hPowBound k i
    rw [hNatCast2] at h
    rw [hβ, NNReal.le_inv_iff_mul_le (pow_ne_zero _ hValNe), mul_comm]
    exact h
  have hchain : ∀ k j, D k (χ (x j)) = ∑ i, D k (u i) * E i (χ (x j)) := by
    intro k j
    have h0 := ((hDerivExt2 (Fin G) u).2 (D k - ∑ i, D k (u i) • E i) _ (hWittMem _ (hChiMem (x j)))).1 fun j' => by
      simp [hE, Finset.sum_ite_eq']
    simpa [sub_eq_zero] using h0
  have hChain6 := (hPlaceResidue3 K A.functionField2 g φ x χ D w' β).2 G E (fun k i => D k (u i)) hcc hchain
  have hEMem6 : ∀ i y, E i (χ y) ∈ fieldValue2 := fun i y =>
    ((hDerivExt2 (Fin G) u).2 (E i) (χ y) (hWittMem _ (hChiMem y))).2 fieldValue2
      (fun j => ⟨huMem7 j, by rw [hE]; split_ifs; exacts [one_mem _, zero_mem _]⟩) (hChiMem y)
  have hValueMem3 : ∀ I : Fin g → Fin G, value2 φ x χ (E ∘ I) ∈ fieldValue2 := by
    intro I
    refine mul_mem (hChiMem φ) ?_
    have h : (Matrix.of fun k j => (E ∘ I) k (χ (x j))) =
        (algebraMap fieldValue2 ℂ).mapMatrix (Matrix.of fun k j => (⟨_, hEMem6 (I k) (x j)⟩ : fieldValue2)) := by
      ext; rfl
    rw [h, ← RingHom.map_det]
    exact SetLike.coe_mem _
  have hsup : (Finset.univ.sup fun I : Fin g → Fin G => w' (value2 φ x χ (E ∘ I))) =
      Finset.univ.sup fun I : Fin g → Fin G => w (value2 φ x χ (E ∘ I)) :=
    Finset.sup_congr rfl fun I _ => hValBound _ (hValueMem3 I)
  rw [hValueEq3, hsup] at hChain6
  calc s.v n ^ (4 * g) * t ≤ s.v n ^ (4 * g) * (β ^ g * _) := by gcongr
    _ = _ := by rw [← mul_assoc, hβ, inv_pow, ← pow_mul, mul_inv_cancel₀ (pow_ne_zero _ hValNe), one_mul]

theorem tangent_bound_holds : CountingPrerequisites → DerivationExtension2 → ExchangeData → PlaceResidueProperties → DescentDataProperties → CoordinatesAlgebraicallyDependent → FrameEmbeddingExists →
    TangentDerivativeBound → DerivativeValueLowerBound := by
  intro hk hDerivExt2 hExchange hPlaceResidue3 pStep hDependent2 hDecompose6 hAdd
  unfold DerivativeValueLowerBound ForallDescentForms ForallDescentData
  intro _ K _ A L _ W ι _ _ G δ n 𝒞 g φ x F _ _ ψ s hψ hx hT w b χ E hb hu hχ hw hwu hn hE
  rw [localFormNorm, ENNReal.mul_iSup]
  refine iSup_le fun v => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun t => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hN => ?_
  exact_mod_cast ComplexTranscendence.norm_le_sup_determinants hk hDerivExt2 hExchange hPlaceResidue3 pStep hDependent2 hDecompose6 hAdd 𝒞 hψ hx hT w b χ E hb hu hχ hw hwu hn hE v t hN

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
