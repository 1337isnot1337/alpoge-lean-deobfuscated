/- Reading edition
Shows that a specialization of chart coordinates is either exceptional at an eightfold
growth iterate or has log height bounded in terms of degree and discriminant, proving the
chart height reduction. Warning: `hSecondBound11` and `hAuxBound2` are the
defining equations for the second and third growth iterates, not bounds.
-/

module

public import P.Vojta.J.JacobianUnitCoordinateCover

@[expose] public section

noncomputable section

namespace ArithmeticCore.V.SchemeSetting2

open MvPolynomial NumberField Module ArithmeticCore.V.Vojta StatementData ChartHeightSupport

private theorem chart_exceptional_or_height_bound {k K : Type} [Field k] [NumberField k] [Field K]
    [CharZero K] [Algebra k K] (gaussInput : PluriFormEvaluation) (hS : ChartDifferentialExpansion)
    (hR : DivisorialRegularity) (algInput : LocalFormGenerator) {G : ℕ → ℕ} (hG : Good G)
    (boxEstimates2 : Size2.BoxEstimates G) (atlas5 : BoundedAtlas G) (langVojta2 : EffectiveHeights.ImportedLangVojtaWith G) {ι : Type}
    [Fintype ι] (w : ι → K) (hgen : gen w = ⊤) {n m g : ℕ} (T : Fin n → ι)
    (ht : AlgebraicIndependent ℚ fun l => w (T l))
    (hw : ∀ o, AlgOfSize2 g (fun l => w (T l)) (w o)) (i0 : ι) (f : Fin (n + 1) → K)
    (hf : ∀ i, QuotOfSize2 g w (f i)) (hfGood2 : BigDivisorial2 k m (fun l => w (T l)) f)
    (hTrdeg : HasTrdeg2 k K n) (hTrBasis4 : IsTranscendenceBasis ℚ fun l => w (T l))
    (shiftDerivation : Basis (Fin n) K (Derivation ℚ K K)) (hι : Fintype.card ι ≤ g + 2) (hmLe20 : m ≤ g)
    (hnLe : n ≤ g + 1) (F : Type) [Field F] [NumberField F] (w' : ι → F)
    (hspec : Specialises2 w w') :
    Exceptional2 (G (G (G (G (G (G (G (G g)))))))) (fun l => w' (T l)) ∨
      Height.logHeight (prependOneToSelectedCoords w w') / finrank ℚ F ≤
        G (G (G (G (G (G (G (G g)))))) + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  set t : Fin n → K := fun l => w (T l) with htDef
  have hDerivTNeZero : jacobianDet3 shiftDerivation t ≠ 0 := jacobian_ne_zero_of_transcendence_basis shiftDerivation t hTrBasis4
  set P := chartPairOfGenerators w hgen shiftDerivation with hP
  set f' : Fin (P.n + 1) → P.K := fun i => f i * jacobianDet3 shiftDerivation t ^ m with hf'
  have h2 : ∀ b', b' ≤ G b' := fun b' => (by omega : b' ≤ b' + 2).trans (add_two_le_growth2 hG b')
  have hGrowth : g + 2 ≤ G g := add_two_le_growth2 hG g
  have hGMono : G g ≤ G (G g) := h2 _
  set s := G (G (G g)) with hs
  have hGGLeS : G (G g) ≤ s := h2 _
  have hgs : g ≤ s := by omega
  have hcard : 0 + n + Fintype.card ι ≤ s := by
    have := add_le_growth2 hG (a := n) (b := Fintype.card ι) (c := G g) (by omega) (by omega)
    omega
  have hmn : g + m * n ≤ s := by
    have h1 := mul_le_growth3 hG (a := m) (b := n) (c := G g) (by omega) (by omega)
    exact add_le_growth2 hG (a := g) (b := m * n) (c := G (G g)) (by omega) h1
  set e0 := Equiv.emptySum (Fin 0) (Fin n) with he0
  set Y : Fin 0 ⊕ Fin n → K := t ∘ e0 with hY
  have hYComp : Y ∘ e0.symm = t := by funext l; simp [hY]
  have hYIndep : AlgebraicIndependent ℚ Y := ht.comp _ e0.injective
  have hwAlg : ∀ o, AlgOfSize2 s Y (w o) := fun o =>
    alg_of_size_mono2 (algOfSize_comp_equiv3 e0 (hw o)) hgs
  have hGenTop3 : gen (Sum.elim Y w) = ⊤ := by
    rw [eq_top_iff, ← hgen]
    exact IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨o, rfl⟩; exact ⟨.inr o, rfl⟩)
  obtain ⟨J, hJLe, A, hcomp, hA⟩ := atlas5 s K (ι) 0 n Y w hcard
    hYIndep hwAlg hGenTop3
  obtain ⟨hMAux, hResult, -, -, hDegAux, -⟩ := boxEstimates2
  let E : IndependentParameterField := { K := K, τ := Fin n, y := t, indep := ht }
  set s1 := G s with hs1
  set s2 := G s1 with hSecondBound11
  set s3 := G s2 with hAuxBound2
  set s4 := G s3 with hsAux
  have hsLe : s ≤ s1 := h2 s
  have hS1Step : s + 2 ≤ s1 := add_two_le_growth2 hG s
  have hS2Step : s1 + 2 ≤ s2 := add_two_le_growth2 hG s1
  have hS3Step : s2 + 2 ≤ s3 := add_two_le_growth2 hG s2
  have hFrameStep : s3 + 2 ≤ s4 := add_two_le_growth2 hG s3
  have hs1Le : s1 ≤ s2 := h2 s1
  have hs2Le : s2 ≤ s3 := h2 s2
  have hIterLe14 : s3 ≤ s4 := h2 s3
  have hGLeS1 : G g ≤ s1 := hG.1 hgs
  have hMSpec := hMAux E g (w i0) (w i0) (hw i0) (hw i0)
  have hOneSize : AlgOfSize2 s1 t (1 : K) := by
    have h := hMSpec.2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
    exact alg_of_size_mono2 (by simpa using h) hGLeS1
  have htAlg : ∀ l, AlgOfSize2 s1 t (t l) := fun l => alg_of_size_mono2 (hMSpec.2.2.2.2.1 l) hGLeS1
  have hAAlg : ∀ j i, AlgOfSize2 s1 t ((A j).x (.inl i)) := by
    intro j i
    have h := algOfSize_comp_equiv3 e0.symm ((hA j).2.1 (.inl i))
    rwa [hYComp] at h
  have hfr : ∀ p, AlgOfSize2 s3 t (chartAndUnitTripleCoords A t p) := by
    rintro (⟨j, i, c⟩ | ⟨l, c⟩)
    · cases c
      · exact alg_of_size_mono2 (hAAlg j i) (by omega)
      · exact alg_of_size_mono2 (hMAux E s1 1 _ hOneSize (hAAlg j i)).1 hs2Le
    · fin_cases c
      · exact alg_of_size_mono2 (htAlg l) (by omega)
      · exact alg_of_size_mono2 (hMAux E s1 1 _ hOneSize (htAlg l)).1 hs2Le
      · have hinv := (hMAux E s1 (t l) (t l) (htAlg l) (htAlg l)).2.2.2.1
        exact (hMAux E s2 1 _ (alg_of_size_mono2 hOneSize hs1Le) hinv).1
  have hMLe : P.M ≤ Fintype.card ι := by
    exact chartPair_M_le_card w hgen shiftDerivation
  have hPx : ∀ l, AlgOfSize2 s1 t (P.x l) := by
    intro l
    refine Fin.cases ?_ (fun j => ?_) l
    · exact hOneSize
    · exact alg_of_size_mono2 (hw _) (by omega)
  have hPx2 : E.StructuralData s3 P.x := by
    refine ⟨?_, ?_, fun l => alg_of_size_mono2 (hPx l) (by omega)⟩
    · change Fintype.card (Fin n) ≤ s3
      simp only [Fintype.card_fin]; omega
    · simp only [Fintype.card_fin]; omega
  have hGenTop : ∀ z : K, z ∈ gen (prependOneToSelectedCoords w w) := fun z => by
    rw [gen_restrictCoordinates_self, hgen]; trivial
  have hBaseQuot : ∀ p, QuotOfSize2 s4 (prependOneToSelectedCoords w w) (chartAndUnitTripleCoords A t p) := fun p =>
    hDegAux E s3 (Fin (P.M + 1)) P.x _ hPx2 (hfr p) (hGenTop _)
  have htne : ∀ l, w (T l) ≠ 0 := fun l => ht.ne_zero l
  obtain ⟨T', hLiftCoordinates, hTInj⟩ : ∃ T' : Fin n → Fin (P.M + 1), (∀ l, prependOneToSelectedCoords w w (T' l) = t l) ∧
      ∀ (F : Type) [One F] (w' : ι → F) (l : Fin n), prependOneToSelectedCoords w w' (T' l) = w' (T l) :=
    ⟨fun l => restrictIndex w (T l) (htne l), fun l => restrictCoordinates_restrictIndex w w _ (htne l),
      fun _ _ w' l => restrictCoordinates_restrictIndex w w' _ (htne l)⟩
  have hCompEq : (P.x ∘ T' : Fin P.n → P.K) = t := funext hLiftCoordinates
  have hProdNe : ∏ l, t l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => htne l
  have hFDiv : ∀ i, f' i / P.logJacobian2 (P.x ∘ T') ^ m = f i * (∏ l, t l) ^ m := by
    intro i
    rw [log_jacobian_eq_det_div_prod2, show jacobianDet3 P.basisOfQDerivations (P.x ∘ T') = jacobianDet3 shiftDerivation t from congrArg (jacobianDet3 shiftDerivation) hCompEq]
    change f i * jacobianDet3 shiftDerivation t ^ m / (jacobianDet3 shiftDerivation t / ∏ l, prependOneToSelectedCoords w w (T' l)) ^ m = _
    simp only [hLiftCoordinates]
    exact mul_pow_div_jacobian_pow hDerivTNeZero
  have hfInt : ∀ i, QuotOfSize2 s4 P.x (f' i / P.logJacobian2 (P.x ∘ T') ^ m) := by
    intro i
    rw [hFDiv i]
    obtain ⟨a, b', ha, hb', hfProp, hab⟩ := hf i
    have hq : QuotOfSize2 s w (f i * (∏ l, t l) ^ m) := by
      refine ⟨a * (∏ l, X (T l)) ^ m, b', bounded_mono39 (bounded_mul_prod_X_pow ha _ m) hmn,
        bounded_mono39 hb' (by omega), hfProp, ?_⟩
      simp only [map_mul, map_pow, map_prod, aeval_X, ← hab]
      ring
    have hwt : ∀ l, AlgOfSize2 s t (w l) := fun l => alg_of_size_mono2 (hw l) hgs
    have h1 := (hResult E s (ι)).1 w _ hwt hq
    exact hDegAux E s3 (Fin (P.M + 1)) P.x _ hPx2 (alg_of_size_mono2 h1 (by omega)) (hGenTop _)
  have hCert : EffectiveHeights.FormsBounded2 s4 P T' m 0 f' := by
    refine ⟨⟨?_, ?_, ?_, fun _ => bounded_one _⟩, ?_, hfInt⟩
    · change P.M + 1 ≤ s4; omega
    · rw [hCompEq]; exact ht
    · intro l; rw [hCompEq]; exact alg_of_size_mono2 (hPx l) (by omega)
    · change m + 0 + (n + 1) ≤ s4
      have hMnLe : m + (n + 1) ≤ G (G g) := add_le_growth2 hG (by omega) (by omega)
      omega
  have hCardLe49 : Fintype.card ((Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3)) ≤ s4 :=
    (card_candidates_le_growth hG hJLe (by
      have hGStep4 : G g + 2 ≤ G (G g) := add_two_le_growth2 hG _
      have := add_le_growth2 hG (a := n + 1) (b := n + 2) (c := G (G g)) (by omega) (by omega)
      omega)).trans hIterLe14
  have hfb := gaussian_witness_of_chart_cover gaussInput hS hR algInput w hgen hTrdeg shiftDerivation t hTrBasis4 f hfGood2 (Y ∘ Sum.inl) A hcomp
  have hGaussRank : EffectiveHeights.HasBoundedGaussianWitness s4 P m 0 f' :=
    ⟨Fintype.card ((Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3)), hCardLe49,
      (candidateCoords A t : _ → K), fun l => hBaseQuot _,
      hfb⟩
  have hRatioIndep : AlgebraicIndependent ℚ fun i : Fin P.n => f' i.succ / f' 0 :=
    algebraicIndependent_ratios_of_big_divisorial hfGood2 (pow_ne_zero m hDerivTNeZero)
  rcases langVojta2 s4 P T' m f' hCert hGaussRank hRatioIndep F (prependOneToSelectedCoords w w') (specialises_restrictCoordinates hspec) with
    hE | hH
  · left
    exact exceptional_congr (fun l => hTInj F w' l) hE
  · right
    have h0 : P.truncCount2 (prependOneToSelectedCoords w w') = 0 := chartPair_truncCount_eq_zero w hgen shiftDerivation _
    have h1 : (G s4 : ℝ) * P.truncCount2 (prependOneToSelectedCoords w w') = 0 := by rw [h0, mul_zero]
    exact hH.trans_eq (by rw [h1, zero_add])

theorem chart_height_reduction : ChartHeightReduction := by
  intro hEllAux hDAux gaussInput hS hR algInput G G' hL boxEstimates2 atlas5 langVojta2 g k _ _ θ V b hb n m T f w t hθ hg ht hw hf hfGood2 F
    _ _ _ x hx hxb
  have hG := hL.1
  have hgen : gen w = ⊤ := gen_indeterminateValues_eq_top V θ hb hθ
  have hTrdeg : HasTrdeg2 k V.functionField2 n := hasTrdeg_of_algebraic_generators t w ht hw hgen
  have hTrBasis4 : IsTranscendenceBasis ℚ t := isTranscendenceBasis_of_algebraic_generators t w ht hw hgen
  obtain ⟨shiftDerivation⟩ := hDAux _ n (hEllAux k _ n hTrdeg)
  have hTInj2 : Function.Injective T := fun l l' h => ht.injective (by simp only [t, h])
  have hnLe : n ≤ V.M + 1 := by simpa using Fintype.card_le_of_injective T hTInj2
  obtain ⟨projectedFamily, hProjFamily⟩ : ∃ projectedFamily : Option (Fin (V.M + 1)) → F,
      projectedFamily = fun o => o.elim (algebraMap k F θ) fun i => x i / x b := ⟨_, rfl⟩
  have hspec : Specialises2 w projectedFamily := hProjFamily ▸ specialises_indeterminateValues_dehomogenize V θ hb x hx hxb
  rcases chart_exceptional_or_height_bound gaussInput hS hR algInput hG boxEstimates2 atlas5 langVojta2 w hgen (fun l => some (T l)) ht hw none f
    hf hfGood2 hTrdeg hTrBasis4 shiftDerivation (by simp only [Fintype.card_option, Fintype.card_fin]; omega) (by omega)
    (by omega) F projectedFamily hspec with hE | hH
  · left
    have hyT : (fun l => projectedFamily (some (T l))) = fun l => x (T l) / x b := by subst hProjFamily; rfl
    rw [hyT] at hE
    refine exceptional_mono hE ((?_ : _ ≤ G^[99] g).trans (hL.2 g))
    exact iterate_mono_in_count hG (i := 8) (j := 99) (by norm_num) le_rfl
  · right
    set d := finrank ℚ F with hd
    have hdPos : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
    have hLogDiscNonneg : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by
      have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
        exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
      linarith [Real.log_nonneg h1]
    have hxy : Height.logHeight x ≤ Height.logHeight (prependOneToSelectedCoords w projectedFamily) := by
      rw [← Height.logHeight_smul_eq_logHeight x (inv_ne_zero hxb)]
      refine logHeight_le_restrictCoordinates w projectedFamily _ fun l hl => ⟨some l, ?_, ?_⟩
      · rw [Ne, indeterminateValues_some_eq_zero_iff]
        intro hI
        apply hl
        have := hx.2 (X l) hI
        simp only [aeval_X] at this
        simp [this]
      · simp [hProjFamily, div_eq_inv_mul]
    have hG' : G (G^[7] g + d) ≤ G' (g + d) := by
      have ha : G^[7] g ≤ G^[7] (g + d) := iterate_mono_in_count hG (i := 7) (j := 7) le_rfl (Nat.le_add_right g d)
      have hdLe : d ≤ G^[7] (g + d) :=
        iterate_mono_in_count hG (i := 0) (j := 7) (by norm_num) (Nat.le_add_left d g)
      have hsum := add_le_growth2 hG ha hdLe
      refine (hG.1 hsum).trans ?_
      refine (?_ : G (G (G^[7] (g + d))) ≤ G^[99] (g + d)).trans (hL.2 _)
      exact iterate_mono_in_count hG (i := 9) (j := 99) (by norm_num) le_rfl
    calc Height.logHeight x / d ≤ Height.logHeight (prependOneToSelectedCoords w projectedFamily) / d :=
          div_le_div_of_nonneg_right hxy hdPos.le
      _ ≤ G (G^[7] g + d) * (1 + Real.log |(discr F : ℝ)|) := hH
      _ ≤ G' (g + d) * (1 + Real.log |(discr F : ℝ)|) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hG') hLogDiscNonneg

end ArithmeticCore.V.SchemeSetting2
