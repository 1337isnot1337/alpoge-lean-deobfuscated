/- Reading edition
Develops additivity, multiplicativity and normalization of partial valuation points,
restricts a point along a ring map to an intermediate field, and assembles local estimates
into a generator frame bound.
-/

import P.GeometricBounds.C.ConeHeightDescentRequirements
import P.GeometricBounds.S.SpecializedFrameHeightsAndDiscriminants

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone
open NumberField Module Real ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm

section SelectionBounds

private lemma bounded_mono210 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma algOfSize_mono50 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, bounded_mono210 h hb, hz⟩

private lemma self_le_apply12 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private lemma iterate_le_iterate11 {G : ℕ → ℕ} (hG : Good G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact self_le_apply12 hG _)

private lemma alg_of_size_log_wronskian_iterate {G : ℕ → ℕ} (hG : Good G) (hL : Size2.BoxEstimates G) {n : ℕ} (Y : DifferentialField n) {g : ℕ}
    (hn : n ≤ g) {x₀ : Y.K} (hx₀ : AlgOfSize2 g Y.τ x₀) (u : Fin n → Y.K)
    (hu : ∀ l, AlgOfSize2 g Y.τ (u l)) :
    AlgOfSize2 (G^[4] g) Y.τ (placeVolumeSum Y.D u) := by
  let B : IndependentParameterField := { K := Y.K, τ := Fin n, y := Y.τ, indep := Y.basis.1 }
  obtain ⟨hMAux, hResult, -, -, -, -, -, hDerivationAux, -⟩ := hL
  have hg1 : g ≤ G g := self_le_apply12 hG g
  have hg2 : G g ≤ G (G g) := self_le_apply12 hG _
  have hg3 : G (G g) ≤ G (G (G g)) := self_le_apply12 hG _
  have hAlgData := hMAux B g x₀ x₀ hx₀ hx₀
  have hOneAlg : AlgOfSize2 (G g) Y.τ ((1 : ℤ) : Y.K) := hAlgData.2.2.2.2.2 1 (by simp [Nat.one_le_two_pow])
  have hZeroAlg : AlgOfSize2 (G g) Y.τ ((0 : ℤ) : Y.K) := hAlgData.2.2.2.2.2 0 (by simp)
  rw [Int.cast_one] at hOneAlg
  rw [Int.cast_zero] at hZeroAlg
  have hDerivAlg : ∀ a, B.StructuralData (G g) (fun i => Y.D a (B.y i)) := fun a =>
    ⟨(Fintype.card_fin n).le.trans (hn.trans hg1), (Fintype.card_fin n).le.trans (hn.trans hg1), fun i => by
      show AlgOfSize2 (G g) Y.τ (Y.D a (Y.τ i))
      rw [Y.dual a i]
      split_ifs
      exacts [hOneAlg, hZeroAlg]⟩
  have hLogDerivAlg : ∀ a i, AlgOfSize2 (G (G (G g))) Y.τ (Y.D a (u i) / u i) := fun a i => by
    have hd : AlgOfSize2 (G (G g)) Y.τ (Y.D a (u i)) :=
      hDerivationAux B (G g) (Y.D a) (u i) (hDerivAlg a) (algOfSize_mono50 hg1 (hu i))
    have hinv : AlgOfSize2 (G (G g)) Y.τ (u i)⁻¹ :=
      algOfSize_mono50 hg2 (hMAux B g (u i) (u i) (hu i) (hu i)).2.2.2.1
    rw [div_eq_mul_inv]
    exact (hMAux B (G (G g)) _ _ hd hinv).2.1
  exact (hResult B (G (G (G g))) (Fin n)).2 (Matrix.of fun a i => Y.D a (u i) / u i)
    (by simpa using ((hn.trans hg1).trans hg2).trans hg3) (fun a i => hLogDerivAlg a i)

end SelectionBounds

section Restriction
variable {K L E : Type} [Field K] [Field L] [Field E]

private lemma val_eq_hom_of_mem11 (z : ScaledPoint K E) {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [ScaledPoint.val, h]

private lemma val_add13 (z : ScaledPoint K E) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [val_eq_hom_of_mem11 z (z.A.add_mem hx hy), val_eq_hom_of_mem11 z hx, val_eq_hom_of_mem11 z hy, ← map_add]
  rfl

private lemma val_mul34 (z : ScaledPoint K E) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [val_eq_hom_of_mem11 z (z.A.mul_mem hx hy), val_eq_hom_of_mem11 z hx, val_eq_hom_of_mem11 z hy, ← map_mul]
  rfl

private lemma val_neg3 (z : ScaledPoint K E) {x : K} (hx : x ∈ z.A) : z.val (-x) = -z.val x := by
  rw [val_eq_hom_of_mem11 z (z.A.neg_mem hx), val_eq_hom_of_mem11 z hx, ← map_neg]
  rfl

private lemma val_one6 (z : ScaledPoint K E) : z.val 1 = 1 := by
  rw [val_eq_hom_of_mem11 z z.A.one_mem, ← map_one z.φ]
  rfl

private lemma val_zero9 (z : ScaledPoint K E) : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem11 z z.A.zero_mem, ← map_zero z.φ]
  rfl

private def pullbackRestrict [CharZero E] (z : ScaledPoint K E) (ι : L →+* K) (M : IntermediateField ℚ E) : ScaledPoint L M where
  A :=
    { carrier := {y | ι y ∈ z.A ∧ z.val (ι y) ∈ M}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul] at *
        exact ⟨z.A.mul_mem ha.1 hb.1, by rw [val_mul34 z ha.1 hb.1]; exact M.mul_mem ha.2 hb.2⟩
      one_mem' := by
        simp only [Set.mem_ofPred_eq, map_one]
        exact ⟨z.A.one_mem, by rw [val_one6]; exact M.one_mem⟩
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *
        exact ⟨z.A.add_mem ha.1 hb.1, by rw [val_add13 z ha.1 hb.1]; exact M.add_mem ha.2 hb.2⟩
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, map_zero]
        exact ⟨z.A.zero_mem, by rw [val_zero9]; exact M.zero_mem⟩
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq, map_neg] at *
        exact ⟨z.A.neg_mem ha.1, by rw [val_neg3 z ha.1]; exact M.neg_mem ha.2⟩ }
  φ :=
    { toFun := fun y => ⟨z.val (ι y), y.2.2⟩
      map_one' := Subtype.ext (by simp [val_one6])
      map_mul' := fun a b => Subtype.ext (by
        show z.val (ι (a * b)) = z.val (ι a) * z.val (ι b)
        rw [map_mul, val_mul34 z a.2.1 b.2.1])
      map_zero' := Subtype.ext (by simp [val_zero9])
      map_add' := fun a b => Subtype.ext (by
        show z.val (ι (a + b)) = z.val (ι a) + z.val (ι b)
        rw [map_add, val_add13 z a.2.1 b.2.1]) }

private lemma mem_restrict_and_val [CharZero E] (z : ScaledPoint K E) (ι : L →+* K) (M : IntermediateField ℚ E) {y : L}
    (hy : ι y ∈ z.A) (hM : z.val (ι y) ∈ M) :
    y ∈ (pullbackRestrict z ι M).A ∧ ((pullbackRestrict z ι M).val y : E) = z.val (ι y) := by
  have h : y ∈ (pullbackRestrict z ι M).A := ⟨hy, hM⟩
  refine ⟨h, ?_⟩
  simp only [ScaledPoint.val, h, dite_true]
  rfl

end Restriction

private lemma natCast_le_one7 {E : Type} [Field E] [NumberField E] (v : FinitePlace E) (N : ℕ) :
    v (N : E) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  simpa using FinitePlace.norm_le_one (K := E) (v := FinitePlace.maximalIdeal v) (N : 𝓞 E)

theorem generator_frame_bound_from_local_bounds : GeneratorFrameBoundFromLocalBounds := by
  intro hEval hFirstStep G G' hLift hEstimates hBalancedBounds hFormHeight s n m X b F E _ _ _ _ z v hns hms hgen hfac hreg
  obtain ⟨Y, ι, r, w, b', hData, hw, hGenMem, hwProp, rfl, hb'⟩ := hreg
  have hG := hLift.1
  have hGG' : ∀ i ≤ 99, G^[i] s ≤ G' s := fun i hi =>
    (iterate_le_iterate11 hG hi s).trans (hLift.2 s)
  obtain ⟨-, hIotaProp, hSize, -⟩ := (hEval n X).1 Y ι hData
  set g := G^[5] s with hg
  have hsg : s ≤ g := iterate_le_iterate11 hG (i := 0) (by norm_num) s
  have hGsLe : G s ≤ g := iterate_le_iterate11 hG (i := 1) (by norm_num) s
  have hgLe : g ≤ G' s := hGG' 5 (by norm_num)
  have hGgLe : G g ≤ G' s := by
    rw [hg, ← Function.iterate_succ_apply' G 5 s]; exact hGG' 6 (by norm_num)
  have hGsLift : G s ≤ G' s := hGsLe.trans hgLe
  set T : Set E := Set.range (z.val ∘ ι ∘ w)
  let M : IntermediateField ℚ E :=
    (IntermediateField.adjoin F T).toSubfield.toIntermediateField (fun q => by simp)
  have hMemAdjoin : ∀ x, x ∈ M ↔ x ∈ IntermediateField.adjoin F T := fun x => Iff.rfl
  have hGenMemY : ∀ y : Y.K, ι y ∈ gen (ι ∘ w) := by
    intro y
    have hy : y ∈ gen w := by rw [hGenMem]; trivial
    have key : (gen w).map ι.toRatAlgHom = gen (ι ∘ w) := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]; rfl
    rw [← key]
    exact ⟨y, hy, rfl⟩
  have hImageMem : ∀ y : Y.K, AlgOfSize2 g Y.τ y → ι y ∈ z.A ∧ z.val (ι y) ∈ M := by
    intro y hy
    have hIotaAlg : AlgOfSize2 g X.τ (ι y) := (hSize g y).2 hy
    have hGenericX : X.ContainsElementsOfSize z (G g) := fun f hf => hgen f (algOfSize_mono50 hGgLe hf)
    have hBalancedInst := hBalancedBounds g n X E z (hns.trans hsg) hGenericX
    refine ⟨hgen _ (algOfSize_mono50 hgLe hIotaAlg), ?_⟩
    have hRangeProp := (hBalancedInst.2.2 (Fin r) (ι ∘ w)
      (fun i => algOfSize_mono50 hsg ((hSize s (w i)).2 (hw.2 i)))).2
      (by simpa using hw.1.trans hsg) (ι y) (hGenMemY y) hIotaAlg
    have hle : Subfield.closure (Set.range (z.val ∘ (ι ∘ w))) ≤ (IntermediateField.adjoin F T).toSubfield :=
      Subfield.closure_le.mpr (IntermediateField.subset_adjoin F T)
    exact hle hRangeProp
  set z' := pullbackRestrict z ι M
  have hRestrict : ∀ y, AlgOfSize2 g Y.τ y → y ∈ z'.A ∧ (z'.val y : E) = z.val (ι y) := fun y hy =>
    mem_restrict_and_val z ι M (hImageMem y hy).1 (hImageMem y hy).2
  obtain ⟨w', k, hk, -, hvRestrict⟩ := (hFirstStep E v).2 M
  obtain ⟨ϖ, hVarpiPos, hVarpiUnit, hVarpiBound4, -⟩ := (hFirstStep M w').1
  have hvEqPow : ∀ x : M, v (x : E) = w' x ^ k := hvRestrict
  have hnorm : ∀ y, AlgOfSize2 g Y.τ y → v (z.val (ι y)) = w' (z'.val y) ^ k := fun y hy => by
    rw [← hvEqPow, (hRestrict y hy).2]
  have hLogEq : ∀ y, AlgOfSize2 g Y.τ y → log (v (z.val (ι y))) = k * log (w' (z'.val y)) := fun y hy => by
    rw [hnorm y hy, Real.log_pow]
  have hLogEq8 : ∀ y, AlgOfSize2 g Y.τ y → log⁺ (v (z.val (ι y))) = k * log⁺ (w' (z'.val y)) := fun y hy => by
    rw [hnorm y hy, Real.posLog_pow]
  have hFactV : v (((G s).factorial : ℕ) : E) = 1 := by
    obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hGsLift
    have h := hfac
    rw [hq, Nat.cast_mul, map_mul] at h
    have h1 := natCast_le_one7 v (G s).factorial
    have h2 := natCast_le_one7 v q
    have h3 : 0 ≤ v (q : E) := apply_nonneg _ _
    have h4 : 0 ≤ v ((G s).factorial : E) := apply_nonneg _ _
    nlinarith
  have hFactW : w' (((G s).factorial : ℕ) : M) = 1 := by
    have h := hvEqPow ((G s).factorial : M)
    rw [show (((G s).factorial : M) : E) = ((G s).factorial : E) by push_cast; rfl, hFactV] at h
    exact (pow_eq_one_iff_of_nonneg (apply_nonneg _ _) hk.ne').mp h.symm
  have hbound : log (IndexSet.bound (Sum.inr w' : IndexSet M) (factorialPNat (G s))) = 0 := by
    simp [IndexSet.bound, IndexSet.norm, factorialPNat, hFactW]
  have hTauBound : HasBoundedFieldGenerators s Y.τ := ⟨Y.basis.1, hns, r, hw.1, w, hw.2, hGenMem⟩
  have hGenericY : Y.ContainsElementsOfSize z' (G s) := fun f hf => (hRestrict f (algOfSize_mono50 hGsLe hf)).1
  obtain ⟨hbBase, hbs, r₂, t, ht, htv, hbSpec⟩ := hb'
  have hApprox : Y.HasBoundedLocalWitness Y.HasUnitDivisorialBound z'.val (.inr w') s m b' := by
    refine ⟨hbBase, hbs, r₂, t, ht, fun j => ?_, hbSpec⟩
    have h1 := htv j
    change v (z.val (ι (t j))) ≤ 1 at h1
    change w' (z'.val (t j)) ≤ 1
    rw [hnorm _ (algOfSize_mono50 hsg (ht.2 j))] at h1
    exact (pow_le_one_iff_of_nonneg (apply_nonneg _ _) hk.ne').mp h1
  obtain ⟨u', ⟨hUAlg, huProp⟩, hineq⟩ := (hFormHeight s n m Y b' M z' (.inr w') hTauBound hms hGenericY).2 hApprox
  have hbg : AlgOfSize2 g Y.τ b' := algOfSize_mono50 hsg hbs
  have hUSize : ∀ l, AlgOfSize2 g Y.τ (u' l) := fun l => algOfSize_mono50 hGsLe (hUAlg l)
  let B : IndependentParameterField := { K := Y.K, τ := Fin n, y := Y.τ, indep := Y.basis.1 }
  have hTauAlg : ∀ l, AlgOfSize2 g Y.τ (Y.τ l) := fun l =>
    algOfSize_mono50 hGsLe ((hEstimates.1 B s b' b' hbs hbs).2.2.2.2.1 l)
  have hSumAlg : AlgOfSize2 g Y.τ (placeVolumeSum Y.D u') := by
    have h := alg_of_size_log_wronskian_iterate hG hEstimates Y (hns.trans (self_le_apply12 hG s))
      (algOfSize_mono50 (self_le_apply12 hG s) hbs) u' hUAlg
    rwa [← Function.iterate_succ_apply G 4 s] at h
  set zeroLocus_subset_closure := IndexSet.nonUnitLogNorm (.inr v) (z.val ∘ (ι ∘ u')) with hRewrite23
  set residuePrime := IndexSet.nonUnitLogNorm (.inr w') (z'.val ∘ u') with hKeyEq3
  have hkNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have key : ∀ c : ℝ, zeroLocus_subset_closure ≤ k * residuePrime + c → log (v (z.val (ι b'))) ≤
      m * (X.localFrameContribution z (.inr v) (ι ∘ u') + c) + X.unitEdge z (.inr v) m (ι b') / (s + 1) := by
    intro c hc
    have hHeightEq : X.localFrameContribution z (.inr v) (ι ∘ u') = k * log (w' (z'.val (placeVolumeSum Y.D u'))) - zeroLocus_subset_closure := by
      unfold DifferentialField.localFrameContribution
      rw [← hIotaProp]
      change log (v _) - _ = _
      rw [hLogEq _ hSumAlg]
    have hScaleEq : X.unitEdge z (.inr v) m (ι b') = k * Y.unitEdge z' (.inr w') m b' := by
      unfold DifferentialField.unitEdge
      change log⁺ (v _) + 2 * m * ∑ l, log⁺ (v (z.val (X.τ l))) =
        k * (log⁺ (w' _) + 2 * m * ∑ l, log⁺ (w' (z'.val (Y.τ l))))
      have hτ : ∀ l, log⁺ (v (z.val (X.τ l))) = k * log⁺ (w' (z'.val (Y.τ l))) := fun l => by
        rw [← hLogEq8 _ (hTauAlg l), ← congrFun hData l]; rfl
      rw [hLogEq8 _ hbg, Finset.sum_congr rfl (fun l _ => hτ l), ← Finset.mul_sum]
      ring
    have hLogLe : log (w' (z'.val b')) ≤ m * (log (w' (z'.val (placeVolumeSum Y.D u'))) - residuePrime) +
        Y.unitEdge z' (.inr w') m b' / (s + 1) := by
      have h := hineq
      unfold DifferentialField.localFrameContribution at h
      rw [hbound, add_zero] at h
      exact h
    rw [hHeightEq, hScaleEq, hLogEq _ hbg, mul_div_assoc]
    have h1 := mul_le_mul_of_nonneg_left hLogLe hkNonneg
    have h2 := mul_le_mul_of_nonneg_left hc hm0
    nlinarith
  have hframe : X.IsFrame2 (G' s) (ι ∘ u') :=
    ⟨fun l => (hSize _ _).2 (algOfSize_mono50 hGsLift (hUAlg l)), by
      rw [← hIotaProp]; exact (map_ne_zero ι).mpr huProp⟩
  have hRangeProp2 : HasBaseFieldValues F v (Set.range (z.val ∘ (ι ∘ u'))) := by
    intro a ha
    refine hwProp a ((IntermediateField.adjoin_le_iff.mpr ?_) ha)
    rintro _ ⟨l, rfl⟩
    exact (hMemAdjoin _).1 (hImageMem (u' l) (hUSize l)).2
  by_cases hAllUnit2 : ∀ l, w' (z'.val (u' l)) = 1
  · have hunit : ∀ l, v (z.val ((ι ∘ u') l)) = 1 := fun l => by
      change v (z.val (ι (u' l))) = 1
      rw [hnorm _ (hUSize l), hAllUnit2 l, one_pow]
    have hSumZeroW : residuePrime = 0 := by
      have hex : ¬ ∃ i, IndexSet.norm (Sum.inr w' : IndexSet M) ((z'.val ∘ u') i) ≠ 1 :=
        fun ⟨i, hi⟩ => hi (hAllUnit2 i)
      simp only [hKeyEq3, IndexSet.nonUnitLogNorm, hex, ↓reduceIte]
    have hSumZeroV : zeroLocus_subset_closure = 0 := by
      have hex : ¬ ∃ i, IndexSet.norm (Sum.inr v : IndexSet E) ((z.val ∘ (ι ∘ u')) i) ≠ 1 :=
        fun ⟨i, hi⟩ => hi (hunit i)
      simp only [hRewrite23, IndexSet.nonUnitLogNorm, hex, ↓reduceIte]
    exact ⟨ι ∘ u', 0, hframe, hRangeProp2, Or.inl ⟨rfl, hunit⟩, key 0 (by rw [hSumZeroW, hSumZeroV]; simp)⟩
  · simp only [not_forall] at hAllUnit2
    have hLogNormW : residuePrime = IndexSet.logNorm2 (.inr w') := by
      have hex : ∃ i, IndexSet.norm (Sum.inr w' : IndexSet M) ((z'.val ∘ u') i) ≠ 1 := hAllUnit2
      simp only [hKeyEq3, IndexSet.nonUnitLogNorm, hex, ↓reduceIte]
    have hLogNonneg : 0 ≤ IndexSet.logNorm2 (.inr v : IndexSet E) := Real.log_natCast_nonneg _
    have hLogNormLe4 : zeroLocus_subset_closure ≤ IndexSet.logNorm2 (.inr v) := by
      rw [hRewrite23, IndexSet.nonUnitLogNorm]
      split_ifs
      exacts [le_rfl, hLogNonneg]
    obtain ⟨a, ha⟩ := hwProp (ϖ : E) ((hMemAdjoin _).1 ϖ.2)
    have hVarpiEq : v (ϖ : E) = w' ϖ ^ k := hvEqPow ϖ
    have hPiPos : 0 < w' ϖ := FinitePlace.pos_iff.mpr hVarpiPos
    refine ⟨ι ∘ u', IndexSet.logNorm2 (.inr v) - k * IndexSet.logNorm2 (.inr w'), hframe, hRangeProp2, Or.inr ⟨a, ?_, ?_, ?_⟩,
      key _ (by rw [hLogNormW]; linarith)⟩
    · rintro rfl
      rw [map_zero, map_zero, hVarpiEq] at ha
      exact (pow_ne_zero _ hPiPos.ne') ha
    · rw [← ha, hVarpiEq]
      exact pow_lt_one₀ hPiPos.le hVarpiUnit hk.ne'
    · rw [← ha, hVarpiEq, Real.log_pow, hVarpiBound4]
      linarith

end ArithmeticCore.MilnorWood2.Cone
