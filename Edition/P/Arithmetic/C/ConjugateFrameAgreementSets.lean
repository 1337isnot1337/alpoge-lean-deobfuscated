/- Reading edition
Pulls points back along automorphisms, uses Galois fixed fields to describe invariant
sections, and defines a transported norm. Shows agreement sets are closed under products
and grow monotonically with the basis.
-/

import P.Arithmetic.P.PairArgumentStepStatements
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Pair.ConjugateFrameTransport

open Module IntermediateField ArithmeticCore.ValuedFunctionFields
open scoped NNReal Classical

section Auxiliary65

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem alg_equiv_eq_self_of_mem_adjoin2 (σ : Ω ≃ₐ[L⟮t⟯] Ω) (x : Ω) (hx : x ∈ L⟮t⟯) : σ x = x :=
  σ.commutes (⟨x, hx⟩ : L⟮t⟯)

def comapScaledPoint (σ : Ω ≃ₐ[L⟮t⟯] Ω) (b : NormalizedPlace L t) : NormalizedPlace L t :=
  ⟨b.1.comap (σ : Ω →+* Ω), fun a ha => by
      have h := b.2.1 a ha
      simpa [alg_equiv_eq_self_of_mem_adjoin2 σ _ (IntermediateField.algebraMap_mem _ a)] using h, by
      have ht : σ t = t := alg_equiv_eq_self_of_mem_adjoin2 σ t (mem_adjoin_simple_self L t)
      have h := b.2.2
      simpa [ht, alg_equiv_eq_self_of_mem_adjoin2 σ _ (IntermediateField.algebraMap_mem _ _)] using h⟩

theorem comapScaledPoint_eq_of_symmetry (σ : Ω ≃ₐ[L⟮t⟯] Ω) (b b' : NormalizedPlace L t) (h : b.IsPullbackBy σ b') : comapScaledPoint σ b = b' :=
  Subtype.ext (Valuation.ext fun a => (h a).symm)

theorem automorphism_weight_nonneg (N : FiniteIntermediateField L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) (b : NormalizedPlace L t) : 0 ≤ symmetricScale N σ b := by
  unfold symmetricScale NormalizedPlace.positiveOrderInf
  split_ifs
  · exact Real.sInf_nonneg fun x hx => hx.1.le
  · exact le_rfl

theorem mem_of_forall_fixed2 (hB : FunctionFieldBase L t) (N : FiniteIntermediateField L t) (x : Ω)
    (h : ∀ γ : Ω ≃ₐ[N.1] Ω, γ x = x) : x ∈ N.1 := by
  have := hB.char
  have := hB.closed
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have : CharZero N.1 := (algebraMap N.1 Ω).charZero
  have : Algebra.IsAlgebraic N.1 Ω := ⟨fun x => (hB.alg.isAlgebraic x).tower_top N.1⟩
  have : Normal N.1 Ω := normal_iff.mpr fun x =>
    ⟨(Algebra.IsAlgebraic.isAlgebraic x).isIntegral, IsAlgClosed.splits _⟩
  have : IsGalois N.1 Ω := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have hx := (InfiniteGalois.mem_bot_iff_fixed x).mpr h
  rw [IntermediateField.mem_bot] at hx
  obtain ⟨y, rfl⟩ := hx
  exact y.2

end Auxiliary65


section StructuralData

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}
  (C : WeightedCopyFamily L F t)

theorem action_smul3 (γ : Ω ≃ₐ[C.N.1] Ω) (c : Ω) (v : F) : C.ρ γ (c • v) = γ c • C.ρ γ v := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, C.hFixed66]

theorem action_sum_smul {r : ℕ} (γ : Ω ≃ₐ[C.N.1] Ω) (a : Fin r → Ω) (e : Fin r → F) :
    C.ρ γ (∑ i, a i • e i) = ∑ i, γ (a i) • C.ρ γ (e i) := by
  rw [map_sum]
  simp only [action_smul3]

theorem mem_span_of_mem_projEmbedding {r : ℕ} (N : FiniteIntermediateField L t) (e : Fin r → F) {q : F} (hq : q ∈ intermediateFieldSpan N e) :
    q ∈ Submodule.span Ω (Set.range e) := by
  obtain ⟨g, -, rfl⟩ := hq
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem fixed_of_mem_projEmbedding {r : ℕ} (e : Fin r → F) (he : ∀ γ i, C.ρ γ (e i) = e i) {q : F} (hq : q ∈ intermediateFieldSpan C.N e)
    (γ : Ω ≃ₐ[C.N.1] Ω) : C.ρ γ q = q := by
  obtain ⟨g, hg, rfl⟩ := hq
  rw [action_sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hgi : γ (g i) = g i := γ.commutes ⟨g i, hg i⟩
  rw [he, hgi]

theorem mem_intermediate_span_iff_mem_span_and_fixed (hB : FunctionFieldBase L t) {r : ℕ} (e : Fin r → F) (hli : LinearIndependent Ω e)
    (he : ∀ γ i, C.ρ γ (e i) = e i) (q : F) :
    q ∈ intermediateFieldSpan C.N e ↔ q ∈ Submodule.span Ω (Set.range e) ∧ ∀ γ, C.ρ γ q = q := by
  refine ⟨fun hq => ⟨mem_span_of_mem_projEmbedding C.N e hq, fixed_of_mem_projEmbedding C e he hq⟩, fun ⟨hq, hfix⟩ => ?_⟩
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hq
  refine ⟨a, fun i => mem_of_forall_fixed2 hB C.N (a i) fun γ => ?_, rfl⟩
  have h := hfix γ
  rw [action_sum_smul] at h
  simp only [he] at h
  have h0 := Fintype.linearIndependent_iff.mp hli (fun i => γ (a i) - a i)
    (by simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self])
  exact sub_eq_zero.mp (h0 i)

theorem mul_mem_graded_piece2 [IsCurveFunctionField Ω F] (hL : FunctionFieldInputs) (X : Frame Ω F) {m m' : ℤ} {x y : F} (hx : x ∈ X.R m 0)
    (hy : y ∈ X.R m' 0) : x * y ∈ X.R (m + m') 0 := by
  unfold Frame.R at *
  rw [hL.spaceMono] at *
  intro P
  have h := P.bounded_mul67 hL.existence3 (hx P) (hy P)
  convert h using 1
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, add_mul]
  ring

variable {F' : Type} [Field F'] [Algebra Ω F'] (σ : Ω ≃ₐ[L⟮t⟯] Ω) (j : F ≃+* F')

theorem semilinear_smul_of_algebraMap (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) (c : Ω) (v : F) :
    j (c • v) = σ c • j v := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, hj]

theorem map_mem_span_comp (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {r : ℕ} (e : Fin r → F)
    {v : F} (hWitness : v ∈ Submodule.span Ω (Set.range e)) : j v ∈ Submodule.span Ω (Set.range (j ∘ e)) := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hWitness
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [semilinear_smul_of_algebraMap σ j hj]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem symm_mem_span_of_mem_comp (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {r : ℕ} (e : Fin r → F)
    {w : F'} (hw : w ∈ Submodule.span Ω (Set.range (j ∘ e))) : j.symm w ∈ Submodule.span Ω (Set.range e) := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hw
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have h : a i • (j ∘ e) i = j (σ.symm (a i) • e i) := by
    rw [semilinear_smul_of_algebraMap σ j hj, AlgEquiv.apply_symm_apply, Function.comp_apply]
  rw [h, RingEquiv.symm_apply_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

def transportedHatNorm (n : ℤ) (b : NormalizedPlace L t) (q : F') : ℝ≥0 := C.hat n (comapScaledPoint σ b) (j.symm q)

theorem hat_eq_of_symmetry [IsCurveFunctionField Ω F] (hWeightSubmult : MainResults) (hB : FunctionFieldBase L t) (hg : 2 ≤ genus2 Ω F) {n : ℤ} (hn : 2 ≤ n) {q : F}
    (hq : q ∈ C.X.R n 0) (γ : Ω ≃ₐ[C.N.1] Ω) (b b' : NormalizedPlace L t) (h : b.IsPullbackBy γ b') :
    C.hat n b' q = C.hat n b (C.ρ γ q) := by
  obtain ⟨r, e, hs, hli, hinv, -, hEBound⟩ := (hWeightSubmult L Ω F t hB hg C n hn).2.2.1
  rw [← hs] at hq
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hq
  rw [hEBound γ b b' h a, action_sum_smul]
  simp only [hinv]

theorem semilinear_graph_data_of_invariant_sections [IsCurveFunctionField Ω F] (hA : NormMeanDegreeAxioms) (hWeightSubmult : MainResults) (hB : FunctionFieldBase L t) (hg : 2 ≤ genus2 Ω F)
    (hSigmaNontriv : ∃ c ∈ C.N.1, σ c ≠ c) (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {n : ℤ}
    (hn : 2 ≤ n) {r : ℕ} (e : Fin r → F) (hli : LinearIndependent Ω e) (hR : ∀ i, e i ∈ C.X.R n 0)
    (hinv : ∀ γ i, C.ρ γ (e i) = e i) :
    SemilinearGraphData C.N σ j.toAddEquiv (C.hat n) (transportedHatNorm C σ j n) e where
  hSemilinear2 := hSigmaNontriv
  hFixed66 c v := semilinear_smul_of_algebraMap σ j hj c v
  conj b b' h v := by
    show C.hat n (comapScaledPoint σ b) (j.symm (j v)) = _
    rw [comapScaledPoint_eq_of_symmetry σ b b' h, RingEquiv.symm_apply_apply]
  ind := hli
  degreeSub := (hA.degree L Ω t hB F F F).sub _ _ _ (hWeightSubmult L Ω F t hB hg C n hn).2.1
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr hR))
  independentSections γ b b' h a := by
    have hq : ∑ i, a i • e i ∈ C.X.R n 0 :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hR i)
    rw [hat_eq_of_symmetry C hWeightSubmult hB hg hn hq γ b b' h, action_sum_smul]
    simp only [hinv]
  value b v hWitness := ((hWeightSubmult L Ω F t hB hg C n hn).2.2.2.1 b v
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr hR) (mem_span_of_mem_projEmbedding C.N e hWitness))).2
    (fixed_of_mem_projEmbedding C e hinv hWitness)

end StructuralData

section Agree

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}
  (C : WeightedCopyFamily L F t) {F' : Type} [Field F'] [Algebra Ω F'] (σ : Ω ≃ₐ[L⟮t⟯] Ω) (j : F ≃+* F')

theorem le_of_le_mul_of_factor_le (w u v : ℝ≥0) (ε : ℝ) (h : w ≤ u * v) (hu : u ≤ 1) (hWitness : v ≤ 1)
    (hε : (u : ℝ) ≤ ε ∨ (v : ℝ) ≤ ε) : (w : ℝ) ≤ ε := by
  have hw : (w : ℝ) ≤ u * v := by exact_mod_cast h
  have hu' : (u : ℝ) ≤ 1 := by exact_mod_cast hu
  have hv' : (v : ℝ) ≤ 1 := by exact_mod_cast hWitness
  have hu0 := u.2
  have hvProp := v.2
  rcases hε with h1 | h1
  · nlinarith
  · nlinarith

theorem mem_agreeSet_cases (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {m : ℤ} {r : ℕ}
    (e : Fin r → F) (hR : ∀ i, e i ∈ C.X.R m 0) (b : NormalizedPlace L t) {p : F × F'}
    (hp : p ∈ graphBallUnion C.N σ j.toAddEquiv (C.hat m) (transportedHatNorm C σ j m) e b) :
    p.1 ∈ C.X.R m 0 ∧ j.symm p.2 ∈ C.X.R m 0 ∧ C.hat m b p.1 ≤ 1 ∧ transportedHatNorm C σ j m b p.2 ≤ 1 ∧
      ((p.1 ∈ intermediateFieldSpan C.N e ∧ p.2 = j p.1) ∨
        ((C.hat m b p.1 : ℝ) ≤ Real.exp (-symmetricScale C.N σ b) ∧
          (transportedHatNorm C σ j m b p.2 : ℝ) ≤ Real.exp (-symmetricScale C.N σ b))) := by
  have hSpanLe22 : Submodule.span Ω (Set.range e) ≤ C.X.R m 0 :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hR)
  have hε : Real.exp (-symmetricScale C.N σ b) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (automorphism_weight_nonneg C.N σ b))
  rcases hp with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
  · have h2' : p.2 = j p.1 := h2
    refine ⟨hSpanLe22 (mem_span_of_mem_projEmbedding C.N e h1), ?_, h3, h4, Or.inl ⟨h1, h2'⟩⟩
    rw [h2', RingEquiv.symm_apply_apply]
    exact hSpanLe22 (mem_span_of_mem_projEmbedding C.N e h1)
  · have ha : (C.hat m b p.1 : ℝ) ≤ Real.exp (-symmetricScale C.N σ b) :=
      le_trans (by exact_mod_cast le_sup_left) h3
    have hb : (transportedHatNorm C σ j m b p.2 : ℝ) ≤ Real.exp (-symmetricScale C.N σ b) :=
      le_trans (by exact_mod_cast le_sup_right) h3
    refine ⟨hSpanLe22 h1, hSpanLe22 (symm_mem_span_of_mem_comp σ j hj e h2), ?_, ?_, Or.inr ⟨ha, hb⟩⟩
    · exact_mod_cast ha.trans hε
    · exact_mod_cast hb.trans hε

theorem mul_mem_agreeSet [IsCurveFunctionField Ω F] (hL : FunctionFieldInputs) (hWeightSubmult : MainResults) (hB : FunctionFieldBase L t) (hg : 2 ≤ genus2 Ω F)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {m m' : ℤ} (hm : 2 ≤ m) (hm' : 2 ≤ m')
    {r r' r'' : ℕ} (e : Fin r → F) (e' : Fin r' → F) (e'' : Fin r'' → F) (hR : ∀ i, e i ∈ C.X.R m 0)
    (hR' : ∀ i, e' i ∈ C.X.R m' 0) (hinv : ∀ γ i, C.ρ γ (e i) = e i)
    (hinv' : ∀ γ i, C.ρ γ (e' i) = e' i) (hIndepDoublePrime : LinearIndependent Ω e'')
    (hs'' : Submodule.span Ω (Set.range e'') = C.X.R (m + m') 0) (hInvDoublePrime : ∀ γ i, C.ρ γ (e'' i) = e'' i)
    (b : NormalizedPlace L t) {p p' : F × F'}
    (hp : p ∈ graphBallUnion C.N σ j.toAddEquiv (C.hat m) (transportedHatNorm C σ j m) e b)
    (hp' : p' ∈ graphBallUnion C.N σ j.toAddEquiv (C.hat m') (transportedHatNorm C σ j m') e' b) :
    p * p' ∈ graphBallUnion C.N σ j.toAddEquiv (C.hat (m + m')) (transportedHatNorm C σ j (m + m')) e'' b := by
  obtain ⟨x1, hScaledC0Le, hCubicLeN, hDeltaLe, hCases⟩ := mem_agreeSet_cases C σ j hj e hR b hp
  obtain ⟨hOneLeY, y2, hCubeAux, hDelta4Val, hCasesAux⟩ := mem_agreeSet_cases C σ j hj e' hR' b hp'
  have hmul := (hWeightSubmult L Ω F t hB hg C m hm).2.2.2.2 m' hm'
  have hx := (hmul b p.1 x1 p'.1 hOneLeY).2
  have hy := (hmul (comapScaledPoint σ b) (j.symm p.2) hScaledC0Le (j.symm p'.2) y2).2
  have hx' : C.hat (m + m') b (p * p').1 ≤ C.hat m b p.1 * C.hat m' b p'.1 := hx
  have hy' : transportedHatNorm C σ j (m + m') b (p * p').2 ≤ transportedHatNorm C σ j m b p.2 * transportedHatNorm C σ j m' b p'.2 := by
    show C.hat (m + m') (comapScaledPoint σ b) (j.symm (p.2 * p'.2)) ≤ _
    rw [map_mul]
    exact hy
  have hR1 : (p * p').1 ∈ C.X.R (m + m') 0 := mul_mem_graded_piece2 hL C.X x1 hOneLeY
  have hProdMem : j.symm (p * p').2 ∈ C.X.R (m + m') 0 := by
    show j.symm (p.2 * p'.2) ∈ _
    rw [map_mul]
    exact mul_mem_graded_piece2 hL C.X hScaledC0Le y2
  rcases hCases with ⟨hCaseLeft, hCaseRight⟩ | ⟨hCaseLeft, hCaseRight⟩
  · rcases hCasesAux with ⟨hAuxLeft, hAuxRight⟩ | ⟨hAuxLeft, hAuxRight⟩
    · refine Or.inl ⟨?_, ?_, ?_, ?_⟩
      · refine (mem_intermediate_span_iff_mem_span_and_fixed C hB e'' hIndepDoublePrime hInvDoublePrime _).mpr ⟨hs'' ▸ hR1, fun γ => ?_⟩
        show C.ρ γ (p.1 * p'.1) = p.1 * p'.1
        rw [map_mul, fixed_of_mem_projEmbedding C e hinv hCaseLeft, fixed_of_mem_projEmbedding C e' hinv' hAuxLeft]
      · show p.2 * p'.2 = j (p.1 * p'.1)
        rw [map_mul, hCaseRight, hAuxRight]
      · exact hx'.trans (mul_le_one' hCubicLeN hCubeAux)
      · exact hy'.trans (mul_le_one' hDeltaLe hDelta4Val)
    · refine Or.inr ⟨hs'' ▸ hR1, ?_, ?_⟩
      · have h := map_mem_span_comp σ j hj e'' (hs'' ▸ hProdMem)
        rwa [RingEquiv.apply_symm_apply] at h
      · rw [NNReal.coe_max, max_le_iff]
        exact ⟨le_of_le_mul_of_factor_le _ _ _ _ hx' hCubicLeN hCubeAux (Or.inr hAuxLeft), le_of_le_mul_of_factor_le _ _ _ _ hy' hDeltaLe hDelta4Val (Or.inr hAuxRight)⟩
  · refine Or.inr ⟨hs'' ▸ hR1, ?_, ?_⟩
    · have h := map_mem_span_comp σ j hj e'' (hs'' ▸ hProdMem)
      rwa [RingEquiv.apply_symm_apply] at h
    · rw [NNReal.coe_max, max_le_iff]
      exact ⟨le_of_le_mul_of_factor_le _ _ _ _ hx' hCubicLeN hCubeAux (Or.inl hCaseLeft), le_of_le_mul_of_factor_le _ _ _ _ hy' hDeltaLe hDelta4Val (Or.inl hCaseRight)⟩

theorem agreeSet_mono_basis (hB : FunctionFieldBase L t) (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {m : ℤ}
    {r s : ℕ} (e : Fin r → F) (f : Fin s → F) (hR : ∀ i, e i ∈ C.X.R m 0)
    (hinv : ∀ γ i, C.ρ γ (e i) = e i) (hli : LinearIndependent Ω f)
    (hs : Submodule.span Ω (Set.range f) = C.X.R m 0) (hFlatAux : ∀ γ i, C.ρ γ (f i) = f i) (b : NormalizedPlace L t) :
    graphBallUnion C.N σ j.toAddEquiv (C.hat m) (transportedHatNorm C σ j m) e b ⊆
      graphBallUnion C.N σ j.toAddEquiv (C.hat m) (transportedHatNorm C σ j m) f b := by
  have hSpanLe22 : Submodule.span Ω (Set.range e) ≤ Submodule.span Ω (Set.range f) :=
    hs ▸ Submodule.span_le.mpr (Set.range_subset_iff.mpr hR)
  rintro p (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩)
  · exact Or.inl ⟨(mem_intermediate_span_iff_mem_span_and_fixed C hB f hli hFlatAux _).mpr ⟨hSpanLe22 (mem_span_of_mem_projEmbedding C.N e h1), fixed_of_mem_projEmbedding C e hinv h1⟩,
      h2, h3, h4⟩
  · refine Or.inr ⟨hSpanLe22 h1, ?_, h3⟩
    have h := map_mem_span_comp σ j hj f (hSpanLe22 (symm_mem_span_of_mem_comp σ j hj e h2))
    rwa [RingEquiv.apply_symm_apply] at h

theorem mem_both_iff_mem_graded_piece (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {m : ℤ} {s : ℕ}
    (f : Fin s → F) (hs : Submodule.span Ω (Set.range f) = C.X.R m 0) (p : F × F') :
    p ∈ both Ω j.toAddEquiv f ↔ p.1 ∈ C.X.R m 0 ∧ j.symm p.2 ∈ C.X.R m 0 := by
  rw [both, Submodule.mem_prod, ← hs]
  refine and_congr_right fun _ => ⟨symm_mem_span_of_mem_comp σ j hj f, fun h => ?_⟩
  have h' := map_mem_span_comp σ j hj f h
  rwa [RingEquiv.apply_symm_apply] at h'

end Agree

end ArithmeticCore.ValuedFunctionFields.Pair.ConjugateFrameTransport
