/- Reading edition
Bounds the number of curve points where one function’s height exceeds a growth estimate in
another function’s height, assuming the latter has nonzero derivative.
-/

module
public import P.Consequences.E.ExceptionalCurvePlaceBounds
public import P.Consequences.C.CurveRepresentationArithmetic
public import P.Consequences.B.BoundedCurveEliminationRelation

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2.CurveHeightComparison
open ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {G : ℕ → ℕ}


lemma transcendental_of_derivation_ne_zero {D : Derivation F K K} {a : K} (hDerivNe23 : D a ≠ 0) :
    Transcendental F a := by
  intro halg
  have hsep : (minpoly F a).Separable := (minpoly.irreducible halg.isIntegral).separable
  have h1 := hsep.aeval_derivative_ne_zero (minpoly.aeval F a)
  have h2 := D.map_aeval (minpoly F a) a
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h2
  exact (mul_ne_zero h1 hDerivNe23) h2.symm

lemma growth_iterate_mono_count (hG : Good G) {i j : ℕ} (b : ℕ) (hij : i ≤ j) :
    G^[i] b ≤ G^[j] b :=
  (growth_closure_properties_hold G hG).2.2.2.1 i j b b hij le_rfl

lemma add_mul_pow_le_next_iterate2 (hG : Good G) {i b x z : ℕ} (hx : x ≤ G^[i] b) (hz : z ≤ G^[i] b) :
    x + z ≤ G^[i + 1] b ∧ x * z ≤ G^[i + 1] b ∧ x ^ z ≤ G^[i + 1] b := by
  obtain ⟨h1, h2, h3, -⟩ := (growth_closure_properties_hold G hG).2.2.2.2.1 i b x z hx hz
  exact ⟨h1, h2, h3⟩

lemma le_third_iterate_of_le_billion (hG : Good G) (b : ℕ) {x : ℕ} (hx : x ≤ 10 ^ 9) : x ≤ G^[3] b :=
  hx.trans ((growth_closure_properties_hold G hG).2.2.2.2.2.1 b)

omit [NumberField F] in
lemma evalEval_eq_map_eval (Ψ : F[X][X]) (x z : F) :
    Ψ.evalEval x z = (Ψ.map (evalRingHom x)).eval z := by
  simp only [evalEval, eval_map]
  exact (Polynomial.hom_eval₂ Ψ (RingHom.id _) (evalRingHom x) (C z)).trans (by simp)

lemma ht_root_le_of_coeff_bound {c : F[X]} (hc : c ≠ 0) {x : F} (hx : c.eval x = 0) {D : ℕ}
    {M : ℝ} (hD : c.natDegree ≤ D) (hM : ∀ i, ht (c.coeff i) ≤ M) : ht x ≤ (D + 1) * (1 + M) := by
  have h1 := ht_root_le_log_degree_add_sum hc hx
  have hMNonneg : 0 ≤ M := (ht_nonneg4 _).trans (hM 0)
  have hLogBound28 : Real.log (c.natDegree + 1) ≤ c.natDegree := by
    have := Real.log_le_sub_one_of_pos (x := (c.natDegree : ℝ) + 1) (by positivity); linarith
  have hsum : ∑ i ∈ Finset.range (c.natDegree + 1), ht (c.coeff i) ≤ (c.natDegree + 1) * M := by
    calc _ ≤ ∑ i ∈ Finset.range (c.natDegree + 1), M := Finset.sum_le_sum fun i _ => hM i
      _ = _ := by simp
  have hD' : (c.natDegree : ℝ) ≤ D := by exact_mod_cast hD
  nlinarith [mul_le_mul_of_nonneg_right hD' hMNonneg]

lemma ht_eval_le_of_coeff_bound {q : F[X]} {D : ℕ} {h : ℝ} (hq : q.natDegree ≤ D)
    (hh : ∀ j, ht (q.coeff j) ≤ h) (h0 : 0 ≤ h) (x : F) :
    ht (q.eval x) ≤ 2 * (D + 1) ^ 3 * (1 + h + ht x) := by
  have hS := size_bound_C hq hh h0
  have h1 := ht_eval_eval_le hS x 0
  rw [evalEval_C, ht_zero_and_one2.1] at h1
  have hx := ht_nonneg4 x
  have hLogBound28 : Real.log ((D : ℝ) + 1) ≤ D := by
    have := Real.log_le_sub_one_of_pos (x := (D : ℝ) + 1) (by positivity); linarith
  have e1 : (1 : ℝ) ≤ D + 1 := by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  have e2 : ((D : ℝ) + 1) ^ 2 ≤ (D + 1) ^ 3 := pow_le_pow_right₀ e1 (by norm_num)
  have hSqMulLe : ((D : ℝ) + 1) ^ 2 * D ≤ (D + 1) ^ 3 := by nlinarith
  have hDLeCube : (D : ℝ) ≤ (D + 1) ^ 3 := by nlinarith
  have a1 : ((D : ℝ) + 1) ^ 2 * h ≤ (D + 1) ^ 3 * h := mul_le_mul_of_nonneg_right e2 h0
  have a2 : ((D : ℝ) + 1) ^ 2 * D * ht x ≤ (D + 1) ^ 3 * ht x := mul_le_mul_of_nonneg_right hSqMulLe hx
  have a3 : 0 ≤ ((D : ℝ) + 1) ^ 3 * h := by positivity
  have hFactBound3 : 0 ≤ ((D : ℝ) + 1) ^ 3 * ht x := by positivity
  nlinarith

lemma degree_compatible_algebraMap {t y : K} {g : ℕ} {H : ℝ} (hH : 0 ≤ H) (c : F) (hc : ht c ≤ H) :
    DegreeCompatible F t y g H (algebraMap F K c) := by
  refine ⟨C (C c), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, ?_⟩
  · rw [coeff_C]; split_ifs <;> simp
  · rw [coeff_C]; split_ifs
    · rw [coeff_C]; split_ifs
      · exact hc
      · rw [ht_zero_and_one2.1]; exact hH
    · rw [coeff_zero, ht_zero_and_one2.1]; exact hH
  · rw [coeff_one]; split_ifs
    · rw [ht_zero_and_one2.2]; exact hH
    · rw [ht_zero_and_one2.1]; exact hH
  · simp

lemma value_add_algebraMap (hV : PlaceResidueProperties) {O : points2 F K} {f : K} (hf : f ∈ O.1) (c : F) :
    residueValue O (f + algebraMap F K c) = residueValue O f + c := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  have hCMem : algebraMap F K c ∈ O.1 := O.2.1 c
  have := map_add φ ⟨f, hf⟩ ⟨_, hCMem⟩
  rw [hφ, hφ, hφ, hc] at this
  exact this

omit [NumberField F] in
lemma value_eq_zero_of_not_mem {O : points2 F K} {f : K} (hf : f ∉ O.1) : residueValue O f = 0 := by
  simp [residueValue, hf]


lemma encard_height_exceptions_le (hV : PlaceResidueProperties) (hG : Good G) {P : F[X][X]} {t y : K} {g : ℕ} {H : ℝ}
    (hM : importedIsModel P t y) (hP : DegreeLe2 P g) (hHeightLe49 : height2 P ≤ H) {D : Derivation F K K}
    {a b : K} (ha : DegreeCompatible F t y g H a) (hb : DegreeCompatible F t y g H b) (hDerivNe23 : D a ≠ 0) :
    {O : points2 F K | G^[20] g * (1 + H + ht (residueValue O a)) < ht (residueValue O b)}.encard ≤ G^[20] g := by
  classical
  have hH : 0 ≤ H := (height_nonneg_and_coeff_ht_le P 0 0).1.trans hHeightLe49
  have hTranscendental := transcendental_of_derivation_ne_zero hDerivNe23
  have ha0 : a ≠ 0 := fun h => hTranscendental (h ▸ isAlgebraic_zero)
  have hValueZero : ∀ O : points2 F K, residueValue O 0 = 0 := fun O => by
    simpa using ((hV F K).1 O).choose_spec.2.1 0
  have mono : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => growth_iterate_mono_count hG g h
  have hIterNonneg : ∀ i, 0 ≤ ((G^[i] g : ℕ) : ℝ) := fun i => Nat.cast_nonneg _
  have hLeIter3 : ∀ {x : ℕ}, x ≤ 10 ^ 9 → x ≤ G^[3] g := fun hx => le_third_iterate_of_le_billion hG g hx
  have hGLeIter3 : g ≤ G^[3] g := by simpa using mono (i := 0) (j := 3) (by norm_num)
  by_cases hbZero12 : b = 0
  · subst hbZero12
    refine (Set.encard_le_encard (t := ∅) fun O hO => ?_).trans (by simp)
    simp only [Set.mem_ofPred_eq, hValueZero, ht_zero_and_one2.1] at hO
    have := ht_nonneg4 (residueValue O a)
    exact absurd hO (not_lt.mpr (mul_nonneg (hIterNonneg 20) (by linarith)))
  obtain ⟨hfin, hrank⟩ := importedIsModel.finite_dimensional_and_finrank_eq_degree hM
  have hP0 : P ≠ 0 := fun h => by have := hM.natDegree_pos; simp [h] at this
  have hLeadingCoeffPNeZero : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  obtain ⟨Ψ, hPsiNe, hPsiBound, hTorsionRep⟩ := exists_bounded_relation_with_parameter hG hM hP hHeightLe49 ha hTranscendental
  obtain ⟨i0, hCoeffNe⟩ : ∃ i, Ψ.coeff i ≠ 0 := by
    by_contra h; simp only [not_exists, ne_eq, not_not] at h; exact hPsiNe (Polynomial.ext fun n => by simp [h n])
  set iter3 := G^[3] g with hDLower
  set iter6 := G^[6] g with hSixLe
  set S := (Ψ.coeff i0).roots.toFinset with hS
  set badB : Set (points2 F K) := {O | residueValue O b = 0 ∨
    iter6 * (1 + H + ht (residueValue O t) + ht (residueValue O y)) < ht (residueValue O b)} with hEstimateAux
  set badA : Set (points2 F K) := {O | residueValue O a = 0 ∨
    iter6 * (1 + H + ht (residueValue O t) + ht (residueValue O y)) < ht (residueValue O a)} with hDslopeAnalytic
  set Ti : Set (points2 F K) := {O | t ∉ O.1} with hTi
  set leadZeros : Set (points2 F K) := {O | P.leadingCoeff.eval (residueValue O t) = 0} with hL4
  set zeroFiber : F → Set (points2 F K) := fun c => {O | residueValue O (a + algebraMap F K (-c)) = 0} with hZc
  have hsub : {O : points2 F K | G^[20] g * (1 + H + ht (residueValue O a)) < ht (residueValue O b)} ⊆
      badB ∪ badA ∪ Ti ∪ leadZeros ∪ ⋃ c ∈ S, zeroFiber c := by
    intro O hO
    simp only [Set.mem_ofPred_eq] at hO
    by_contra hn
    simp only [Set.mem_union, not_or] at hn
    obtain ⟨⟨⟨⟨hnLeft, hnRight⟩, hTMem⟩, hNonvanish5⟩, hnExtra⟩ := hn
    simp only [hEstimateAux, hDslopeAnalytic, hTi, hL4, Set.mem_ofPred_eq, not_or, not_lt, not_not] at hnLeft hnRight hTMem hNonvanish5
    have hPointProps := y_mem_of_leading_coeff_ne_zero hV hM hTMem hNonvanish5
    have hAMem : a ∈ O.1 := by
      by_contra h; exact hnRight.1 (value_eq_zero_of_not_mem h)
    have hψ : (Ψ.coeff i0).eval (residueValue O a) ≠ 0 := by
      intro h0; apply hnExtra; rw [Set.mem_iUnion₂]
      refine ⟨residueValue O a, ?_, ?_⟩
      · rw [hS, Multiset.mem_toFinset, mem_roots hCoeffNe]; exact h0
      · show residueValue O (a + algebraMap F K (-(residueValue O a))) = 0
        rw [value_add_algebraMap hV hAMem]; ring
    have hrel := (chart_eval_mem_and_value hV hAMem hTMem Ψ).2
    rw [hTorsionRep, hValueZero] at hrel
    have hc0 : Ψ.map (evalRingHom (residueValue O a)) ≠ 0 := fun h => hψ (by
      have := congrArg (fun p => coeff p i0) h; simpa [coeff_map] using this)
    have hcx : (Ψ.map (evalRingHom (residueValue O a))).eval (residueValue O t) = 0 := by
      rw [← evalEval_eq_map_eval]; exact hrel.symm
    have hcd : (Ψ.map (evalRingHom (residueValue O a))).natDegree ≤ iter3 := natDegree_map_le.trans hPsiBound.1.1
    have hHeightNonneg15 : (0 : ℝ) ≤ iter3 * (1 + H) := mul_nonneg (hIterNonneg 3) (by linarith)
    have hvt := ht_root_le_of_coeff_bound hc0 hcx hcd (fun i => by
      rw [coeff_map]; exact ht_eval_le_of_coeff_bound (hPsiBound.1.2 i) (fun j => hPsiBound.2 i j) hHeightNonneg15 _)
    have hRoot : evalBivariate5 t y P = 0 := hM.root
    have hChartEval := (chart_eval_mem_and_value hV hTMem hPointProps P).2
    rw [hRoot, hValueZero] at hChartEval
    have hMapNe : P.map (evalRingHom (residueValue O t)) ≠ 0 := fun h => hNonvanish5 (by
      have := congrArg (fun p => coeff p P.natDegree) h; simpa [coeff_map] using this)
    have hEvalZero26 : (P.map (evalRingHom (residueValue O t))).eval (residueValue O y) = 0 := by
      rw [← evalEval_eq_map_eval]; exact hChartEval.symm
    have hvy := ht_root_le_of_coeff_bound hMapNe hEvalZero26 (natDegree_map_le.trans hP.1) (fun i => by
      rw [coeff_map]
      exact ht_eval_le_of_coeff_bound (hP.2 i) (fun j => (height_nonneg_and_coeff_ht_le P i j).2.trans hHeightLe49) hH _)
    have hvb := hnLeft.2
    set X := 1 + H + ht (residueValue O a) with hX
    have hva := ht_nonneg4 (residueValue O a)
    have hHtNonneg := ht_nonneg4 (residueValue O t)
    have hX1 : 1 ≤ X := by linarith
    set e : ℝ := (iter3 : ℝ) + 1 with he
    have he1 : 1 ≤ e := by linarith [hIterNonneg 3]
    have hSumLeEX : 1 + (iter3 : ℝ) * (1 + H) + ht (residueValue O a) ≤ e * X := by
      have := mul_nonneg (hIterNonneg 3) hva; rw [he, hX]; nlinarith
    have hTwoCubeLe : 2 * e ^ 3 * (1 + (iter3 : ℝ) * (1 + H) + ht (residueValue O a)) ≤ 2 * e ^ 4 * X := by
      calc _ ≤ 2 * e ^ 3 * (e * X) := by gcongr
        _ = _ := by ring
    have hOneLeE4X : 1 ≤ e ^ 4 * X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ he1) hX1
    have hHtTLe : ht (residueValue O t) ≤ 3 * e ^ 5 * X := by
      calc _ ≤ e * (1 + 2 * e ^ 3 * (1 + (iter3 : ℝ) * (1 + H) + ht (residueValue O a))) := hvt
        _ ≤ e * (3 * e ^ 4 * X) := by gcongr; linarith
        _ = _ := by ring
    set m : ℝ := (g : ℝ) + 1 with hm
    have hm1 : 1 ≤ m := by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    set U := (1 + 3 * e ^ 5) * X with hU
    have hSumLeU : 1 + H + ht (residueValue O t) ≤ U := by rw [hU]; nlinarith
    have hE5Nonneg : 0 ≤ e ^ 5 := by positivity
    have hOneLeU : 1 ≤ U := by rw [hU]; nlinarith
    have hOneLeM3U : 1 ≤ m ^ 3 * U := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) hOneLeU
    have hyHeight2 : ht (residueValue O y) ≤ 3 * m ^ 4 * U := by
      calc _ ≤ m * (1 + 2 * m ^ 3 * (1 + H + ht (residueValue O t))) := hvy
        _ ≤ m * (1 + 2 * m ^ 3 * U) := by gcongr
        _ ≤ m * (3 * m ^ 3 * U) := by gcongr; linarith
        _ = _ := by ring
    have hN : ht (residueValue O b) ≤ (iter6 : ℝ) * (1 + 3 * e ^ 5 + 3 * m ^ 4 * (1 + 3 * e ^ 5)) * X := by
      calc _ ≤ (iter6 : ℝ) * (1 + H + ht (residueValue O t) + ht (residueValue O y)) := hvb
        _ ≤ (iter6 : ℝ) * (X + 3 * e ^ 5 * X + 3 * m ^ 4 * U) := by
          gcongr
          linarith
        _ = _ := by rw [hU]; ring
    have nat : iter6 * (1 + 3 * (iter3 + 1) ^ 5 + 3 * (g + 1) ^ 4 * (1 + 3 * (iter3 + 1) ^ 5)) ≤ G^[20] g := by
      have hFactBound3 := (add_mul_pow_le_next_iterate2 hG (le_refl iter3) (hLeIter3 (x := 1) (by norm_num))).1
      have hIterStep4 := (add_mul_pow_le_next_iterate2 hG hFactBound3 ((hLeIter3 (x := 5) (by norm_num)).trans (mono (by norm_num)))).2.2
      have hIterStep2 := (add_mul_pow_le_next_iterate2 hG ((hLeIter3 (x := 3) (by norm_num)).trans (mono (by norm_num))) hIterStep4).2.1
      have a7 := (add_mul_pow_le_next_iterate2 hG ((hLeIter3 (x := 1) (by norm_num)).trans (mono (by norm_num))) hIterStep2).1
      have hIterStep10 := (add_mul_pow_le_next_iterate2 hG hGLeIter3 (hLeIter3 (x := 1) (by norm_num))).1
      have hIterStep5 := (add_mul_pow_le_next_iterate2 hG hIterStep10 ((hLeIter3 (x := 4) (by norm_num)).trans (mono (by norm_num)))).2.2
      have hIterStep3 := (add_mul_pow_le_next_iterate2 hG ((hLeIter3 (x := 3) (by norm_num)).trans (mono (by norm_num))) hIterStep5).2.1
      have hIterStep8 := (add_mul_pow_le_next_iterate2 hG (hIterStep3.trans (mono (by norm_num))) a7).2.1
      have hIterStep12 := (add_mul_pow_le_next_iterate2 hG (a7.trans (mono (by norm_num))) hIterStep8).1
      have hIterStep7 := (add_mul_pow_le_next_iterate2 hG (mono (i := 6) (j := 9) (by norm_num)) hIterStep12).2.1
      exact hIterStep7.trans (mono (by norm_num))
    have hFactorIterate : ((iter6 : ℕ) : ℝ) * (1 + 3 * e ^ 5 + 3 * m ^ 4 * (1 + 3 * e ^ 5)) ≤ G^[20] g := by
      have := (Nat.cast_le (α := ℝ)).mpr nat
      rw [he, hm]; push_cast at this ⊢; exact this
    have : ht (residueValue O b) ≤ (G^[20] g : ℝ) * X :=
      hN.trans (mul_le_mul_of_nonneg_right hFactorIterate (by linarith))
    linarith
  have hGLe : g ≤ G g := ((growth_closure_properties_hold G hG).1 g).le
  have hClosureCard : ∀ c ∈ S, (zeroFiber c).encard ≤ G^[7] g := by
    intro c _
    set H1 := H + ht (-c) with hOneLeH
    have hc1 : 0 ≤ ht (-c) := ht_nonneg4 _
    have hH1Nonneg : 0 ≤ H1 := by linarith
    have hrep := represents_add hG hH1Nonneg (degree_compatible_mono ha le_rfl (by linarith))
      (degree_compatible_algebraMap (t := t) (y := y) (g := g) hH1Nonneg (-c) (by linarith))
    have hShiftNe : a + algebraMap F K (-c) ≠ 0 := by
      intro h; apply hTranscendental
      rw [map_neg, ← sub_eq_add_neg, sub_eq_zero] at h
      rw [h]; exact isAlgebraic_algebraMap c
    have hOneLeG : (1 : ℝ) ≤ G g := by
      exact_mod_cast Nat.succ_le_of_lt ((Nat.zero_le g).trans_lt ((growth_closure_properties_hold G hG).1 g))
    have hPolyHeight : height2 P ≤ G g * (1 + H1) := by nlinarith
    have := encard_zero_or_large_height_le hV hG hM ⟨hP.1.trans hGLe, fun i => (hP.2 i).trans hGLe⟩ hPolyHeight
      hrep hShiftNe
    rw [show G^[7] g = G^[6] (G g) from Function.iterate_succ_apply G 6 g]
    exact (Set.encard_le_encard fun O hO => Or.inl hO).trans this
  have hn : finrank F⟮t⟯ K ≤ g := hrank ▸ hP.1
  have hLeadDeg : P.leadingCoeff.natDegree ≤ g := hP.2 _
  have hBadBCard : badB.encard ≤ iter6 := encard_zero_or_large_height_le hV hG hM hP hHeightLe49 hb hbZero12
  have hBadACard : badA.encard ≤ iter6 := encard_zero_or_large_height_le hV hG hM hP hHeightLe49 ha ha0
  have hTiCard : Ti.encard ≤ (2 * finrank F⟮t⟯ K : ℕ) := encard_parameter_poles_le hV hM.transcendental hfin
  have hLeadingZerosCard : leadZeros.encard ≤ (P.leadingCoeff.natDegree * (2 * finrank F⟮t⟯ K) : ℕ) :=
    encard_poly_value_zeros_le hV hM.transcendental hfin hLeadingCoeffPNeZero
  have hUnionCard : (⋃ c ∈ S, zeroFiber c).encard ≤ (S.card * G^[7] g : ℕ) := by
    refine (Finset.set_encard_biUnion_le S zeroFiber).trans ?_
    refine (Finset.sum_le_card_nsmul S _ _ hClosureCard).trans ?_
    simp [nsmul_eq_mul]
  have hSCard : S.card ≤ iter3 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hPsiBound.1.2 i0))
  have u1 := Set.encard_union_le badB badA
  have hUnionLe := Set.encard_union_le (badB ∪ badA) Ti
  have hUnionLeAll := Set.encard_union_le (badB ∪ badA ∪ Ti) leadZeros
  have u4 := Set.encard_union_le (badB ∪ badA ∪ Ti ∪ leadZeros) (⋃ c ∈ S, zeroFiber c)
  have total : (badB ∪ badA ∪ Ti ∪ leadZeros ∪ ⋃ c ∈ S, zeroFiber c).encard ≤ ((iter6 + iter6 + 2 * finrank F⟮t⟯ K +
      P.leadingCoeff.natDegree * (2 * finrank F⟮t⟯ K) + S.card * G^[7] g : ℕ) : ℕ∞) := by
    simp only [Nat.cast_add]
    exact u4.trans (add_le_add (hUnionLeAll.trans (add_le_add (hUnionLe.trans (add_le_add
      (u1.trans (add_le_add hBadBCard hBadACard)) hTiCard)) hLeadingZerosCard)) hUnionCard)
  have t1 := (add_mul_pow_le_next_iterate2 hG (le_refl iter6) (le_refl iter6)).1
  have t2 := (add_mul_pow_le_next_iterate2 hG (hLeIter3 (x := 2) (by norm_num)) (hn.trans hGLeIter3)).2.1
  have hIterStep11 := (add_mul_pow_le_next_iterate2 hG ((hLeadDeg.trans hGLeIter3).trans (mono (by norm_num))) t2).2.1
  have hIterStep9 := (add_mul_pow_le_next_iterate2 hG (hSCard.trans (mono (i := 3) (j := 7) (by norm_num)))
    (le_refl (G^[7] g))).2.1
  have hIterStep13 := (add_mul_pow_le_next_iterate2 hG t1 (t2.trans (mono (by norm_num)))).1
  have hIterStep6 := (add_mul_pow_le_next_iterate2 hG hIterStep13 (hIterStep11.trans (mono (by norm_num)))).1
  have hIterStep := (add_mul_pow_le_next_iterate2 hG hIterStep6 (hIterStep9.trans (mono (by norm_num)))).1
  exact (Set.encard_le_encard hsub).trans (total.trans (by exact_mod_cast hIterStep.trans (mono (by norm_num))))

end ArithmeticResults.Curves2.CurveHeightComparison
