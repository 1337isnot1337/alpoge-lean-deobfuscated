/- Reading edition
Splits bounded-level pair configurations by whether a nonconstant vertex separates the two
relations, ruling out relations between distinct constant non-CM coordinates and bounding
counts in the separated case.
-/

import Mathlib
import P.AdditionalResults.C.CountingToAnalyticArcInterfaces
import P.AdditionalResults.S.SectorPiecesInUpperHalfPlane

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.E.Torsion4

open ModularUnlikelyIntersections

noncomputable section

theorem nonscalar_of_primitive_det_ge_two {g : Matrix (Fin 2) (Fin 2) ℤ} {N : ℕ} (hg : ModularUnlikelyIntersections.J.IsPrimitiveMatrix g)
    (hd : g.det = (N : ℤ)) (h2 : 2 ≤ N) : ModularUnlikelyIntersections.H.nonScalar g := by
  rintro ⟨m, rfl⟩
  have hu : IsUnit m := hg m (fun a b => by
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs <;> simp)
  have hDetScalar : (Matrix.scalar (Fin 2) m).det = m * m := by
    rw [Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two]
  rw [hDetScalar] at hd
  rcases Int.isUnit_iff.mp hu with rfl | rfl <;> omega

theorem mem_bounded_parameter_set (hIndexJ : ModularUnlikelyIntersections.J.MobiusOfIsogenyRelated) {n : ℕ} (P : UpperHalfPlaneParametrization n) (i k i' k' : Fin n) (X : ℝ) {u : ℂ}
    (hu : u ∈ R) {N N' : ℕ} (hN : (N : ℝ) ≤ X) (hN' : (N' : ℝ) ≤ X)
    (hr : IsTranslationBound N (jMap (P.β u)) i k) (hr' : IsTranslationBound N' (jMap (P.β u)) i' k') :
    u ∈ ModularUnlikelyIntersections.H.isogenyPairSet P i k i' k' X := by
  have hc : ∀ m, P.β u m ∈ upperHalf := fun m => ModularUnlikelyIntersections.P.SectorCovers.sector_mem_upper P (fundStrip_subset_upper hu) m
  obtain ⟨g, hg, hgd, hgm⟩ := hIndexJ N _ _ (hc i) (hc k) hr.1
  obtain ⟨g', hg', hgProp, hgSpec⟩ := hIndexJ N' _ _ (hc i') (hc k') hr'.1
  refine ⟨hu, g, g', ?_, ?_, hgm, hgSpec, fun h => nonscalar_of_primitive_det_ge_two hg hgd (hr.2 h),
    fun h => nonscalar_of_primitive_det_ge_two hg' hgProp (hr'.2 h)⟩
  · rw [hgd]; push_cast; exact hN
  · rw [hgProp]; push_cast; exact hN'

theorem boundedPairSet_swap {n : ℕ} (C : AlgebraicCurveData n) (i k i' k' : Fin n) (X : ℝ) :
    boundedPairSet C i k i' k' X = boundedPairSet C i' k' i k X := by
  ext x
  constructor
  · rintro ⟨hx, N, N', h1, h2, h3, h4⟩
    exact ⟨hx, N', N, h2, h1, h4, h3⟩
  · rintro ⟨hx, N, N', h1, h2, h3, h4⟩
    exact ⟨hx, N', N, h2, h1, h4, h3⟩

theorem logSupports_swap {n : ℕ} (S : Finset (Fin n)) (i k i' k' : Fin n) :
    ModularUnlikelyIntersections.H.LogarithmicSupports S i k i' k' = ModularUnlikelyIntersections.H.LogarithmicSupports S i' k' i k := by
  unfold ModularUnlikelyIntersections.H.LogarithmicSupports
  congr 1
  ext a
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem pair_count_of_separated_vertex (hCover40 : ModularUnlikelyIntersections.P.FiniteCurveCover) (hIndexJ : ModularUnlikelyIntersections.J.MobiusOfIsogenyRelated) (hHGe8 : ModularUnlikelyIntersections.H.SubpolynomialPairCount) {n : ℕ} (C : AlgebraicCurveData n)
    (i k i' k' v1 v2 : Fin n)
    (hIndep66 : ∀ P : UpperHalfPlaneParametrization n, Over P C → Indep P (ModularUnlikelyIntersections.H.LogarithmicSupports C.S i k i' k'))
    (hvOneMemS : v1 ∈ C.S) (hv1 : v1 = i ∨ v1 = k) (hVOneAux : v1 ≠ i') (hVTwoAux : v1 ≠ k')
    (hvTwoMemS : v2 ∈ C.S) (hvTwoEq : v2 = i' ∨ v2 = k') (ε : ℝ) (hε : 0 < ε) :
    ∃ C0 : ℝ, ∀ X : ℝ, 1 ≤ X →
      (boundedPairSet C i k i' k' X).Finite ∧ ((boundedPairSet C i k i' k' X).ncard : ℝ) ≤ C0 * X ^ ε := by
  classical
  obtain ⟨B, hBFinite, hBSub, hBProp, hV0, hcov⟩ := hCover40 n C ⟨v1, hvOneMemS⟩
  have hH : ∀ β ∈ B, ∃ Cb : ℝ, ∀ X : ℝ, 1 ≤ X →
      (ModularUnlikelyIntersections.H.isogenyPairSet β i k i' k' X).Finite ∧
        ((ModularUnlikelyIntersections.H.isogenyPairSet β i k i' k' X).ncard : ℝ) ≤ Cb * X ^ ε := fun β hβ =>
    hHGe8 n β C.S i k i' k' v1 v2 (fun k₀ hk₀ => ((hBSub β hβ).2.1 k₀ hk₀).2)
      (hIndep66 β (hBSub β hβ)) hvOneMemS hv1 hVOneAux hVTwoAux hvTwoMemS hvTwoEq ε hε
  choose! Cb hCbBound using hH
  set s : Finset (UpperHalfPlaneParametrization n) := hBFinite.toFinset with hs
  refine ⟨(hBProp.ncard : ℝ) + ∑ β ∈ s, max (Cb β) 0, fun X hX => ?_⟩
  set W : Set (Fin n → ℂ) :=
    hBProp ∪ ⋃ β ∈ s, (fun u => jMap (β.β u)) '' ModularUnlikelyIntersections.H.isogenyPairSet β i k i' k' X with hW
  have hsub : boundedPairSet C i k i' k' X ⊆ W := by
    rintro x ⟨hxV, N, N', hN, hN', hr, hr'⟩
    rcases hcov hxV with hx0 | hx
    · exact Or.inl hx0
    · right
      simp only [Set.mem_iUnion] at hx
      obtain ⟨β, hβ, z, ⟨u, hu, rfl⟩, rfl⟩ := hx
      exact Set.mem_biUnion (hBFinite.mem_toFinset.2 hβ) ⟨u, mem_bounded_parameter_set hIndexJ β i k i' k' X hu hN hN' hr hr', rfl⟩
  have hImgFinite : ∀ β ∈ s, ((fun u => jMap (β.β u)) '' ModularUnlikelyIntersections.H.isogenyPairSet β i k i' k' X).Finite :=
    fun β hβ => ((hCbBound β (hBFinite.mem_toFinset.1 hβ) X hX).1).image _
  have hUnionFinite : (⋃ β ∈ s, (fun u => jMap (β.β u)) '' ModularUnlikelyIntersections.H.isogenyPairSet β i k i' k' X).Finite :=
    Set.Finite.biUnion s.finite_toSet fun β hβ => hImgFinite β hβ
  have hWFinite : W.Finite := hV0.union hUnionFinite
  refine ⟨hWFinite.subset hsub, ?_⟩
  have h1 : (boundedPairSet C i k i' k' X).ncard ≤ W.ncard := Set.ncard_le_ncard hsub hWFinite
  have h2 : W.ncard ≤ hBProp.ncard +
      (⋃ β ∈ s, (fun u => jMap (β.β u)) '' ModularUnlikelyIntersections.H.isogenyPairSet β i k i' k' X).ncard :=
    Set.ncard_union_le _ _
  have h3 := Finset.set_ncard_biUnion_le s
    (fun β => (fun u => jMap (β.β u)) '' ModularUnlikelyIntersections.H.isogenyPairSet β i k i' k' X)
  have h4 : ∀ β ∈ s, (((fun u => jMap (β.β u)) '' ModularUnlikelyIntersections.H.isogenyPairSet β i k i' k' X).ncard : ℝ) ≤
      max (Cb β) 0 * X ^ ε := by
    intro β hβ
    have hb := hCbBound β (hBFinite.mem_toFinset.1 hβ) X hX
    have hi : ((fun u => jMap (β.β u)) '' ModularUnlikelyIntersections.H.isogenyPairSet β i k i' k' X).ncard ≤
        (ModularUnlikelyIntersections.H.isogenyPairSet β i k i' k' X).ncard := Set.ncard_image_le hb.1
    have hXe : 0 ≤ X ^ ε := Real.rpow_nonneg (by linarith) ε
    calc (((fun u => jMap (β.β u)) '' ModularUnlikelyIntersections.H.isogenyPairSet β i k i' k' X).ncard : ℝ)
        ≤ (ModularUnlikelyIntersections.H.isogenyPairSet β i k i' k' X).ncard := by exact_mod_cast hi
      _ ≤ Cb β * X ^ ε := hb.2
      _ ≤ max (Cb β) 0 * X ^ ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hXe
  have hX1 : (1 : ℝ) ≤ X ^ ε := Real.one_le_rpow hX hε.le
  have h5 : ((boundedPairSet C i k i' k' X).ncard : ℝ) ≤ (hBProp.ncard : ℝ) +
      ∑ β ∈ s, (((fun u => jMap (β.β u)) '' ModularUnlikelyIntersections.H.isogenyPairSet β i k i' k' X).ncard : ℝ) := by
    have := h1.trans (h2.trans (Nat.add_le_add_left h3 _))
    exact_mod_cast this
  calc ((boundedPairSet C i k i' k' X).ncard : ℝ)
      ≤ (hBProp.ncard : ℝ) +
        ∑ β ∈ s, (((fun u => jMap (β.β u)) '' ModularUnlikelyIntersections.H.isogenyPairSet β i k i' k' X).ncard : ℝ) := h5
    _ ≤ (hBProp.ncard : ℝ) * X ^ ε + ∑ β ∈ s, max (Cb β) 0 * X ^ ε := by
        gcongr with β hβ
        · exact le_mul_of_one_le_right (Nat.cast_nonneg _) hX1
        · exact h4 β hβ
    _ = ((hBProp.ncard : ℝ) + ∑ β ∈ s, max (Cb β) 0) * X ^ ε := by
        rw [add_mul, Finset.sum_mul]

theorem false_of_constant_relation (hWitnessAux : ModularUnlikelyIntersections.J.CMIffSelfIsogeny) {n : ℕ} (C : AlgebraicCurveData n) (T : Fin n → Prop)
    (hNotCM3 : ∀ a, T a → a ∉ C.S → ¬ IsCM2 (C.c a))
    (hNotRel : ∀ a b, T a → T b → a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ IsModularRelated N (C.c a) (C.c b))
    {x : Fin n → ℂ} (hx : x ∈ C.V) {a b : Fin n} (ha : T a) (hb : T b) (haS : a ∉ C.S)
    (hbNotMem2 : b ∉ C.S) {M : ℕ} (hr : IsTranslationBound M x a b) : False := by
  have hxa : x a = C.c a := C.const a haS x hx
  have hxb : x b = C.c b := C.const b hbNotMem2 x hx
  have hm := hr.1
  rw [hxa, hxb] at hm
  by_cases hab : a = b
  · subst hab
    exact hNotCM3 a ha haS ((hWitnessAux _).2 ⟨M, hr.2 rfl, hm⟩)
  · exact hNotRel a b ha hb haS hbNotMem2 hab M hm

theorem false_of_overlapping_variable_pairs (hJInput2 : ModularUnlikelyIntersections.J.IsogenyRelationProperties) (hWitnessAux : ModularUnlikelyIntersections.J.CMIffSelfIsogeny) {n : ℕ} (C : AlgebraicCurveData n) (T : Fin n → Prop)
    (hNotCM3 : ∀ a, T a → a ∉ C.S → ¬ IsCM2 (C.c a))
    (hNotRel : ∀ a b, T a → T b → a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ IsModularRelated N (C.c a) (C.c b))
    (i k i' k' : Fin n) (hTi : T i) (hTk : T k) (hTSpec2 : T i') (hTkPrime : T k')
    {x : Fin n → ℂ} (hx : x ∈ C.V) {N N' : ℕ} (hr : IsTranslationBound N x i k) (hr' : IsTranslationBound N' x i' k')
    (a v : Fin n) (ha : a = i ∨ a = k) (haNeI : a ≠ i') (haNeK : a ≠ k') (haS : a ∉ C.S)
    (hvMem8 : v ∈ C.S) (hWitness : v = i ∨ v = k) (hv' : v = i' ∨ v = k')
    (hSubsetCase : ∀ w ∈ C.S, (w = i' ∨ w = k') → (w = i ∨ w = k)) : False := by
  have hTA : T a := by rcases ha with rfl | rfl <;> assumption
  have hav : a ≠ v := fun h => haS (h ▸ hvMem8)
  have hva : IsModularRelated N (x v) (x a) := by
    rcases ha with rfl | rfl <;> rcases hWitness with rfl | rfl
    · exact absurd rfl hav
    · exact hJInput2.1 _ _ _ hr.1
    · exact hr.1
    · exact absurd rfl hav
  obtain ⟨a', ha', hRelXa, hrefl⟩ : ∃ a', (a' = i' ∨ a' = k') ∧ IsModularRelated N' (x v) (x a') ∧
      (v = a' → 2 ≤ N') := by
    rcases hv' with rfl | rfl
    · exact ⟨k', Or.inr rfl, hr'.1, hr'.2⟩
    · exact ⟨i', Or.inl rfl, hJInput2.1 _ _ _ hr'.1, fun h => hr'.2 h.symm⟩
  have hTOther : T a' := by rcases ha' with rfl | rfl <;> assumption
  have hxa : x a = C.c a := C.const a haS x hx
  by_cases hVEq : v = a'
  · have hxvProp : IsCM2 (x v) := (hWitnessAux _).2 ⟨N', hrefl hVEq, by rw [hVEq] at hRelXa ⊢; exact hRelXa⟩
    have hCM : IsCM2 (x a) := (hJInput2.2.2 _ _ _ hva).1 hxvProp
    rw [hxa] at hCM
    exact hNotCM3 a hTA haS hCM
  · have haNotMem : a' ∉ C.S := by
      intro h
      have h1 := hSubsetCase a' h ha'
      have : a' = a := by
        simp only [Fin.ext_iff] at *
        omega
      rw [this] at ha'
      rcases ha' with h | h
      · exact haNeI h
      · exact haNeK h
    have haNe : a ≠ a' := by
      intro h
      rw [← h] at ha'
      rcases ha' with h | h
      · exact haNeI h
      · exact haNeK h
    obtain ⟨K, hK⟩ := hJInput2.2.1 _ _ _ _ _ (hJInput2.1 _ _ _ hva) hRelXa
    have hxConst : x a' = C.c a' := C.const a' haNotMem x hx
    rw [hxa, hxConst] at hK
    exact hNotRel a a' hTA hTOther haS haNotMem haNe K hK

theorem false_of_no_separated_vertex (hJInput2 : ModularUnlikelyIntersections.J.IsogenyRelationProperties) (hWitnessAux : ModularUnlikelyIntersections.J.CMIffSelfIsogeny) {n : ℕ} (C : AlgebraicCurveData n) (T : Fin n → Prop)
    (hNotCM3 : ∀ a, T a → a ∉ C.S → ¬ IsCM2 (C.c a))
    (hNotRel : ∀ a b, T a → T b → a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ IsModularRelated N (C.c a) (C.c b))
    (i k i' k' : Fin n) (hTi : T i) (hTk : T k) (hTSpec2 : T i') (hTkPrime : T k')
    (hNonzero : s(i, k) ≠ s(i', k'))
    (h1 : ¬ ∃ v1 v2 : Fin n, v1 ∈ C.S ∧ (v1 = i ∨ v1 = k) ∧ v1 ≠ i' ∧ v1 ≠ k' ∧
      v2 ∈ C.S ∧ (v2 = i' ∨ v2 = k'))
    (h2 : ¬ ∃ v1 v2 : Fin n, v1 ∈ C.S ∧ (v1 = i' ∨ v1 = k') ∧ v1 ≠ i ∧ v1 ≠ k ∧
      v2 ∈ C.S ∧ (v2 = i ∨ v2 = k))
    {x : Fin n → ℂ} (hx : x ∈ C.V) {N N' : ℕ} (hr : IsTranslationBound N x i k) (hr' : IsTranslationBound N' x i' k') :
    False := by
  by_cases hA : ∃ v, v ∈ C.S ∧ (v = i ∨ v = k)
  swap
  · have hi : i ∉ C.S := fun h => hA ⟨i, h, Or.inl rfl⟩
    have hk : k ∉ C.S := fun h => hA ⟨k, h, Or.inr rfl⟩
    exact false_of_constant_relation hWitnessAux C T hNotCM3 hNotRel hx hTi hTk hi hk hr
  by_cases hB : ∃ v, v ∈ C.S ∧ (v = i' ∨ v = k')
  swap
  · have hi : i' ∉ C.S := fun h => hB ⟨i', h, Or.inl rfl⟩
    have hk : k' ∉ C.S := fun h => hB ⟨k', h, Or.inr rfl⟩
    exact false_of_constant_relation hWitnessAux C T hNotCM3 hNotRel hx hTSpec2 hTkPrime hi hk hr'
  obtain ⟨v, hvMem8, hWitness⟩ := hA
  obtain ⟨w, hwMem, hw⟩ := hB
  have hPairSub : ∀ u ∈ C.S, (u = i ∨ u = k) → (u = i' ∨ u = k') := by
    intro u hu hu'
    by_contra hc
    exact h1 ⟨u, w, hu, hu', fun e => hc (Or.inl e), fun e => hc (Or.inr e), hwMem, hw⟩
  have hPairSubRev : ∀ u ∈ C.S, (u = i' ∨ u = k') → (u = i ∨ u = k) := by
    intro u hu hu'
    by_contra hc
    exact h2 ⟨u, v, hu, hu', fun e => hc (Or.inl e), fun e => hc (Or.inr e), hvMem8, hWitness⟩
  have four : ¬ ((i = i' ∨ i = k') ∧ (k = i' ∨ k = k') ∧ (i' = i ∨ i' = k) ∧
      (k' = i ∨ k' = k)) := by
    intro h
    apply hNonzero
    rw [Sym2.eq_iff]
    simp only [Fin.ext_iff] at h ⊢
    omega
  by_cases c1 : i = i' ∨ i = k'
  · by_cases c2 : k = i' ∨ k = k'
    · by_cases hiCase : i' = i ∨ i' = k
      · by_cases hkCase : k' = i ∨ k' = k
        · exact four ⟨c1, c2, hiCase, hkCase⟩
        · replace hkCase := not_or.1 hkCase
          have hS : k' ∉ C.S := fun h => by
            rcases hPairSubRev k' h (Or.inr rfl) with h' | h'
            · exact hkCase.1 h'
            · exact hkCase.2 h'
          exact false_of_overlapping_variable_pairs hJInput2 hWitnessAux C T hNotCM3 hNotRel i' k' i k hTSpec2 hTkPrime hTi hTk hx hr' hr k' w
            (Or.inr rfl) hkCase.1 hkCase.2 hS hwMem hw (hPairSubRev w hwMem hw) hPairSub
      · replace hiCase := not_or.1 hiCase
        have hS : i' ∉ C.S := fun h => by
          rcases hPairSubRev i' h (Or.inl rfl) with h' | h'
          · exact hiCase.1 h'
          · exact hiCase.2 h'
        exact false_of_overlapping_variable_pairs hJInput2 hWitnessAux C T hNotCM3 hNotRel i' k' i k hTSpec2 hTkPrime hTi hTk hx hr' hr i' w
          (Or.inl rfl) hiCase.1 hiCase.2 hS hwMem hw (hPairSubRev w hwMem hw) hPairSub
    · replace c2 := not_or.1 c2
      have hS : k ∉ C.S := fun h => by
        rcases hPairSub k h (Or.inr rfl) with h' | h'
        · exact c2.1 h'
        · exact c2.2 h'
      exact false_of_overlapping_variable_pairs hJInput2 hWitnessAux C T hNotCM3 hNotRel i k i' k' hTi hTk hTSpec2 hTkPrime hx hr hr' k v
        (Or.inr rfl) c2.1 c2.2 hS hvMem8 hWitness (hPairSub v hvMem8 hWitness) hPairSubRev
  · replace c1 := not_or.1 c1
    have hS : i ∉ C.S := fun h => by
      rcases hPairSub i h (Or.inl rfl) with h' | h'
      · exact c1.1 h'
      · exact c1.2 h'
    exact false_of_overlapping_variable_pairs hJInput2 hWitnessAux C T hNotCM3 hNotRel i k i' k' hTi hTk hTSpec2 hTkPrime hx hr hr' i v
      (Or.inl rfl) c1.1 c1.2 hS hvMem8 hWitness (hPairSub v hvMem8 hWitness) hPairSubRev

end

end ModularUnlikelyIntersections.E.Torsion4

namespace ModularUnlikelyIntersections.E

open ModularUnlikelyIntersections

theorem pair_count_step_holds : PairCountStep := by
  intro hCover40 hAux hFiltrationAux2 hFiltrationBound hHGe8 n C i k i' k' hNonzero hIndep66 hNotCM3 hNotRel ε hε
  classical
  let T : Fin n → Prop := fun a => a = i ∨ a = k ∨ a = i' ∨ a = k'
  have hT : ∀ a, T a → a ∈ ({i, k, i', k'} : Finset (Fin n)) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ha
  have hNotProp : ∀ a, T a → a ∉ C.S → ¬ IsCM2 (C.c a) := fun a ha haS => hNotCM3 a (hT a ha) haS
  have hPairEstimate6 : ∀ a b, T a → T b → a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ,
      ¬ IsModularRelated N (C.c a) (C.c b) := fun a b ha hb haS hbNotMem2 hab =>
    hNotRel a (hT a ha) b (hT b hb) haS hbNotMem2 hab
  have hTi : T i := Or.inl rfl
  have hTk : T k := Or.inr (Or.inl rfl)
  have hTSpec2 : T i' := Or.inr (Or.inr (Or.inl rfl))
  have hTkPrime : T k' := Or.inr (Or.inr (Or.inr rfl))
  by_cases h1 : ∃ v1 v2 : Fin n, v1 ∈ C.S ∧ (v1 = i ∨ v1 = k) ∧ v1 ≠ i' ∧ v1 ≠ k' ∧
      v2 ∈ C.S ∧ (v2 = i' ∨ v2 = k')
  · obtain ⟨v1, v2, a1, a2, a3, hFirstProp, hSecondProp3, hvTwoProp⟩ := h1
    exact Torsion4.pair_count_of_separated_vertex hCover40 hAux.2 hHGe8 C i k i' k' v1 v2 hIndep66 a1 a2 a3 hFirstProp hSecondProp3 hvTwoProp ε hε
  by_cases h2 : ∃ v1 v2 : Fin n, v1 ∈ C.S ∧ (v1 = i' ∨ v1 = k') ∧ v1 ≠ i ∧ v1 ≠ k ∧
      v2 ∈ C.S ∧ (v2 = i ∨ v2 = k)
  · obtain ⟨v1, v2, a1, a2, a3, hFirstProp, hSecondProp3, hvTwoProp⟩ := h2
    have hIndep : ∀ P : UpperHalfPlaneParametrization n, Over P C → Indep P (ModularUnlikelyIntersections.H.LogarithmicSupports C.S i' k' i k) := fun P hP => by
      rw [← Torsion4.logSupports_swap]
      exact hIndep66 P hP
    obtain ⟨C0, hC0⟩ :=
      Torsion4.pair_count_of_separated_vertex hCover40 hAux.2 hHGe8 C i' k' i k v1 v2 hIndep a1 a2 a3 hFirstProp hSecondProp3 hvTwoProp ε hε
    refine ⟨C0, fun X hX => ?_⟩
    rw [Torsion4.boundedPairSet_swap]
    exact hC0 X hX
  have hempty : ∀ X : ℝ, boundedPairSet C i k i' k' X = ∅ := by
    intro X
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx, N, N', -, -, hr, hr'⟩
    exact Torsion4.false_of_no_separated_vertex hFiltrationAux2 hFiltrationBound.2.1 C T hNotProp hPairEstimate6 i k i' k' hTi hTk hTSpec2 hTkPrime hNonzero h1 h2
      hx hr hr'
  refine ⟨0, fun X _ => ?_⟩
  rw [hempty X]
  simp

end ModularUnlikelyIntersections.E
