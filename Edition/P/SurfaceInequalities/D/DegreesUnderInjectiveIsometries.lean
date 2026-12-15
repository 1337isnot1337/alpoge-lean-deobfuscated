/- Reading edition
Shows orthonormality, regularity, volume and degree transfer along injective
norm-preserving linear maps, and checks that the trivial norm on one-dimensional space has
zero degree.
-/

import P.SurfaceInequalities.L.LocalDropStatementGraph
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields
open scoped NNReal Classical Matrix

namespace dropReduction

section Transport

variable {L Ω V₁ V₂ : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}
  [AddCommGroup V₁] [Module Ω V₁] [AddCommGroup V₂] [Module Ω V₂]

theorem exists_preimage_spanning_family {E : V₁ →ₗ[Ω] V₂} (hE : Function.Injective E) {U : Submodule Ω V₁} {r : ℕ}
    {f : Fin r → V₂} (hf : Submodule.span Ω (Set.range f) = U.map E) :
    ∃ g : Fin r → V₁, Submodule.span Ω (Set.range g) = U ∧ ∀ i, E (g i) = f i := by
  have hmem : ∀ i, ∃ u ∈ U, E u = f i := fun i =>
    (Submodule.mem_map).1 (hf ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose g _ hg using hmem
  refine ⟨g, Submodule.map_injective_of_injective hE ?_, hg⟩
  rw [Submodule.map_span, ← Set.range_comp, show (E ∘ g) = f from funext hg, hf]

theorem orthonormal_of_injective_pullback {b : Valuation Ω ℝ≥0} {ν₁ : V₁ → ℝ≥0} {ν₂ : V₂ → ℝ≥0} {E : V₁ →ₗ[Ω] V₂}
    (hν : ∀ v, ν₁ v = ν₂ (E v)) {r : ℕ} {g : Fin r → V₁} {f : Fin r → V₂} (hg : ∀ i, E (g i) = f i)
    (h : IsOrthonormal2 b ν₂ f) : IsOrthonormal2 b ν₁ g := by
  intro a
  rw [hν, map_sum]
  simp only [map_smul, hg]
  exact h a

theorem regular_of_map_injective {ν₁ : NormalizedPlace L t → V₁ → ℝ≥0} {ν₂ : NormalizedPlace L t → V₂ → ℝ≥0} {E : V₁ →ₗ[Ω] V₂}
    (hE : Function.Injective E) (hν : ∀ b v, ν₁ b v = ν₂ b (E v)) {U : Submodule Ω V₁}
    (h : HasGaloisOrthonormalBasis ν₂ (U.map E)) : HasGaloisOrthonormalBasis ν₁ U := by
  refine ⟨fun b => ?_, ?_⟩
  · obtain ⟨r, f, hs, hon⟩ := h.1 b
    obtain ⟨g, hgs, hg⟩ := exists_preimage_spanning_family hE hs
    exact ⟨r, g, hgs, orthonormal_of_injective_pullback (hν b) hg hon⟩
  · obtain ⟨N, r, f, hs, hfProp, a, ha, haProp⟩ := h.2
    obtain ⟨g, hgs, hg⟩ := exists_preimage_spanning_family hE hs
    refine ⟨N, r, g, hgs, ?_, a, ha, fun b hb => orthonormal_of_injective_pullback (hν b) hg (haProp b hb)⟩
    intro γ b b' hm c
    rw [hν, hν, map_sum, map_sum]
    simp only [map_smul, hg]
    exact hfProp γ b b' hm c

theorem volume_comp_isometry {ν₁ : V₁ → ℝ≥0} {ν₂ : V₂ → ℝ≥0} {E : V₁ →ₗ[Ω] V₂} (hν : ∀ v, ν₁ v = ν₂ (E v))
    {r : ℕ} (g : Fin r → V₁) : determinantNorm Ω ν₁ g = determinantNorm Ω ν₂ (E ∘ g) := by
  unfold determinantNorm
  congr 1
  funext m
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hν, map_sum]
  simp only [map_smul, Function.comp_apply]

theorem degree_eq_of_injective_isometry (d₁ : AdelicNormProperties L t V₁ V₁ V₁) (d₂ : AdelicNormProperties L t V₂ V₂ V₂)
    {ν₁ : NormalizedPlace L t → V₁ → ℝ≥0} {ν₂ : NormalizedPlace L t → V₂ → ℝ≥0} {E : V₁ →ₗ[Ω] V₂}
    (hE : Function.Injective E) (hν : ∀ b v, ν₁ b v = ν₂ b (E v)) {U : Submodule Ω V₁}
    [FiniteDimensional Ω U] (h₁ : HasGaloisOrthonormalBasis ν₁ U) (h₂ : HasGaloisOrthonormalBasis ν₂ (U.map E)) : avgLogCovolume ν₁ U = avgLogCovolume ν₂ (U.map E) := by
  obtain ⟨hli, hSpan43⟩ := linearIndependent_and_span_base U
  have hSpanMapEq : Submodule.span Ω (Set.range (E ∘ base_proof U)) = U.map E := by
    rw [Set.range_comp, ← Submodule.map_span, hSpan43]
  have hMapLinIndep : LinearIndependent Ω (E ∘ base_proof U) := hli.map' E (LinearMap.ker_eq_bot.2 hE)
  have a₁ := (d₁.basis ν₁ _ (base_proof U) (by rw [hSpan43]; exact h₁) hli).2.1
  have a₂ := (d₂.basis ν₂ _ (E ∘ base_proof U) (by rw [hSpanMapEq]; exact h₂) hMapLinIndep).2.1
  rw [hSpan43] at a₁
  rw [hSpanMapEq] at a₂
  rw [a₁, a₂]
  congr 1
  funext b
  rw [volume_comp_isometry (hν b)]

end Transport

section AuxLemmas9

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {m : ℕ}

variable (Ω) in
def linearCombinationMap (e : Fin m → V) : (Fin m → Ω) →ₗ[Ω] V where
  toFun w := ∑ i, w i • e i
  map_add' w w' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c w := by simp [Finset.smul_sum, smul_smul]

theorem linearCombinationMap_apply (e : Fin m → V) (w : Fin m → Ω) : linearCombinationMap Ω e w = ∑ i, w i • e i := rfl

theorem linearCombinationMap_injective {e : Fin m → V} (he : LinearIndependent Ω e) : Function.Injective (linearCombinationMap Ω e) := by
  intro w w' h
  have h0 := Fintype.linearIndependent_iff.1 he (w - w') (by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h)
  funext i
  exact sub_eq_zero.1 (h0 i)

theorem map_top_linearCombinationMap (e : Fin m → V) : (⊤ : Submodule Ω (Fin m → Ω)).map (linearCombinationMap Ω e) = .span Ω (Set.range e) := by
  ext x
  simp [Submodule.mem_span_range_iff_exists_fun, linearCombinationMap_apply]

theorem one_row_eq_single (i : Fin m) : (1 : Matrix (Fin m) (Fin m) Ω) i = Pi.single i 1 := by
  funext j
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

theorem linearCombinationMap_one_row (e : Fin m → V) (i : Fin m) : linearCombinationMap Ω e ((1 : Matrix (Fin m) (Fin m) Ω) i) = e i := by
  rw [one_row_eq_single, linearCombinationMap_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem map_span_rows_one (e : Fin m → V) (S : Set (Fin m)) :
    (Submodule.span Ω ((1 : Matrix (Fin m) (Fin m) Ω) '' S)).map (linearCombinationMap Ω e) = .span Ω (e '' S) := by
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨j, hj, (linearCombinationMap_one_row e j).symm⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, ⟨j, hj, rfl⟩, linearCombinationMap_one_row e j⟩

end AuxLemmas9


section Line

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem degree_bot_eq_zero (hMean3 : MeanValueAxioms L t) {V : Type} [AddCommGroup V] [Module Ω V] (ν : NormalizedPlace L t → V → ℝ≥0) :
    avgLogCovolume ν (⊥ : Submodule Ω V) = 0 := by
  have hBotEqZero : (fun b => size2 (determinantNorm Ω (ν b) (base_proof (⊥ : Submodule Ω V)))) = (0 : NormalizedPlace L t → ℝ) := by
    funext b
    have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω V))) := by rw [finrank_bot]; infer_instance
    simp [determinantNorm, size2]
  unfold avgLogCovolume
  rw [hBotEqZero]
  exact hMean3.linear2.map_zero10

variable (L t) in
def unitNorm (b : NormalizedPlace L t) (w : Fin 1 → Ω) : ℝ≥0 := b.1 (w 0)

theorem unit_vector_orthonormal (b : NormalizedPlace L t) : IsOrthonormal2 b.1 (unitNorm L t b) (fun _ : Fin 1 => (1 : Fin 1 → Ω)) := by
  intro a
  simp [unitNorm, Finset.univ_unique]

theorem span_unit_vector_eq_top : Submodule.span Ω (Set.range fun _ : Fin 1 => (1 : Fin 1 → Ω)) = ⊤ := by
  rw [eq_top_iff]
  rintro w -
  have hw : w = w 0 • (1 : Fin 1 → Ω) := by
    funext i
    fin_cases i
    simp
  rw [hw]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

theorem unit_norm_regular : HasGaloisOrthonormalBasis (unitNorm L t) (⊤ : Submodule Ω (Fin 1 → Ω)) := by
  refine ⟨fun b => ⟨1, _, span_unit_vector_eq_top, unit_vector_orthonormal b⟩, FiniteIntermediateField.baseField9, 1, _, span_unit_vector_eq_top, ?_, 1, one_ne_zero,
    fun b _ => unit_vector_orthonormal b⟩
  intro γ b b' hm a
  simp only [unitNorm, Finset.univ_unique, Finset.sum_singleton, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  exact hm _

theorem degree_unit_norm_eq_zero (k : GaloisBasis) (hB : FunctionFieldBase L t) : avgLogCovolume (unitNorm L t) (⊤ : Submodule Ω (Fin 1 → Ω)) = 0 := by
  have d := k.degreeSub.degree L Ω t hB (Fin 1 → Ω) (Fin 1 → Ω) (Fin 1 → Ω)
  have h := (d.line (unitNorm L t) ⊤ 1 unit_norm_regular Submodule.mem_top one_ne_zero).2
  have hs : (Ω ∙ (1 : Fin 1 → Ω)) = ⊤ := by
    rw [← span_unit_vector_eq_top, Set.range_const]
  rw [hs] at h
  rw [h]
  unfold vectorDegree
  simp only [unitNorm, Pi.one_apply, map_one, neg_log_one]
  exact (k.degreeSub.mean L Ω t hB).linear2.map_zero10

theorem successive_drop_unit_zero (k : GaloisBasis) (hB : FunctionFieldBase L t) (i : Fin 1) :
    flagDegreeIncrement (Ω := Ω) (unitNorm L t) (1 : Matrix (Fin 1) (Fin 1) Ω) i = 0 := by
  have h1 : Submodule.span Ω ((1 : Matrix (Fin 1) (Fin 1) Ω) '' {j | j ≤ i}) = ⊤ := by
    rw [eq_top_iff, ← span_unit_vector_eq_top]
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    refine ⟨0, show (0 : Fin 1) ≤ i from (Subsingleton.elim _ _).le, ?_⟩
    funext x
    rw [Subsingleton.elim x 0]
    exact Matrix.one_apply_eq (0 : Fin 1)
  have h2 : Submodule.span Ω ((1 : Matrix (Fin 1) (Fin 1) Ω) '' {j | j < i}) = ⊥ := by
    refine Submodule.span_eq_bot.2 ?_
    rintro _ ⟨j, hj, -⟩
    exact absurd (show j < i from hj) (by simp [Subsingleton.elim j i])
  unfold flagDegreeIncrement
  rw [h1, h2, degree_unit_norm_eq_zero k hB, degree_bot_eq_zero (k.degreeSub.mean L Ω t hB)]
  ring

end Line

end dropReduction

open dropReduction in
theorem isometric_transfer_holds : QuotientReductionStep := by
  intro k hSub exists_span_decomp stepReduction L Ω _ _ _ t hB r ν hν s Ξ κ ε hκ hKappaSpec hε
  have hMean3 : MeanValueAxioms L t := k.degreeSub.mean L Ω t hB
  have hDegRS := k.degreeSub.degree L Ω t hB (Fin r → Ω) (Fin s → Ω) (Fin s → Ω)
  have hDegSS := k.degreeSub.degree L Ω t hB (Fin s → Ω) (Fin s → Ω) (Fin s → Ω)
  have hμ := (hDegRS.shift_div_gen_eq ν Ξ.mulVecLin ⊤ hν).1
  have hk := hSub L Ω t hB r ν hν s Ξ
  have hXiNonneg : 0 ≤ mean2 (matrixNormDrop ν Ξ) := by
    have h := hk ⊥ bot_le
    rwa [degree_bot_eq_zero hMean3] at h
  have hle : ∀ b v, quotientNorm2 (ν b) Ξ.mulVecLin ⊤ (Ξ *ᵥ v) ≤ ν b v := fun b v =>
    csInf_le (OrderBot.bddBelow _) ⟨v, Submodule.mem_top, Matrix.mulVecLin_apply Ξ v, rfl⟩
  have hfac : ∀ a a', Ξ *ᵥ a = Ξ *ᵥ a' → κ ⬝ᵥ a = κ ⬝ᵥ a' := fun a a' h =>
    sub_eq_zero.1 (by rw [← dotProduct_sub]; exact hκ _ (by rw [Matrix.mulVec_sub, h, sub_self]))
  obtain ⟨n', e, hli, hSpan43, hsum⟩ := exists_span_decomp L Ω t hB (Fin s → Ω) (fun b => quotientNorm2 (ν b) Ξ.mulVecLin ⊤)
    ((⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin) (mean2 (matrixNormDrop ν Ξ)) (ε / 2) hμ hk (half_pos hε)
  rcases n' with _ | n
  ·
    have hz : ∀ v, Ξ *ᵥ v = 0 := fun v => by
      have h : Ξ *ᵥ v ∈ (⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin := ⟨v, trivial, rfl⟩
      rw [← hSpan43, Set.range_eq_empty, Submodule.span_empty] at h
      exact (Submodule.mem_bot Ω).1 h
    have hKappaZero : κ = 0 := funext fun i => by
      have h := hκ (Pi.single i 1) (hz _)
      rwa [dotProduct_single, mul_one] at h
    refine ⟨0, 0, 0, unitNorm L t, unit_norm_regular, fun b v => ?_, by rw [hKappaZero, Matrix.vecMul_zero],
      ⟨{0}, fun b => ⟨0, by simp, fun v _ => by simp⟩⟩, fun i => (successive_drop_unit_zero k hB i).ge, ?_⟩
    · rw [Matrix.zero_mulVec]
      simp [unitNorm]
    · rw [degree_unit_norm_eq_zero k hB]
      linarith
  ·
    have hLinIndepSpec := linearCombinationMap_injective hli
    have hrange : (⊤ : Submodule Ω (Fin (n + 1) → Ω)).map (linearCombinationMap Ω e) =
        (⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin := by
      rw [map_top_linearCombinationMap, hSpan43]
    obtain ⟨extNorm, hExtNorm⟩ : ∃ extNorm : NormalizedPlace L t → (Fin (n + 1) → Ω) → ℝ≥0,
        ∀ b w, extNorm b w = quotientNorm2 (ν b) Ξ.mulVecLin ⊤ (linearCombinationMap Ω e w) := ⟨_, fun _ _ => rfl⟩
    have hA : HasGaloisOrthonormalBasis extNorm ⊤ := regular_of_map_injective hLinIndepSpec hExtNorm (by rw [hrange]; exact hμ)
    obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective (linearCombinationMap Ω e) (LinearMap.ker_eq_bot.2 hLinIndepSpec)
    obtain ⟨π, hπ⟩ : ∃ π : Matrix (Fin (n + 1)) (Fin r) Ω, ∀ v, linearCombinationMap Ω e (π *ᵥ v) = Ξ *ᵥ v := by
      refine ⟨LinearMap.toMatrix' (P ∘ₗ Ξ.mulVecLin), fun v => ?_⟩
      have h : Ξ *ᵥ v ∈ (⊤ : Submodule Ω (Fin (n + 1) → Ω)).map (linearCombinationMap Ω e) := by
        rw [hrange]
        exact ⟨v, trivial, rfl⟩
      obtain ⟨w, -, hw⟩ := h
      rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, Matrix.mulVecLin_apply, ← hw,
        ← LinearMap.comp_apply P (linearCombinationMap Ω e), hP, LinearMap.id_apply]
    have hpre : ∀ j, ∃ u, Ξ *ᵥ u = e j := fun j => by
      have h : e j ∈ (⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin := hSpan43 ▸ Submodule.subset_span ⟨j, rfl⟩
      obtain ⟨u, -, hu⟩ := h
      exact ⟨u, hu⟩
    choose u hu using hpre
    obtain ⟨kappaNext, hKappaNext⟩ : ∃ kappaNext : Fin (n + 1) → Ω, ∀ j, kappaNext j = κ ⬝ᵥ u j := ⟨_, fun _ => rfl⟩
    have hXiMulVecEq : ∀ w, Ξ *ᵥ (∑ j, w j • u j) = linearCombinationMap Ω e w := fun w => by
      rw [← Matrix.mulVecLin_apply, map_sum, linearCombinationMap_apply]
      simp only [map_smul, Matrix.mulVecLin_apply, hu]
    have hKappaDotEq : ∀ w, κ ⬝ᵥ (∑ j, w j • u j) = kappaNext ⬝ᵥ w := fun w => by
      simp only [dotProduct, hKappaNext, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have hDotEqOfMulVec : ∀ w a, linearCombinationMap Ω e w = Ξ *ᵥ a → kappaNext ⬝ᵥ w = κ ⬝ᵥ a := fun w a h => by
      rw [← hKappaDotEq]
      exact hfac _ _ (by rw [hXiMulVecEq, h])
    have hKappaNextSpec : boundedByFiniteCentres extNorm kappaNext := by
      obtain ⟨Z, hZSpec⟩ := hKappaSpec
      refine ⟨Z, fun b => ?_⟩
      obtain ⟨c, hc, hcSpec⟩ := hZSpec b
      refine ⟨c, hc, fun w hw => ?_⟩
      have hmem : linearCombinationMap Ω e w ∈ (⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin := by
        rw [← hrange]
        exact ⟨w, trivial, rfl⟩
      obtain ⟨a, -, ha, hna⟩ :=
        ((k.degreeSub.norm Ω (Fin r → Ω) (Fin s → Ω) b.1).quotient2 (ν b) Ξ.mulVecLin ⊤ (hν.1 b)).2 _ hmem
      rw [hDotEqOfMulVec w a (by rw [← ha, Matrix.mulVecLin_apply])]
      exact hcSpec a (by rw [hna, ← hExtNorm]; exact hw)
    have hDegSucc := k.degreeSub.degree L Ω t hB (Fin (n + 1) → Ω) (Fin (n + 1) → Ω) (Fin (n + 1) → Ω)
    have hOneMatrixEq : ∀ i, flagDegreeIncrement (Ω := Ω) extNorm (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Ω) i =
        flagDegreeIncrement (Ω := Ω) (fun b => quotientNorm2 (ν b) Ξ.mulVecLin ⊤) e i := fun i => by
      have hS : ∀ S : Set (Fin (n + 1)),
          avgLogCovolume extNorm (Submodule.span Ω ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Ω) '' S)) =
            avgLogCovolume (fun b => quotientNorm2 (ν b) Ξ.mulVecLin ⊤) (Submodule.span Ω (e '' S)) := fun S => by
        rw [← map_span_rows_one (Ω := Ω) e S]
        exact degree_eq_of_injective_isometry hDegSucc hDegSS hLinIndepSpec hExtNorm (hDegSucc.sub _ _ _ hA le_top)
          (hDegSS.sub _ _ _ hμ (by rw [← hrange]; exact Submodule.map_mono le_top))
      unfold flagDegreeIncrement
      rw [hS, hS]
    obtain ⟨ν', hν', hle', hStepMid, hst', hStepEnd⟩ := stepReduction L Ω t hB (n + 1) extNorm hA kappaNext (ε / 2) hKappaNextSpec (half_pos hε)
    refine ⟨n, π, kappaNext, ν', hν', fun b v => ?_, ?_, hStepMid, hst', ?_⟩
    · calc ν' b (π *ᵥ v) ≤ extNorm b (π *ᵥ v) := hle' b _
        _ = quotientNorm2 (ν b) Ξ.mulVecLin ⊤ (Ξ *ᵥ v) := by rw [hExtNorm, hπ]
        _ ≤ ν b v := hle b v
    · funext i
      have h := hDotEqOfMulVec (π *ᵥ Pi.single i 1) (Pi.single i 1) (hπ _)
      rwa [Matrix.dotProduct_mulVec, dotProduct_single, dotProduct_single, mul_one, mul_one] at h
    · simp only [hOneMatrixEq] at hStepEnd
      linarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
