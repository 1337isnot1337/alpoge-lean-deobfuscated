/- Reading edition
Relates fixed coordinate ratios to automorphisms of ℂ over countable subfields, proves
countability of finitely generated extensions, and transports independent families by
automorphisms to establish Galois facts for period data.
-/

module
public import P.AbelianHeights.C.CountingPrerequisiteStatements
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
open Semistable2 _root_.ArithmeticCore.AbelianHeights2.Dual

namespace AutomorphismRatios

theorem automorphism_fixes_ratio {W ι : Type} {p : W → ι → ℂ} {σ : ℂ ≃+* ℂ} {b : W} (hp : p b ≠ 0)
    (h : ValuesConjugate p σ b b) (i j : ι) : σ (p b i / p b j) = p b i / p b j := by
  obtain ⟨κ, hκ⟩ := h
  have hκ' : ∀ i, σ (p b i) = κ * p b i := fun i => by simpa using congrFun hκ i
  have hKappaNe7 : κ ≠ 0 := by
    rintro rfl
    exact hp (funext fun i => by simpa using hκ' i)
  rw [map_div₀, hκ', hκ', mul_div_mul_left _ _ hKappaNe7]

theorem proportional_of_fixes_ratios {W ι : Type} {p : W → ι → ℂ} {B : Subfield ℂ} {σ : ℂ ≃+* ℂ} (hσ : ∀ y ∈ B, σ y = y) {b : W}
    (hp : p b ≠ 0) (hb : QuotientClosure p B b) : ValuesConjugate p σ b b := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hp
  have hNe : σ (p b j) ≠ 0 := by simpa using hj
  refine ⟨σ (p b j) / p b j, funext fun i => ?_⟩
  have h := hσ _ (hb i j)
  rw [map_div₀, div_eq_div_iff hNe hj] at h
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hj]
  linear_combination h

theorem ratios_mem_of_all_fix (hA : CountableSubfieldGaloisProperty) {W ι : Type} {p : W → ι → ℂ} {B : Subfield ℂ} (hB : Countable B)
    {b : W} (hp : p b ≠ 0) (h : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ B, σ y = y) → ValuesConjugate p σ b b) : QuotientClosure p B b :=
  fun i j => (hA B hB).2 _ fun σ hσ => automorphism_fixes_ratio hp (h σ hσ) i j

theorem countable_algebraic_closure : Countable AlgebraicNumbers3 := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (Algebra.IsAlgebraic.cardinalMk_le_max ℚ AlgebraicNumbers3).trans ?_
  simp

theorem countable_adjoin_finite [Algebra AlgebraicNumbers3 ℂ] {J : Type} [Finite J] (t : J → ℂ) :
    Countable (IntermediateField.adjoin AlgebraicNumbers3 (Set.range t)) := by
  have := countable_algebraic_closure
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (IntermediateField.cardinalMk_adjoin_le AlgebraicNumbers3 (Set.range t)).trans (max_le (max_le ?_ ?_) le_rfl)
  · exact Cardinal.mk_le_aleph0
  · exact (Set.finite_range t).countable.le_aleph0

theorem exists_automorphism_mapping_independent [Algebra AlgebraicNumbers3 ℂ] (hA : CountableSubfieldGaloisProperty) {J : Type} [Finite J] {t u : J → ℂ} (ht : AlgebraicIndependent AlgebraicNumbers3 t)
    (hu : AlgebraicIndependent AlgebraicNumbers3 u) :
    ∃ σ : ℂ ≃+* ℂ, (∀ c, σ (algebraMap AlgebraicNumbers3 ℂ c) = algebraMap AlgebraicNumbers3 ℂ c) ∧ ∀ i, σ (t i) = u i := by
  set E := IntermediateField.adjoin AlgebraicNumbers3 (Set.range t)
  let φ := ht.aevalEquivField.symm.trans hu.aevalEquivField
  let j : E.toSubfield →+* ℂ := (IntermediateField.val _).toRingHom.comp φ.toRingHom
  have hE : Countable E.toSubfield := countable_adjoin_finite t
  obtain ⟨σ, hσ⟩ := (hA E.toSubfield hE).1 j
  refine ⟨σ, fun c => ?_, fun i => ?_⟩
  · have := hσ ⟨_, E.algebraMap_mem c⟩
    rw [this]
    exact congrArg Subtype.val (φ.commutes c)
  · have hX : (⟨t i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : E) =
        ht.aevalEquivField (algebraMap _ _ (MvPolynomial.X i)) :=
      Subtype.ext (by rw [ht.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X])
    have := hσ ⟨t i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
    rw [this]
    change (φ ⟨t i, _⟩ : ℂ) = u i
    rw [hX]
    simp [φ, hu.aevalEquivField_algebraMap_apply_coe]

end AutomorphismRatios

open AutomorphismRatios

theorem period_data_galois_facts : CountingPrerequisites → CountableSubfieldGaloisProperty → DescentDataProperties := by
  intro k hA _ K _ A L _ W ι _ _ G δ n 𝒞
  obtain ⟨hex, hMetric, -, hBase⟩ := k.model_metric_properties K ℂ A (base_proof K)
  have fixed : ∀ (σ : ℂ ≃+* ℂ) (P : A.points2 (base_proof K)) (χ : A.functionField2 →+* ℂ), GaloisConjugatePoints σ P P → RepresentsGenericPoint P χ → (σ : ℂ →+* ℂ).comp χ = χ := by
    rintro σ P χ ⟨h, hP⟩ hχ
    have := (hBase ℂ (σ : ℂ →+* ℂ) (base_proof K) h).2 P χ hχ
    rw [hP] at this
    exact (hMetric P χ hχ).2 _ this
  refine ⟨fun B hB hL => ⟨?_, ?_, ?_⟩, fun u hu => ?_⟩
  · intro b χ hχ hb y
    refine (hA B hB).2 _ fun σ hσ => ?_
    have hs := 𝒞.imageCompat σ (fun c => hσ _ (hL c)) b b (proportional_of_fixes_ratios hσ (𝒞.prime_cast_ne_zero2 b) hb)
    exact congrArg (fun ψ : A.functionField2 →+* ℂ => ψ y) (fixed σ _ χ hs hχ)
  · intro a χ hχ hB'
    refine ratios_mem_of_all_fix hA hB (𝒞.prime_cast_ne_zero2 _) fun σ hσ => 𝒞.mapBase σ (fun c => hσ _ (hL c)) a a ?_
    have hSigmaCompChi : (σ : ℂ →+* ℂ).comp χ = χ := RingHom.ext fun y => hσ _ (hB' y)
    have hK : (σ : ℂ →+* ℂ).comp (base_proof K) = base_proof K := by
      rw [← (hMetric a χ hχ).1, ← RingHom.comp_assoc, hSigmaCompChi]
    refine ⟨hK, (hex χ (hMetric a χ hχ).1).unique ?_ hχ⟩
    simpa [hSigmaCompChi] using (hBase ℂ (σ : ℂ →+* ℂ) (base_proof K) hK).2 a χ hχ
  · intro b c hb hc
    refine ratios_mem_of_all_fix hA hB (𝒞.prime_cast_ne_zero2 _) fun σ hσ => ?_
    have hF : IsGaloisFixed σ L := fun c => hσ _ (hL c)
    exact 𝒞.mapAdd σ hF b b c c (proportional_of_fixes_ratios hσ (𝒞.prime_cast_ne_zero2 b) hb) (proportional_of_fixes_ratios hσ (𝒞.prime_cast_ne_zero2 c) hc)
  · obtain ⟨b₀, χ₀, hNe4, hind, hχ₀⟩ := 𝒞.generic2
    obtain ⟨σ, hFix, hσ⟩ := exists_automorphism_mapping_independent hA hind hu
    have hF : IsGaloisFixed σ L := fun c => hFix _
    obtain ⟨b, κ, hκ⟩ := 𝒞.galoisStable σ hF b₀
    have hκ' : ∀ i, σ (𝒞.p b₀ i) = κ * 𝒞.p b i := fun i => by simpa using congrFun hκ i
    have hNe3 : σ (𝒞.p b₀ (𝒞.f none)) ≠ 0 := by simpa using hNe4
    have hKappaNe7 : κ ≠ 0 := fun h => hNe3 (by rw [hκ', h, zero_mul])
    have hNe2 : 𝒞.p b (𝒞.f none) ≠ 0 := fun h => hNe3 (by rw [hκ', h, mul_zero])
    obtain ⟨h, hP⟩ := 𝒞.imageCompat σ hF b₀ b ⟨κ, hκ⟩
    refine ⟨b, (σ : ℂ →+* ℂ).comp χ₀, hNe2, funext fun i => ?_, ?_⟩
    · rw [← hσ i]
      simp only [coordinateRatio5, ratio_const_of_sq_eq, map_div₀, hκ', mul_div_mul_left _ _ hKappaNe7]
    · rw [← hP]
      exact (hBase ℂ (σ : ℂ →+* ℂ) (base_proof K) h).2 _ χ₀ hχ₀

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
