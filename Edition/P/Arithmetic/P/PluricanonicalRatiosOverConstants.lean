/- Reading edition
Extends derivations to the algebraic constant field, compares valuation conditions, and
extracts algebraically independent pluricanonical ratios to construct regular sections at
prescribed levels.
-/

import P.Arithmetic.V.ValuationSubringPowerRepresentations
import P.Arithmetic.R.RegularFunctionAlgebra

noncomputable section

namespace ArithmeticCore.ProjectiveHeights2

open IntermediateField Module HeightTransfer2

theorem is_algebraic_of_mem_all_valuation_subrings2 {K : Type} [Field K] [CharZero K] {x : K}
    (hx : ∀ O : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ O) → x ∈ O) : IsAlgebraic ℚ x := by
  have hmem : x ∈ ⨅ V : {V : ValuationSubring K // Set.range (algebraMap ℚ K) ⊆ V.toSubring},
      V.1.toSubring := by
    rw [Subring.mem_iInf]
    intro V
    exact hx V.1 fun q => V.2 ⟨q, by simp⟩
  rw [iInf_valuationSubring_superset] at hmem
  obtain ⟨p, hp, hpx⟩ := hmem
  have hle : Subring.closure (Set.range (algebraMap ℚ K)) ≤ (algebraMap ℚ K).range :=
    Subring.closure_le.2 (by rintro _ ⟨q, rfl⟩; exact ⟨q, rfl⟩)
  have hCoeffMem : ∀ n, (p.map (algebraMap (Subring.closure (Set.range (algebraMap ℚ K))) K)).coeff n ∈
      Set.range (algebraMap ℚ K) := fun n => by
    rw [Polynomial.coeff_map]
    exact hle (p.coeff n).2
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts _).2 hCoeffMem)
  refine ⟨q, ?_, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero] at hq
    exact (hp.map _).ne_zero hq.symm
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq, Polynomial.eval_map, hpx]

variable {M : ℕ} (X : ImportedHeightTransferSite M)

abbrev constantField6 : IntermediateField ℚ X.K := algebraicClosure ℚ X.K

theorem derivation_zero_on_constants (δ : Derivation ℚ X.K X.K) : ∀ a ∈ constantField6 X, δ a = 0 :=
  fun _ ha => derivation_eq_zero_of_is_algebraic5 δ (mem_algebraicClosure_iff.1 ha)

def derivationOverConstants3 (δ : Derivation ℚ X.K X.K) : Derivation (constantField6 X) X.K X.K :=
  derivationOverIntermediateField3 _ δ (derivation_zero_on_constants X δ)

@[simp]
theorem derivation_over_constants_apply (δ : Derivation ℚ X.K X.K) (a : X.K) : derivationOverConstants3 X δ a = δ a := rfl

theorem mem_bot_of_algebraic_over_constants (a : X.K) (ha : IsAlgebraic (constantField6 X) a) :
    a ∈ (⊥ : IntermediateField (constantField6 X) X.K) := by
  have ha' : IsAlgebraic ℚ a := by
    by_contra h
    exact Transcendental.algebraicClosure h ha
  exact IntermediateField.mem_bot.2 ⟨⟨a, mem_algebraicClosure_iff.2 ha'⟩, rfl⟩

theorem transcendence_basis_over_constants {ι : Type} {z : ι → X.K} (hz : IsTranscendenceBasis ℚ z) :
    IsTranscendenceBasis (constantField6 X) z :=
  (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (constantField6 X)).1 hz

theorem fg_top_over_constants : (⊤ : IntermediateField (constantField6 X) X.K).FG := by
  classical
  refine ⟨Finset.univ.image X.x, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
  intro y _
  have hy : y ∈ adjoin ℚ (Set.range X.x) := X.top ▸ mem_top
  exact (adjoin_le_iff (T := (adjoin (constantField6 X) (Set.range X.x)).restrictScalars ℚ)).2
    (subset_adjoin (constantField6 X) (Set.range X.x)) hy

theorem rat_mem_of_constants_mem {O : ValuationSubring X.K}
    (hk : ∀ c : constantField6 X, algebraMap (constantField6 X) X.K c ∈ O) (q : ℚ) : (q : X.K) ∈ O := by
  simpa using hk (q : constantField6 X)

theorem constants_mem_of_rat_mem {O : ValuationSubring X.K} (hO : ∀ q : ℚ, algebraMap ℚ X.K q ∈ O)
    (c : constantField6 X) : algebraMap (constantField6 X) X.K c ∈ O :=
  mem_valuation_subring_of_is_algebraic O (fun q => by simpa using hO q) (mem_algebraicClosure_iff.1 c.2)

theorem regular_of_pluricanonical_coeff (hn : 0 < X.n) {m : ℕ} (hm : 0 < m) {g : X.K} (hg : g ≠ 0)
    (h : isPluricanonicalCoeff (fun i => derivationOverConstants3 X (X.D i)) m g) : EffectiveSectionBounds.Regular2 X m g := by
  intro O hO
  obtain ⟨a, u, hu⟩ := h O (dvr_of_site_valuation_condition X hn hO) (constants_mem_of_rat_mem X hO.1)
  have hj : EffectiveSectionBounds.jacobianDet8 X (fun l => (u l : X.K)) =
      (Matrix.of fun i j => derivationOverConstants3 X (X.D i) (u j)).det := by
    rw [← Matrix.det_transpose]
    rfl
  have hj0 : EffectiveSectionBounds.jacobianDet8 X (fun l => (u l : X.K)) ≠ 0 := by
    rw [hj]
    intro h0
    exact hg (by rw [hu, h0, zero_pow hm.ne', mul_zero])
  refine ⟨fun l => u l, fun l => (u l).2, hj0, ?_⟩
  rw [hu, ← hj, mul_div_cancel_right₀ _ (pow_ne_zero _ hj0)]
  exact a.2

theorem constant_field_condition_of_search (hn : 0 < X.n) (hG : SearchHeights2.ImportedGeneralCase X.K) : hasPluricanonicalCoordinates (constantField6 X) X.K := by
  obtain ⟨m, f, hind, hf⟩ := hG X.n X.D hn
  have hTransZero := hind.transcendental ⟨0, hn⟩
  have hfZeroNe : f 0 ≠ 0 := fun h0 => hTransZero (by simp [h0, isAlgebraic_zero])
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exfalso
      have hO : ∀ i, IsAlgebraic ℚ (f i) := fun i => is_algebraic_of_mem_all_valuation_subrings2 fun O hO => by
        have h := hf i O hO
        have hEmptyProd : {w | ∃ z : Fin 0 → Fin X.n → O, w = ∏ e, SearchHeights2.jacobianDet8 X.D fun a => (z e a : X.K)} =
            {1} := by
          ext w
          simp
        rw [hEmptyProd] at h
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
        rw [← ha, Algebra.smul_def, mul_one]
        exact a.2
      apply hTransZero
      exact mem_algebraicClosure_iff.1 (div_mem (mem_algebraicClosure_iff.2 (hO _))
        (mem_algebraicClosure_iff.2 (hO 0)))
    · exact hm
  set z : Fin X.n → X.K := fun i => f i.succ / f 0 with hzDef
  have hz : IsTranscendenceBasis ℚ z :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite X.basis.cardinalMk_eq_trdeg.symm.le
  set J := derivationMatrix X.D z
  have hDetNeZero : J.det ≠ 0 := derivation_matrix_det_ne_zero X.D hz
  have hreg : ∀ i, isPluricanonicalCoeff (fun l => derivationOverConstants3 X (normalizedDerivations X.D z l)) m (f i / J.det ^ m) := by
    intro i O _ hk
    have : Inhabited (Fin X.n → O) := ⟨0⟩
    have hψ : ∀ u : Fin X.n → O, SearchHeights2.jacobianDet8 X.D (fun a => (u a : X.K)) =
        J.det * (Matrix.of fun i j => derivationOverConstants3 X (normalizedDerivations X.D z i) (u j)).det := by
      intro u
      have h1 := det_derivation_matrix_dual X.D z (fun a => (u a : X.K))
      have h2 : SearchHeights2.jacobianDet8 X.D (fun a => (u a : X.K)) = (derivationMatrix X.D fun a => (u a : X.K)).det := by
        rw [← Matrix.det_transpose]
        rfl
      change _ = J.det * (derivationMatrix (normalizedDerivations X.D z) fun a => (u a : X.K)).det
      rw [h2, h1, ← mul_assoc, mul_inv_cancel₀ hDetNeZero, one_mul]
    obtain ⟨a, ha, u, hu⟩ := span_products_eq_scaled_power O (fun u : Fin X.n → O =>
      (Matrix.of fun i j => derivationOverConstants3 X (normalizedDerivations X.D z i) (u j)).det) hm _ hψ
      (hf i O (rat_mem_of_constants_mem X hk))
    refine ⟨⟨a, ha⟩, u, ?_⟩
    rw [hu, mul_div_cancel_left₀ _ (pow_ne_zero _ hDetNeZero)]
  refine ⟨fg_top_over_constants X, X.n, z, fun l => derivationOverConstants3 X (normalizedDerivations X.D z l), m, f 0 / J.det ^ m,
    transcendence_basis_over_constants X hz, derivation_matrix_dual_eq_one X.D hz, hm,
    div_ne_zero hfZeroNe (pow_ne_zero _ hDetNeZero), hreg 0, fun i => ?_⟩
  have : f 0 / J.det ^ m * z i = f i.succ / J.det ^ m := by
    rw [hzDef]
    field_simp
  rw [this]
  exact hreg _

def coordinateDerivationsOverConstants : Fin X.n → Derivation (constantField6 X) X.K X.K := fun i => derivationOverConstants3 X (X.D i)

theorem constant_derivations_matrix_eq_one : (Matrix.of fun i j => coordinateDerivationsOverConstants X i (X.x (X.T j))) = 1 := by
  ext i j
  simp [coordinateDerivationsOverConstants, X.dual, Matrix.one_apply]

theorem exists_independent_coeff_ratios {m : ℕ} (h : adjoin (constantField6 X) {a | ∃ g g', isPluricanonicalCoeff (coordinateDerivationsOverConstants X) m g ∧
    isPluricanonicalCoeff (coordinateDerivationsOverConstants X) m g' ∧ a = g / g'} = ⊤) :
    ∃ g g' : Fin X.n → X.K, (∀ i, isPluricanonicalCoeff (coordinateDerivationsOverConstants X) m (g i)) ∧
      (∀ i, isPluricanonicalCoeff (coordinateDerivationsOverConstants X) m (g' i)) ∧ AlgebraicIndependent ℚ fun i => g i / g' i := by
  set S := {a | ∃ g g', isPluricanonicalCoeff (coordinateDerivationsOverConstants X) m g ∧ isPluricanonicalCoeff (coordinateDerivationsOverConstants X) m g' ∧ a = g / g'}
  have halg : Algebra.IsAlgebraic (Algebra.adjoin (constantField6 X) S) X.K := by
    refine ⟨fun y => ?_⟩
    have hy : y ∈ adjoin (constantField6 X) S := h ▸ mem_top
    obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hy
    by_cases hs0 : s = 0
    · rw [hs0, div_zero]
      exact isAlgebraic_zero
    refine ⟨Polynomial.C ⟨s, hs⟩ * Polynomial.X - Polynomial.C ⟨r, hr⟩, fun h0 => hs0 ?_, ?_⟩
    · have := congrArg (fun p => Polynomial.coeff p 1) h0
      simpa using congrArg Subtype.val this
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change s * (r / s) - r = 0
      field_simp
      ring
  obtain ⟨t, htSub, ht⟩ := exists_isTranscendenceBasis_subset (R := constantField6 X) S
  obtain ⟨e⟩ := Cardinal.eq.1 (ht.cardinalMk_eq (transcendence_basis_over_constants X X.basis))
  have hind : AlgebraicIndependent ℚ fun i => ((e.symm i : t) : X.K) :=
    (ht.1.comp _ e.symm.injective).restrictScalars (FaithfulSMul.algebraMap_injective ℚ (constantField6 X))
  have hS : ∀ i, ((e.symm i : t) : X.K) ∈ S := fun i => htSub (e.symm i).2
  choose g g' hg hg' hgg' using hS
  refine ⟨g, g', hg, hg', ?_⟩
  have : (fun i => g i / g' i) = fun i => ((e.symm i : t) : X.K) := funext fun i => (hgg' i).symm
  rw [this]
  exact hind

theorem ordered_levels_from_controlled_ratios : OrderedLevelsFromControlledRatios := by
  intro m₀ hm₀ hB M X hn hG
  have hgen := hB X.n (constantField6 X) X.K (X.x ∘ X.T) (coordinateDerivationsOverConstants X) (mem_bot_of_algebraic_over_constants X) (constant_field_condition_of_search X hn hG)
    (transcendence_basis_over_constants X X.basis) (constant_derivations_matrix_eq_one X)
  obtain ⟨g, g', hg, hg', hind⟩ := exists_independent_coeff_ratios X hgen
  have hgNeZero : ∀ i, g i ≠ 0 ∧ g' i ≠ 0 := fun i => by
    have := hind.transcendental i
    constructor <;> intro h0 <;> exact this (by simp [h0, isAlgebraic_zero])
  have hr : ∀ i, EffectiveSectionBounds.Regular2 X (m₀ X.n) (g i) := fun i =>
    regular_of_pluricanonical_coeff X hn (hm₀ _) (hgNeZero i).1 (hg i)
  have hr' : ∀ i, EffectiveSectionBounds.Regular2 X (m₀ X.n) (g' i) := fun i =>
    regular_of_pluricanonical_coeff X hn (hm₀ _) (hgNeZero i).2 (hg' i)
  have key : ∀ a : Fin X.n → X.K, (∀ j, EffectiveSectionBounds.Regular2 X (m₀ X.n) (a j)) →
      EffectiveSectionBounds.Regular2 X (X.n * m₀ X.n) (∏ j, a j) := fun a ha => by
    simpa using EffectiveSectionBounds.Regular2.abelianProd (ha ⟨0, hn⟩) ha Finset.univ
  let f : Fin (X.n + 1) → X.K := Fin.cons (∏ j, g' j) fun i => ∏ j, if j = i then g j else g' j
  refine ⟨f, fun i => ?_, ?_⟩
  · cases i using Fin.cases with
    | zero => exact key _ hr'
    | succ i => exact key _ fun j => by split_ifs; exacts [hr j, hr' j]
  · have : (fun i : Fin X.n => f i.succ / f 0) = fun i => g i / g' i := by
      funext i
      simp only [f, Fin.cons_succ, Fin.cons_zero]
      rw [← Finset.prod_div_distrib, Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [hj, (hgNeZero j).2]
      · simp
    rw [this]
    exact hind

end ArithmeticCore.ProjectiveHeights2
