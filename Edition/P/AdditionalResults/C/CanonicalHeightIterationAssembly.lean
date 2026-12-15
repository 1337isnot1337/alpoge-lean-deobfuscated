/- Reading edition
Shows iterates scale the canonical height by dⁱ, bounds sets of points of small canonical
height under iterates, and combines earlier statements to obtain the uniform approximation
scheme.
-/

import P.AdditionalResults.D.DynamicalUniformBoundednessFramework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace TwoEmbeddingInterpolation.M
open Polynomial NumberField Height Module

theorem projective_rep_ne_zero {E : Type} [Field E] (x : E) : (![x, 1] : Fin 2 → E) ≠ 0 := fun h => by
  simpa using congrFun h 1

theorem iterate_canonical_height_scaling {K : Type} [Field K] [NumberField K] {de : ℕ} (f : HomogeneousMap2 K de)
    (hNonzero : ∀ v : Fin 2 → K, v ≠ 0 → f.act2 v ≠ 0)
    (hmul : ∀ v : Fin 2 → K, v ≠ 0 → Resultant3.hWitness f (f.act2 v) = de * Resultant3.hWitness f v) :
    ∀ (i : ℕ) (v : Fin 2 → K), v ≠ 0 →
      f.act2^[i] v ≠ 0 ∧ Resultant3.hWitness f (f.act2^[i] v) = (de : ℝ) ^ i * Resultant3.hWitness f v := by
  intro i
  induction i with
  | zero => intro v hWitness; simp [hWitness]
  | succ i ih =>
    intro v hWitness
    obtain ⟨h1, h2⟩ := ih v hWitness
    rw [Function.iterate_succ_apply']
    exact ⟨hNonzero _ h1, by rw [hmul _ h1, h2, pow_succ]; ring⟩

theorem iterate_low_height_set_bound (keyEst : Resultant3.HomogeneousMapIterateExists) (localBound7 : Resultant3.SmallGraphHeightGivesEvaluationBasis) {K : Type} [Field K] [NumberField K] {de : ℕ}
    (hde : 2 ≤ de) (f : HomogeneousMap2 K de) (curve_evaluation_finrank V : ℝ)
    (hNonzero : ∀ v : Fin 2 → K, v ≠ 0 → f.act2 v ≠ 0)
    (h3 : ∀ v : Fin 2 → K, v ≠ 0 → 0 ≤ Resultant3.hWitness f v ∧ |Resultant3.hWitness f v - logHeight v| ≤ curve_evaluation_finrank * Resultant3.budget f ∧
      Resultant3.hWitness f (f.act2 v) = de * Resultant3.hWitness f v)
    (hV : 4 * curve_evaluation_finrank * Resultant3.budget f ≤ V) (i : ℕ) (hi : 1 ≤ i) :
    HasSmallEvaluationBasis V (de ^ i) {x : K | ((de ^ i : ℕ) : ℝ) * Resultant3.hWitness f ![x, 1] ≤ V} := by
  obtain ⟨g, hg⟩ := keyEst K de i f
  refine localBound7 K (de ^ i) g V _ (Nat.one_le_pow _ _ (by omega)) fun x hx => ?_
  obtain ⟨hn, hValBound17⟩ := iterate_canonical_height_scaling f hNonzero (fun v hWitness => (h3 v hWitness).2.2) i _ (projective_rep_ne_zero x)
  obtain ⟨h0, hab, -⟩ := h3 _ (projective_rep_ne_zero x)
  obtain ⟨-, hab', -⟩ := h3 _ hn
  rw [hg, logHeight₁_eq_logHeight]
  have hx' : ((de ^ i : ℕ) : ℝ) * Resultant3.hWitness f ![x, 1] ≤ V := hx
  have h2 : (2 : ℝ) ≤ ((de ^ i : ℕ) : ℝ) := by
    have : 2 ≤ de ^ i := le_trans hde (Nat.le_self_pow (by omega) de)
    exact_mod_cast this
  push_cast at hx' h2
  rw [abs_le] at hab hab'
  rw [hValBound17] at hab'
  nlinarith [mul_le_mul_of_nonneg_right h2 h0]

theorem coprime_sub_multiple_ne_zero {E : Type} [Field E] (A B : E[X]) (N : ℕ) (hN : 1 ≤ N) (hcop : IsCoprime A B)
    (htop : A.coeff N ≠ 0 ∨ B.coeff N ≠ 0) : B ≠ 0 ∧ ∀ c : E, A - C c * B ≠ 0 := by
  have hconst : ∀ p : E[X], IsUnit p → p.coeff N = 0 := fun p hp => by
    rw [eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hp), coeff_C, if_neg (by omega)]
  refine ⟨fun h => ?_, fun c h => ?_⟩
  · subst h
    have hu : IsUnit A := isCoprime_zero_right.mp hcop
    rcases htop with h | h
    · exact h (hconst A hu)
    · exact h (by simp)
  · have hAB : A = C c * B := sub_eq_zero.mp h
    have hu : IsUnit B := by
      rw [hAB] at hcop
      obtain ⟨u, v, huv⟩ := hcop
      exact isUnit_iff_exists_inv.mpr ⟨u * C c + v, by rw [← huv]; ring⟩
    rcases htop with h' | h'
    · exact h' (by rw [hAB, coeff_C_mul, hconst B hu, mul_zero])
    · exact h' (hconst B hu)

theorem approximation_scheme_holds (m0 : Resultant3.HomogeneousMapProperties) (hBound2_2 : Resultant3.CanonicalHeightProperties) (keyEst : Resultant3.HomogeneousMapIterateExists) (localBound7 : Resultant3.SmallGraphHeightGivesEvaluationBasis) (hExpansion13 : Resultant3.baseChangeExists) (hProductBound13 : Resultant3.baseChangeCompat2) :
    Resultant3.UniformSmallHeightBasisAndInterpolation := by
  intro de hde
  obtain ⟨curve_evaluation_finrank, hConstPos, h3⟩ := hBound2_2 de hde
  refine ⟨4 * curve_evaluation_finrank, by linarith, ?_⟩
  have fac : ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousMap2 K de) (v : Fin 2 → K), v ≠ 0 →
      0 ≤ Resultant3.hWitness f v ∧ |Resultant3.hWitness f v - logHeight v| ≤ curve_evaluation_finrank * Resultant3.budget f ∧ Resultant3.hWitness f (f.act2 v) = de * Resultant3.hWitness f v :=
    fun K _ _ f v hWitness => ⟨(h3 K f v hWitness).2.1, (h3 K f v hWitness).2.2.1, (h3 K f v hWitness).2.2.2.1⟩
  have hNonzero : ∀ (K : Type) [Field K] (f : HomogeneousMap2 K de) (v : Fin 2 → K), v ≠ 0 → f.act2 v ≠ 0 :=
    fun K _ f => (m0 K de f).2.2.2.2.2.2.2.1
  have hExpansionNonneg : ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousMap2 K de), 0 ≤ Resultant3.budget f := by
    intro K _ _ f
    unfold Resultant3.budget coeffLogHeight
    have := logHeight_nonneg (coefficientVector de ![f.F, f.G])
    positivity
  intro K _ _ f U hU
  have hFinrankPos : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  refine ⟨fun i hi => iterate_low_height_set_bound keyEst localBound7 hde f curve_evaluation_finrank _ (hNonzero K f) (fac K f) (by linarith) i hi, ?_⟩
  intro P i₀ i₁ J X hs₀ hs₁ hE hX L _ _ s
  obtain ⟨g, hlift⟩ := hExpansion13 K L s de f
  obtain ⟨hLiftSpec, -, hvs⟩ := hProductBound13 de hde K L s f g hlift
  obtain ⟨g', hg'⟩ := keyEst L de J g
  obtain ⟨hFactorF, hFactorG, hcop, htop, -, -, hFactorSpec, -, -⟩ := m0 L (de ^ J) g'
  have hDegPos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hUg : 4 * curve_evaluation_finrank * Resultant3.budget g ≤ U * finrank ℚ L := by
    have h : (finrank ℚ K : ℝ) * (4 * curve_evaluation_finrank * Resultant3.budget g) ≤ finrank ℚ K * (U * finrank ℚ L) := by
      calc (finrank ℚ K : ℝ) * (4 * curve_evaluation_finrank * Resultant3.budget g) = 4 * curve_evaluation_finrank * (finrank ℚ K * Resultant3.budget g) := by ring
        _ = 4 * curve_evaluation_finrank * (finrank ℚ L * Resultant3.budget f) := by rw [hLiftSpec]
        _ = finrank ℚ L * (4 * curve_evaluation_finrank * Resultant3.budget f) := by ring
        _ ≤ finrank ℚ L * (U * finrank ℚ K) := mul_le_mul_of_nonneg_left hU hDegPos.le
        _ = _ := by ring
    exact le_of_mul_le_mul_left h hFinrankPos
  have hOneLePow : 1 ≤ de ^ J := Nat.one_le_pow _ _ (by omega)
  obtain ⟨hB₁, hB₀⟩ := coprime_sub_multiple_ne_zero (Resultant3.dehomogenize3 g'.F) (Resultant3.dehomogenize3 g'.G) (de ^ J) hOneLePow hcop htop
  have hFac := fac L g
  have hPairingSpec := iterate_canonical_height_scaling g (hNonzero L g) (fun v hWitness => (hFac v hWitness).2.2)
  have hi₀ : 1 ≤ i₀ := by
    rcases Nat.eq_zero_or_pos i₀ with h | h
    · exfalso
      have h1 := P.hm
      have h2 := P.m_ge_three
      rw [hs₀, h, pow_zero, one_pow] at h1
      omega
    · exact h
  have hi₁ : 1 ≤ i₁ := by
    rcases Nat.eq_zero_or_pos i₁ with h | h
    · exfalso
      have h1 := P.hs₁
      have h2 := P.m_ge_three
      rw [hs₁, h, pow_zero] at h1
      omega
    · exact h
  have hGlobal := hExpansionNonneg L g
  refine ⟨⟨fun x => Resultant3.hWitness g ![x, 1], fun x => (hFac _ (projective_rep_ne_zero x)).1, fun x => ?_,
    Resultant3.dehomogenize3 g'.F, Resultant3.dehomogenize3 g'.G, by rw [hE]; exact hFactorF, by rw [hE]; exact hFactorG, hB₁, hB₀,
    fun x hx => ?_, ?_, ?_⟩, ?_⟩
  ·
    show |Resultant3.hWitness g ![x, 1] - logHeight₁ x| ≤ U * finrank ℚ L
    rw [logHeight₁_eq_logHeight]
    have h := (hFac _ (projective_rep_ne_zero x)).2.1
    nlinarith
  ·
    have hw : (![(Resultant3.dehomogenize3 g'.F).eval x, (Resultant3.dehomogenize3 g'.G).eval x] : Fin 2 → L) ≠ 0 := fun h =>
      hx (by simpa using congrFun h 1)
    have e1 : (![(Resultant3.dehomogenize3 g'.F).eval x / (Resultant3.dehomogenize3 g'.G).eval x, 1] : Fin 2 → L) =
        ((Resultant3.dehomogenize3 g'.G).eval x)⁻¹ • ![(Resultant3.dehomogenize3 g'.F).eval x, (Resultant3.dehomogenize3 g'.G).eval x] := by
      funext i
      fin_cases i
      · simp [div_eq_inv_mul]
      · simp [hx]
    show Resultant3.hWitness g ![(Resultant3.dehomogenize3 g'.F).eval x / (Resultant3.dehomogenize3 g'.G).eval x, 1] = (P.E : ℝ) * Resultant3.hWitness g ![x, 1]
    rw [e1, (h3 L g _ hw).2.2.2.2.1 _ (inv_ne_zero hx), ← hFactorSpec, hg', (hPairingSpec J _ (projective_rep_ne_zero x)).2, hE]
    push_cast
    ring
  ·
    show HasSmallEvaluationBasis (U * finrank ℚ L) P.s₀ {x | (P.s₀ : ℝ) * Resultant3.hWitness g ![x, 1] ≤ U * finrank ℚ L}
    rw [hs₀]
    exact iterate_low_height_set_bound keyEst localBound7 hde g curve_evaluation_finrank _ (hNonzero L g) hFac hUg i₀ hi₀
  ·
    show HasSmallEvaluationBasis (U * finrank ℚ L) P.s₁ {x | (P.s₁ : ℝ) * Resultant3.hWitness g ![x, 1] ≤ U * finrank ℚ L}
    rw [hs₁]
    exact iterate_low_height_set_bound keyEst localBound7 hde g curve_evaluation_finrank _ (hNonzero L g) hFac hUg i₁ hi₁
  ·
    intro x hx
    obtain ⟨hx1, hxh⟩ := hX x hx
    obtain ⟨hXLocal, hValBound17⟩ := hvs ![x, 1] (projective_rep_ne_zero x)
    have hEvalVec : (fun i => s ((![x, 1] : Fin 2 → K) i)) = ![s x, 1] := by
      funext i
      fin_cases i <;> simp
    rw [hEvalVec] at hXLocal hValBound17
    obtain ⟨c, hc, hBEq⟩ := hValBound17 J
    have hB : (![(Resultant3.dehomogenize3 g'.F).eval (s x), (Resultant3.dehomogenize3 g'.G).eval (s x)] : Fin 2 → L) =
        c • fun i => s (f.act2^[J] ![x, 1] i) := by
      rw [← hFactorSpec, hg', hBEq]
    have hb1 := congrFun hB 1
    have hB0 := congrFun hB 0
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at hB0 hb1
    refine ⟨?_, ?_, ?_⟩
    · show (Resultant3.dehomogenize3 g'.G).eval (s x) ≠ 0
      rw [hb1]
      exact mul_ne_zero hc ((_root_.map_ne_zero s).mpr hx1)
    · show s (f.act2^[J] ![x, 1] 0 / f.act2^[J] ![x, 1] 1) =
        (Resultant3.dehomogenize3 g'.F).eval (s x) / (Resultant3.dehomogenize3 g'.G).eval (s x)
      rw [hB0, hb1, map_div₀, mul_div_mul_left _ _ hc]
    · show (P.E : ℝ) * P.s₀ * Resultant3.hWitness g ![s x, 1] ≤ U * finrank ℚ L
      have h : (finrank ℚ K : ℝ) * ((P.E : ℝ) * P.s₀ * Resultant3.hWitness g ![s x, 1]) ≤
          finrank ℚ K * (U * finrank ℚ L) := by
        calc _ = (P.E : ℝ) * P.s₀ * (finrank ℚ K * Resultant3.hWitness g ![s x, 1]) := by ring
          _ = (P.E : ℝ) * P.s₀ * (finrank ℚ L * Resultant3.hWitness f ![x, 1]) := by rw [hXLocal]
          _ = finrank ℚ L * ((P.E : ℝ) * P.s₀ * Resultant3.hWitness f ![x, 1]) := by ring
          _ ≤ finrank ℚ L * (U * finrank ℚ K) := mul_le_mul_of_nonneg_left hxh         hDegPos.le
          _ = _ := by ring
      exact le_of_mul_le_mul_left h hFinrankPos

end TwoEmbeddingInterpolation.M
