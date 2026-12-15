/- Reading edition
Combines integral Fricke expansions and matrix rigidity to show that sufficiently accurate
approximations at the same argument determine the matrix modulo p up to sign.
-/

module
public import P.Consequences.F.FrickeApproximationAltExpansionPart2
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Helpers

private lemma sl2_reduction_det_eq_one {p : ℕ} (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2, map_one] at h
  exact h.symm

private lemma sl2_reduction_mul_vec_ne_zero {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, sl2_reduction_det_eq_one, one_smul,
    Matrix.one_mulVec, Matrix.mulVec_zero] at this

private lemma x_rep_one_of_ne_zero {K : Type} [Field K] {W' : WeierstrassCurve.Affine K}
    {P : W'.Point} (hP : P ≠ 0) : P.xRep 1 = 1 := by
  cases P with
  | zero => exact absurd rfl hP
  | some h => simp [WeierstrassCurve.Affine.Point.xRep_some]

private lemma eq_or_eq_neg_of_x_rep_eq {K : Type} [Field K] {W' : WeierstrassCurve.Affine K}
    {P Q : W'.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  refine WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep (funext fun i => ?_)
  fin_cases i
  · exact h
  · exact (x_rep_one_of_ne_zero hP).trans (x_rep_one_of_ne_zero hQ).symm

variable {F : Type} [Field F] [NumberField F]

private lemma order_nonneg_iff_valuation_le_one4 {v : HeightOneSpectrum (𝓞 F)} (x : F) :
    0 ≤ projectiveVanishingOrder v x ↔ v.valuation F x ≤ 1 := by
  unfold projectiveVanishingOrder
  by_cases hx : v.valuation F x = 0
  · simp [hx]
  · rw [neg_nonneg, WithZero.log_le_iff_le_exp hx, WithZero.exp_zero]

private lemma c4_c6_ne_zero_of_j_pole {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0)
    {v : HeightOneSpectrum (𝓞 F)} (hWitness : 0 < -projectiveVanishingOrder v (jInv2 W)) : W.c₄ ≠ 0 ∧ W.c₆ ≠ 0 := by
  constructor
  · intro h
    simp [jInv2, h, projectiveVanishingOrder] at hWitness
  · intro h
    have hj : jInv2 W = ((1728 : ℕ) : F) := by
      have hrel := W.c_relation
      rw [h] at hrel
      rw [jInv2, div_eq_iff hΔ]
      push_cast
      linear_combination -hrel
    have h0 := (order_nonneg_iff_valuation_le_one4 (v := v) ((1728 : ℕ) : F)).2
      (by have h1 := v.valuation_le_one (K := F) ((1728 : ℕ) : 𝓞 F); exact_mod_cast h1)
    rw [hj] at hWitness
    omega

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

theorem fricke_approx_matrix_eq_up_to_sign (hWBound : frickeIntegralExpansion)
    (hHoms : matrixAgreementRigidity) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (P : CompatibleTorsionBasis F L W p ι ζ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (hvSix : projectiveVanishingOrder v (6 * p : F) = 0) (hWitness : 0 < -projectiveVanishingOrder v (jInv2 W)) {Ω : Type} [Field Ω]
    [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((projectiveVanishingOrder w y : ℝ) : WithTop ℝ))
    (κ : cyclotomicIntegers p →+* L) (l : ℝ) :
    ∃ Λ : ℝ, ∀ (x : Ω) (g h : SL(2, ℤ)), ν x = ((l : ℝ) : WithTop ℝ) →
      FrickeValuationApprox P.e ν κ x g Λ → FrickeValuationApprox P.e ν κ x h Λ →
      ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧
        h.1.map ((↑) : ℤ → ZMod p) = ε • g.1.map ((↑) : ℤ → ZMod p) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  obtain ⟨d, hd⟩ : ∃ d : (Fin 2 → ZMod p) → (Fin 2 → ZMod p) → L, ∀ a b, d a b =
      (frickeScale 0 p : L) * algebraicFrickeValue2 P.e 0 a -
        (frickeScale 0 p : L) * algebraicFrickeValue2 P.e 0 b := ⟨_, fun _ _ => rfl⟩
  refine ⟨p * l + 1 + ∑ exists_fourth_roots : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), |(projectiveVanishingOrder w (d exists_fourth_roots.1 exists_fourth_roots.2) : ℝ)|,
    fun x g h hx sizeLogCost mulHeight_le_exp => ?_⟩
  set G := g.1.map ((↑) : ℤ → ZMod p) with hG
  set H := h.1.map ((↑) : ℤ → ZMod p) with hH
  have hSwap3 : IsUnit G.det := by rw [hG, sl2_reduction_det_eq_one]; exact isUnit_one
  have hCoeffBound2 : ∀ a, G.mulVec (G⁻¹.mulVec (H.mulVec a)) = H.mulVec a := fun a => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hSwap3, Matrix.one_mulVec]
  have hNonneg6 : ∀ a, a ≠ 0 → G⁻¹.mulVec (H.mulVec a) ≠ 0 := fun a ha h0 =>
    sl2_reduction_mul_vec_ne_zero h ha (by rw [← hCoeffBound2 a, h0, Matrix.mulVec_zero])
  have hVal2 : ∀ a, a ≠ 0 →
      algebraicFrickeValue2 P.e 0 a = algebraicFrickeValue2 P.e 0 (G⁻¹.mulVec (H.mulVec a)) := by
    intro a ha
    have hHLocal : H.mulVec a ≠ 0 := sl2_reduction_mul_vec_ne_zero h ha
    obtain ⟨β, hBetaMem10, hβ⟩ := hWBound 0 p (H.mulVec a) hHLocal
    obtain ⟨D₁, hDBound⟩ := mulHeight_le_exp 0 a (fun n => ⟨β n, hBetaMem10 n⟩) ha hβ
    obtain ⟨D₂, hNondeg3⟩ := sizeLogCost 0 (G⁻¹.mulVec (H.mulVec a)) (fun n => ⟨β n, hBetaMem10 n⟩) (hNonneg6 a ha)
      (by rw [hCoeffBound2 a]; exact hβ)
    have hle := le_trans (le_min (hDBound (max D₁ D₂) (le_max_left _ _))
      (hNondeg3 (max D₁ D₂) (le_max_right _ _))) (ν.map_sub _ _)
    rw [sub_sub_sub_cancel_right, ← sub_mul, ← map_sub, ← hd] at hle
    by_contra hNonzero
    have hdNonneg : d a (G⁻¹.mulVec (H.mulVec a)) ≠ 0 := by
      intro h0
      apply hNonzero
      have hm : (frickeScale 0 p : L) ≠ 0 :=
        Nat.cast_ne_zero.2 (pow_ne_zero _ (mul_ne_zero (by norm_num) hp0))
      rw [hd] at h0
      exact mul_left_cancel₀ hm (sub_eq_zero.1 h0)
    rw [ν.map_mul, ν.map_pow, hν _ hdNonneg, hx, ← WithTop.coe_nsmul, ← WithTop.coe_add,
      WithTop.coe_le_coe, nsmul_eq_mul] at hle
    have hs := Finset.single_le_sum
      (f := fun exists_fourth_roots : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) => |(projectiveVanishingOrder w (d exists_fourth_roots.1 exists_fourth_roots.2) : ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (a, G⁻¹.mulVec (H.mulVec a)))
    have habs := le_abs_self (projectiveVanishingOrder w (d a (G⁻¹.mulVec (H.mulVec a))) : ℝ)
    simp only at hs
    linarith
  obtain ⟨hc₄, hC6⟩ := c4_c6_ne_zero_of_j_pole hΔ hWitness
  have hSign : ∀ a, a ≠ 0 →
      G⁻¹.mulVec (H.mulVec a) = a ∨ G⁻¹.mulVec (H.mulVec a) = -a := by
    intro a ha
    have heq := hVal2 a ha
    simp only [algebraicFrickeValue2] at heq
    have hDeltaMapNe : algebraMap F L W.Δ ≠ 0 := (map_ne_zero _).2 hΔ
    have hcc : algebraMap F L W.c₄ * algebraMap F L W.c₆ ≠ 0 :=
      mul_ne_zero ((map_ne_zero _).2 hc₄) ((map_ne_zero _).2 hC6)
    have hx0 := add_right_cancel (mul_left_cancel₀ hcc ((div_left_inj' hDeltaMapNe).1 heq))
    have hNonzero : ∀ c, c ≠ 0 → P.e c ≠ 0 := fun c hc h0 =>
      hc (P.embed_injective2 (h0.trans (map_zero P.e).symm))
    rcases eq_or_eq_neg_of_x_rep_eq (hNonzero a ha) (hNonzero _ (hNonneg6 a ha)) hx0 with h1 | h1
    · exact Or.inl (P.embed_injective2 h1).symm
    · rw [← map_neg] at h1
      have h2 := P.embed_injective2 h1
      exact Or.inr (neg_eq_iff_eq_neg.2 h2).symm
  have hPoint4 : ∀ a, ∃ U ∈ ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
      H.mulVec a = U.mulVec (G.mulVec a) := by
    intro a
    by_cases ha : a = 0
    · exact ⟨1, by simp, by simp [ha]⟩
    rcases hSign a ha with hb | hb
    · exact ⟨1, by simp, (hCoeffBound2 a).symm.trans (by rw [hb, Matrix.one_mulVec])⟩
    · exact ⟨-1, by simp, (hCoeffBound2 a).symm.trans
        (by rw [hb, Matrix.mulVec_neg, Matrix.neg_mulVec, Matrix.one_mulVec])⟩
  obtain ⟨U, hU, hEntropyBound⟩ := hHoms p _ H G (by omega) (Finset.card_le_two.trans (by norm_num)) hPoint4
  rcases Finset.mem_insert.1 hU with rfl | hU
  · exact ⟨1, Or.inl rfl, by rw [hEntropyBound, one_mul, one_smul]⟩
  · rw [Finset.mem_singleton.1 hU] at hEntropyBound
    exact ⟨-1, Or.inr rfl, by rw [hEntropyBound, neg_one_mul, neg_one_smul]⟩

end ArithmeticResults
