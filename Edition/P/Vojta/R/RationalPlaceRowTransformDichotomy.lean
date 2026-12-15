/- Reading edition
Combines local control of logarithmic derivatives with auxiliary estimates to obtain
either a small common row combination or a bounded rational row transform.
-/

module
public import P.Vojta.E.ExplicitIntermediateStatements
public import P.Vojta.R.RationalRowMatrixDichotomy
public import P.Arithmetic.L.LocalPointEvaluationArithmetic
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.stages2
open StatementData Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.AbcCriteria ArithmeticCore.V.Main7
open ArithmeticCore.V.AbcCriteria.stages2 (stageFactor ProductFormulaProperties)
open Matrix

private theorem bounded_mono49 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P)
    (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem algOfSize_mono7 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : AlgOfSize2 g y x) (hg : g ≤ g') : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, bounded_mono49 hb hg, hz⟩

private theorem locallyRealizable_of_le (X : GaussianRayAgreement) {g e e' : ℕ} {J : ℝ} (h : X.Admissible4 g e J) (he : e' ≤ e) :
    X.Admissible4 g e' J := by
  obtain ⟨h1, h2, ⟨h3, h4⟩, h5⟩ := h
  have hELe : (e' : ℝ) ≤ e := by exact_mod_cast he
  refine ⟨h1, h2, ⟨hELe.trans h3, fun k => le_trans ?_ (h4 k)⟩,
    fun f hf => h5 f (algOfSize_mono7 hf he)⟩
  have h0 : 0 ≤ ht (X.z.val (X.c k)) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right hELe h0

private theorem logDeriv_mem_integers {G G' : ℕ → ℕ} (hGG' : Lift G G') (additionLawsExistIff : Size2.BoxEstimates G) (X : GaussianRayAgreement)
    {g : ℕ} {J : ℝ} (hLocReal : X.Admissible4 g (G' g) J) (d : Derivation ℚ X.K X.K) {f : X.K}
    (hf : AlgOfSize2 g X.y f) (hd : AlgOfSize2 (G g) X.y (d f)) : d f / f ∈ X.z.A := by
  let B : IndependentParameterField := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hLocReal.1.indep }
  have hG := hGG'.1
  have hf' : AlgOfSize2 (G g) X.y f := algOfSize_mono7 hf (hG.le_growth_iterate 1 g)
  have hinv : AlgOfSize2 (G (G g)) X.y f⁻¹ := (additionLawsExistIff.1 B (G g) f f hf' hf').2.2.2.1
  have hd' : AlgOfSize2 (G (G g)) X.y (d f) := algOfSize_mono7 hd (hG.le_growth_iterate 1 (G g))
  have hq : AlgOfSize2 (G (G (G g))) X.y (d f * f⁻¹) := (additionLawsExistIff.1 B (G (G g)) _ _ hd' hinv).2.1
  rw [div_eq_mul_inv]
  exact hLocReal.2.2.2 _ (algOfSize_mono7 hq (hGG'.le (i := 3) le_rfl (by norm_num)))

private theorem rank_mul_three_pow_le_exp_lift {G G' : ℕ → ℕ} (hGG' : Lift G G') {r g : ℕ} (hr : r ≤ g) :
    (r : ℝ) * 3 ^ r ≤ Real.exp (G' g) := by
  have hG := hGG'.1
  have hrLeIter2 : r ≤ G^[2] g := hr.trans (hG.le_growth_iterate 2 g)
  have h3 : 3 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_iterate g)
  have hp : 3 ^ r ≤ G^[3] g := hG.twice_pow_le h3 hrLeIter2
  have hrLeIter3 : r ≤ G^[3] g := hG.up hrLeIter2 (by norm_num)
  have hn : r * 3 ^ r ≤ G' g := hGG'.le (hG.val_prod_le_add hrLeIter3 hp) (by norm_num)
  have hn' : (r : ℝ) * 3 ^ r ≤ G' g := by exact_mod_cast hn
  linarith [Real.add_one_le_exp (G' g : ℝ)]

theorem small_combination_or_row_transform : SmallCombinationOrRowTransformReduction := by
  intro slotCardLe short G G' hGG' additionLawsExistIff deriv volumeBounds X E Φ r g v Λ J hLocReal hLevelAux hVanish
  classical
  have hDeriv := deriv X g (Fin r) v hLocReal.1 hVanish
  have hr : r ≤ g := by
    have h1 := hDeriv.1
    have h2 := hLocReal.1.card_le
    rw [Fintype.card_fin] at h1
    omega
  have hStageG : X.Admissible4 g (G g) J := locallyRealizable_of_le X hLocReal (hGG'.le (i := 1) le_rfl (by norm_num))
  have hvol := fun w => ((volumeBounds X E Φ g (Fin r) v J hStageG hLevelAux hVanish).1 w).1
  set x : Φ → Fin r → ℚ := fun f => X.row v f with hx
  set R : Option Nat.Primes → Φ → Fin r → ℚ :=
    fun w f => if X.admissibleTermAssignment E w f then X.row v f else 0 with hR
  have hVolPos : ∀ w, 0 < determinantValue (stageFactor w) (R w) := fun w => hvol w
  have hRowCases : ∀ w f, R w f = x f ∨ R w f = 0 := fun w f => by
    by_cases h : X.admissibleTermAssignment E w f
    · left; simp only [hR, hx, h, ↓reduceIte]
    · right; simp only [hR, h, ↓reduceIte]
  have key := stages2.SmallCombinationOrRowTransform.bounded_row_or_matrix_transform slotCardLe short x R hRowCases hVolPos (Real.exp_pos (-Λ))
    (Finset.prod_pos fun p _ => (x p.1 p.2).den_pos)
    (fun f a => stages2.RationalHeightGrowth.den_nat_mul_eq_one_of_dvd (Finset.dvd_prod_of_mem
      (fun p : Φ × Fin r => (x p.1 p.2).den) (Finset.mem_univ (f, a))))
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    (fun f a => le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum
      (f := fun p : Φ × Fin r => |(x p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (f, a))))
  rcases key with ⟨θ, hThetaNe, hθ, -⟩ | ⟨e, P, he0, he, -⟩
  · left
    refine ⟨θ, hThetaNe, fun w => ?_⟩
    obtain ⟨fr, c, hFrInj, hc, hsum⟩ := hθ w
    have hAdmissible : ∀ k, X.admissibleTermAssignment E w (fr k) := fun k => by
      by_contra hk
      exact hFrInj (Matrix.det_eq_zero_of_row_eq_zero k fun a => by simp [hR, hk])
    have hRowEq : ∀ k a, R w (fr k) a = X.row v (fr k) a := fun k a => by
      simp only [hR, hAdmissible k, ↓reduceIte]
    refine ⟨fun k => (fr k : X.K), c, fun k => ⟨(fr k).2, hAdmissible k, ?_⟩, ?_, fun a => ?_⟩
    · have h1 := hc k
      rcases w with _ | q
      · simpa [bound] using h1
      · simpa [bound] using h1
    · intro h0
      apply hFrInj
      have hmem : ∀ a i, v a (fr i : X.K) / (fr i : X.K) ∈ X.z.A := fun a i =>
        logDeriv_mem_integers hGG' additionLawsExistIff X hLocReal (v a) (hLevelAux.1.2 _ (fr i).2)
          (hDeriv.2.1 a _ (hLevelAux.1.2 _ (fr i).2))
      have e1 := ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.val_det8 X.z
        (Matrix.of fun a i => v a (fr i : X.K) / (fr i : X.K)) fun a i => hmem a i
      have e2 : (Matrix.of fun b a => R w (fr b) a) =
          ((Matrix.of fun a i => v a (fr i : X.K) / (fr i : X.K)).map X.z.val)ᵀ := by
        ext b a
        rw [Matrix.of_apply, hRowEq]
        rfl
      rw [e2, Matrix.det_transpose, ← e1]
      have hDetZero : (Matrix.of fun a i => v a (fr i : X.K) / (fr i : X.K)).det = 0 := h0
      rw [hDetZero]
      exact ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.val_zero2 X.z
    · rw [hsum a]
      simp only [hRowEq]
  · right
    refine ⟨eᵀ, by rwa [Matrix.det_transpose], fun w f hf hfMem a => ?_⟩
    have e1 : (eᵀ *ᵥ X.row v f) a = ∑ b, R w ⟨f, hf⟩ b * e b a := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hR, hfMem, ↓reduceIte]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    rw [e1]
    refine (he w ⟨f, hf⟩ a).trans ?_
    rcases w with _ | q
    · simp only [Option.elim, bound]
      rw [Real.exp_add, div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_comm (Real.exp Λ)]
      exact mul_le_mul_of_nonneg_right (rank_mul_three_pow_le_exp_lift hGG' hr) (Real.exp_pos _).le
    · simp [bound]

end ArithmeticCore.V.Main7.stages2
