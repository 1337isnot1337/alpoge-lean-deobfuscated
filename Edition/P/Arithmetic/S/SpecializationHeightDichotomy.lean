/- Reading edition
Reindexes polynomials onto variables for nonzero entries while preserving bounds and
evaluations, then proves that a specialization is either exceptional or has height bounded
by the error function.
-/

module
public import P.Arithmetic.L.LocalAndGlobalFormHeightConditions
public import P.Arithmetic.L.LangVojtaToBombieriLang
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence
open MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2 ArithmeticCore.V.SchemeSetting2.ChartHeightSupport StatementData
open ArithmeticCore.ProofSteps ArithmeticCore.ProofSteps.LangVojtaToBombieriLang

namespace SpecializationHeightDichotomy

theorem alg_of_size_one {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize2 2 y (1 : K) := by
  obtain ⟨-, -, hX, hC, -, hConstBound, -⟩ := polynomial_bound_properties2 (Option τ) τ 1 1 (X none) (C (-1))
  refine ⟨X none + C (-1), fun h => ?_, hConstBound (hX none) (hC (-1) (by norm_num)), by simp⟩
  have := congrArg (eval fun _ => (0 : ℤ)) h
  simp at this

open Classical in
def nonzeroCoordVar {ι K : Type} [Fintype ι] [Zero K] (w : ι → K) (i : ι) :
    MvPolynomial (Fin (Nat.card (NonzeroIndex w) + 1)) ℤ :=
  if h : w i = 0 then 0 else X (restrictIndex w i h)

theorem aeval_nonzeroCoordVar {ι K : Type} [Fintype ι] [Field K] (w : ι → K) (i : ι) :
    aeval (prependOneToSelectedCoords w w) (nonzeroCoordVar w i) = w i := by
  unfold nonzeroCoordVar
  split_ifs with h
  · rw [map_zero, h]
  · rw [aeval_X, restrictCoordinates_restrictIndex]

theorem bounded_aeval_nonzeroCoordVar {ι K : Type} [Fintype ι] [Field K] (w : ι → K) {g : ℕ}
    {p : MvPolynomial ι ℤ} (hp : Bounded2 g p) :
    Bounded2 (2 * g) (aeval (nonzeroCoordVar w) p) ∧ aeval (prependOneToSelectedCoords w w) (aeval (nonzeroCoordVar w) p) = aeval w p := by
  obtain ⟨-, h0, hX, -, -, -, -, -, -, -, -, hPBound, -⟩ :=
    polynomial_bound_properties2 ι (Fin (Nat.card (NonzeroIndex w) + 1)) g 1 p 0
  obtain ⟨-, hZero, hX', -⟩ := polynomial_bound_properties2 (Fin (Nat.card (NonzeroIndex w) + 1)) ι 1 1 0 0
  refine ⟨?_, ?_⟩
  · have hb := hPBound hp (nonzeroCoordVar w) fun i => by
      unfold nonzeroCoordVar
      split_ifs
      · exact hZero
      · exact hX' _
    rwa [mul_one, ← two_mul] at hb
  · rw [aeval_eq_bind₁, aeval_bind₁]
    exact congrArg (fun v => aeval v p) (funext (aeval_nonzeroCoordVar w))

theorem specialisation_height_or_exceptional {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K]
    (hPluriEval : PluriFormEvaluation) (hDivisorial6 : Complete2.IdealSheafHeightBounds.DivisorialOverNumberField) {A : ℕ → ℕ} {e : ℕ → ℕ → ℕ}
    {err : ℕ → ℕ → ℝ → ℝ} (hErrorBound23 : EffectiveHeights.LangBound2 (fun _ P m f => ∀ i, IsDivisorialForm2 P m 0 (f i)) A e err)
    {ι : Type} [Fintype ι] (w : ι → K) (hgen : gen w = ⊤) {n m g : ℕ} (T : Fin n → ι)
    (ht : AlgebraicIndependent ℚ fun l => w (T l)) (hw : ∀ o, AlgOfSize2 g (fun l => w (T l)) (w o))
    (f : Fin (n + 1) → K) (hf : ∀ i, QuotOfSize2 g w (f i)) (hBigDivisorial : BigDivisorial2 k m (fun l => w (T l)) f)
    (hTrBasis4 : IsTranscendenceBasis ℚ fun l => w (T l)) (shiftDerivation : Basis (Fin n) K (Derivation ℚ K K))
    (hι : Fintype.card ι ≤ g + 2) (hmn : m + n ≤ g + 1) (F : Type) [Field F] [NumberField F] (w' : ι → F)
    (hspec : Specialises2 w w') :
    Exceptional2 (e ((g + 2) ^ 2) (finrank ℚ F)) (fun l => w' (T l)) ∨
      Height.logHeight (prependOneToSelectedCoords w w') / finrank ℚ F ≤
        err ((g + 2) ^ 2) (finrank ℚ F) (Real.log |(discr F : ℝ)|) := by
  set t : Fin n → K := fun l => w (T l)
  have hDerivTNeZero : jacobianDet3 shiftDerivation t ≠ 0 := jacobian_ne_zero_of_transcendence_basis shiftDerivation t hTrBasis4
  set P := chartPairOfGenerators w hgen shiftDerivation
  set f' : Fin (P.n + 1) → P.K := fun i => f i * jacobianDet3 shiftDerivation t ^ m
  set s := (g + 2) ^ 2 with hs
  have hg3 : g + 3 ≤ s := by rw [hs]; nlinarith
  have hSizeLe : 2 * g + m * n ≤ s := by
    have h1 : m * n ≤ (g + 1) * (g + 1) := (Nat.mul_le_mul (by omega) (by omega) : m * n ≤ _)
    rw [hs]; nlinarith
  have hMLeCard : P.M ≤ Fintype.card ι := chartPair_M_le_card w hgen shiftDerivation
  have hPx : ∀ l, AlgOfSize2 s t (P.x l) := by
    intro l
    refine Fin.cases ?_ (fun j => ?_) l
    · rw [P.x_zero]
      exact alg_of_size_mono2 (alg_of_size_one t) (by omega)
    · exact alg_of_size_mono2 (hw _) (by omega)
  have htne : ∀ l, w (T l) ≠ 0 := fun l => ht.ne_zero l
  obtain ⟨T', hLiftCoordinates, hTInj⟩ : ∃ T' : Fin n → Fin (P.M + 1), (∀ l, prependOneToSelectedCoords w w (T' l) = t l) ∧
      ∀ (F : Type) [One F] (w' : ι → F) (l : Fin n), prependOneToSelectedCoords w w' (T' l) = w' (T l) :=
    ⟨fun l => restrictIndex w (T l) (htne l), fun l => restrictCoordinates_restrictIndex w w _ (htne l),
      fun _ _ w' l => restrictCoordinates_restrictIndex w w' _ (htne l)⟩
  have hCompEq : (P.x ∘ T' : Fin P.n → P.K) = t := funext hLiftCoordinates
  have hFDiv : ∀ i, f' i / P.logJacobian2 (P.x ∘ T') ^ m = f i * (∏ l, t l) ^ m := by
    intro i
    rw [log_jacobian_eq_det_div_prod2, show jacobianDet3 P.basisOfQDerivations (P.x ∘ T') = jacobianDet3 shiftDerivation t from
      congrArg (jacobianDet3 shiftDerivation) hCompEq]
    change f i * jacobianDet3 shiftDerivation t ^ m / (jacobianDet3 shiftDerivation t / ∏ l, prependOneToSelectedCoords w w (T' l)) ^ m = _
    simp only [hLiftCoordinates]
    exact mul_pow_div_jacobian_pow hDerivTNeZero
  have hFDivProp : ∀ i, QuotOfSize2 s P.x (f' i / P.logJacobian2 (P.x ∘ T') ^ m) := by
    intro i
    rw [hFDiv i]
    obtain ⟨a, b', ha, hb', hfSpec, hab⟩ := hf i
    obtain ⟨hABound, hae⟩ := bounded_aeval_nonzeroCoordVar w ha
    obtain ⟨hb2, hbe⟩ := bounded_aeval_nonzeroCoordVar w hb'
    let T'' : Fin n → Fin (Nat.card (NonzeroIndex w) + 1) := fun l => restrictIndex w (T l) (htne l)
    refine ⟨aeval (nonzeroCoordVar w) a * (∏ l, X (T'' l)) ^ m, aeval (nonzeroCoordVar w) b',
      bounded_mono39 (bounded_mul_prod_X_pow hABound T'' m) hSizeLe, bounded_mono39 hb2 (by omega), ?_, ?_⟩
    · exact fun h => hfSpec (hbe.symm.trans h)
    · have e1 : aeval (prependOneToSelectedCoords w w) (aeval (nonzeroCoordVar w) b') * (f i * (∏ l, t l) ^ m) =
          aeval (prependOneToSelectedCoords w w) (aeval (nonzeroCoordVar w) a * (∏ l, X (T'' l)) ^ m) := by
        rw [hbe, map_mul, map_pow, map_prod, hae]
        simp only [aeval_X, T'', restrictCoordinates_restrictIndex]
        rw [← mul_assoc, hab]
      exact e1
  have hAux : EffectiveHeights.FormsBounded2 s P T' m 0 f' := by
    refine ⟨⟨?_, ?_, ?_, fun _ => bounded_one _⟩, ?_, hFDivProp⟩
    · change P.M + 1 ≤ s
      omega
    · rw [hCompEq]
      exact ht
    · intro l
      rw [hCompEq]
      exact hPx l
    · change m + 0 + (n + 1) ≤ s
      omega
  have hFProp : ∀ i, IsDivisorialForm2 P m 0 (f' i) :=
    bigDivisorial_mul_jac_pow hPluriEval hDivisorial6 w hgen shiftDerivation t htne hDerivTNeZero f hBigDivisorial
  have hRatioIndep : AlgebraicIndependent ℚ fun i : Fin P.n => f' i.succ / f' 0 :=
    algebraicIndependent_ratios_of_big_divisorial hBigDivisorial (pow_ne_zero m hDerivTNeZero)
  rcases hErrorBound23 s P T' m f' hAux hFProp hRatioIndep F (prependOneToSelectedCoords w w') (specialises_restrictCoordinates hspec) with hE | hH
  · exact Or.inl (exceptional_congr (fun l => hTInj F w' l) hE)
  · right
    have h0 : P.truncCount2 (prependOneToSelectedCoords w w') = 0 := chartPair_truncCount_eq_zero w hgen shiftDerivation _
    rw [h0, mul_zero, zero_add] at hH
    exact hH

end SpecializationHeightDichotomy

open SpecializationHeightDichotomy in
theorem specialization_height_dichotomy2 : SpecializationHeightDichotomy := by
  intro hMainAux hDerivationAux hPluriEval hDivisorial6 A e err hErrorBound23 g k _ _ θ V b hb n m T f w t hθ hg ht hw hf hBigDivisorial F _ _ _ x hx hxb
  have hgen : gen w = ⊤ := gen_indeterminateValues_eq_top V θ hb hθ
  have hTrdeg : HasTrdeg2 k V.functionField2 n := hasTrdeg_of_algebraic_generators t w ht hw hgen
  have hTrBasis4 : IsTranscendenceBasis ℚ t := isTranscendenceBasis_of_algebraic_generators t w ht hw hgen
  obtain ⟨shiftDerivation⟩ := hDerivationAux _ n (hMainAux k _ n hTrdeg)
  have hTInj2 : Function.Injective T := fun l l' h => ht.injective (by simp only [t, h])
  have hNLe : n ≤ V.M + 1 := by simpa using Fintype.card_le_of_injective T hTInj2
  obtain ⟨projectedFamily, hProjFamily⟩ : ∃ projectedFamily : Option (Fin (V.M + 1)) → F,
      projectedFamily = fun o => o.elim (algebraMap k F θ) fun i => x i / x b := ⟨_, rfl⟩
  have hspec : Specialises2 w projectedFamily := hProjFamily ▸ specialises_indeterminateValues_dehomogenize V θ hb x hx hxb
  rcases specialisation_height_or_exceptional hPluriEval hDivisorial6 hErrorBound23 w hgen (fun l => some (T l)) ht hw f hf hBigDivisorial hTrBasis4 shiftDerivation
    (by simp only [Fintype.card_option, Fintype.card_fin]; omega) (by omega) F projectedFamily hspec with hE | hH
  · left
    have hyT : (fun l => projectedFamily (some (T l))) = fun l => x (T l) / x b := by subst hProjFamily; rfl
    rw [hyT] at hE
    exact hE
  · right
    have hFinrankPos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have hxy : Height.logHeight x ≤ Height.logHeight (prependOneToSelectedCoords w projectedFamily) := by
      rw [← Height.logHeight_smul_eq_logHeight x (inv_ne_zero hxb)]
      refine logHeight_le_restrictCoordinates w projectedFamily _ fun l hl => ⟨some l, ?_, ?_⟩
      · rw [Ne, indeterminateValues_some_eq_zero_iff]
        intro hI
        apply hl
        have := hx.2 (X l) hI
        simp only [aeval_X] at this
        simp [this]
      · simp [hProjFamily, div_eq_inv_mul]
    exact (div_le_div_of_nonneg_right hxy hFinrankPos.le).trans hH

end ArithmeticCore.EffectiveTranscendence
