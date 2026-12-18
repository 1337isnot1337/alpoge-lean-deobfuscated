/- Reading edition
Builds an integer polynomial system with ranked auxiliary variables, proves its Jacobian
is triangular via vanishing partial derivatives, bounds its coefficients, and uses it for
local auxiliary function bounds.
-/

module
public import P.Consequences.T.TriangularDerivativesAndPointSelection
import P.Consequences.S.SpecializedJacobianAndHeightEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial ArithmeticCore.V ArithmeticCore.V.Vojta StatementData ArithmeticResults.RelativeHeightBounds ArithmeticResults.Curves2.JacobianSpecializationBounds

private abbrev CoeffVar (g : ℕ) (φ S : Type) : Type :=
  (Fin (g + 1) × Fin (g + 1)) ⊕ (φ × Fin (g + 1) × Fin (g + 1)) ⊕ (φ × Fin (g + 1)) ⊕ S

private abbrev AuxVar4 (M φ U : Type) : Type := Option (M ⊕ (M × φ) ⊕ U)

private def auxRank {M φ U : Type} : AuxVar4 M φ U → ℕ
  | none => 0
  | some (.inl _) => 0
  | some (.inr (.inl _)) => 1
  | some (.inr (.inr _)) => 2

open MvPolynomial in
private def auxPolynomial (g : ℕ) {M φ S U : Type} (numer6 map_u_eq_swapped_level : U → MvPolynomial (M × φ) ℤ) :
    AuxVar4 M φ U → MvPolynomial (CoeffVar g φ S ⊕ M ⊕ AuxVar4 M φ U) ℤ
  | none => X (.inr (.inr none))
  | some (.inl i) => ∑ selectedCoordinates : Fin (g + 1) × Fin (g + 1),
      X (.inl (.inl selectedCoordinates)) * X (.inr (.inl i)) ^ (selectedCoordinates.2 : ℕ) *
        X (.inr (.inr (some (.inl i)))) ^ (selectedCoordinates.1 : ℕ)
  | some (.inr (.inl (i, f))) => (∑ b : Fin (g + 1), X (.inl (.inr (.inr (.inl (f, b))))) *
      X (.inr (.inl i)) ^ (b : ℕ)) * X (.inr (.inr (some (.inr (.inl (i, f)))))) -
      ∑ selectedCoordinates : Fin (g + 1) × Fin (g + 1), X (.inl (.inr (.inl (f, selectedCoordinates.1, selectedCoordinates.2)))) *
        X (.inr (.inl i)) ^ (selectedCoordinates.2 : ℕ) * X (.inr (.inr (some (.inl i)))) ^ (selectedCoordinates.1 : ℕ)
  | some (.inr (.inr u)) => rename (fun p => .inr (.inr (some (.inr (.inl p))))) (map_u_eq_swapped_level u) *
      X (.inr (.inr (some (.inr (.inr u))))) -
      rename (fun p => .inr (.inr (some (.inr (.inl p))))) (numer6 u)

open MvPolynomial in
private theorem pderiv_rename_eq_zero {σ τ : Type} (f : σ → τ) (j : τ) (hf : ∀ a, f a ≠ j)
    (p : MvPolynomial σ ℤ) : MvPolynomial.pderiv j (MvPolynomial.rename f p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a hp =>
    simp [Derivation.leibniz, hp, MvPolynomial.pderiv_X, hf a]

open MvPolynomial in
private theorem pderiv_auxPolynomial_eq_zero (g : ℕ) {M φ S U : Type}
    (numer6 map_u_eq_swapped_level : U → MvPolynomial (M × φ) ℤ) (r j : AuxVar4 M φ U) (hjNe8 : j ≠ r)
    (hrk : auxRank r ≤ auxRank j) :
    pderiv (.inr (.inr j)) (auxPolynomial (S := S) g numer6 map_u_eq_swapped_level r) = 0 := by
  classical
  rcases r with _ | (i | ⟨i, f⟩ | u) <;> rcases j with _ | (j | ⟨j, f'⟩ | u') <;>
    simp_all [auxPolynomial, auxRank, map_sum, Derivation.leibniz, Derivation.leibniz_pow,
      pderiv_rename_eq_zero]

open MvPolynomial in
private theorem pderiv_auxPolynomial_none (g : ℕ) {M φ S U : Type}
    (numer6 map_u_eq_swapped_level : U → MvPolynomial (M × φ) ℤ) :
    pderiv (.inr (.inr none)) (auxPolynomial (S := S) g numer6 map_u_eq_swapped_level none) = 1 ∧
    (∀ i, pderiv (.inr (.inr (some (.inl i)))) (auxPolynomial (S := S) g numer6 map_u_eq_swapped_level (some (.inl i))) =
      ∑ selectedCoordinates : Fin (g + 1) × Fin (g + 1), X (.inl (.inl selectedCoordinates)) * X (.inr (.inl i)) ^ (selectedCoordinates.2 : ℕ) *
        (((selectedCoordinates.1 : ℕ) : MvPolynomial (CoeffVar g φ S ⊕ M ⊕ AuxVar4 M φ U) ℤ) *
          X (.inr (.inr (some (.inl i)))) ^ ((selectedCoordinates.1 : ℕ) - 1))) ∧
    (∀ i f, pderiv (.inr (.inr (some (.inr (.inl (i, f))))))
        (auxPolynomial (S := S) g numer6 map_u_eq_swapped_level (some (.inr (.inl (i, f))))) =
      ∑ b : Fin (g + 1), X (.inl (.inr (.inr (.inl (f, b))))) * X (.inr (.inl i)) ^ (b : ℕ)) ∧
    ∀ u, pderiv (.inr (.inr (some (.inr (.inr u)))))
        (auxPolynomial (S := S) g numer6 map_u_eq_swapped_level (some (.inr (.inr u)))) =
      rename (fun p => .inr (.inr (some (.inr (.inl p))))) (map_u_eq_swapped_level u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [auxPolynomial]
  · intro i
    simp [auxPolynomial, map_sum, Derivation.leibniz, Derivation.leibniz_pow]
  · intro i f
    simp [auxPolynomial, map_sum, Derivation.leibniz, Derivation.leibniz_pow]
  · intro u
    have h0 : ∀ w : MvPolynomial (M × φ) ℤ,
        pderiv (Sum.inr (Sum.inr (some (Sum.inr (Sum.inr u)))) :
            CoeffVar g φ S ⊕ M ⊕ AuxVar4 M φ U)
          (rename (fun p : M × φ => (Sum.inr (Sum.inr (some (Sum.inr (Sum.inl p)))) :
            CoeffVar g φ S ⊕ M ⊕ AuxVar4 M φ U)) w) = 0 :=
      fun w => pderiv_rename_eq_zero _ _ (fun p => by simp) w
    simp [auxPolynomial, Derivation.leibniz, h0]

private theorem auxPolynomial_bounded (hPolyBound26 : PolynomialBoundProperties) (g : ℕ) {M φ S U : Type}
    (numer6 map_u_eq_swapped_level : U → MvPolynomial (M × φ) ℤ) (ha : ∀ u, Bounded2 g (numer6 u)) (hb : ∀ u, Bounded2 g (map_u_eq_swapped_level u))
    (r : AuxVar4 M φ U) : Bounded2 (3 * (g + 2) ^ 2) (auxPolynomial (S := S) g numer6 map_u_eq_swapped_level r) := by
  classical
  set V := CoeffVar g φ S ⊕ M ⊕ AuxVar4 M φ U
  have mono : ∀ {a b : ℕ} {P : MvPolynomial V ℤ}, a ≤ b → Bounded2 a P → Bounded2 b P :=
    fun {a b P} h hP => (hPolyBound26 V V a b P P).1 h hP
  have hX : ∀ v : V, Bounded2 1 (MvPolynomial.X v : MvPolynomial V ℤ) :=
    fun v => (hPolyBound26 V V 0 0 0 0).2.2.1 v
  have hneg : ∀ {a : ℕ} {P : MvPolynomial V ℤ}, Bounded2 a P → Bounded2 a (-P) :=
    fun {a P} hP => (hPolyBound26 V V a 0 P P).2.2.2.2.1 hP
  have hBoundedBinary : ∀ {a : ℕ} {P Q : MvPolynomial V ℤ}, Bounded2 a P → Bounded2 a Q →
      Bounded2 (a + 1) (P + Q) :=
    fun {a P Q} hP hQ => (hPolyBound26 V V a 0 P Q).2.2.2.2.2.1 hP hQ
  have hmul : ∀ {a b : ℕ} {P Q : MvPolynomial V ℤ}, Bounded2 a P → Bounded2 b Q →
      Bounded2 (a + b) (P * Q) :=
    fun {a b P Q} hP hQ => (hPolyBound26 V V a b P Q).2.2.2.2.2.2.1 hP hQ
  have hBoundedPow : ∀ {a : ℕ} {P : MvPolynomial V ℤ} (k : ℕ), Bounded2 a P → Bounded2 (k * a) (P ^ k) :=
    fun {a P} k hP => (hPolyBound26 V V a 0 P P).2.2.2.2.2.2.2.1 hP k
  have hBoundedRename : ∀ {a : ℕ} {P : MvPolynomial (M × φ) ℤ} (f : M × φ → V), Bounded2 a P →
      Bounded2 a (MvPolynomial.rename f P) :=
    fun {a P} f hP => (hPolyBound26 (M × φ) V a 0 P P).2.2.2.2.2.2.2.2.2.1 hP f
  have hsum : ∀ {ι : Type} {a : ℕ} (s : Finset ι) (f : ι → MvPolynomial V ℤ),
      (∀ i ∈ s, Bounded2 a (f i)) → Bounded2 (a + s.card) (∑ i ∈ s, f i) :=
    fun {ι a} s f hf => ((hPolyBound26 V ι a 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1
  have hsub : ∀ {a : ℕ} {P Q : MvPolynomial V ℤ}, Bounded2 a P → Bounded2 a Q →
      Bounded2 (a + 1) (P - Q) :=
    fun hP hQ => by rw [sub_eq_add_neg]; exact hBoundedBinary hP (hneg hQ)
  have hMonomialBound : ∀ (c t y : V) (a b : ℕ), a ≤ g → b ≤ g →
      Bounded2 (2 * g + 1)
        (MvPolynomial.X c * MvPolynomial.X t ^ b * MvPolynomial.X y ^ a : MvPolynomial V ℤ) := by
    intro c t y a b ha hb
    exact mono (by nlinarith) (hmul (hmul (hX c) (hBoundedPow b (hX t))) (hBoundedPow a (hX y)))
  have hP : ∀ (c : Fin (g + 1) × Fin (g + 1) → V) (t y : V),
      Bounded2 (2 * g + 1 + (g + 1) ^ 2) (∑ selectedCoordinates : Fin (g + 1) × Fin (g + 1), MvPolynomial.X (c selectedCoordinates) *
        MvPolynomial.X t ^ (selectedCoordinates.2 : ℕ) * MvPolynomial.X y ^ (selectedCoordinates.1 : ℕ) : MvPolynomial V ℤ) := by
    intro c t y
    have h := hsum (Finset.univ : Finset (Fin (g + 1) × Fin (g + 1))) _
      (fun selectedCoordinates _ => hMonomialBound (c selectedCoordinates) t y selectedCoordinates.1 selectedCoordinates.2 (Nat.lt_succ_iff.mp selectedCoordinates.1.2)
        (Nat.lt_succ_iff.mp selectedCoordinates.2.2))
    simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq] using h
  have hB : ∀ (c : Fin (g + 1) → V) (t : V),
      Bounded2 (2 * g + 2) (∑ b : Fin (g + 1), MvPolynomial.X (c b) * MvPolynomial.X t ^ (b : ℕ) :
        MvPolynomial V ℤ) := by
    intro c t
    have h := hsum (Finset.univ : Finset (Fin (g + 1))) _
      (fun b _ => mono (a := 1 + (b : ℕ) * 1) (b := g + 1) (by have := b.2; omega)
        (hmul (hX (c b)) (hBoundedPow b (hX t))))
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact mono (by omega) h
  rcases r with _ | i | ⟨i, f⟩ | u
  · exact mono (Nat.one_le_iff_ne_zero.mpr (by positivity)) (hX _)
  · exact mono (by nlinarith) (hP _ _ _)
  · refine mono (a := 2 * g + 3 + (g + 1) ^ 2 + 1) (by nlinarith) (hsub ?_ ?_)
    · exact mono (by nlinarith) (hmul (hB _ _) (hX _))
    · exact mono (by nlinarith) (hP _ _ _)
  · refine mono (a := g + 1 + 1) (by nlinarith) (hsub ?_ ?_)
    · exact hmul (hBoundedRename _ (hb u)) (hX _)
    · exact mono (by omega) (hBoundedRename _ (ha u))

private def auxAssignment2 {L M φ U : Type} [Zero L] (leftVal hComparableXY : M → L) (pairValues : M × φ → L) (unitVal : U → L) :
    M ⊕ AuxVar4 M φ U → L
  | .inl i => leftVal i
  | .inr none => 0
  | .inr (some (.inl i)) => hComparableXY i
  | .inr (some (.inr (.inl p))) => pairValues p
  | .inr (some (.inr (.inr u))) => unitVal u

private def coeffAssignment {F : Type} (g : ℕ) {φ S : Type} (c₀ : Fin (g + 1) × Fin (g + 1) → F)
    (tableVal : φ × Fin (g + 1) × Fin (g + 1) → F) (modelInst : φ × Fin (g + 1) → F) (cS : S → F) :
    CoeffVar g φ S → F
  | .inl selectedCoordinates => c₀ selectedCoordinates
  | .inr (.inl p) => tableVal p
  | .inr (.inr (.inl p)) => modelInst p
  | .inr (.inr (.inr s)) => cS s

open MvPolynomial in
theorem local_auxiliary_triangular_system : CoordinateHeightBoundsReduction := by
  intro hV hB3 hPolyBound26 hE G hG hR F K _ _ _ _ P₀ t y D g H A M φ _ _ _ _ _ P q Φ 𝒰 S hCurve hDNe hDegree hHeight
    hcard hrep h𝒰 hS
  classical
  obtain ⟨hVr, -⟩ := hV F K
  obtain ⟨hFirstBound, hSecondBound⟩ := hR F K P₀ t y D g H hCurve hDNe hDegree hHeight
  have hH : 0 ≤ H := (height_nonneg11 P₀).trans hHeight
  obtain ⟨hWeightAux, hGBase, hTNine, hInvTForty⟩ := growth_third_and_fortieth_bounds hB3 hG g
  obtain ⟨hN1, hN2, hNCubeLe, hNFourth, hPowerBound, hNLe, hPowAux⟩ := auxiliary_sizes_le_of_eighth_power g (G g) (G^[3] g) (Fintype.card M)
    (Fintype.card φ) 𝒰.card S.card (G^[40] g) hcard hWeightAux hGBase hTNine hInvTForty
  have hValueZero : ∀ O : points2 F K, residueValue O 0 = 0 := fun O => by
    obtain ⟨ψ, hψ, -⟩ := hVr O
    simpa using (hψ 0).symm
  have hRepOriginal := hrep
  choose Af repPoly hRepNe hADegree hBDegree hHtLe4 hHeightBound32 hEvalRelation using hrep
  have hq : ∀ u : {u // u ∈ 𝒰}, ∃ a b : MvPolynomial (M × φ) ℤ, Bounded2 g a ∧ Bounded2 g b ∧
      aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) b ≠ 0 ∧
      aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) b * (u : P.L) =
        aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) a :=
    fun u => (h𝒰 u u.2).2
  choose numer6 map_u_eq_swapped_level haBounded hbBounded hbNeZero hab using hq
  have hane : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (numer6 u) ≠ 0 := by
    intro u h
    rw [← hab u] at h
    exact (h𝒰 u u.2).1 ((mul_eq_zero.mp h).resolve_left (hbNeZero u))
  set derivEval : K := (derivative P₀).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y with hPLeY
  have hDerivNe9 : derivEval ≠ 0 := model_derivative_eval_ne_zero hCurve
  obtain ⟨hDerivDegree, hDerivCoeffDegree2⟩ := derivative_degree_le_and_coeff P₀ g hDegree
  have hDerivCompatible : DegreeCompatible F t y g (H + g + 1) derivEval := by
    refine ⟨derivative P₀, 1, one_ne_zero, hDerivDegree, by simp, fun i j => ?_, fun j => ?_,
      by simp [hPLeY]⟩
    · rw [hDerivCoeffDegree2]
      by_cases hi : i + 1 ≤ g
      · rw [mul_comm]
        refine (ht_nat_cast_mul_le _ _).trans ?_
        have := coeff_ht_le_height P₀ (i + 1) j
        have : ((i + 1 : ℕ) : ℝ) ≤ g := by exact_mod_cast hi
        linarith
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := P₀) (by have := hDegree.1; omega),
          Polynomial.coeff_zero, zero_mul, (ht_zero_and_one).1]
        positivity
    · rw [Polynomial.coeff_one]
      split_ifs <;> simp only [(ht_zero_and_one).1, (ht_zero_and_one).2] <;> positivity
  obtain ⟨-, hRaisedHeightBound⟩ := hR F K P₀ t y D g (H + g + 1) hCurve hDNe hDegree (by linarith)
  have hDenomEvalNe : ∀ f, aeval t (repPoly f) ≠ 0 := fun f h => hCurve.transcendental ⟨repPoly f, hRepNe f, h⟩
  have hDenomDegreeCompatible : ∀ f, DegreeCompatible F t y g H (aeval t (repPoly f)) := by
    intro f
    refine ⟨Polynomial.C (repPoly f), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_,
      fun j => ?_, by simp⟩
    · rw [Polynomial.coeff_C]; split_ifs
      · exact hBDegree f
      · simp
    · rw [Polynomial.coeff_C]; split_ifs
      · exact hHeightBound32 f j
      · simp [(ht_zero_and_one).1, hH]
    · rw [Polynomial.coeff_one]
      split_ifs <;> simp [(ht_zero_and_one).1, (ht_zero_and_one).2, hH]
  let badHeightPoints : K → Set (points2 F K) := fun a =>
    {O | (G g : ℝ) * (1 + H + ht (residueValue O t) + ht (residueValue O y)) < ht (residueValue O a)}
  let B : Set (points2 F K) := {O | ¬(t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)} ∪
    {O | residueValue O derivEval = 0} ∪ ⋃ f, ({O | residueValue O (aeval t (repPoly f)) = 0} ∪ badHeightPoints (Φ f))
  have hPhiSetEncard : ∀ f, (badHeightPoints (Φ f)).encard ≤ G g := by
    intro f
    by_cases hf : Φ f = 0
    · have : badHeightPoints (Φ f) = ∅ := by
        ext O
        simp only [badHeightPoints, hf, hValueZero, (ht_zero_and_one).1, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_lt]
        have := ht_nonneg4 (residueValue O t); have := ht_nonneg4 (residueValue O y)
        positivity
      rw [this, Set.encard_empty]; simp
    · exact (Set.encard_le_encard fun O hO => Or.inr hO).trans
        ((hSecondBound _ _ (hRepOriginal f) (hRepOriginal f)).2.1 hf)
  have hBEncard : B.encard ≤ (G^[40] g : ℕ) := by
    have h1 : ({O : points2 F K | residueValue O derivEval = 0}).encard ≤ G g :=
      (Set.encard_le_encard fun O hO => Or.inl hO).trans ((hRaisedHeightBound _ _ hDerivCompatible hDerivCompatible).2.1 hDerivNe9)
    have h2 : ∀ f, ({O : points2 F K | residueValue O (aeval t (repPoly f)) = 0} ∪ badHeightPoints (Φ f)).encard ≤
        (G g + G g : ℕ) :=
      fun f => (Set.encard_union_le _ _).trans (by
        push_cast
        exact add_le_add ((Set.encard_le_encard fun O hO => Or.inl hO).trans
          ((hSecondBound _ _ (hDenomDegreeCompatible f) (hDenomDegreeCompatible f)).2.1 (hDenomEvalNe f))) (hPhiSetEncard f))
    refine (Set.encard_union_le _ _).trans ((add_le_add
      ((Set.encard_union_le _ _).trans (add_le_add hFirstBound h1)) (encard_iUnion_le_card_mul _ _ h2)).trans ?_)
    exact_mod_cast hNCubeLe
  have hEvalEvalMem : ∀ O : points2 F K, t ∈ O.1 → y ∈ O.1 → ∀ Q : F[X][X], DegreeLe2 Q g →
      Q.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ∈ O.1 := by
    intro O ht hy Q hQ
    rw [← sum_bivariate_coeff_eq_eval Q g hQ t y]
    exact sum_mem fun selectedCoordinates _ => mul_mem (mul_mem (O.2.1 _) (pow_mem ht _)) (pow_mem hy _)
  have hEvalMem9 : ∀ O : points2 F K, t ∈ O.1 → ∀ Q : F[X], Q.natDegree ≤ g → aeval t Q ∈ O.1 := by
    intro O ht Q hQ
    rw [← aeval_eq_coeff_sum_symm Q g hQ t]
    exact sum_mem fun b _ => mul_mem (O.2.1 _) (pow_mem ht _)
  have hGoodOutsideB : ∀ O, O ∉ B → t ∈ O.1 ∧ y ∈ O.1 ∧ (∀ f ∈ O.1, D f ∈ O.1) ∧ residueValue O derivEval ≠ 0 ∧
      (∀ f, residueValue O (aeval t (repPoly f)) ≠ 0) ∧
      (∀ f, ht (residueValue O (Φ f)) ≤ G g * (1 + H + ht (residueValue O t) + ht (residueValue O y))) := by
    intro O hO
    simp only [B, badHeightPoints, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
      not_not, not_lt] at hO
    exact ⟨hO.1.1.1, hO.1.1.2.1, hO.1.1.2.2, hO.1.2, fun f => (hO.2 f).1, fun f => (hO.2 f).2⟩
  have hPhiMem : ∀ O, O ∉ B → ∀ f, Φ f ∈ O.1 := by
    intro O hO f
    obtain ⟨ht, hy, -, -, hDenomValueNe, -⟩ := hGoodOutsideB O hO
    obtain ⟨ψ, -, -, hinv⟩ := hVr O
    have : Φ f = (aeval t (repPoly f))⁻¹ * (Af f).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
      rw [← hEvalRelation f, inv_mul_cancel_left₀ (hDenomEvalNe f)]
    rw [this]
    exact mul_mem (hinv _ (hDenomValueNe f)) (hEvalEvalMem O ht hy _ (hADegree f))
  let c : CoeffVar g φ {c // c ∈ S} → F := coeffAssignment g (fun selectedCoordinates => (P₀.coeff selectedCoordinates.1).coeff selectedCoordinates.2)
    (fun p => ((Af p.1).coeff p.2.1).coeff p.2.2) (fun p => (repPoly p.1).coeff p.2) fun s => s.1
  let co : P.L → AuxVar4 M φ {u // u ∈ 𝒰} := fun u =>
    if h : u ∈ 𝒰 then some (.inr (.inr ⟨u, h⟩)) else none
  let 𝒲 : Finset (MvPolynomial (M × φ) F) :=
    Finset.univ.image (fun u : {u // u ∈ 𝒰} => map (Int.castRingHom F) (numer6 u)) ∪
      Finset.univ.image (fun u : {u // u ∈ 𝒰} => map (Int.castRingHom F) (map_u_eq_swapped_level u))
  have hEvalExtension : ∀ (w : M × φ → P.L) (Q : MvPolynomial (M × φ) ℤ),
      aeval w (map (Int.castRingHom F) Q) = aeval w Q := by
    intro w Q
    rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]
  have hEvalBase3 : ∀ (w : M × φ → F) (Q : MvPolynomial (M × φ) ℤ),
      eval w (map (Int.castRingHom F) Q) = aeval w Q := by
    intro w Q
    rw [MvPolynomial.eval_map, MvPolynomial.aeval_def, algebraMap_int_eq]
  refine ⟨CoeffVar g φ {c // c ∈ S}, AuxVar4 M φ {u // u ∈ 𝒰}, inferInstance, inferInstance,
    inferInstance, auxPolynomial (S := {c // c ∈ S}) g numer6 map_u_eq_swapped_level, c, co, 𝒲, B, ?_, fun r => ?_, ?_, ?_,
    ?_, ?_, hBEncard, ?_, ?_⟩
  · calc Fintype.card (CoeffVar g φ {c // c ∈ S} ⊕ M ⊕ AuxVar4 M φ {u // u ∈ 𝒰})
        = (g + 1) * (g + 1) + Fintype.card φ * ((g + 1) * (g + 1)) + Fintype.card φ * (g + 1) +
          S.card + Fintype.card M +
            (Fintype.card M + Fintype.card M * Fintype.card φ + 𝒰.card + 1) := by
          simp [CoeffVar, AuxVar4, Fintype.card_sum, Fintype.card_option, Fintype.card_prod]
          ring
      _ ≤ _ := hN1
  · exact (hPolyBound26 _ Unit (3 * (g + 2) ^ 2) (G^[40] g) _ 0).1 hN2
      (auxPolynomial_bounded hPolyBound26 g numer6 map_u_eq_swapped_level haBounded hbBounded r)
  · intro b hb
    exact ⟨.inr (.inr (.inr ⟨b, hb⟩)), rfl⟩
  · have hcj : ∀ j, ht (c j) ≤ H := by
      rintro (selectedCoordinates | p | p | s)
      · exact (coeff_ht_le_height P₀ _ _).trans hHeight
      · exact hHtLe4 _ _ _
      · exact hHeightBound32 _ _
      · exact (hS s.1 s.2).2
    have hCoeffVarCard : Fintype.card (CoeffVar g φ {c // c ∈ S}) ≤ G^[40] g := by
      calc Fintype.card (CoeffVar g φ {c // c ∈ S})
          = (g + 1) * (g + 1) + Fintype.card φ * ((g + 1) * (g + 1)) + Fintype.card φ * (g + 1) +
            S.card := by
            simp [CoeffVar, Fintype.card_sum, Fintype.card_prod]
            ring
        _ ≤ _ := hPowAux
    calc ∑ j, ht (c j) ≤ ∑ _j : CoeffVar g φ {c // c ∈ S}, (1 + H) :=
          Finset.sum_le_sum fun j _ => by linarith [hcj j]
      _ = (Fintype.card (CoeffVar g φ {c // c ∈ S}) : ℝ) * (1 + H) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (G^[40] g : ℝ) * (1 + H) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hCoeffVarCard) (by linarith)
  · refine (Finset.card_union_le _ _).trans (le_trans
      (add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp)))
      hNFourth)
  · intro h hh
    simp only [𝒲, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hh
    rcases hh with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact ⟨((total_degree_map_le6 _ _).trans (haBounded u).1).trans hPowerBound,
        by rw [hEvalExtension]; exact hane u⟩
    · exact ⟨((total_degree_map_le6 _ _).trans (hbBounded u).1).trans hPowerBound,
        by rw [hEvalExtension]; exact hbNeZero u⟩
  · intro O hO
    obtain ⟨ht, hy, hD, -⟩ := hGoodOutsideB O hO
    exact ⟨ht, hy, hPhiMem O hO, hD⟩
  · intro x z hx hz hSpecialization
    have hxg := fun i => hGoodOutsideB (x i) (hx i)
    have hmem : ∀ i, ∀ f ∈ (x i).1,
        P.x (.inr i) f ∈ z.A ∧ z.val (P.x (.inr i) f) = residueValue (x i) f :=
      fun i f hf => by simpa using hz.mem (.inr i) f hf
    have hPhiImageMem : ∀ p : M × φ, P.x (.inr p.1) (Φ p.2) ∈ z.A :=
      fun p => (hmem p.1 (Φ p.2) (hPhiMem _ (hx p.1) p.2)).1
    have hPhiValuesEq : (fun p : M × φ => z.val (P.x (.inr p.1) (Φ p.2))) =
        fun p : M × φ => residueValue (x p.1) (Φ p.2) :=
      funext fun p => (hmem p.1 (Φ p.2) (hPhiMem _ (hx p.1) p.2)).2
    have hFirstEvalMemAndVal : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (numer6 u) ∈ z.A ∧
        z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (numer6 u)) =
          aeval (fun p : M × φ => residueValue (x p.1) (Φ p.2)) (numer6 u) := by
      intro u; rw [← hPhiValuesEq]; exact int_mv_aeval_mem_and_val z _ hPhiImageMem (numer6 u)
    have hSecondEvalMemAndVal : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (map_u_eq_swapped_level u) ∈ z.A ∧
        z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (map_u_eq_swapped_level u)) =
          aeval (fun p : M × φ => residueValue (x p.1) (Φ p.2)) (map_u_eq_swapped_level u) := by
      intro u; rw [← hPhiValuesEq]; exact int_mv_aeval_mem_and_val z _ hPhiImageMem (map_u_eq_swapped_level u)
    have hFirstEvalNe : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => residueValue (x p.1) (Φ p.2)) (numer6 u) ≠ 0 := by
      intro u
      have := hSpecialization _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
      rwa [hEvalBase3] at this
    have hSecondEvalNe : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => residueValue (x p.1) (Φ p.2)) (map_u_eq_swapped_level u) ≠ 0 := by
      intro u
      have := hSpecialization _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
      rwa [hEvalBase3] at this
    have huMem21 : ∀ u : {u // u ∈ 𝒰}, (u : P.L) ∈ z.A ∧
        z.val (u : P.L) * z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (map_u_eq_swapped_level u)) =
          z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (numer6 u)) := by
      intro u
      have hEvalNe60 : z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (map_u_eq_swapped_level u)) ≠ 0 := by
        rw [(hSecondEvalMemAndVal u).2]; exact hSecondEvalNe u
      have hinv := hz.inv _ (hSecondEvalMemAndVal u).1 hEvalNe60
      have hu : (u : P.L) = (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (map_u_eq_swapped_level u))⁻¹ *
          aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (numer6 u) := by
        rw [← hab u, inv_mul_cancel_left₀ (hbNeZero u)]
      have huMem21 : (u : P.L) ∈ z.A := by rw [hu]; exact z.A.mul_mem hinv (hFirstEvalMemAndVal u).1
      refine ⟨huMem21, ?_⟩
      rw [← val_mul13 z huMem21 (hSecondEvalMemAndVal u).1, mul_comm, hab u]
    let W : M ⊕ AuxVar4 M φ {u // u ∈ 𝒰} → P.L := auxAssignment2 (fun i => P.x (.inr i) t)
      (fun i => P.x (.inr i) y) (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) fun u => (u : P.L)
    have hWMem : ∀ l, W l ∈ z.A := by
      rintro (i | _ | i | p | u)
      · exact (hmem i t (hxg i).1).1
      · exact z.A.zero_mem
      · exact (hmem i y (hxg i).2.1).1
      · exact hPhiImageMem p
      · exact (huMem21 u).1
    have hPdW : ∀ s t', P.pd (.inr s) (W (.inl t')) = if s = t' then 1 else 0 := by
      intro s t'
      simp only [W, auxAssignment2, P.pdOnVars, hDNe, map_one, Sum.inr.injEq]
    have heq : ∀ r, aeval (Sum.elim (fun j => algebraMap F P.L (c j)) W)
        (auxPolynomial (S := {c // c ∈ S}) g numer6 map_u_eq_swapped_level r) = 0 := by
      rintro (_ | i | ⟨i, f⟩ | u)
      · simp [auxPolynomial, W, auxAssignment2]
      · refine (?_ : _ = P.x (.inr i) (P₀.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y)).trans
          (by rw [hCurve.root, map_zero])
        rw [← sum_bivariate_coeff_eq_eval P₀ g hDegree t y]
        simp [auxPolynomial, W, auxAssignment2, c, coeffAssignment, map_sum, map_mul, map_pow, AlgHom.commutes]
      · have hK : (∑ b : Fin (g + 1), algebraMap F K ((repPoly f).coeff b) * t ^ (b : ℕ)) * Φ f -
            ∑ selectedCoordinates : Fin (g + 1) × Fin (g + 1), algebraMap F K (((Af f).coeff selectedCoordinates.1).coeff selectedCoordinates.2) *
              t ^ (selectedCoordinates.2 : ℕ) * y ^ (selectedCoordinates.1 : ℕ) = 0 := by
          rw [aeval_eq_coeff_sum_symm (repPoly f) g (hBDegree f) t, sum_bivariate_coeff_eq_eval (Af f) g (hADegree f) t y, hEvalRelation f,
            sub_self]
        have := congrArg (P.x (.inr i)) hK
        simp only [map_sub, map_mul, map_sum, map_pow, AlgHom.commutes, map_zero] at this
        rw [← this]
        simp [auxPolynomial, W, auxAssignment2, c, coeffAssignment]
      · have := hab u
        simp [auxPolynomial, W, auxAssignment2, MvPolynomial.aeval_rename, Function.comp_def, this]
    have hAssignmentMem : ∀ k, Sum.elim (fun j => algebraMap F P.L (c j)) W k ∈ z.A := by
      rintro (j | l)
      · exact (hz.const _).1
      · exact hWMem l
    have hwv : (fun k => z.val (Sum.elim (fun j => algebraMap F P.L (c j)) W k)) =
        Sum.elim c fun l => z.val (W l) := by
      funext k; rcases k with j | l
      · exact (hz.const _).2
      · rfl
    have hPolynomialEval : ∀ Q : MvPolynomial
        (CoeffVar g φ {c // c ∈ S} ⊕ M ⊕ AuxVar4 M φ {u // u ∈ 𝒰}) ℤ,
        aeval (Sum.elim c fun l => z.val (W l)) Q =
          z.val (aeval (Sum.elim (fun j => algebraMap F P.L (c j)) W) Q) := by
      intro Q; rw [← hwv]; exact (int_mv_aeval_mem_and_val z _ hAssignmentMem Q).2.symm
    have hEvalMatrix : (Matrix.of fun i j => aeval (Sum.elim c fun l => z.val (W l))
        (pderiv (.inr (.inr j)) (auxPolynomial (S := {c // c ∈ S}) g numer6 map_u_eq_swapped_level i))).det ≠ 0 := by
      obtain ⟨d0, hPartialFirst, hPartialSecond, du⟩ := pderiv_auxPolynomial_none (S := {c // c ∈ S}) g numer6 map_u_eq_swapped_level
      refine det_ne_zero_of_rank_triangular _ auxRank (fun r j hjNe8 hrk => ?_) (fun r => ?_)
      · simp only [Matrix.of_apply, pderiv_auxPolynomial_eq_zero g numer6 map_u_eq_swapped_level r j hjNe8 hrk, map_zero]
      · rcases r with _ | i | ⟨i, f⟩ | u
        · simp [Matrix.of_apply, d0]
        · rw [Matrix.of_apply, hPartialFirst, hPolynomialEval]
          have hK := congrArg (P.x (.inr i)) (sum_bivariate_deriv_eq_eval P₀ g hDegree t y)
          rw [← hPLeY] at hK
          have e : MvPolynomial.aeval (Sum.elim (fun j => algebraMap F P.L (c j)) W)
              (∑ selectedCoordinates : Fin (g + 1) × Fin (g + 1), MvPolynomial.X (.inl (.inl selectedCoordinates)) *
                MvPolynomial.X (.inr (.inl i)) ^ (selectedCoordinates.2 : ℕ) *
                (((selectedCoordinates.1 : ℕ) : MvPolynomial
                  (CoeffVar g φ {c // c ∈ S} ⊕ M ⊕ AuxVar4 M φ {u // u ∈ 𝒰}) ℤ) *
                  MvPolynomial.X (.inr (.inr (some (.inl i)))) ^ ((selectedCoordinates.1 : ℕ) - 1))) =
                P.x (.inr i) derivEval := by
            rw [← hK]
            simp [W, auxAssignment2, c, coeffAssignment, map_sum, map_mul, map_pow, AlgHom.commutes]
          rw [e, (hmem i derivEval (hEvalEvalMem _ (hxg i).1 (hxg i).2.1 _ hDerivDegree)).2]
          exact (hxg i).2.2.2.1
        · rw [Matrix.of_apply, hPartialSecond, hPolynomialEval]
          have e : MvPolynomial.aeval (Sum.elim (fun j => algebraMap F P.L (c j)) W)
              (∑ b : Fin (g + 1), MvPolynomial.X (.inl (.inr (.inr (.inl (f, b))))) *
                MvPolynomial.X (.inr (.inl i)) ^ (b : ℕ) :
                MvPolynomial (CoeffVar g φ {c // c ∈ S} ⊕ M ⊕ AuxVar4 M φ {u // u ∈ 𝒰}) ℤ) =
                P.x (.inr i) (Polynomial.aeval t (repPoly f)) := by
            rw [← aeval_eq_coeff_sum_symm (repPoly f) g (hBDegree f) t]
            simp [W, auxAssignment2, c, coeffAssignment, map_sum, map_mul, map_pow, AlgHom.commutes]
          rw [e, (hmem i _ (hEvalMem9 _ (hxg i).1 _ (hBDegree f))).2]
          exact (hxg i).2.2.2.2.1 f
        · rw [Matrix.of_apply, du, hPolynomialEval, MvPolynomial.aeval_rename]
          have e : (Sum.elim (fun j => algebraMap F P.L (c j)) W ∘
              fun p : M × φ => (Sum.inr (Sum.inr (some (Sum.inr (Sum.inl p)))) :
                CoeffVar g φ {c // c ∈ S} ⊕ M ⊕ AuxVar4 M φ {u // u ∈ 𝒰})) =
              fun p : M × φ => P.x (.inr p.1) (Φ p.2) := rfl
          rw [e, (hSecondEvalMemAndVal u).2]
          exact hSecondEvalNe u
    have hAuxEval := specialize_derivations_of_jacobian z (auxPolynomial (S := {c // c ∈ S}) g numer6 map_u_eq_swapped_level) c W
      (fun s => P.pd (.inr s)) (fun j => hz.const _) hWMem (fun s l => hz.bounded_images_form_sublattice _ _ (hWMem l)) hPdW
      heq hEvalMatrix
    refine ⟨fun u hu => ⟨(huMem21 ⟨u, hu⟩).1, fun h0 => ?_⟩, fun l => z.val (W l),
      fun s l => z.val (P.pd (.inr s) (W l)), hAuxEval, fun i => (hmem i t (hxg i).1).2,
      fun u hu => ?_, ?_⟩
    · have := (huMem21 ⟨u, hu⟩).2
      rw [h0, zero_mul, (hFirstEvalMemAndVal ⟨u, hu⟩).2] at this
      exact hFirstEvalNe ⟨u, hu⟩ this.symm
    · simp only [co, hu, ↓reduceDIte]
      exact ⟨rfl, fun s => rfl⟩
    · have ht' : ∀ i, z.val (P.x (.inr i) t) = residueValue (x i) t := fun i => (hmem i t (hxg i).1).2
      have hy' : ∀ i, z.val (P.x (.inr i) y) = residueValue (x i) y := fun i => (hmem i y (hxg i).2.1).2
      have hPhiValue : ∀ p : M × φ, z.val (P.x (.inr p.1) (Φ p.2)) = residueValue (x p.1) (Φ p.2) :=
        fun p => congrFun hPhiValuesEq p
      have hsum : ∑ l, ht (z.val (W l)) = ∑ i, ht (residueValue (x i) t) + (0 + (∑ i, ht (residueValue (x i) y) +
          (∑ p : M × φ, ht (residueValue (x p.1) (Φ p.2)) +
            ∑ u : {u // u ∈ 𝒰}, ht (z.val (u : P.L))))) := by
        simp only [Fintype.sum_sum_type, Fintype.sum_option, W, auxAssignment2, ht', hy', hPhiValue,
          (val_zero_and_one z).1, (ht_zero_and_one).1]
      rw [hsum]
      have hM : Fintype.card M ≤ g := by omega
      have hφ : Fintype.card φ ≤ g := by omega
      have hU : Fintype.card {u // u ∈ 𝒰} ≤ g := by simp; omega
      refine (combined_coordinate_height_le g (G g) H hM hφ hU hH (fun i => ht (residueValue (x i) t))
        (fun i => ht (residueValue (x i) y)) (fun p => ht (residueValue (x p.1) (Φ p.2)))
        (fun u => ht (z.val (u : P.L))) (fun _ => ht_nonneg4 _) (fun _ => ht_nonneg4 _)
        (fun p => ?_) (fun u => ?_)).trans ?_
      · have := (hxg p.1).2.2.2.2.2 p.2
        have e : (1 + H + ht (residueValue (x p.1) t) + ht (residueValue (x p.1) y)) =
            1 + H + (ht (residueValue (x p.1) t) + ht (residueValue (x p.1) y)) := by ring
        rw [e] at this; exact this
      · have hEvalNe60 := hSecondEvalNe u
        have hq : z.val (u : P.L) = aeval (fun p : M × φ => residueValue (x p.1) (Φ p.2)) (numer6 u) *
            (aeval (fun p : M × φ => residueValue (x p.1) (Φ p.2)) (map_u_eq_swapped_level u))⁻¹ := by
          rw [← (hFirstEvalMemAndVal u).2, ← (huMem21 u).2, (hSecondEvalMemAndVal u).2, mul_inv_cancel_right₀ hEvalNe60]
        rw [hq]
        refine (ht_mul_le _ _).trans ?_
        rw [ht_inv2]
        have h1 := hE F (M × φ) g (numer6 u) (fun p : M × φ => residueValue (x p.1) (Φ p.2)) (haBounded u)
        have h2 := hE F (M × φ) g (map_u_eq_swapped_level u) (fun p : M × φ => residueValue (x p.1) (Φ p.2)) (hbBounded u)
        linarith
      · refine mul_le_mul_of_nonneg_right (by exact_mod_cast hNLe) ?_
        have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
          add_nonneg (ht_nonneg4 (residueValue (x i) t)) (ht_nonneg4 (residueValue (x i) y))
        linarith

end ArithmeticResults.Curves2
