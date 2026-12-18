/- Reading edition
Defines a truncated affine chart predicate for scale-invariant polynomial zero sets over
an algebraic number, proves its computable definability and homogeneous-component
vanishing, and derives the target property from hyperbolicity at fixed and arbitrary
conjugate roots.
-/

import P.Arithmetic.D.DefinableCongruenceAndGaloisHelpers

noncomputable section

namespace ArithmeticCore.SearchHeights2.ChartHeightReduction2

open MvPolynomial V.SchemeSetting2

abbrev QueryData : Type := (ℕ × SignedPolynomialCode × List SignedPolynomialCode × List SignedPolynomialCode) × ℕ

def trunc (N : ℕ) (x : ℕ → ℂ) (i : ℕ) : ℂ := if i < N + 1 then x i else 0

def AdmissibleCondition2 (a : QueryData) (x : ℕ → ℂ) : Prop :=
  (a.1.2.1.val fun _ => x 0) = 0 ∧ (∀ c ∈ a.1.2.2.1, c.val (trunc a.1.1 x) = 0) ∧
    (∃ c ∈ a.1.2.2.2, c.val (trunc a.1.1 x) ≠ 0) ∧ x (a.2 + 1) = 1

theorem definable_cone_chart_rel (hDL : DiophantineRelationClosure) (hDefinable11 : DefinableFunctionClosure) : IsDiophantineRel AdmissibleCondition2 := by
  have hb : ComputablePred fun p : (QueryData × SignedPolynomialCode) × ℕ => p.2 < p.1.1.1.1 + 1 :=
    computablePred_lt Computable.snd
      (Computable.succ.comp (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))))
  have hTrunc3 : HasDefinableGraph fun (p : (QueryData × SignedPolynomialCode) × ℕ) x => trunc p.1.1.1.1 x p.2 :=
    definable_fun_congr (hDefinable11.ite hb (hDefinable11.var Computable.snd) (hDefinable11.int (f := fun _ => (0 : ℤ)) (Computable.const 0)))
      fun p x => by simp [trunc]
  have hInterpVal : HasDefinableGraph fun (q : QueryData × SignedPolynomialCode) x => q.2.val (trunc q.1.1.1 x) :=
    definable_fun_congr (hDefinable11.val (c := Prod.snd) Computable.snd hTrunc3) fun q x => rfl
  have h0 := hDefinable11.eq hInterpVal (hDefinable11.int (f := fun _ => (0 : ℤ)) (Computable.const 0))
  have hG : IsDiophantineRel fun (a : QueryData) x => ∀ c ∈ a.1.2.2.1, c.val (trunc a.1.1 x) = 0 :=
    definable_congr2 (hDL.all h0.1 (l := fun a : QueryData => a.1.2.2.1)
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))) fun a x => by simp
  have hH : IsDiophantineRel fun (a : QueryData) x => ∃ c ∈ a.1.2.2.2, c.val (trunc a.1.1 x) ≠ 0 :=
    definable_congr2 (hDL.any h0.2 (l := fun a : QueryData => a.1.2.2.2)
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))) fun a x => by simp
  have hw : IsDiophantineRel fun (a : QueryData) x => (a.1.2.1.val fun _ => x 0) = 0 :=
    definable_congr2 (hDefinable11.eq (hDefinable11.val (c := fun a : QueryData => a.1.2.1)
      (Computable.fst.comp (Computable.snd.comp Computable.fst))
      (hDefinable11.var (f := fun _ : QueryData × ℕ => 0) (Computable.const 0)))
      (hDefinable11.int (f := fun _ : QueryData => (0 : ℤ)) (Computable.const 0))).1 fun a x => by simp
  have h1 : IsDiophantineRel fun (a : QueryData) x => x (a.2 + 1) = 1 :=
    definable_congr2 (hDefinable11.eq (hDefinable11.var (f := fun a : QueryData => a.2 + 1) (Computable.succ.comp Computable.snd))
      (hDefinable11.int (f := fun _ : QueryData => (1 : ℤ)) (Computable.const 1))).1 fun a x => by simp
  exact definable_congr2 (hDL.and hw (hDL.and hG (hDL.and hH h1))) fun a x => Iff.rfl

variable {N : ℕ} {w : SignedPolynomialCode} {G H : List SignedPolynomialCode} {θ : ℂ}

theorem trunc_eq_prepend_fin {x : ℕ → ℂ} : trunc N x = point2 (x 0) (fun j : Fin N => x (j + 1)) := by
  funext i
  cases i with
  | zero => simp [trunc]
  | succ j =>
    rw [prepend_fin_succ, trunc]
    by_cases h : j < N
    · simp [h]
    · simp [h]

def polyOverAdjoin (θ : ℂ) (N : ℕ) (c : SignedPolynomialCode) : MvPolynomial (Fin N) (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) :=
  c.val (point2 (C (IntermediateField.AdjoinSimple.gen ℚ θ)) X)

theorem aeval_polyOverAdjoin (c : SignedPolynomialCode) (z : Fin N → ℂ) : aeval z (polyOverAdjoin θ N c) = c.val (point2 θ z) := by
  have h := ringHom_map_val3 (aeval z).toRingHom (point2 (C (IntermediateField.AdjoinSimple.gen ℚ θ)) X) c
  have e : (aeval z).toRingHom ∘ point2 (C (IntermediateField.AdjoinSimple.gen ℚ θ)) X = point2 θ z := by
    funext i
    rw [Function.comp_apply, map_prepend_fin _ (map_zero _)]
    congr 1
    · simp
    · funext j; simp
  rw [polyOverAdjoin, ← e, ← h]
  rfl

theorem val_eq_sum_homogeneousComponents (c : SignedPolynomialCode) (z : Fin N → ℂ) : c.val (point2 θ z) =
    ∑ a ∈ Finset.range ((polyOverAdjoin θ N c).totalDegree + 1), aeval z (homogeneousComponent a (polyOverAdjoin θ N c)) := by
  rw [← aeval_polyOverAdjoin, ← map_sum, sum_homogeneousComponent]

theorem homogeneous_part_vanishes_on_cone (hG : ∀ c : ℂ, ∀ y ∈ commonZerosAtParameter θ N G, c • y ∈ commonZerosAtParameter θ N G) {c : SignedPolynomialCode} (hc : c ∈ G)
    {z : Fin N → ℂ} (hz : z ∈ commonZerosAtParameter θ N G) (a : ℕ) : aeval z (homogeneousComponent a (polyOverAdjoin θ N c)) = 0 :=
  aeval_homogeneousComponent_eq_zero (fun s => by rw [aeval_polyOverAdjoin]; exact hG s z hz c hc) a

theorem hyperbolic_chart_witness_at_root (hGeneral3 : GeneralCaseTransfer) (hPG : HyperbolicGeneralCase)
    (hw : Irreducible (w.val fun _ => (Polynomial.X : Polynomial ℚ))) (hθ : w.val (fun _ => θ) = 0)
    (hG : ∀ c : ℂ, ∀ y ∈ commonZerosAtParameter θ N G, c • y ∈ commonZerosAtParameter θ N G)
    (hH : ∀ c : ℂ, ∀ y ∈ commonZerosAtParameter θ N H, c • y ∈ commonZerosAtParameter θ N H)
    (hyp : Hyperbolic2.importedHyperbolicModulo (commonZerosAtParameter θ N G \ {0}) (commonZerosAtParameter θ N H)) {b : ℕ} (hb : b < N)
    {x : ℕ → ℂ} (hx : AdmissibleCondition2 ((N, w, G, H), b) x) (hx0 : x 0 = θ) : ImportedGeneralCase (prefixField (N + 1) x) := by
  set y : Fin N → ℂ := fun j => x (j + 1) with hy
  have hTrunc3 : trunc N x = point2 θ y := by rw [trunc_eq_prepend_fin, hx0]
  obtain ⟨-, hPairMem, ⟨c, hcHAux, hCoeff⟩, hxb⟩ := hx
  dsimp only at hPairMem hCoeff hcHAux
  rw [hTrunc3] at hPairMem hCoeff
  have hint : IsIntegral ℚ θ :=
    (show IsAlgebraic ℚ θ from ⟨_, hw.ne_zero, by rw [aeval_const_poly_code]; exact hθ⟩).isIntegral
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) :=
    IntermediateField.adjoin.finiteDimensional hint
  have : NumberField (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) := ⟨⟩
  have hyZeros : y ∈ commonZerosAtParameter θ N G := hPairMem
  obtain ⟨e, he⟩ : ∃ e, aeval y (homogeneousComponent e (polyOverAdjoin θ N c)) ≠ 0 := by
    by_contra hNonzero
    push Not at hNonzero
    exact hCoeff (by rw [val_eq_sum_homogeneousComponents]; exact Finset.sum_eq_zero fun a _ => hNonzero a)
  have hgen := hPG (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) N (commonZerosAtParameter θ N G \ {0}) (commonZerosAtParameter θ N H) y ⟨b, hb⟩ e
    (homogeneousComponent e (polyOverAdjoin θ N c)) hyp hxb (fun z hzMem hz => ⟨fun c' hc' => by
      show c'.val (point2 θ z) = 0
      rw [val_eq_sum_homogeneousComponents]
      exact Finset.sum_eq_zero fun a _ =>
        hz a _ (homogeneousComponent_isHomogeneous a _) (homogeneous_part_vanishes_on_cone hG hc' hyZeros a), hzMem⟩)
    (homogeneousComponent_isHomogeneous e _) (fun z hz => homogeneous_part_vanishes_on_cone hH hcHAux hz e) he
  have hImageEq : x '' Set.Iio (N + 1) = {θ} ∪ Set.range y := by
    ext z
    constructor
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => exact Or.inl hx0
      | succ j => exact Or.inr ⟨⟨j, by have := Set.mem_Iio.mp hi; omega⟩, rfl⟩
    · rintro (h | ⟨j, rfl⟩)
      · exact ⟨0, Set.mem_Iio.mpr (Nat.succ_pos N), hx0.trans (Set.mem_singleton_iff.mp h).symm⟩
      · exact ⟨j + 1, Set.mem_Iio.mpr (by omega), rfl⟩
  have e1 : (IntermediateField.adjoin (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) (Set.range y)).restrictScalars ℚ =
      prefixField (N + 1) x := by
    rw [IntermediateField.adjoin_adjoin_left, prefixField, hImageEq]
  exact hGeneral3.2 _ _ (IntermediateField.equivOfEq e1).toRingEquiv hgen

theorem hyperbolic_chart_witness_any_root (hGeneral3 : GeneralCaseTransfer) (hPG : HyperbolicGeneralCase) (hDL : DiophantineRelationClosure) (hDefinable11 : DefinableFunctionClosure)
    (hw : Irreducible (w.val fun _ => (Polynomial.X : Polynomial ℚ))) (hθ : w.val (fun _ => θ) = 0)
    (hG : ∀ c : ℂ, ∀ y ∈ commonZerosAtParameter θ N G, c • y ∈ commonZerosAtParameter θ N G)
    (hH : ∀ c : ℂ, ∀ y ∈ commonZerosAtParameter θ N H, c • y ∈ commonZerosAtParameter θ N H)
    (hyp : Hyperbolic2.importedHyperbolicModulo (commonZerosAtParameter θ N G \ {0}) (commonZerosAtParameter θ N H)) {b : ℕ} (hb : b < N)
    {x : ℕ → ℂ} (hx : AdmissibleCondition2 ((N, w, G, H), b) x) : ImportedGeneralCase (prefixField (N + 1) x) := by
  obtain ⟨σ, hσ⟩ := exists_ringEquiv_map_root hw (by rw [aeval_const_poly_code]; exact hx.1) (by rw [aeval_const_poly_code]; exact hθ)
  have hx' : AdmissibleCondition2 ((N, w, G, H), b) (σ.toRingHom ∘ x) := (hDL.map (definable_cone_chart_rel hDL hDefinable11)) _ x σ.toRingHom hx
  have key := hyperbolic_chart_witness_at_root hGeneral3 hPG hw hθ hG hH hyp hb hx' (by simp [hσ])
  have e : prefixField (N + 1) (σ.toRingHom ∘ x) = (prefixField (N + 1) x).map σ.toRingHom.toRatAlgHom := by
    simp only [prefixField, IntermediateField.adjoin_map, Set.image_comp]
    rfl
  exact hGeneral3.2 _ _ ((IntermediateField.equivOfEq e).trans
    (IntermediateField.equivMap (prefixField (N + 1) x) σ.toRingHom.toRatAlgHom).symm).toRingEquiv key

end ArithmeticCore.SearchHeights2.ChartHeightReduction2
