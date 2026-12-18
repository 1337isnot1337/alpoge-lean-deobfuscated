/- Reading edition
Proves that the lambda bound and index escape conditions are definable formulas, and packs
stage constraints into a single natural-number code via pairing whose predicate is
uniformly definable.
-/

import P.UniformPoints.A.AdmissibleSetupCollisionAssembly
import P.UniformPoints.D.DefinabilityOfSegmentConditions
import P.UniformPoints.E.EncodedPointCountFormulas
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.ResidueReductionTransfer
open MvPolynomial Complexes.FirstOrder3 SmoothHypersurfaces2.Vojta.Definable2 UniformPoints2.PointCountEncoding
open SmoothHypersurfaces2.Vojta (HasBoundedRationalExpression HasBoundedAlgebraicRelation)
open SmoothHypersurfaces2.Vojta.FormRepresentationCompactness (hNormHeight2 pm)
def BoundedRationalPair {s r : ℕ} (n : ℕ) (y : Fin n → ℂ) (u v : Fin s ⊕ Fin r → ℂ) : Prop :=
  (∃ a : Fin n → ℂ, (∀ l, HasBoundedAlgebraicRelation n y (a l)) ∧ ∀ o, HasBoundedRationalExpression n (Sum.elim a u) (v o) ∧ HasBoundedRationalExpression n (Sum.elim a v) (u o)) ∧ (u = v ∨ ∃ P, IsThetaSystemPolynomial n y P ∧ eval u P = 0 ∧ eval v P ≠ 0)
def HasPointCountObstruction {N s r : ℕ} (n m C : ℕ) (e : ℕ → ℂ) (ξ : Fin N → ℂ) (η : ℕ → Fin s ⊕ Fin r → ℂ) (f : ℕ → Option (Fin r) → ℂ) (i : ℕ) : Prop :=
  ¬ AdmissibleData2 m (pairedSequence2 C e i) ξ (η i) (f i) ∨ (∃ A ≠ 0, IsThetaSystemPolynomial n (pre e n) A ∧ eval (fun l => f i (some l) / f i none) A = 0) ∨ (∃ o, encodedChartWitness n (pre e n) (η i) m (f i o)) ∨
    ∃ j ≤ n, j ≠ i ∧ BoundedRationalPair n (pre e n) (η i) (η j)
section
variable {Γ : EncodedContext} {n m C N s r i : Γ.α → ℕ} {e : Γ.α → ℕ → ℂ} {ξ : ∀ a, Fin (N a) → ℂ} {η : ∀ a, ℕ → Fin (s a) ⊕ Fin (r a) → ℂ} {f : ∀ a, ℕ → Option (Fin (r a)) → ℂ} (K : Complexes.FirstOrder3.GaloisBasis)
include K
theorem isFormula_lambda_bounds {y : ∀ a, Fin (n a) → ℂ} {u v : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ} (hn : bigN Γ n) (hs : bigN Γ s) (hr : bigN Γ r) (hy : Vec2 Γ y) (hu : Vec2 Γ u) (hWitness : Vec2 Γ v) :
    IsFormula Γ fun a => BoundedRationalPair (n a) (y a) (u a) (v a) := by
  have hType := isType_fin K hn
  have ye := scaleChain K (isType_fin K hs) (isType_fin K hr)
  have a1 := isFormula_exists_vector K hType (Φ := fun a c => (∀ l, HasBoundedAlgebraicRelation (n a) (y a) (c l)) ∧ ∀ o, HasBoundedRationalExpression (n a) (Sum.elim c (u a)) (v a o) ∧ HasBoundedRationalExpression (n a) (Sum.elim c (v a)) (u a o)) fun Δ σ μ c hc => by
    have n₁ := is_nat_comp K μ hn
    have t₁ := is_index_comp K μ hType
    have t₂ := is_index_comp K μ ye
    have y₁ := flattenMatrix K μ hy
    have u₁ := flattenMatrix K μ hu
    have v₁ := flattenMatrix K μ hWitness
    have hAnalytic50 := is_formula_forall_bounded_annihilator K t₁ t₁ n₁ y₁ hc
    have hFormula10 := isFormula_forall_rational_expr K (scaleChain K t₁ t₂) t₂ n₁ (is_vector_sum_elim K t₁ hc u₁) v₁
    have hRes := isFormula_forall_rational_expr K (scaleChain K t₁ t₂) t₂ n₁ (is_vector_sum_elim K t₁ hc v₁) u₁
    have b := isFormula_and2 K hAnalytic50 (isFormula_and2 K hFormula10 hRes)
    exact isFormula_congr b fun _ => and_congr_right' forall_and.symm
  have a2 := isFormula_vector_eq K ye hu hWitness
  have a3 := isFormula_exists_square_site K hType ye hn hy (Φ := fun a P => eval (u a) P = 0 ∧ eval (v a) P ≠ 0) fun Δ σ μ P hP => by
    have t₂ := is_index_comp K μ ye
    have u₁ := flattenMatrix K μ hu
    have v₁ := flattenMatrix K μ hWitness
    have b := isFormula_and2 K (is_formula_eq_zero K (isScalar_eval K t₂ hP u₁)) (isFormula_negation K (is_formula_eq_zero K (isScalar_eval K t₂ hP v₁)))
    exact b
  have a := isFormula_and2 K a1 (isFormula_or K a2 a3)
  exact a
theorem admissible_map_vector (he : Vec2 Γ e) (hi : bigN Γ i) : Vec2 Γ fun a => pairedSequence2 (C a) (e a) (i a) :=
  isVector_of_coords2 K (x := fun a => pairedSequence2 (C a) (e a) (i a)) fun Δ σ μ l hl => by
    have l' : bigN Δ fun z => (l z).1 := (isIndex_fin_iff K (n := fun z => C (σ z))).1 hl
    have p := nat_pair_definable K (is_nat_comp K μ hi) l'
    have a := isScalar_apply_comp K μ he p
    exact a
variable (hn : bigN Γ n) (hm : bigN Γ m) (hC : bigN Γ C) (hN : bigN Γ N) (hs : bigN Γ s) (hr : bigN Γ r) (he : Vec2 Γ e) (hξ : Vec2 Γ ξ) (hη : weights5 Γ η) (hf : weights5 Γ f)
include hn hm hC hN hs hr he hξ hη hf
theorem isFormula_index_escape (hi : bigN Γ i) : IsFormula Γ fun a => HasPointCountObstruction (n a) (m a) (C a) (e a) (ξ a) (η a) (f a) (i a) := by
  have t := isType_fin K hn
  have y := prefix_definable K (n := n) he
  have u := isMatrix_row K hη hi
  have g := isMatrix_row K hf hi
  have a0 := isFormula_negation K (point_count_hypotheses_is_formula K hm hC hN hs hr (admissible_map_vector K he hi) hξ u g)
  have a1 := normalized_relation_is_formula K t hn y hr g
  have a2 := exists_coordinate_test_is_formula K t hn y hm hs hr u g
  have a3 := is_formula_exists_nat_le K hn (Φ := fun a j => j ≠ i a ∧ BoundedRationalPair (n a) (pre (e a) (n a)) (η a (i a)) (η a j)) fun Δ σ μ j hj => by
    have i₁ := is_nat_comp K μ hi
    have y₁ := flattenMatrix K μ y
    have u₁ := flattenMatrix K μ u
    have η₁ := isMatrix_comp K μ hη
    have v₁ := isMatrix_row K η₁ hj
    have hAnalytic50 := isFormula_negation K (isFormula_index_eq K hj i₁)
    have hFormula10 := isFormula_lambda_bounds K (is_nat_comp K μ hn) (is_nat_comp K μ hs) (is_nat_comp K μ hr) y₁ u₁ v₁
    have b := isFormula_and2 K hAnalytic50 hFormula10
    exact b
  have a := isFormula_or K a0 (isFormula_or K a1 (isFormula_or K a2 a3))
  exact a
theorem isFormula_all_index_escape : IsFormula Γ fun a => hasObstructionAt (n a) (m a) (C a) (e a) (ξ a) (η a) (f a) := by
  have a := is_formula_exists_nat_le K hn (Φ := fun a i => HasPointCountObstruction (n a) (m a) (C a) (e a) (ξ a) (η a) (f a) i) fun Δ σ μ i hi => by
    have e₁ := flattenMatrix K μ he
    have ξ₁ := flattenMatrix K μ hξ
    have η₁ := isMatrix_comp K μ hη
    have f₁ := isMatrix_comp K μ hf
    have b := isFormula_index_escape K (is_nat_comp K μ hn) (is_nat_comp K μ hm) (is_nat_comp K μ hC) (is_nat_comp K μ hN) (is_nat_comp K μ hs) (is_nat_comp K μ hr) e₁ ξ₁ η₁ f₁ hi
    exact b
  exact a
end
def EncodedPointCountCondition (m C N s r : ℕ) (t : ℕ → ℂ) (n : ℕ) : Prop :=
  hasObstructionAt n m C (decodeBlock 0 t ℕ) (decodeBlock 1 t (Fin N)) (Function.curry (decodeBlock 2 t (ℕ × (Fin s ⊕ Fin r)))) (Function.curry (decodeBlock 3 t (ℕ × Option (Fin r))))
def Sc (c : ℕ) : (ℕ → ℂ) → ℕ → Prop :=
  EncodedPointCountCondition c.unpair.1 c.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.2.unpair.2
theorem stage_code_pair_eq (m C N s r : ℕ) : Sc (m.pair (C.pair (N.pair (s.pair r)))) = EncodedPointCountCondition m C N s r := by
  simp only [Sc, Nat.unpair_pair]
theorem isFormula_stage_constraint (K : GaloisBasis) (Γ : EncodedContext) {n m C N s r : Γ.α → ℕ} (hn : bigN Γ n) (hm : bigN Γ m) (hC : bigN Γ C) (hN : bigN Γ N) (hs : bigN Γ s) (hr : bigN Γ r) :
    IsFormula Γ fun a => EncodedPointCountCondition (m a) (C a) (N a) (s a) (r a) (Γ.arr a) (n a) := by
  have v2 : weights5 Γ fun a => Function.curry (decodeBlock 2 (Γ.arr a) (ℕ × (Fin (s a) ⊕ Fin (r a)))) := decoded_array_definable K Γ 2 fun a => ℕ × (Fin (s a) ⊕ Fin (r a))
  have v3 : weights5 Γ fun a => Function.curry (decodeBlock 3 (Γ.arr a) (ℕ × Option (Fin (r a)))) := decoded_array_definable K Γ 3 fun a => ℕ × Option (Fin (r a))
  have a := isFormula_all_index_escape K hn hm hC hN hs hr (decoded_array_definable K Γ 0 fun _ => ℕ) (decoded_array_definable K Γ 1 fun a => Fin (N a)) v2 v3
  exact a
theorem isFormula_stage_code (K : GaloisBasis) (Γ : EncodedContext) {c n : Γ.α → ℕ} (hc : bigN Γ c) (hn : bigN Γ n) : IsFormula Γ fun a => Sc (c a) (Γ.arr a) (n a) := by
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have hSndPrimrec : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
  have c1 := hNormHeight2 hSndPrimrec hc
  have c2 := hNormHeight2 hSndPrimrec c1
  have hComp := hNormHeight2 hSndPrimrec c2
  have a := isFormula_stage_constraint K Γ hn (hNormHeight2 u1 hc) (hNormHeight2 u1 c1) (hNormHeight2 u1 c2) (hNormHeight2 u1 hComp) (hNormHeight2 hSndPrimrec hComp)
  exact a
theorem stage_formula_of_inputs (log : Complexes.FirstOrder3.JacobianOrPowerRatioBasis) (closure6 : Complexes.FirstOrder3.GaloisBasis) (computable4 : Complexes.FirstOrder3.UniformComputableBound) : UniformPoints2.obstructionCompactness := by
  intro hArg
  obtain ⟨L⟩ := log
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have k : bigN (((top L).finiteIndex fun _ => ℕ).finiteIndex fun _ => ℕ) fun w => w.1.1.1 := ⟨fun e => e.unpair.1.unpair.1, u1.comp u1, fun w => by simp only [Nat.unpair_pair]; rfl⟩
  have f := isFormula_stage_code closure6 _ k (closure6.mor ((top L).finiteIndex fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have g := (closure6.bdd ((top L).finiteIndex fun _ => ℕ) (fun _ => Unit) (closure6.sort_closure_properties _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (closure6.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z b => Sc z.1.1 z.1.2 b) f
  have p : ∀ {v : ℕ → ℕ}, Primrec v → Primrec fun e : ℕ => e.pair (v e) := fun h => Primrec₂.natPair.comp Primrec.id h
  have co : ∀ m C N s r t, ∃ n, EncodedPointCountCondition m C N s r t n := fun m C N s r t => hArg m C N s r _ _ _ _
  obtain ⟨G, c, h⟩ := computable4 L (fun a M => ∃ b ≤ M, Sc a.1 a.2 b) (fun e => e.pair (e.pair (e.pair (e.pair e)))) (p (p (p (p Primrec.id)))) g
    fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, (co _ _ _ _ _ a.2).imp fun b q => ⟨b, le_rfl, q⟩⟩
  refine ⟨G, c, fun σ m C N s r e ξ η v l => ?_⟩
  have l' : m + C + N + s + r ≤ σ := l
  obtain ⟨W, hW0, hW1, hW2, hWRest⟩ : ∃ W : ℕ → ℕ → ℂ, W 0 = Function.extend NatCoded.cd e 0 ∧ W 1 = Function.extend NatCoded.cd ξ 0 ∧ W 2 = Function.extend NatCoded.cd (Function.uncurry η) 0 ∧
      W 3 = Function.extend NatCoded.cd (Function.uncurry v) 0 :=
    ⟨fun j => [Function.extend NatCoded.cd e 0, Function.extend NatCoded.cd ξ 0, Function.extend NatCoded.cd (Function.uncurry η) 0, Function.extend NatCoded.cd (Function.uncurry v) 0].getD j 0,
      rfl, rfl, rfl, rfl⟩
  obtain ⟨b, lb, q⟩ := h σ (m.pair (C.pair (N.pair (s.pair r))), fun n => W n.unpair.1 n.unpair.2)
    (pm (by omega) (pm (by omega) (pm (by omega) (pm (by omega) (by omega)))))
  have q' : Sc (m.pair (C.pair (N.pair (s.pair r)))) (fun n => W n.unpair.1 n.unpair.2) b := q
  rw [stage_code_pair_eq, EncodedPointCountCondition, decode_extended_array W 0 e hW0, decode_extended_array W 1 ξ hW1, decode_extended_array W 2 _ hW2, decode_extended_array W 3 _ hWRest, Function.curry_uncurry, Function.curry_uncurry] at q'
  exact ⟨b, lb, q'⟩
end UniformPoints2.ResidueReductionTransfer
