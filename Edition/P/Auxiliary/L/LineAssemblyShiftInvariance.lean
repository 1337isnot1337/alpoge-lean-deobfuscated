/- Reading edition
Assembles line data from two inputs and a difference function, shows shift invariance
holds exactly when both inputs agree, and builds a translation-invariant equality test of
bounded size.
-/

module
public import P.Auxiliary.L.LayeredLayoutAndWiringsPart2
public import P.Auxiliary.F.FamilySizeWithAdviceClosure

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.LayeredLineFamily
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
noncomputable section
variable {𝓛 : LayeredLayout}

abbrev LineDelta (𝓛 : LayeredLayout) := BinaryVector 𝓛.T → BinaryVector (𝓛.l + 1) × Fin 𝓛.layoutScale → F

def assembleLine (δ : LineDelta 𝓛) (xl rightPoint : 𝓛.CellAssignment) : BinaryVector 𝓛.T → 𝓛.Place2 → F := fun g p =>
  p.2.elim (fun q => (if (𝓛.ε.symm g).2 0 = 0 then xl else rightPoint) (𝓛.ε ((𝓛.ε.symm g).1, p.1))
    (q, Fin.tail (𝓛.ε.symm g).2)) fun a => δ g (p.1, a)

def cmFieldPropertiesProof (δ : LineDelta 𝓛) (a : BinaryVector 𝓛.T × Fin 𝓛.layoutScale) : LatticeExpression (𝓛.l + 1) :=
  fun j => δ (𝓛.ε ((𝓛.ε.symm a.1).1, j)) ((𝓛.ε.symm a.1).2, a.2)

lemma wireValue_assembleLine (δ : LineDelta 𝓛) (xl rightPoint : 𝓛.CellAssignment) : (fun a => 𝓛.wireValue (assembleLine δ xl rightPoint) (a.1, .inr a.2)) = cmFieldPropertiesProof δ := rfl

lemma half_assembleLine (δ : LineDelta 𝓛) (xl rightPoint : 𝓛.CellAssignment) (s : F) : 𝓛.cellsFromWires s (assembleLine δ xl rightPoint) = if s = 0 then xl else rightPoint := by
  funext g p
  by_cases hs : s = 0 <;> simp [LayeredLayout.cellsFromWires, LayeredLayout.wireValue, assembleLine, hs]

def IsShiftInvariant (x : BinaryVector 𝓛.T → 𝓛.Place2 → F) : Prop :=
  ∀ g (p : BinaryVector (𝓛.l + 1) × 𝓛.Cell2), x g (p.1, .inl p.2) = x (g + 𝓛.ε (0, Pi.single 0 1)) (p.1, .inl p.2)

private lemma equivSymm_add_shiftUnit (g : BinaryVector 𝓛.T) :
    𝓛.ε.symm (g + 𝓛.ε (0, Pi.single 0 1)) = 𝓛.ε.symm g + (0, Pi.single 0 1) := by
  simp [map_add]

private lemma tail_add_single_zero {n : ℕ} (j : BinaryVector (n + 1)) : Fin.tail (j + Pi.single 0 1) = Fin.tail j := by
  funext i; simp [Fin.tail, Fin.succ_ne_zero]

lemma shiftInvariant_assembleLine_iff (δ : LineDelta 𝓛) (xl rightPoint : 𝓛.CellAssignment) : IsShiftInvariant (assembleLine δ xl rightPoint) ↔ xl = rightPoint := by
  constructor
  · intro h
    funext G k
    have := h (𝓛.ε ((𝓛.ε.symm G).1, Fin.cons 0 k.2)) ((𝓛.ε.symm G).2, k.1)
    simp only [assembleLine, equivSymm_add_shiftUnit, Sum.elim_inl, AddEquiv.symm_apply_apply] at this
    simpa [Prod.ext_iff, tail_add_single_zero] using this
  · rintro rfl g p
    simp [assembleLine, equivSymm_add_shiftUnit, tail_add_single_zero]

lemma sizeBound_shiftInvariant : @hasTranslationInvariantSize Val.empty2 _ _ (card 𝓛.Place2) fun x : BinaryVector 𝓛.T → 𝓛.Place2 → F => indicator2 (IsShiftInvariant x) := by
  let _ : Val := Val.empty2
  have h := translated_product_of_local (T := 𝓛.T) (ι := 𝓛.Place2) <| indicator_forall (J := BinaryVector (𝓛.l + 1) × 𝓛.Cell2) fun p =>
    atom_relation (f := fun y : BinaryVector 𝓛.T × 𝓛.Place2 → F => y (0, (p.1, .inl p.2)))
      (g := fun y => y (𝓛.ε (0, Pi.single 0 1), (p.1, .inl p.2))) (k := fun y => y (0, (p.1, .inl p.2)))
      (DependsOnOneCoord.coord3 _) (DependsOnOneCoord.coord3 _) (DependsOnOneCoord.coord3 _) fun a b _ => a = b
  refine translated_mono_congr h ?_ fun x => ?_
  · simp only [LayeredLayout.Place2, Fintype.card_prod, Fintype.card_sum, mul_one]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  · rw [prod_boolIndicator]; exact bool_indicator_congr (by simp [IsShiftInvariant])

lemma scaled_translationSize {T s h₀ : ℕ} {ι : Type} {Θ : (BinaryVector T → ι → F) → LaurentPoly} (H : @hasTranslationInvariantSize Val.empty2 _ _ s Θ) :
    @hasTranslationInvariantSize Val.empty2 _ _ (h₀ + s) fun x => 2 ^ (h₀ * 2 ^ T) * Θ x := by
  let _ : Val := Val.empty2
  have h := translated_sum_aux (B := Fin h₀) (translated_comp_coordwise (f := fun (z : ι ⊕ Fin h₀ → F) i => z (.inl i)) H fun _ => DependsOnOneCoord.coord3 _)
  refine translated_mono_congr h (by simp) fun x => ?_
  simp only [Sum.elim_inl, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]
  push_cast; rw [← pow_mul]

lemma exists_uniform_diagonal_perturbation {I : Type} {s α h₀ y : ℕ} {Ψ : I → (BinaryVector 𝓛.T → 𝓛.Place2 → F) → ℤ}
    (H : @hasFamilySizeWithAdvice Val.empty2 _ _ _ s α fun i x => (Ψ i x : LaurentPoly)) (hα : α ≤ 2 ^ (𝓛.l + 1) * 𝓛.layoutScale)
    (hy : 10 * (h₀ + card 𝓛.Place2 + s) + 𝓛.T + 1 ≤ y) :
    ∃ U : (BinaryVector 𝓛.T → 𝓛.Place2 → F) → LaurentPoly, @hasTranslationInvariantSize Val.empty2 _ _ y U ∧ ∀ i, ∃ δ : LineDelta 𝓛, ∀ xl rightPoint, U (assembleLine δ xl rightPoint) =
      ((2 ^ (h₀ * 2 ^ 𝓛.T) * indicator2 (xl = rightPoint) + Ψ i (assembleLine δ xl rightPoint) : ℤ) : LaurentPoly) := by
  let _ : Val := Val.empty2
  obtain ⟨D, _, Θ, d, hD, hΘ, hd⟩ := H
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (β := BinaryVector (𝓛.l + 1) × Fin 𝓛.layoutScale)
    (hD.trans (by simpa using hα))
  let f : (𝓛.Place2 → F) → D ⊕ 𝓛.Place2 → F := fun z => Sum.elim (fun a => z ((e a).1, .inr (e a).2)) z
  have hf : ∀ j, DependsOnOneCoord (f · j) := by rintro (a | p) <;> exact DependsOnOneCoord.coord3 _
  refine ⟨_, translated_mono_congr (translated_add (scaled_translationSize (h₀ := h₀) sizeBound_shiftInvariant) (translated_comp_coordwise hΘ hf)) hy fun _ => rfl, fun i => ?_⟩
  refine ⟨fun g => Function.extend e (d i g) 0, fun xl rightPoint => ?_⟩
  have hFunEq : (fun g => f (assembleLine (fun g => Function.extend e (d i g) 0) xl rightPoint g)) =
      fun g => Sum.elim (d i g) (assembleLine (fun g => Function.extend e (d i g) 0) xl rightPoint g) := by
    funext g a; rcases a with a | p
    · simp [f, assembleLine, e.injective.extend_apply]
    · rfl
  simp only [hFunEq, hd, bool_indicator_congr (shiftInvariant_assembleLine_iff _ xl rightPoint)]
  by_cases h : xl = rightPoint <;> simp [h]

end
end AuxiliaryTheory.SignedSumProduct.LayeredLineFamily
