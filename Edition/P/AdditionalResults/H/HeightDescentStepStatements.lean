/- Reading edition
States the bounded algebraicity, valuation, height comparison and Galois-shift inputs for
a height descent, and assembles them into the claim that no admissible configuration
survives at a very large level.
-/

import P.AdditionalResults.U.UniformSmallHeightCountStatements
import P.AdditionalResults.U.UniformityFromHeightMatrixEstimates
import P.AdditionalResults.S.SmallPointFailureToLimitModel
import P.AdditionalResults.E.EffectiveAlgebraicAndHeightConditions
import P.AdditionalResults.D.DefinableFamiliesAndAlgebraicHeightStatements
set_option autoImplicit false

namespace ValuationHeights3
open MvPolynomial IntermediateField BoundContext ArithmeticBackground Matrix DerivationHeights SupplementaryConsequences ArithmeticCore.V.Vojta NumberField
open Fintype (card)
open Module (finrank)
noncomputable section
def W (g : ℕ) : ℕ := slotDegree (T 9 g) 1

section
variable (k : Type) {L τ κ : Type} [Field k] [Field L] [Algebra k L] (g : ℕ)
def HasBoundedAlgebraicRelation4 (y : τ → L) (a : L) : Prop := ∃ P : MvPolynomial (Option τ) k, P ≠ 0 ∧ P.totalDegree ≤ g ∧ aeval (fun o => o.elim a y) P = 0
def BoundedDegreeRational (w : κ → L) (a : L) : Prop := ∃ p q : MvPolynomial κ k, p.totalDegree ≤ g ∧ q.totalDegree ≤ g ∧ aeval w q ≠ 0 ∧
  aeval w q * a = aeval w p
def ModPReduction [Fintype τ] [Fintype κ] (y : τ → L) (w : κ → L) : Prop := AlgebraicIndependent k y ∧ card τ + card κ ≤ g ∧ ∀ l, HasBoundedAlgebraicRelation4 k g y (w l)
end
def ForAllReductionSetups (P : ∀ (k L τ κ : Type) [Field k] [Field L] [Algebra k L] [Fintype κ], ℕ → (τ → L) → (κ → L) → Prop) : Prop :=
  ∀ (k L τ κ : Type) [Field k] [CharZero k] [Field L] [Algebra k L] [Fintype τ] [Fintype κ] g y w, ModPReduction k g y w → P k L τ κ g y w
def AlgebraicDependenceBound4 : Prop := ForAllReductionSetups fun k L _ κ _ _ _ _ g y w => (∀ (P : Polynomial (MvPolynomial κ k)) (a : L), P.natDegree ≤ g →
  (∀ i, (P.coeff i).totalDegree ≤ g) → P.map (aeval w).toRingHom ≠ 0 → P.eval₂ (aeval w).toRingHom a = 0 → HasBoundedAlgebraicRelation4 k (T 8 g) y a) ∧
  (¬ AlgebraicIndependent k w → ∃ P : MvPolynomial κ k, P ≠ 0 ∧ P.totalDegree ≤ T 8 g ∧ aeval w P = 0)
def EquationHeightBound : Prop := ForAllReductionSetups fun k _ _ κ _ _ _ _ g _ w => ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (z : κ → Ω),
  (∀ P ∈ defectIdeal k w, P.totalDegree ≤ T 20 g → aeval z P = 0) → defectIdeal k w ≤ defectIdeal k z
def NullstellensatzBound : Prop := ForAllReductionSetups fun k L _ κ _ _ _ _ g _ w => ∀ S : Finset κ, (∀ O : ValuationSubring L, Over k O → (∀ l, w l ∈ O) →
  ∃ l ∈ S, O.valuation (w l) = 1) → ∃ Q : κ → MvPolynomial κ k, (∀ l, (Q l).totalDegree ≤ T 30 g) ∧ ∑ l ∈ S, w l * aeval w (Q l) = 1
def AdjoinElementBoundedFraction : Prop := ForAllReductionSetups fun k L _ _ _ _ _ _ g y w => Set.range y ⊆ Set.range w → ∀ a : L, a ∈ adjoin k (Set.range w) → HasBoundedAlgebraicRelation4 k g y a →
  BoundedDegreeRational k (T 20 g) w a
def ShiftAutomorphismNonzeroMinor : Prop := ∀ (Ω L τ ι ι' : Type) [Field Ω] [CharZero Ω] [Field L] [IsAlgClosed L] [Algebra Ω L] [Finite τ] [Fintype ι] (y : τ → L)
  (v : ι' → ι → L), IsTranscendenceBasis Ω y → ∃ (r : ℕ) (σ : Fin r → L ≃ₐ[Ω] L) (α : Fin r → ι') (c : Fin r ↪ ι),
    (∀ j t, ∃ n : ℤ, n.natAbs ≤ card ι ∧ σ j (y t) = y t + n) ∧ (of fun j j' => σ j (v (α j) (c j'))).det ≠ 0 ∧
    ∀ i ∉ Set.range c, ∃ u : ι → Ω, u i = 1 ∧ (∀ i' ∉ Set.range c, i' ≠ i → u i' = 0) ∧ ∀ a, ∑ l, u l • v a l = 0
def SmallDegreeKernelVector : Prop := ∀ (k Ω L β τ τ' ι ι' V : Type) [Field k] [CharZero k] [Field Ω] [Field L] [Algebra k Ω] [Algebra Ω L] [Algebra k L]
  [IsScalarTower k Ω L] [Fintype β] [Fintype τ] [Fintype τ'] [Fintype ι] [AddCommGroup V] [Module Ω V] (g : ℕ) (b : β → Ω) (S : τ → β)
  (y : τ' → L) (v : ι' → ι → L) (φ : (ι → Ω) →ₗ[Ω] V), adjoin k (Set.range b) = ⊤ → ModPReduction k g (b ∘ S) b →
  (∀ a, ModPReduction k g (Sum.elim (algebraMap Ω L ∘ b ∘ S) y) (v a)) → (∃ u, φ u ≠ 0 ∧ ∀ a, ∑ l, u l • v a l = 0) →
    ∃ u, φ u ≠ 0 ∧ (∀ a, ∑ l, u l • v a l = 0) ∧ ∀ l, ∃ p : MvPolynomial β k, p.totalDegree ≤ T 50 g ∧ u l = aeval b p

def IsSplitGadget (k : Type) {L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ} (g : ℕ) (y z : Fin n → L) : Prop :=
  ∀ j, z j ≠ 0 ∧ HasBoundedAlgebraicRelation4 k g (fun i : Set.Iio j => y i) (y j - z j)
abbrev Frame2 (k : Type) [Field k] (n : ℕ) := Fin n → MvPolynomial (Fin n) k
def JacobianFrameCover : Prop := ForAllDualDerivations fun k L _ _ _ n D y => ∀ g z, IsSplitGadget k g y z → ∃ U : Finset (Frame2 k (n + 1)), U.card ≤ g ^ (n + 1) ∧
  (∀ u ∈ U, logJacobianDet2 D (fun i => aeval y (u i)) ≠ 0 ∧ ∀ i, (u i).totalDegree ≤ g) ∧ ∀ O : ValuationSubring L, Over k O →
    ∃ u ∈ U, 1 ≤ O.valuation (∏ j, z j) * O.valuation (logJacobianDet2 D fun i => aeval y (u i))
def LocalLogApproximationAndSeparation : Prop := ForAllDualDerivations fun k L _ _ _ n D y => ∀ (g : ℕ) (A : Finset L), ModPReduction k g y (fun a : A => a.1) → ∃ U : Finset (Frame2 k (n + 1)),
  U.card ≤ T (50 * g) g ∧ (∀ u ∈ U, logJacobianDet2 D (fun i => aeval y (u i)) ≠ 0 ∧ ∀ i, (u i).totalDegree ≤ T (50 * g) g) ∧
  ∀ O : ValuationSubring L, Over k O → (∃ a ∈ A, a ≠ 0 ∧ O.valuation a ≠ 1) → ∃ u ∈ U, ∀ γ ∈ A, ∀ (e l : ℕ) (s : Fin l → L), 0 < e →
    (∀ i, s i ∈ A) → weightedSimplex D γ e (maxValuation2 · s) → O.valuation γ ^ e < O.valuation (logJacobianDet2 D fun i => aeval y (u i)) ^ e * maxValuation2 O s
def CommonDenominatorBound3 : Prop := ForAllDualDerivations fun k L _ _ _ _ D y => ∀ (κ : Type) [Fintype κ] (g l : ℕ) (w : κ → L) (s : Fin l → L), ModPReduction k g y w → ModPReduction k g y s →
  Set.range y ⊆ Set.range w → ∃ q : MvPolynomial κ k, q.totalDegree ≤ T 30 g ∧ aeval w q ≠ 0 ∧ ∀ γ ∈ adjoin k (Set.range w), ∀ e, 0 < e →
    weightedSimplex D γ e (maxValuation2 · s) → ∃ p : MvPolynomial κ k, p.totalDegree ≤ T 30 g ∧ aeval w q * γ = aeval w p

def BoundedFieldOfDefinition2 {E Λ : Type} [Field E] [NumberField E] (g : ℕ) (lam : Λ → E) : Prop := finrank ℚ E ≤ g ∧ SupplementaryConditions.logDiscr E ≤ g ∧ ∃ N : ℕ, 0 < N ∧ N ≤ g ∧
  ∀ l, IsIntegral ℤ (N * lam l) ∧ ∀ v : InfinitePlace E, v (lam l) ≤ N
def SpecialisationPreservesRelations : Prop := ∀ (L τ κ Λ ι : Type) [Field L] [CharZero L] [Fintype τ] [Fintype κ] [Fintype Λ] [Finite ι] (g : ℕ) (w : κ → L) (S : τ → κ)
  (lam : Λ → ℚ) (F : Option ι → MvPolynomial (κ ⊕ Λ) ℤ), B.StructuralData g (w ∘ S) w → card Λ ≤ g → (∀ a, Bounded2 g (F a)) →
  (∀ a, aeval (Sum.elim w fun l => (lam l : L)) (F a) = 0 ↔ a ≠ none) → ∃ (E : Type) (_ : Field E) (_ : NumberField E) (mu : Λ → E),
    BoundedFieldOfDefinition2 (T 60 g) mu ∧ ∀ (Ω : Type) [Field Ω] (j : E →+* Ω) (x : κ → Ω), Specialises2 w x →
      (∀ a, aeval (Sum.elim x (j ∘ mu)) (F (some a)) = 0) ∧ (aeval (Sum.elim x (j ∘ mu)) (F none) = 0 → Exceptional2 (T 60 g) (x ∘ S))
def JacobianLogPlaceBound : Prop := ∀ (E Λ B : Type) [Field E] [NumberField E] [Fintype Λ] [Fintype B] (n g : ℕ) (mu : Λ → E) (y : Fin n → E)
  (u : B → Fin n → MvPolynomial (Fin n ⊕ Λ) ℤ) (H : ℝ), n + card Λ + card B ≤ g → BoundedFieldOfDefinition2 g mu → (∀ β i, Bounded2 g (u β i)) → 0 ≤ H →
  (∀ i, SupplementaryConditions.logHouse ![1, y i] ≤ H) → ¬ Exceptional2 (T 20 g) y → ∀ (v : B → Fin n → E) (j : B → E), (∀ β i, v β i = aeval (Sum.elim y mu) (u β i)) →
  (∀ β, j β ≠ 0 ∧ j β = (of fun a i => aeval (Sum.elim y mu) (pderiv (.inl a) (u β i)) / v β i).det) →
    ∀ α β, weightedPlaceSum2 (fun p => Real.log (norm2 p)) j v α β ≤ finrank ℚ E * (H + (T 30 g : ℕ))
def PlacewiseHeightComparison : Prop := ∀ (E ι ι' ι'' B κ : Type) [Field E] [NumberField E] [Fintype ι] [Fintype ι'] [Fintype ι''] [Finite B] [Finite κ]
  (γ : ι → E) (s : ι' → E) (b : ι'' → E) (j : B → E) (v : B → κ → E) (e N : ℕ) (C : ℝ), 0 < e → 0 < N → s ≠ 0 → (∀ β, j β ≠ 0 ∧ ∀ i, v β i ≠ 0) →
  (∀ (p : InfinitePlace E) i, ∃ β k, p (γ i) ^ e ≤ N * (p (j β) ^ e * p (s k))) →
  (∀ (p : FinitePlace E) i, ∃ β k, p N * p (γ i) ^ e ≤ p (j β) ^ e * p (s k) ∧
    (p N = 1 → (∀ l, p (v β l) = 1) ∨ p (γ i) ^ e < p (j β) ^ e * p (s k))) →
  (∀ p : FinitePlace E, (∀ l, p (b l) ≤ 1) → ∃ ξ, ⨆ k, p (s k) = p ξ ^ e) → (∀ α β, weightedPlaceSum2 (fun p => Real.log (norm2 p)) j v α β ≤ finrank ℚ E * C) →
    e * SupplementaryConditions.logHouse γ ≤ SupplementaryConditions.logHouse s + e * (∑ l, SupplementaryConditions.logHouse ![1, b l] + max C 0 + 3 * N)
def uniformHeightOrSubspace : Prop := ∀ (L κ Λ ι 𝒜 : Type) [Field L] [IsAlgClosed L] [CharZero L] [Fintype κ] [Fintype Λ] [Finite ι] [Fintype 𝒜] (n g e : ℕ) D
  (w : κ → L) (S : Fin (n + 1) → κ) (lam : Λ → ℚ) (F : Option ι → MvPolynomial (κ ⊕ Λ) ℤ) (r l : 𝒜 → ℕ)
  (p : ∀ a, Fin (r a) → MvPolynomial (κ ⊕ Λ) ℤ) (q : MvPolynomial (κ ⊕ Λ) ℤ) (s : ∀ a, Fin (l a) → MvPolynomial κ ℤ),
  DualTranscendenceBasis ℚ D (w ∘ S) → B.StructuralData g (w ∘ S) w → card Λ + e + ∑ a, (r a + l a) ≤ g → 0 < e → (∀ a, Bounded2 g (F a)) → Bounded2 g q →
  (∀ a, (∀ i, Bounded2 g (p a i)) ∧ ∀ i, Bounded2 g (s a i)) → (∀ a, aeval (Sum.elim w fun l => (lam l : L)) (F a) = 0 ↔ a ≠ none) →
  aeval (Sum.elim w fun l => (lam l : L)) q ≠ 0 → (∀ a i, weightedSimplex D (aeval (Sum.elim w fun l => (lam l : L)) (p a i) /
    aeval (Sum.elim w fun l => (lam l : L)) q) e (maxValuation2 · fun k => aeval w (s a k))) →
  ∃ mu : Λ → Qbar, (∀ x : κ → Qbar, Specialises2 w x → ∀ a, aeval (Sum.elim x mu) (F (some a)) = 0) ∧
    ∀ (x : κ → ℚ) (H : ℝ), Specialises2 w x → ¬ Exceptional2 (W g) (x ∘ S) → (∀ l, SupplementaryConditions.logHouse ![1, x l] ≤ H) →
      aeval (Sum.elim (fun l => (x l : Qbar)) mu) (F none) ≠ 0 ∧ ∀ a (β : Finset κ), (∀ O : ValuationSubring ℚ, (∀ l ∈ β, x l ∈ O) →
        ∃ ξ, maxValuation2 O (fun k => aeval x (s a k)) = O.valuation ξ ^ e) → e * algebraicTupleLogHeight (fun i => aeval (Sum.elim (fun l => (x l : Qbar)) mu) (p a i)) ≤
          SupplementaryConditions.logHouse (fun k => aeval x (s a k)) + e * ((β.card + 1) * H + (W g : ℕ))

abbrev ProjCoords (M : ℕ) := Fin (M + 1) → Qbar
def BoxRow {M : ℕ} (g : ProjCoords M → ProjCoords M) (δ l : ℕ) (z : ProjCoords M) : Prop := ∃ c : ℝ, ∀ n, l * algebraicTupleLogHeight (g^[n] z) ≤ δ ^ n + c
namespace BoxRow
variable {M M' δ l l' : ℕ} {g : ProjCoords M → ProjCoords M} {g' : ProjCoords M' → ProjCoords M'} {z : ProjCoords M}
theorem topPath : BoxRow g δ 0 z := ⟨0, fun n => by simp⟩
theorem mono (q : l' ≤ l) : BoxRow g δ l z → BoxRow g δ l' z := fun ⟨c, a⟩ => ⟨c, fun n =>
  (mul_le_mul_of_nonneg_right (Nat.cast_le.2 q) (normalized_log_height_nonneg3 _)).trans (a n)⟩
theorem ultrafilterProd (m : ℕ) : BoxRow g δ l z → BoxRow g^[m] (δ ^ m) l z := fun ⟨c, a⟩ => ⟨c, fun n => by
  rw [← Function.iterate_mul, Nat.cast_pow, ← pow_mul]; exact a _⟩
theorem next (d : 0 < δ) : BoxRow g δ (δ * l) z → BoxRow g δ l (g z) := fun ⟨c, a⟩ => ⟨c / δ, fun n => by
  have a := a (n + 1)
  rw [Function.iterate_succ_apply, pow_succ, Nat.cast_mul] at a
  rw [← sub_le_iff_le_add', le_div_iff₀ (Nat.cast_pos.2 d)]
  linarith⟩
theorem map {Z : ProjCoords M → ProjCoords M' → Prop} (st : ∀ v w, Z v w → Z (g v) (g' w)) {C : ℝ} (b : ∀ v w, Z v w → algebraicTupleLogHeight w ≤ algebraicTupleLogHeight v + C) {w : ProjCoords M'}
    (m : Z z w) : BoxRow g δ l z → BoxRow g' δ l w := fun ⟨c, a⟩ => ⟨c + l * C, fun n => by
  have : Z (g^[n] z) (g'^[n] w) := n.rec m fun n i => by simp only [Function.iterate_succ_apply']; exact st _ _ i
  linarith [mul_le_mul_of_nonneg_left (b _ _ this) l.cast_nonneg, a n]⟩
theorem relfinrank_bounds_of_orbit_card (d : 2 ≤ δ) (h : ProjCoords M → ℝ) {C : ℝ} (b : ∀ v, h v ≤ algebraicTupleLogHeight v + C) :
    BoxRow g δ 1 z → ∃ n, h z ≤ 2 ∨ h z + h (g (g^[n] z)) ≤ δ * h (g^[n] z) + 2 := fun ⟨c, a⟩ =>
  IntegralBasis.Condition.relfinrank_bounds_of_orbit_card d ⟨c + C, fun n => by have := a n; push_cast at this ⊢; linarith [b (g^[n] z)]⟩
end BoxRow
structure depth4 (M κ δ : ℕ) where
  two : 2 ≤ δ
  pos : 0 < κ
  I : Ideal (FinSuccPolynomial M Qbar)
  prime : I.IsPrime
  hom : Hom I
  dim : Algebra.trdeg Qbar (FinSuccPolynomial M Qbar ⧸ I) = (κ + 1 : ℕ)
  F : Fin (M + 1) → FinSuccPolynomial M Qbar
  mapFilt : ∀ j, (F j).IsHomogeneous δ
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  nd : ∀ x : ProjCoords M, I ≤ defectIdeal Qbar x → map_mem2 F x = 0 → x = 0
namespace depth4
variable {M κ δ : ℕ} (D : depth4 M κ δ)
def P (l : ℕ) : Set (ProjCoords M) := {x | x ≠ 0 ∧ D.I ≤ defectIdeal Qbar x ∧ (∀ j, ∃ q : ℚ, x j = q) ∧ BoxRow (map_mem2 D.F) δ l x}
theorem lower_left_trace_eq_zero {l l' : ℕ} (h : l' ≤ l) : D.P l ⊆ D.P l' := fun _ a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.mono h⟩
theorem heightGrowth_smul {l : ℕ} {x : ProjCoords M} {c : Qbar} (h : c ≠ 0) : BoxRow (map_mem2 D.F) δ l x → BoxRow (map_mem2 D.F) δ l (c • x) :=
  BoxRow.map (Z := fun v w => ∃ c : Qbar, c ≠ 0 ∧ w = c • v) (C := 0) (fun v _ ⟨c, a, b⟩ => ⟨c ^ δ, pow_ne_zero _ a, b ▸ IntegralChangeOfBasis.weightedCopies_smul D.mapFilt c v⟩)
    (fun v _ ⟨c, a, b⟩ => by rw [b, affineHeight_smul3 _ a, add_zero]) ⟨c, h, rfl⟩
def IsAdapted (G : ℕ) (H : FinSuccPolynomial M Qbar) : Prop := H ∉ D.I ∧ ∃ e ≤ G, H.IsHomogeneous e
def Lower2 (G : ℕ) (Y : Set (ProjCoords M)) : Prop := ∀ H, D.IsAdapted G H → ∃ x ∈ Y, eval x H ≠ 0
structure withinBounds (k G : ℕ) : Prop where
  le : M + δ ≤ k
  cut : ∀ x : ProjCoords M, (∀ P ∈ D.I, P.totalDegree ≤ k → eval x P = 0) → D.I ≤ defectIdeal Qbar x
  diagonal_equalizer_stable : ∀ x ∈ D.P 0, ∃ c : Qbar, c • map_mem2 D.F x ∈ D.P 0
  dense : D.Lower2 G (D.P G)
theorem withinBounds.next {D : depth4 M κ δ} {k G l : ℕ} (o : D.withinBounds k G) {x : ProjCoords M} (h : x ∈ D.P (δ * l)) : ∃ c : Qbar, c • map_mem2 D.F x ∈ D.P l :=
  (o.diagonal_equalizer_stable x (D.lower_left_trace_eq_zero (Nat.zero_le _) h)).imp fun _ a => ⟨a.1, a.2.1, a.2.2.1,
    D.heightGrowth_smul (left_ne_zero_of_smul a.1) (h.2.2.2.next (two_pos.trans_le D.two))⟩
def SubmodulesInCoordinateSpan : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra Qbar L] (x : Fin (M + 1) → L) (φ : L →ₐ[Qbar] L)
  (V : Submodule Qbar L), defectIdeal Qbar x = D.I → adjoin Qbar (Set.range x) = ⊤ → φ ∘ x = map_mem2 D.F x →
  (∀ a ∈ V, ∀ O : ValuationSubring L, Over Qbar O → O.valuation a ≤ maxValuation2 O x) → V.map φ.toLinearMap ≤ V ^ δ →
    V ≤ Submodule.span Qbar (Set.range x)
def ActiveKeysBounded (g : Matrix (Fin (M + 1)) (Fin (M + 1)) Qbar) (U : ℝ) : Prop := ∀ x ∈ D.P 1, algebraicTupleLogHeight (g *ᵥ x) ≤ U
end depth4
def ForAllPeriodSetups (P : ∀ {M κ δ : ℕ}, depth4 M κ δ → ℕ → ℕ → Prop) : Prop := ∀ M κ δ (D : depth4 M κ δ) k G, D.withinBounds k G → P D k G
def iterationDepthBound (G : ℕ → ℕ) (k : ℕ) : ℕ := T 12 (G (T 40 k))
def AdaptedPolynomialBasis : Prop := ∀ G : ℕ → ℕ, Monotone G → (∀ k, k ≤ G k) → ∀ M δ e n k₀, 2 ≤ δ → M + δ + e ≤ k₀ → T 9 ((iterationDepthBound G)^[M + 2] k₀) ≤ n →
  IntegralBasis.IntegralChangeOfBasis.RationalOrbitConfiguration (M := M) algebraicTupleLogHeight δ e n → ∃ (κ δ' k : ℕ) (D : depth4 M κ δ'), D.withinBounds k (G k)
def EffectiveNullstellensatz5 : Prop := ForAllPeriodSetups fun {M _ δ} D k _ => ∃ t ≤ T 6 k, ∃ G : Fin (M + 1) → Fin (M + 1) → FinSuccPolynomial M Qbar, ∀ i,
  X i ^ (t + δ) - ∑ j, G i j * D.F j ∈ D.I ∧ ∀ j, (G i j).IsHomogeneous t
def HomogeneousConductorExists : Prop := ForAllPeriodSetups fun {M _ _} D k _ => ∃ e ≤ T 20 k, ∃ Δ ∉ D.I, Δ.IsHomogeneous e ∧ ∀ (L : Type) [Field L] [Algebra Qbar L]
  (x : Fin (M + 1) → L) (a : L), defectIdeal Qbar x = D.I → a ∈ adjoin Qbar (Set.range x) →
  (∀ O : ValuationSubring L, Over Qbar O → O.valuation a ≤ maxValuation2 O x) → ∃ A : FinSuccPolynomial M Qbar, A.IsHomogeneous (e + 1) ∧ aeval x Δ * a = aeval x A
def GaloisEquivThetaRatios : Prop := ForAllPeriodSetups fun {_ κ δ} _ k G => ∀ G', T 60 (k + G') ≤ G → ∃ (M' : ℕ) (D' : depth4 M' κ δ), D'.withinBounds (T 60 k) G' ∧ D'.SubmodulesInCoordinateSpan
def boundedHeightCoordinateReduction : Prop := ForAllPeriodSetups fun {M κ δ} D k G => ∀ g (U : ℝ), D.SubmodulesInCoordinateSpan → k ≤ G → g.det ≠ 0 → 1 ≤ U → D.ActiveKeysBounded g U →
  ∃ D' : depth4 M κ δ, D'.withinBounds k G ∧ D'.SubmodulesInCoordinateSpan ∧ D'.ActiveKeysBounded 1 ((T 4 k : ℕ) * U)
def ActiveKeysBoundIsLarge : Prop := ForAllPeriodSetups fun D k G => (∃ U, D.ActiveKeysBounded 1 U) ∧ ∀ u : ℕ, T 6 (k + u) ≤ G → ¬ D.ActiveKeysBounded 1 u

structure ArithmeticDescentData {M κ δ : ℕ} (D : depth4 M κ δ) (k j G : ℕ) (U : ℝ) where
  (s t q : ℕ)
  le : s + t ≤ k
  b : Fin s → ℚ
  low : ∀ i, SupplementaryConditions.logHouse ![1, b i] ≤ k * U
  S : Fin q ↪ Fin s
  gen : ¬ Exceptional2 G (b ∘ S)
  Ω : Type
  [kerFixedField : Field Ω]
  [tailWittPolynomial : CharZero Ω]
  β : Fin s → Ω
  top : adjoin ℚ (Set.range β) = ⊤
  reg : ∀ a : Ω, IsAlgebraic ℚ a → a ∈ (⊥ : IntermediateField ℚ Ω)
  weightedColumnBlocks : B.StructuralData j (β ∘ S) β
  I : Ideal (FinSuccPolynomial M Ω)
  hom : Hom I
  interp : ∀ (L : Type) [Field L] [Algebra Ω L], (I.map (MvPolynomial.map (algebraMap Ω L))).IsPrime
  dim : Algebra.trdeg Ω (FinSuccPolynomial M Ω ⧸ I) = (κ + 1 : ℕ)
  f : Fin (M + 1) → (Fin (M + 1) → Fin (δ + 1)) → Fin s
  c : Fin (M + 1) → Fin (M + 1) → (Fin (M + 1) → Fin (t + 1)) → Fin s
  maps : ∀ P ∈ I, bind₁ (fun i => C.polynomialFromCoefficients (β ∘ f i)) P ∈ I
  bounded_integral_coefficient_space : ∀ i, X i ^ (t + δ) - ∑ l, C.polynomialFromCoefficients (β ∘ c i l) * C.polynomialFromCoefficients (β ∘ f l) ∈ I
  sp : ∃ a : Qbar, a ≠ 0 ∧ ∀ i, C.polynomialFromCoefficients (fun μ => (b (f i μ) : Qbar)) - MvPolynomial.C a * D.F i ∈ D.I ∧
    X i ^ (t + δ) - ∑ l, C.polynomialFromCoefficients (fun μ => (b (c i l μ) : Qbar)) * C.polynomialFromCoefficients (fun μ => (b (f l μ) : Qbar)) ∈ D.I
  e : Fin (κ + 1) ↪ Fin (M + 1)
  ind : ∀ P : FinSuccPolynomial κ Qbar, rename e P ∈ D.I → P = 0
  Δ : FinSuccPolynomial M Qbar
  off : D.IsAdapted k Δ
  periodPoints2 : ∀ m, ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharZero L) (_ : Algebra Ω L) (x : Fin m → Fin (M + 1) → L), AlgIndependent I κ x ∧
    (∀ i, x i (e 0) = 1) ∧ IsTranscendenceBasis Ω (fun p : Fin m × Fin κ => x p.1 (e p.2.succ)) ∧
    (∀ i l, AlgOfSize2 j (Sum.elim (algebraMap Ω L ∘ β ∘ S) fun p : Fin κ => x i (e p.succ)) (x i l)) ∧
    ∀ z : Fin m → ProjCoords M, (∀ i, D.I ≤ defectIdeal Qbar (z i) ∧ z i (e 0) = 1 ∧ eval (z i) Δ ≠ 0) →
      Specialises2 (Sum.elim (algebraMap Ω L ∘ β) x.uncurry) (Sum.elim (fun i => (b i : Qbar)) z.uncurry)
attribute [instance] ArithmeticDescentData.kerFixedField ArithmeticDescentData.tailWittPolynomial
def ExistsAdmissibleIterationLevel : Prop := ForAllPeriodSetups fun D k G => T 40 k ≤ G → ∀ (U : ℝ) (G₀ : ℕ → ℕ), 1 ≤ U → D.ActiveKeysBounded 1 U → Monotone G₀ → (∀ x, T 60 x ≤ G₀ x) →
  ∃ j, T 40 k ≤ j ∧ j ≤ G₀^[T 42 k] k ∧ Nonempty (ArithmeticDescentData D (T 40 k) j (G₀ j) U)
def HomogeneousReductionInterpolation : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (Φ : StructuralData ℚ Ω) (t : ℕ) (G : Fin (Φ.M + 1) → Fin (Φ.M + 1) → FinSuccPolynomial Φ.M Ω),
  (∀ i, X i ^ (t + Φ.δ) - ∑ l, G i l * Φ.F l ∈ Φ.I ∧ ∀ l, (G i l).IsHomogeneous t) → ∃ (A : IncidenceData Φ.I) (w : Fin 2 → ℕ),
  (∀ a, w a ≤ (Φ.M + 1) * (t + Φ.δ + 3)) ∧ ∀ a m ν, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) Ω, C.det ≠ 0 ∧
    ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra Ω L] [CharZero L] n D (y : Fin (n + 1) → L) (x : Fin m → Fin (Φ.M + 1) → L), DualTranscendenceBasis ℚ D y →
    AlgIndependent Φ.I Φ.κ x → (∀ i, y i ∈ adjoin Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      weightedSimplex D (η * (C.map (algebraMap Ω L) *ᵥ toTensor2 (A.P a) x) J) (Φ.δ ^ ν) fun O =>
        max 1 (maxValuation2 O (algebraMap Ω L ∘ Φ.b)) ^ ((Φ.s + 1) * Φ.δ ^ ν) * ∏ i, maxValuation2 O ((map_mem2 Φ.F)^[ν] (x i)) ^ w a
structure TensorHeightCertificate {M κ δ : ℕ} (D : depth4 M κ δ) (j m G : ℕ) (Θ : ℝ) where
  A : IncidenceData D.I
  le : A.e + A.r 0 + A.r 1 ≤ j
  C : ∀ a, Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) Qbar
  det : ∀ a, (C a).det ≠ 0
  TaggedIndex : ∀ l, (Fin l → ProjCoords M) → Prop
  nil : TaggedIndex 0 Fin.elim0
  smul : ∀ l x (c : Fin l → Qbar), (∀ i, c i ≠ 0) → TaggedIndex l x → TaggedIndex l fun i => c i • x i
  snoc : ∀ l < m, ∀ x, TaggedIndex l x → ∃ H, D.IsAdapted G H ∧ ∀ z ∈ D.P G, eval z H ≠ 0 → TaggedIndex (l + 1) (Fin.snoc x z)
  ht : ∀ x, TaggedIndex m x → ∀ a, algebraicTupleLogHeight (C a *ᵥ toTensor2 (A.P a) x) ≤ Θ
def hErrorNonneg2 : Prop := ForAllPeriodSetups fun D k G => ∀ (k' j m G₀ : ℕ) (U : ℝ), k ≤ k' → k' ≤ j → T 50 j ≤ m → W (W m) ≤ G₀ → W (W (W m)) ≤ G → 1 ≤ U → D.ActiveKeysBounded 1 U →
  ArithmeticDescentData D k' j G₀ U → Nonempty (TensorHeightCertificate D (T 50 j) m (W (W (W m))) ((T 4 k' : ℕ) * U + (W (W m) : ℕ)))
def ImportedArithmeticInput : Prop := ∀ (r m : ℕ) (C : Matrix (Fin m → Fin r) (Fin m → Fin r) Qbar) (w : Fin m → Fin 2 × Fin r → Fin r → Qbar)
  (π : Fin m → Equiv.Perm (Fin 2 × Fin r)) (Θ : ℝ), C.det ≠ 0 → (∀ l h, (of fun i => w l (h, i)).det ≠ 0 ∧ (of fun i => w l (π l (h, i))).det ≠ 0) →
  0 ≤ Θ → (∀ i : Fin m → Fin 2 × Fin r, algebraicTupleLogHeight (C *ᵥ fun J => ∏ l, w l (i l) (J l)) ≤ Θ) →
  ∑ l, algebraicTupleLogHeight ![∏ h : Fin 2, (of fun i => w l (h, i)).det, ∏ h : Fin 2, (of fun i => w l (π l (h, i))).det] ≤ 2 * r * (Θ + m * r)
def SmallAdjointValuesOnOrbit {M κ δ : ℕ} (D : depth4 M κ δ) (j : ℕ) (ε : ℝ) : Prop := ∃ (A : IncidenceData D.I) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) Qbar)
  (Y : Finset (ProjCoords M)), A.e + A.r 0 + A.r 1 ≤ j ∧ Y.card ≤ T 14 j ∧ (∀ a, (B a).det ≠ 0) ∧ D.Lower2 (T 10 j) Y ∧ ∀ x ∈ Y, D.I ≤ defectIdeal Qbar x ∧
    ∀ a, ∀ z ∈ ({x, map_mem2 D.F x} : Set (ProjCoords M)), algebraicTupleLogHeight (B a *ᵥ fun i => eval z (A.P a i)) ≤ ε
def IsKeyConsistent : Prop := ForAllPeriodSetups fun D k G => ∀ j m G' (Θ : ℝ), k ≤ j → 0 < m → T 30 (j + m + G') ≤ G → 0 ≤ Θ → TensorHeightCertificate D j m G' Θ →
  SmallAdjointValuesOnOrbit D j ((T 20 j : ℕ) * (Θ / m + 1))
def LieEnvelopeDimensionCondition : Prop := ForAllPeriodSetups fun D k _ => ∀ j (ε : ℝ), k ≤ j → 1 ≤ ε → D.SubmodulesInCoordinateSpan → SmallAdjointValuesOnOrbit D j ε → ∃ g, g.det ≠ 0 ∧ D.ActiveKeysBounded g ((T 40 j : ℕ) * ε)
def level2 (k : ℕ) : ℕ := W^[T 110 k] k
def IrreducibleModPrime : Prop := ∀ M κ δ (D : depth4 M κ δ) k, ¬ D.withinBounds k (level2 k)
def DescentStepsImplyNoLargeLevel : Prop := GaloisEquivThetaRatios → boundedHeightCoordinateReduction → ActiveKeysBoundIsLarge → ExistsAdmissibleIterationLevel → hErrorNonneg2 → IsKeyConsistent → LieEnvelopeDimensionCondition → IrreducibleModPrime
def UniformBoundStatement6 : Prop := AdaptedPolynomialBasis → IrreducibleModPrime → Small2

end
end ValuationHeights3
