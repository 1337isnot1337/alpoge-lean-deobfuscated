/- Reading edition
Defines orbit height bounds and projective dynamical systems, then formulates arithmetic
descent, coordinate changes and bounded orbit escape as intermediate statements toward
canonical height estimates.
-/

import P.AdditionalResults.C.CanonicalHeightConjugacyBounds
import P.AdditionalResults.H.HeightDescentStepStatements
import P.AdditionalResults.H.HeightReductionAndTensorCriteria
import P.Vojta.T.ThreeExceptionalHeightInequalities
set_option autoImplicit false

namespace AckermannBounds2
open MvPolynomial IntermediateField BoundContext ArithmeticBackground Matrix DerivationHeights SupplementaryConsequences ArithmeticCore.V.Vojta NumberField ValuationHeights3
open Fintype (card)
open Module (finrank)
noncomputable section
theorem _root_.ValuationHeights3.BoxRow.exists_height_iterate_bound {M δ : ℕ} {g : ProjCoords M → ProjCoords M} {z : ProjCoords M} (d : 2 ≤ δ) (h : ProjCoords M → ℝ) (a : ∃ c : ℝ, ∀ n, h (g^[n] z) ≤ δ ^ n + c) :
    ∃ n, h z ≤ 2 ∨ h z + h (g (g^[n] z)) ≤ δ * h (g^[n] z) + 2 := IntegralBasis.Condition.relfinrank_bounds_of_orbit_card d (a.imp fun c a n => by have := a n; push_cast; linarith)
abbrev ImportedArithmeticInput : Prop := ValuationHeights3.ImportedArithmeticInput
abbrev LocalLogApproximationAndSeparation : Prop := ValuationHeights3.LocalLogApproximationAndSeparation
class HeightEliminationSetup where
  K : HeightElimination
  ω : ℝ
  one : 1 ≤ ω
abbrev BaseField [π : HeightEliminationSetup] : Type := π.K.F
def FieldOfDefinitionBound : Prop := ∀ (E₀ κ : Type) [Field E₀] [NumberField E₀] (j : E₀ →+* Qbar) (K : HeightElimination) (x : κ → K.F) (g : ℕ) (H : ℝ), finrank ℚ E₀ ≤ g →
  SupplementaryConditions.logDiscr E₀ ≤ g → 0 ≤ H → (∀ l, SupplementaryConditions.logHouse ![1, x l] ≤ H) → ∃ E : HeightElimination, (∀ a, j a ∈ E.F) ∧ (∀ l, (x l : Qbar) ∈ E.F) ∧
    finrank ℚ E.F ≤ g * finrank ℚ K.F ∧ SupplementaryConditions.logDiscr E.F ≤ finrank ℚ E.F * ((T 3 (finrank ℚ K.F) : ℕ) * (H + 1) + g)
def JacobianLogPlaceBound : Prop := ∀ (E Λ B : Type) [Field E] [NumberField E] [Fintype Λ] [Fintype B] (n g : ℕ) (mu : Λ → E) (y : Fin n → E)
  (u : B → Fin n → MvPolynomial (Fin n ⊕ Λ) ℤ) (H Δ : ℝ) (N : ℕ), n + card Λ + card B ≤ g → finrank ℚ E ≤ g →
  SupplementaryConditions.logDiscr E ≤ finrank ℚ E * Δ → 0 < N → N ≤ g → (∀ l, IsIntegral ℤ (N * mu l) ∧ ∀ v : InfinitePlace E, v (mu l) ≤ N) → (∀ β i, Bounded2 g (u β i)) → 0 ≤ H →
  (∀ i, SupplementaryConditions.logHouse ![1, y i] ≤ H) → ¬ Exceptional2 (T 20 g) y → ∀ (v : B → Fin n → E) (j : B → E), (∀ β i, v β i = aeval (Sum.elim y mu) (u β i)) →
  (∀ β, j β ≠ 0 ∧ j β = (of fun a i => aeval (Sum.elim y mu) (pderiv (.inl a) (u β i)) / v β i).det) →
    ∀ α β, weightedPlaceSum2 (fun p => Real.log (norm2 p)) j v α β ≤ finrank ℚ E * (H + Δ + (T 30 g : ℕ))
def AbelianHeights2 : Prop := ∃ e : ℕ → ℕ, (∀ g, e g ≤ T 9 g) ∧ ArithmeticCore.V.Main7.DegreeBoundStatement e e
def uniformHeightOrSubspace : Prop := ∀ (L κ Λ ι 𝒜 : Type) [Field L] [IsAlgClosed L] [CharZero L] [Fintype κ] [Fintype Λ] [Finite ι] [Fintype 𝒜] (n g e : ℕ) D
  (w : κ → L) (S : Fin (n + 1) → κ) (lam : Λ → ℚ) (F : Option ι → MvPolynomial (κ ⊕ Λ) ℤ) (r l : 𝒜 → ℕ)
  (p : ∀ a, Fin (r a) → MvPolynomial (κ ⊕ Λ) ℤ) (q : MvPolynomial (κ ⊕ Λ) ℤ) (s : ∀ a, Fin (l a) → MvPolynomial κ ℤ),
  DualTranscendenceBasis ℚ D (w ∘ S) → B.StructuralData g (w ∘ S) w → card Λ + e + ∑ a, (r a + l a) ≤ g → 0 < e → (∀ a, Bounded2 g (F a)) → Bounded2 g q →
  (∀ a, (∀ i, Bounded2 g (p a i)) ∧ ∀ i, Bounded2 g (s a i)) → (∀ a, aeval (Sum.elim w fun l => (lam l : L)) (F a) = 0 ↔ a ≠ none) →
  aeval (Sum.elim w fun l => (lam l : L)) q ≠ 0 → (∀ a i, weightedSimplex D (aeval (Sum.elim w fun l => (lam l : L)) (p a i) /
    aeval (Sum.elim w fun l => (lam l : L)) q) e (maxValuation2 · fun k => aeval w (s a k))) →
  ∃ mu : Λ → Qbar, (∀ x : κ → Qbar, Specialises2 w x → ∀ a, aeval (Sum.elim x mu) (F (some a)) = 0) ∧
    ∀ (K : HeightElimination) (x : κ → K.F) (H : ℝ), finrank ℚ K.F ≤ g → 1 ≤ H → Specialises2 w x → ¬ Exceptional2 (W g) (x ∘ S) → (∀ l, SupplementaryConditions.logHouse ![1, x l] ≤ H) →
      aeval (Sum.elim (fun l => (x l : Qbar)) mu) (F none) ≠ 0 ∧ ∀ a (β : Finset κ), (∀ O : ValuationSubring K.F, (∀ l ∈ β, x l ∈ O) →
        ∃ ξ : MvPolynomial κ ℤ, maxValuation2 O (fun k => aeval x (s a k)) = O.valuation (aeval x ξ) ^ e) → e * algebraicTupleLogHeight (fun i => aeval (Sum.elim (fun l => (x l : Qbar)) mu) (p a i)) ≤
          SupplementaryConditions.logHouse (fun k => aeval x (s a k)) + e * ((β.card + (T 4 (finrank ℚ K.F) : ℕ)) * H + (W g : ℕ))

def HomogeneousReductionInterpolation : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (Φ : S.StructuralData ℚ Ω) (t : ℕ) (G : Fin (Φ.M + 1) → Fin (Φ.M + 1) → FinSuccPolynomial Φ.M Ω),
  (∀ i, X i ^ (t + Φ.δ) - ∑ l, G i l * Φ.F l ∈ Φ.I ∧ ∀ l, (G i l).IsHomogeneous t) → ∃ (A : IncidenceData Φ.I) (w : Fin 2 → ℕ),
  (∀ a, w a ≤ (Φ.M + 1) * (t + Φ.δ + 3)) ∧ ∀ a m ν, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) Ω, C.det ≠ 0 ∧
    ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra Ω L] [CharZero L] n D (y : Fin (n + 1) → L) (x : Fin m → Fin (Φ.M + 1) → L), DualTranscendenceBasis ℚ D y →
    AlgIndependent Φ.I Φ.κ x → (∀ i, y i ∈ adjoin Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      weightedSimplex D (η * (C.map (algebraMap Ω L) *ᵥ toTensor2 (A.P a) x) J) (Φ.δ ^ ν) fun O =>
        max 1 (maxValuation2 O (algebraMap Ω L ∘ Φ.b)) ^ ((Φ.s + 1) * Φ.δ ^ ν) * ∏ i, maxValuation2 O ((map_mem2 Φ.F)^[ν] (x i)) ^ w a
variable [HeightEliminationSetup]
def BoxRow {M : ℕ} (g : ProjCoords M → ProjCoords M) (δ l : ℕ) (z : ProjCoords M) : Prop := ∃ c : ℝ, ∀ n, l * algebraicTupleLogHeight (g^[n] z) ≤ HeightEliminationSetup.ω * δ ^ n + c
namespace BoxRow
variable {M M' δ l l' : ℕ} {g : ProjCoords M → ProjCoords M} {g' : ProjCoords M' → ProjCoords M'} {z : ProjCoords M}
theorem topPath : BoxRow g δ 0 z := ⟨0, fun n => by simpa using mul_nonneg (zero_le_one.trans HeightEliminationSetup.one) (by positivity)⟩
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
    BoxRow g δ 1 z → ∃ n, h z ≤ 2 * HeightEliminationSetup.ω ∨ h z + h (g (g^[n] z)) ≤ δ * h (g^[n] z) + 2 * HeightEliminationSetup.ω := fun ⟨c, a⟩ => by
  have p : 0 < HeightEliminationSetup.ω := one_pos.trans_le HeightEliminationSetup.one
  refine (ValuationHeights3.BoxRow.exists_height_iterate_bound (g := g) d (fun v => h v / HeightEliminationSetup.ω) ⟨(c + C) / HeightEliminationSetup.ω, fun n => ?_⟩).imp fun n t => t.imp (div_le_iff₀ p).1 fun t => ?_
  · have := a n
    rw [add_div' _ _ _ p.ne']
    exact div_le_div_of_nonneg_right (by push_cast at this; linarith [b (g^[n] z)]) p.le
  rwa [← add_div, ← mul_div_assoc, div_add' _ _ _ p.ne', div_le_div_iff_of_pos_right p] at t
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
def P (l : ℕ) : Set (ProjCoords M) := {x | x ≠ 0 ∧ D.I ≤ defectIdeal Qbar x ∧ (∀ j, ∃ q : BaseField, x j = q) ∧ BoxRow (map_mem2 D.F) δ l x}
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
  deg : finrank ℚ BaseField ≤ k
theorem withinBounds.next {D : depth4 M κ δ} {k G l : ℕ} (o : D.withinBounds k G) {x : ProjCoords M} (h : x ∈ D.P (δ * l)) : ∃ c : Qbar, c • map_mem2 D.F x ∈ D.P l :=
  (o.diagonal_equalizer_stable x (D.lower_left_trace_eq_zero (Nat.zero_le _) h)).imp fun _ a => ⟨a.1, a.2.1, a.2.2.1,
    D.heightGrowth_smul (left_ne_zero_of_smul a.1) (h.2.2.2.next (two_pos.trans_le D.two))⟩
def SubmodulesInCoordinateSpan : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra Qbar L] (x : Fin (M + 1) → L) (φ : L →ₐ[Qbar] L)
  (V : Submodule Qbar L), defectIdeal Qbar x = D.I → adjoin Qbar (Set.range x) = ⊤ → φ ∘ x = map_mem2 D.F x →
  (∀ a ∈ V, ∀ O : ValuationSubring L, Over Qbar O → O.valuation a ≤ maxValuation2 O x) → V.map φ.toLinearMap ≤ V ^ δ →
    V ≤ Submodule.span Qbar (Set.range x)
def ActiveKeysBounded (g : Matrix (Fin (M + 1)) (Fin (M + 1)) Qbar) (U : ℝ) : Prop := ∀ x ∈ D.P 1, algebraicTupleLogHeight (g *ᵥ x) ≤ U
def IsTranslationBound (D' : depth4 M κ δ) : Prop := ∃ (u : Matrix (Fin (M + 1)) (Fin (M + 1)) Qbar) (c : Qbar), (∀ i j, ∃ q : BaseField, u i j = q) ∧ u.det ≠ 0 ∧ c ≠ 0 ∧
  ∀ x : ProjCoords M, (D'.I ≤ defectIdeal Qbar (u *ᵥ x) ↔ D.I ≤ defectIdeal Qbar x) ∧ (D.I ≤ defectIdeal Qbar x → map_mem2 D'.F (u *ᵥ x) = c • u *ᵥ map_mem2 D.F x)
end depth4
def ForAllPeriodSetups (P : ∀ {M κ δ : ℕ}, depth4 M κ δ → ℕ → ℕ → Prop) : Prop := ∀ M κ δ (D : depth4 M κ δ) k G, D.withinBounds k G → P D k G
def EffectiveNullstellensatz5 : Prop := ForAllPeriodSetups fun {M _ δ} D k _ => ∃ t ≤ T 6 k, ∃ G : Fin (M + 1) → Fin (M + 1) → FinSuccPolynomial M Qbar, ∀ i,
  X i ^ (t + δ) - ∑ j, G i j * D.F j ∈ D.I ∧ ∀ j, (G i j).IsHomogeneous t
def boundedHeightCoordinateReduction : Prop := ForAllPeriodSetups fun {M κ δ} D k G => ∀ g (U : ℝ), D.SubmodulesInCoordinateSpan → k ≤ G → g.det ≠ 0 → 1 ≤ U → D.ActiveKeysBounded g U →
  ∃ D' : depth4 M κ δ, D.IsTranslationBound D' ∧ D'.withinBounds k G ∧ D'.SubmodulesInCoordinateSpan ∧ D'.ActiveKeysBounded 1 ((T 4 k : ℕ) * U)
def ActiveKeysBoundIsLarge : Prop := ForAllPeriodSetups fun D k G => (∃ U, D.ActiveKeysBounded 1 U) ∧ ∀ u : ℕ, T 12 (k + u) ≤ G → ¬ D.ActiveKeysBounded 1 u

structure ArithmeticDescentData {M κ δ : ℕ} (D : depth4 M κ δ) (k j G : ℕ) (U : ℝ) where
  (s t q : ℕ)
  le : s + t ≤ k
  b : Fin s → BaseField
  low : ∀ i, SupplementaryConditions.logHouse ![1, b i] ≤ k * U
  S : Fin q ↪ Fin s
  gen : ¬ Exceptional2 G (b ∘ S)
  Ω : Type
  [kerFixedField : Field Ω]
  [tailWittPolynomial : CharZero Ω]
  β : Fin s → Ω
  top : adjoin ℚ (Set.range β) = ⊤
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
  ArithmeticDescentData D k' j G₀ U → Nonempty (TensorHeightCertificate D (T 50 j) m (W (W (W m))) ((T 7 k' : ℕ) * U + (W (W m) : ℕ)))
def SmallAdjointValuesOnOrbit {M κ δ : ℕ} (D : depth4 M κ δ) (j : ℕ) (ε : ℝ) : Prop := ∃ (A : IncidenceData D.I) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) Qbar)
  (Y : Finset (ProjCoords M)), A.e + A.r 0 + A.r 1 ≤ j ∧ Y.card ≤ T 14 j ∧ (∀ a, (B a).det ≠ 0) ∧ D.Lower2 (T 10 j) Y ∧ ∀ x ∈ Y, D.I ≤ defectIdeal Qbar x ∧
    ∀ a, ∀ z ∈ ({x, map_mem2 D.F x} : Set (ProjCoords M)), algebraicTupleLogHeight (B a *ᵥ fun i => eval z (A.P a i)) ≤ ε
def IsKeyConsistent : Prop := ForAllPeriodSetups fun D k G => ∀ j m G' (Θ : ℝ), k ≤ j → 0 < m → T 30 (j + m + G') ≤ G → 0 ≤ Θ → TensorHeightCertificate D j m G' Θ →
  SmallAdjointValuesOnOrbit D j ((T 20 j : ℕ) * (Θ / m + 1))
def LieEnvelopeDimensionCondition : Prop := ForAllPeriodSetups fun D k _ => ∀ j (ε : ℝ), k ≤ j → HeightEliminationSetup.ω ≤ ε → D.SubmodulesInCoordinateSpan → SmallAdjointValuesOnOrbit D j ε → ∃ g, g.det ≠ 0 ∧ D.ActiveKeysBounded g ((T 40 j : ℕ) * ε)
def DegreeReductionStatement : Prop := ∀ M κ δ (D : depth4 M κ δ) k, D.withinBounds k (W (level2 k)) → D.SubmodulesInCoordinateSpan → ∃ D', D.IsTranslationBound D' ∧ D'.withinBounds k (W (level2 k)) ∧ D'.ActiveKeysBounded 1 ((level2 k : ℕ) * HeightEliminationSetup.ω)
def LieEnvelopeImplication : Prop := boundedHeightCoordinateReduction → ActiveKeysBoundIsLarge → ExistsAdmissibleIterationLevel → hErrorNonneg2 → IsKeyConsistent → LieEnvelopeDimensionCondition → DegreeReductionStatement
def BoundedHomogeneousGenerators : Prop := ForAllPeriodSetups fun {M _ δ} D k G => T 40 k ≤ G → ∀ U : ℝ, 1 ≤ U → D.ActiveKeysBounded 1 U → ∀ β ≤ k, ∃ (r : ℕ) (g : Y.AsympMonotone BaseField M δ β r) (a : Qbar), a ≠ 0 ∧
  g.size ≤ (T 50 k : ℕ) * U ∧ ∀ x : ProjCoords M, (g.On2 x ↔ ∀ P ∈ D.I, P.IsHomogeneous β → eval x P = 0) ∧
    (D.I ≤ defectIdeal Qbar x → g.act2 x = a • map_mem2 D.F x)
end
def UniformBoundStatement6 : Prop := (∀ [HeightEliminationSetup], DegreeReductionStatement ∧ ActiveKeysBoundIsLarge ∧ BoundedHomogeneousGenerators) → BoundedDescent
def uniformHomogeneousOrbitEscape : Prop := ∀ N δ e, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : SupportingContext.ProjectiveEndomorphism K N δ) (x : Fin (N + 1) → K),
  (∀ (G : MvPolynomial (Fin (N + 1)) K) e, G ≠ 0 → G.IsHomogeneous e → ∃ n, eval (f.act2^[n] x) G ≠ 0) →
  ∀ H : MvPolynomial (Fin (N + 1)) K, H ≠ 0 → H.IsHomogeneous e → ∃ n ≤ W (N + δ + e), eval (f.act2^[n] x) H ≠ 0
def CompositeImplication : Prop := BoundedDescent → uniformHomogeneousOrbitEscape → Lang2

end AckermannBounds2
