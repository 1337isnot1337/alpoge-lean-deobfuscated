/- Reading edition
Defines invariant algebraically closed subfields, valuation-based saturation and
controlled one-step extensions, then combines maximality, stability and elimination inputs
to prove saturation by induction on transcendence degree.
-/

import P.AdditionalResults.P.PolarizedDynamicalSystemDefinitions

set_option autoImplicit false
noncomputable section
namespace Bound2.W
open MvPolynomial IntermediateField BoundContext Filter

def algebraicClosureOfSet {Ω : Type} [Field Ω] [Algebra ℂ Ω] (X : Set Ω) : IntermediateField ℂ Ω := (algebraicClosure (adjoin ℂ X) Ω).restrictScalars ℂ
structure DynamicalModel {Ω : Type} [Field Ω] [Algebra ℂ Ω] (s : Ω ≃ₐ[ℂ] Ω) (d : ℕ) (K : IntermediateField ℂ Ω) where
  b : ℕ
  S : Scheme2 ℂ
  y : S.ι → Ω
  deg : 0 < b ∧ S.d = d ^ b
  on : S.On2 y ∧ y ≠ 0 ∧ translateWitt ℂ (embed2 y) + 1 = S.n ∧ algebraicClosureOfSet (embed2 y) = K
  step : ∃ c : Ω, (s ^ b) ∘ y = c • S.map_mem2 y
structure DynamicalFieldData where
  Ω : Type
  [kerFixedField : Field Ω]
  [alg : Algebra ℂ Ω]
  [acl : IsAlgClosed Ω]
  s : Ω ≃ₐ[ℂ] Ω
  d : ℕ
  nonemptyBases : Nonempty (DynamicalModel s d ⊤)
attribute [instance] DynamicalFieldData.kerFixedField DynamicalFieldData.alg DynamicalFieldData.acl
abbrev DynamicalFieldData.F (W : DynamicalFieldData) := IntermediateField ℂ W.Ω
abbrev DynamicalFieldData.V (W : DynamicalFieldData) := ValuationSubring W.Ω
abbrev HeightFunction := ∀ (ι : Type) [Fintype ι], (ι → ℂ) → ℝ
section
variable {W : DynamicalFieldData} (h : HeightFunction) (O : W.V) (K T : W.F)
def IsClosedInvariantField : Prop := algebraicClosureOfSet (K : Set W.Ω) = K ∧ ∃ b, 0 < b ∧ ∀ a, (W.s ^ b) a ∈ K ↔ a ∈ K
def transcendenceDegree : ℕ := (Algebra.trdeg ℂ K).toNat
def IsProjectiveValuationCenter {ι : Type} (y : ι → W.Ω) (D : Ideal (MvPolynomial ι ℂ)) : Prop := ∃ j, y j ≠ 0 ∧ IsValuationCenter O (fun i => y i / y j) D
def HasCenterDimension (j : ℕ) : Prop := ∀ (m : DynamicalModel W.s W.d K) D, IsProjectiveValuationCenter O m.y D → Algebra.trdeg ℂ (m.S.R ⧸ D) = j
def HasDenseRange : Prop := Over ℂ O ∧ ∀ Z : Finset W.Ω, 0 ∉ Z → ∀ b, 0 < b → ∃ j, ∀ a ∈ Z, O.valuation ((W.s ^ (b * j)) a) = 1
def HasSmallHeightApproximations {K : W.F} (m : DynamicalModel W.s W.d K) : Prop := ∀ D, IsProjectiveValuationCenter O m.y D → ∀ ε > (0 : ℝ), ∀ g ∉ D, ∃ x : m.S.ι → ℂ,
  D ≤ defectIdeal ℂ x ∧ eval x g ≠ 0 ∧ ∀ᶠ l in atTop, h _ (m.S.map_mem2^[l] x) ≤ ε * m.S.d ^ l
def IsAdmissible18 : Prop := HasDenseRange O ∧ ∀ (K : W.F) (m : DynamicalModel W.s W.d K), HasSmallHeightApproximations h O m
def IsSaturated2 : Prop := ∃ j j', HasCenterDimension O K j ∧ HasCenterDimension O T j' ∧ j' + transcendenceDegree K = j + transcendenceDegree T
def IsInvarianceSaturated : Prop := IsClosedInvariantField K ∧ IsClosedInvariantField T ∧ K < T ∧ ∀ K', IsClosedInvariantField K' → K < K' → ¬ K' < T
def HasNoSaturatedProperSubfield : Prop := ∀ K, IsClosedInvariantField K → K < T → ¬ IsSaturated2 O K T
def ValuationSeparatesConjugate {T : W.F} (m : DynamicalModel W.s W.d T) : Prop := ∀ Z : Finset W.Ω, 0 ∉ Z → ↑Z ⊆ (T : Set W.Ω) → ∃ (V : W.V) (σ : W.Ω ≃ₐ[ℂ] W.Ω) (n : ℕ) (D : Ideal m.S.R),
  (∀ a ∈ K, a ∈ V ∧ σ a = a) ∧ (∀ a ∈ embed2 m.y, σ ((W.s ^ (m.b * n)) a) = (W.s ^ (m.b * n)) a) ∧ IsProjectiveValuationCenter V m.y D ∧
    Algebra.trdeg ℂ (m.S.R ⧸ D) + 2 = m.S.n ∧ (∀ a ∈ Z, V.valuation a = 1 ∧ V.valuation (σ a) = 1) ∧
      ¬ valuesCoveredBy V (adjoin ℂ (embed2 m.y)) (adjoin ℂ (embed2 (σ ∘ m.y)))
def IsCompatibleWithAllModels : Prop := ∀ m : DynamicalModel W.s W.d T, ValuationSeparatesConjugate K m
def IsFinitelyGeneratedStableField (F : W.F) (b : ℕ) : Prop := F.FG ∧ 0 < b ∧ ∀ a ∈ F, (W.s ^ b) a ∈ F
def IsMonomialExtension : Prop := IsClosedInvariantField K ∧ IsClosedInvariantField T ∧ ∃ u ∉ K, T = algebraicClosureOfSet (insert u K) ∧ ∃ b, (∃ F, IsFinitelyGeneratedStableField F b ∧ u ∈ F) ∧ (∀ a, (W.s ^ b) a ∈ K ↔ a ∈ K) ∧ (W.s ^ b) u / u ^ W.d ^ b ∈ K
end
abbrev FieldPredicate3 := ∀ W : DynamicalFieldData, W.F → Prop
variable (H : FieldPredicate3) (h : HeightFunction)
def IsMaximalPropertySubfield {W : DynamicalFieldData} (K T : W.F) : Prop := IsClosedInvariantField K ∧ K ≤ T ∧ H W K ∧ ∀ K' ≤ T, H W K' → K' ≤ K

def CommonDominatingModelExists : Prop := ∀ (W : DynamicalFieldData) (K F : W.F) (b : ℕ), IsClosedInvariantField K → F ≤ K → F.FG → 0 < b → (∀ a ∈ F, (W.s ^ b) a ∈ F) →
  ∀ (n : ℕ) (K' : Fin n → W.F) (m' : ∀ i, DynamicalModel W.s W.d (K' i)), (∀ i, K' i ≤ K) →
  ∃ m : DynamicalModel W.s W.d K, b ∣ m.b ∧ F ≤ adjoin ℂ (embed2 m.y) ∧ ∀ i, (m' i).b ∣ m.b ∧ ∀ (V : W.V) D, IsProjectiveValuationCenter V m.y D → ∃ (e : ℕ) (P : (m' i).S.ι → m.S.R) (c : W.Ω), (∀ j, (P j).IsHomogeneous e) ∧
    (∃ j, P j ∉ D) ∧ (m' i).y = c • fun j => aeval m.y (P j)
def FieldAndCenterDimensionProperties : Prop := ∀ (W : DynamicalFieldData) (K T : W.F), IsClosedInvariantField K → IsClosedInvariantField T → (K < T → transcendenceDegree K < transcendenceDegree T) ∧ ∀ O, HasDenseRange O → (∃! j, HasCenterDimension O K j) ∧
  (K ≤ T → ∀ j j', HasCenterDimension O K j → HasCenterDimension O T j' → j ≤ j' ∧ j' + transcendenceDegree K ≤ j + transcendenceDegree T)
def SeparationExtendsToAllModels : Prop := ∀ (W : DynamicalFieldData) (K T : W.F) (m : DynamicalModel W.s W.d T), IsClosedInvariantField K → K ≤ T → ValuationSeparatesConjugate K m → IsCompatibleWithAllModels K T
def InvariantFieldsCountable : Prop := ∀ W : DynamicalFieldData, {K : W.F | IsClosedInvariantField K}.Countable
def MaximalPropertySubfieldExists : Prop := ∀ (W : DynamicalFieldData) (T : W.F), IsClosedInvariantField T → ∃ K, IsMaximalPropertySubfield H K T
def PropertyStableUnderControlledStep : Prop := ∀ (W : DynamicalFieldData) (K T : W.F), H W K → IsMonomialExtension K T → H W T
def IsAdmissibleFieldPredicate : Prop := ∀ W : DynamicalFieldData, H W ⊥ ∧ ∀ K, H W K → IsClosedInvariantField K
def InvariantStructureCriterion : Prop := ∀ (W : DynamicalFieldData) (K T : W.F), IsInvarianceSaturated K T → ¬ IsCompatibleWithAllModels K T → (∀ K' ≤ T, H W K' → K' ≤ K) → IsMonomialExtension K T
def ControlledStepValuationIdentity : Prop := ∀ (W : DynamicalFieldData) (K T : W.F), IsMonomialExtension K T → ∃ (u : W.Ω) (b n : ℕ) (a a' : Fin n → W.Ω), u ∉ K ∧ T = algebraicClosureOfSet (insert u K) ∧ 0 < b ∧ a ≠ 0 ∧ a' ≠ 0 ∧
  (∀ i, a i ∈ K ∧ a' i ∈ K) ∧ (∀ x, (W.s ^ b) x ∈ K ↔ x ∈ K) ∧ (W.s ^ b) u / u ^ W.d ^ b ∈ K ∧ ∀ V : W.V, Over ℂ V →
    V.valuation ((W.s ^ b) u) * maxValuation2 V ((W.s ^ b) ∘ a') * maxValuation2 V a ^ W.d ^ b = (V.valuation u * maxValuation2 V a') ^ W.d ^ b * maxValuation2 V ((W.s ^ b) ∘ a)
def ZeroResidueDimensionImpliesZeroTrdeg : Prop := ∀ (W : DynamicalFieldData) (O : W.V) (T : W.F), IsAdmissible18 h O → IsClosedInvariantField T → HasCenterDimension O T 0 → transcendenceDegree T = 0
def SaturationObstruction : Prop := ∀ (W : DynamicalFieldData) (O : W.V) (K₀ K T : W.F), IsAdmissible18 h O → IsInvarianceSaturated K T → IsMaximalPropertySubfield H K₀ K → IsSaturated2 O K₀ K → HasNoSaturatedProperSubfield O T → ¬ IsCompatibleWithAllModels K T
def SaturationAtDegree (n : ℕ) : Prop := ∀ (W : DynamicalFieldData) (O : W.V) (K₀ T : W.F), IsAdmissible18 h O → IsClosedInvariantField T → transcendenceDegree T = n → IsMaximalPropertySubfield H K₀ T → IsSaturated2 O K₀ T
def SaturationDescentForMonomialTower : Prop := ∀ (W : DynamicalFieldData) (O : W.V) (K' K T : W.F), IsAdmissible18 h O → IsMonomialExtension K' K → IsMonomialExtension K T → IsSaturated2 O K' K → ¬ HasNoSaturatedProperSubfield O T
def SaturationDescentForMonomialExtension : Prop := SaturationObstruction H h → ∀ (W : DynamicalFieldData) (O : W.V) (K' K T : W.F), (∀ n < transcendenceDegree T, SaturationAtDegree H h n) → IsAdmissible18 h O → IsInvarianceSaturated K' K → IsCompatibleWithAllModels K' K →
  (∀ K₁ ≤ K, H W K₁ → K₁ ≤ K') → IsMonomialExtension K T → IsSaturated2 O K' K → ¬ HasNoSaturatedProperSubfield O T

section join
variable {H h} (periodLattice5 : FieldAndCenterDimensionProperties) {W : DynamicalFieldData} {O : W.V} (o : HasDenseRange O)
include periodLattice5
theorem exists_maximal_invariant_below {K T : W.F} (k : IsClosedInvariantField K) (t : IsClosedInvariantField T) (l : K < T) : ∃ K', K ≤ K' ∧ IsInvarianceSaturated K' T := by
  obtain ⟨_, ⟨K', ⟨a, b, c⟩, rfl⟩, m⟩ := Set.exists_max_image (transcendenceDegree '' {K' | IsClosedInvariantField K' ∧ K ≤ K' ∧ K' < T}) id
    ((Set.finite_lt_nat (transcendenceDegree T)).subset (by rintro _ ⟨x, ⟨a, -, c⟩, rfl⟩; exact (periodLattice5 W x T a t).1 c)) ⟨_, K, ⟨k, le_rfl, l⟩, rfl⟩
  exact ⟨K', b, a, t, c, fun x p q r => (m _ ⟨x, ⟨p, b.trans q.le, r⟩, rfl⟩).not_gt ((periodLattice5 W K' x a p).1 q)⟩
include o
theorem IsSaturated2.trans {A B C : W.F} (b : IsClosedInvariantField B) : IsSaturated2 O A B → IsSaturated2 O B C → IsSaturated2 O A C := by
  rintro ⟨i, j, p, q, e⟩ ⟨j', k, q', r, e'⟩
  obtain rfl := ((periodLattice5 W B B b b).2 O o).1.unique q q'
  exact ⟨i, k, p, r, by omega⟩
theorem IsSaturated2.up {A B C : W.F} (a : IsClosedInvariantField A) (b : IsClosedInvariantField B) (c : IsClosedInvariantField C) (selectedCoordinates : A ≤ B) (hBLeC : B ≤ C) : IsSaturated2 O A C → IsSaturated2 O B C := by
  rintro ⟨i, k, p, r, e⟩
  obtain ⟨j, q⟩ := ((periodLattice5 W B B b b).2 O o).1.exists
  have := ((periodLattice5 W A B a b).2 O o).2 selectedCoordinates i j p q
  have := ((periodLattice5 W B C b c).2 O o).2 hBLeC j k q r
  exact ⟨j, k, q, r, by omega⟩
end join

theorem reduction_main (periodLattice5 : FieldAndCenterDimensionProperties) (hGrading4 : MaximalPropertySubfieldExists H) (slotDegree : PropertyStableUnderControlledStep H) (g : InvariantStructureCriterion H) (st : SaturationObstruction H h) (hChartPullback : SaturationDescentForMonomialTower h) (hBoundedSpec2 : SaturationDescentForMonomialExtension H h) (n : ℕ) : SaturationAtDegree H h n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro W O K₀ T scaleChain t rfl ⟨hBase, le, h0, hEntrywise⟩
  by_cases u : HasNoSaturatedProperSubfield O T
  swap
  · simp only [HasNoSaturatedProperSubfield, not_forall, not_not] at u
    obtain ⟨K, k, l, s⟩ := u
    obtain ⟨K₁, q⟩ := hGrading4 W K k
    exact ((ih _ ((periodLattice5 W K T k t).1 l) W O K₁ K scaleChain k rfl q).trans periodLattice5 scaleChain.1 k s).up periodLattice5 scaleChain.1 q.1 hBase t
      (hEntrywise _ (q.2.1.trans l.le) q.2.2.1) le
  rcases le.eq_or_lt with rfl | lt
  · obtain ⟨j, q⟩ := ((periodLattice5 W K₀ K₀ t t).2 O scaleChain.1).1.exists
    exact ⟨j, j, q, q, rfl⟩
  obtain ⟨K, l, m⟩ := exists_maximal_invariant_below periodLattice5 hBase t lt
  have q : IsMaximalPropertySubfield H K₀ K := ⟨hBase, l, h0, fun x a b => hEntrywise x (a.trans m.2.2.1.le) b⟩
  have s := ih _ ((periodLattice5 W K T m.1 t).1 m.2.2.1) W O K₀ K scaleChain m.1 rfl q
  have hStep := g W K T m (st W O K₀ K T scaleChain m q s u) fun x a b => (hEntrywise x a b).trans l
  rcases l.eq_or_lt with rfl | hSteps
  · exact absurd (hEntrywise T le_rfl (slotDegree W _ T h0 hStep)) lt.not_ge
  obtain ⟨K', l', m'⟩ := exists_maximal_invariant_below periodLattice5 hBase m.1 hSteps
  have s' := s.up periodLattice5 scaleChain.1 hBase m'.1 m.1 l' m'.2.2.1.le
  have hh : ∀ K₁ ≤ K, H W K₁ → K₁ ≤ K' := fun x a b => (q.2.2.2 x a b).trans l'
  by_cases r : IsCompatibleWithAllModels K' K
  · exact absurd u (hBoundedSpec2 st W O K' K T ih scaleChain m' r hh hStep s')
  · exact absurd u (hChartPullback W O K' K T scaleChain (g W K' K m' r hh) hStep s')

end Bound2.W
