/- Reading edition
Defines bounded polynomial charts with rational coordinate recovery and tangent dimension
bounds, then proves that their existence is expressible by formulas.
-/

import P.UniformPoints.U.UniformLevelBoundReduction
import P.Hypersurfaces.D.DefinablePolynomialPredicates
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace UniformPoints2.BoundedPolynomialCharts
open MvPolynomial Complexes.FirstOrder3 SmoothHypersurfaces2.Vojta.Definable2

section cmFieldPropertiesProof
variable {ι κ ν : Type} [Fintype κ] (P : MvPolynomial ι ℂ) (A : κ → MvPolynomial ι ℂ) (Q : Option ι → MvPolynomial κ ℂ)
  (F : κ × ν → MvPolynomial κ ℂ)
def IsNormalizedChartPoint (z : ι → ℂ) (c : κ) (q : κ → ℂ) : Prop := eval z P = 0 ∧ eval z (A c) ≠ 0 ∧ ∀ i, eval z (A c) * q i = eval z (A i)
def HasNonvanishingChartPoint (o : κ) : Prop := ∃ z q, IsNormalizedChartPoint P A z o q ∧ (∀ i, q i ≠ 0) ∧ eval q (Q none) ≠ 0
def hVolumeBound (o : κ) : Prop := ∀ z q, IsNormalizedChartPoint P A z o q → ∀ i, eval q (Q (some i)) = z i * eval q (Q none)
def satisfiesChartEquations (c : κ) (q : κ → ℂ) : Prop := ∀ l, eval q (F (c, l)) = 0
def hTotalLe : Prop := ∀ z c q, IsNormalizedChartPoint P A z c q → satisfiesChartEquations F c q
def isChartTangent (c : κ) (q w : κ → ℂ) : Prop := ∀ l, ∑ i, w i * eval q (pderiv i (F (c, l))) = 0
def Target3 (n : ℕ) (c : κ) (q : κ → ℂ) : Prop := ∃ J : Fin n → κ, ∀ w : κ → ℂ, isChartTangent F c q w → (∀ j, w (J j) = 0) → w = 0
def hasBoundedTangentDimension (n : ℕ) : Prop := ∀ c q, satisfiesChartEquations F c q → Target3 F n c q
def hasBoundedChartData (ν : Type) (b n : ℕ) (o : κ) : Prop := (∃ Q : Option ι → MvPolynomial κ ℂ, (∀ j, (Q j).totalDegree ≤ b) ∧ HasNonvanishingChartPoint P A Q o ∧ hVolumeBound P A Q o) ∧
  ∃ F : κ × ν → MvPolynomial κ ℂ, (∀ j, (F j).totalDegree ≤ b) ∧ hTotalLe P A F ∧ hasBoundedTangentDimension F n
def admitsBoundedChart (ν : Type) (b n : ℕ) (o : κ) : Prop := ∃ A : κ → MvPolynomial ι ℂ, (∀ j, (A j).totalDegree ≤ b) ∧ hasBoundedChartData P A ν b n o
end cmFieldPropertiesProof

theorem exists_bounded_chart_iff (b n : ℕ) (P : MvPolynomial (Fin (n + 1)) ℂ) : (∃ M ≤ b, admitsBoundedChart P (Fin b) b n (0 : Fin (M + 1))) ↔ upperThreshold b P :=
  exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
    ⟨fun ⟨h1, ⟨Q, h2, r1, r2⟩, F, h3, hPart9, hExtend12⟩ => ⟨Q, fun c l => F (c, l), h1, h2, fun c l => h3 (c, l), r1, r2, hPart9,
      fun c q h => (hExtend12 c q h).imp fun _ g w u v => g w u (congrFun v)⟩,
    fun ⟨Q, F, h1, h2, h3, r1, r2, hPart9, hExtend12⟩ => ⟨h1, ⟨Q, h2, r1, r2⟩, fun p => F p.1 p.2, fun p => h3 p.1 p.2, hPart9,
      fun c q h => (hExtend12 c q h).imp fun _ g w u v => g w u (_root_.funext v)⟩⟩

def HasIndexedScaledHomogeneousExpansion (Γ : EncodedContext) {ι κ : Γ.α → Type} [∀ a, NatCoded (ι a)] [∀ a, NatCoded (κ a)] (A : ∀ a, κ a → MvPolynomial (ι a) ℂ) : Prop :=
  IsDefinablePolynomialFamily (Γ.finiteIndex κ) (ι := fun z => ι z.1) fun z => A z.1 z.2

variable {Γ : EncodedContext} {ι κ ν : Γ.α → Type} [∀ a, NatCoded (ι a)] [∀ a, NatCoded (κ a)] [∀ a, NatCoded (ν a)] [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)]
  [∀ a, Fintype (ν a)] {b n : Γ.α → ℕ} {P : ∀ a, MvPolynomial (ι a) ℂ} {A : ∀ a, κ a → MvPolynomial (ι a) ℂ}
  {Q : ∀ a, Option (ι a) → MvPolynomial (κ a) ℂ} {F : ∀ a, κ a × ν a → MvPolynomial (κ a) ℂ} {z : ∀ a, ι a → ℂ} {c : ∀ a, κ a}
  {q w : ∀ a, κ a → ℂ} (K : Complexes.FirstOrder3.GaloisBasis)
include K
theorem polynomial_family_pullback_apply {Δ : EncodedContext} {σ : Δ.α → Γ.α} (μ : HomogeneousSelfMap Γ Δ σ) (h : HasIndexedScaledHomogeneousExpansion Γ A) {j : ∀ x, κ (σ x)} (hj : Datum2 Δ j) :
    IsDefinablePolynomialFamily Δ fun x => A (σ x) (j x) := by
  have m := finiteIndex K μ hj
  unfold HasIndexedScaledHomogeneousExpansion at h
  have a := is_polynomial_comp K m h
  exact a
theorem polynomial_family_pullback {Δ : EncodedContext} {σ : Δ.α → Γ.α} (μ : HomogeneousSelfMap Γ Δ σ) (h : HasIndexedScaledHomogeneousExpansion Γ A) : HasIndexedScaledHomogeneousExpansion Δ fun x => A (σ x) := by
  have m := computable_comp3 K μ (is_morphism_finiteIndex_fst K (Γ := Δ) (ι := fun x => κ (σ x)))
  have d := isIndex_fiber_snd K (Γ := Δ) (ι := fun x => κ (σ x))
  have a := polynomial_family_pullback_apply K m h d
  exact a
theorem polynomial_family_apply (h : HasIndexedScaledHomogeneousExpansion Γ A) (hc : Datum2 Γ c) : IsDefinablePolynomialFamily Γ fun a => A a (c a) := polynomial_family_pullback_apply K (morphism_id K) h hc
theorem isFormula_exists_bounded_polynomials (t : IsPrimrecBoundedIndex Γ ι) (t' : IsPrimrecBoundedIndex Γ κ) (hb : bigN Γ b) {Φ : ∀ a, (κ a → MvPolynomial (ι a) ℂ) → Prop}
    (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ A : ∀ x, κ (σ x) → MvPolynomial (ι (σ x)) ℂ, HasIndexedScaledHomogeneousExpansion Δ A → IsFormula Δ fun x => Φ (σ x) (A x)) :
    IsFormula Γ fun a => ∃ A : κ a → MvPolynomial (ι a) ℂ, (∀ j, (A j).totalDegree ≤ b a) ∧ Φ a A := by
  have y := isType_fin_arrow2 K (isType_option2 K t) hb
  have e := ((K.right_base_of_compatible_forms Γ ι t).1 b hb).1
  refine isFormula_congr (isFormula_exists_matrix K y t' (Φ := fun a x => Φ a fun j => polyOfCoeffs9 (x j)) fun Δ σ μ x hx => ?_) fun a =>
    ⟨fun ⟨x, g⟩ => ⟨_, fun j => (e a _).2 ⟨x j, rfl⟩, g⟩, fun ⟨A, g, g'⟩ => ?_⟩
  · refine h Δ σ μ (fun u j => polyOfCoeffs9 (x u j)) ?_
    have m := is_morphism_finiteIndex_fst K (Γ := Δ) (ι := fun u => κ (σ u))
    have M := computable_comp3 K μ m
    have d := isIndex_fiber_snd K (Γ := Δ) (ι := fun u => κ (σ u))
    have x₁ := isMatrix_comp K m hx
    have r := isMatrix_row K x₁ d
    have t₁ := is_index_comp K M t
    have b₁ := is_nat_comp K M hb
    have a := isPolyFamily_wordPoly K t₁ b₁ r
    exact a
  · choose x hx using fun j => (e a (A j)).1 (g j)
    exact ⟨x, (_root_.funext hx : A = _) ▸ g'⟩

theorem hSubCompl (t : IsPrimrecBoundedIndex Γ ι) (t' : IsPrimrecBoundedIndex Γ κ) (hP : IsDefinablePolynomialFamily Γ P) (hA : HasIndexedScaledHomogeneousExpansion Γ A) (hz : Vec2 Γ z) (hc : Datum2 Γ c) (hq : Vec2 Γ q) :
    IsFormula Γ fun a => IsNormalizedChartPoint (P a) (A a) (z a) (c a) (q a) := by
  have a1 := is_formula_eq_zero K (isScalar_eval K t hP hz)
  have e := isScalar_eval K t (polynomial_family_apply K hA hc) hz
  have a2 := isFormula_negation K (is_formula_eq_zero K e)
  have a3 := isFormula_forall_index K t' (Φ := fun a i => eval (z a) (A a (c a)) * q a i = eval (z a) (A a i)) fun Δ σ μ i hi => by
    have e₁ := is_scalar_comp K μ e
    have q₁ := isScalar_apply_comp K μ hq hi
    have p := polynomial_family_pullback_apply K μ hA hi
    have t₁ := is_index_comp K μ t
    have z₁ := flattenMatrix K μ hz
    have a := isFormula_scalar_eq K (isScalar_mul K e₁ q₁) (isScalar_eval K t₁ p z₁)
    exact a
  have a := isFormula_and2 K a1 (isFormula_and2 K a2 a3)
  exact a
theorem isFormula_exists_chart_point (t : IsPrimrecBoundedIndex Γ ι) (t' : IsPrimrecBoundedIndex Γ κ) (hP : IsDefinablePolynomialFamily Γ P) (hA : HasIndexedScaledHomogeneousExpansion Γ A) (hQ : HasIndexedScaledHomogeneousExpansion Γ Q) (hc : Datum2 Γ c) :
    IsFormula Γ fun a => HasNonvanishingChartPoint (P a) (A a) (Q a) (c a) := by
  have q0 := polynomial_family_apply K hQ (isIndex_none K (Γ := Γ) (ι := ι))
  refine isFormula_exists_vector K t (Φ := fun a z => ∃ q, IsNormalizedChartPoint (P a) (A a) z (c a) q ∧ (∀ i, q i ≠ 0) ∧ eval q (Q a none) ≠ 0) fun Δ σ μ z hz => ?_
  have y := is_index_comp K μ t'
  refine isFormula_exists_vector K y (Φ := fun u q => IsNormalizedChartPoint (P (σ u)) (A (σ u)) (z u) (c (σ u)) q ∧ (∀ i, q i ≠ 0) ∧ eval q (Q (σ u) none) ≠ 0)
    fun Θ θ μ' q hq => ?_
  have M := computable_comp3 K μ μ'
  have t₁ := is_index_comp K M t
  have t₂ := is_index_comp K M t'
  have P₁ := is_polynomial_comp K M hP
  have A₁ := polynomial_family_pullback K M hA
  have z₁ := flattenMatrix K μ' hz
  have c₁ := isIndex_comp K M hc
  have q₁ := is_polynomial_comp K M q0
  have a1 := hSubCompl K t₁ t₂ P₁ A₁ z₁ c₁ hq
  have a2 := isFormula_forall_index K t₂ (Φ := fun u i => q u i ≠ 0) fun _ _ m i hi => by
    have a := isFormula_negation K (is_formula_eq_zero K (isScalar_apply_comp K m hq hi))
    exact a
  have a3 := isFormula_negation K (is_formula_eq_zero K (isScalar_eval K t₂ q₁ hq))
  have a := isFormula_and2 K a1 (isFormula_and2 K a2 a3)
  exact a
theorem isFormula_recovers_coordinates (t : IsPrimrecBoundedIndex Γ ι) (t' : IsPrimrecBoundedIndex Γ κ) (hP : IsDefinablePolynomialFamily Γ P) (hA : HasIndexedScaledHomogeneousExpansion Γ A) (hQ : HasIndexedScaledHomogeneousExpansion Γ Q) (hc : Datum2 Γ c) :
    IsFormula Γ fun a => hVolumeBound (P a) (A a) (Q a) (c a) := by
  have q0 := polynomial_family_apply K hQ (isIndex_none K (Γ := Γ) (ι := ι))
  refine isFormula_forall_vector K t (Φ := fun a z => ∀ q, IsNormalizedChartPoint (P a) (A a) z (c a) q → ∀ i, eval q (Q a (some i)) = z i * eval q (Q a none))
    fun Δ σ μ z hz => ?_
  have y := is_index_comp K μ t'
  refine isFormula_forall_vector K y (Φ := fun u q => IsNormalizedChartPoint (P (σ u)) (A (σ u)) (z u) (c (σ u)) q →
    ∀ i, eval q (Q (σ u) (some i)) = z u i * eval q (Q (σ u) none)) fun Θ θ μ' q hq => ?_
  have M := computable_comp3 K μ μ'
  have t₁ := is_index_comp K M t
  have t₂ := is_index_comp K M t'
  have P₁ := is_polynomial_comp K M hP
  have A₁ := polynomial_family_pullback K M hA
  have Q₁ := polynomial_family_pullback K M hQ
  have z₁ := flattenMatrix K μ' hz
  have c₁ := isIndex_comp K M hc
  have q₁ := is_polynomial_comp K M q0
  have a1 := hSubCompl K t₁ t₂ P₁ A₁ z₁ c₁ hq
  have e := isScalar_eval K t₂ q₁ hq
  have a2 := isFormula_forall_index K t₁ (Φ := fun u i => eval (q u) (Q (σ (θ u)) (some i)) = z (θ u) i * eval (q u) (Q (σ (θ u)) none))
    fun _ _ m i hi => by
    have s := isIndex_some K hi
    have p := polynomial_family_pullback_apply K m Q₁ s
    have t₃ := is_index_comp K m t₂
    have q₂ := flattenMatrix K m hq
    have e₁ := isScalar_eval K t₃ p q₂
    have e₂ := isScalar_apply_comp K m z₁ hi
    have e₃ := is_scalar_comp K m e
    have a := isFormula_scalar_eq K e₁ (isScalar_mul K e₂ e₃)
    exact a
  have a := isFormula_imp K a1 a2
  exact a
theorem isFormula_satisfies_chart_equations (t' : IsPrimrecBoundedIndex Γ κ) (t'' : IsPrimrecBoundedIndex Γ ν) (hF : HasIndexedScaledHomogeneousExpansion Γ F) (hc : Datum2 Γ c) (hq : Vec2 Γ q) : IsFormula Γ fun a => satisfiesChartEquations (F a) (c a) (q a) :=
  isFormula_forall_index K t'' (Φ := fun a l => eval (q a) (F a (c a, l)) = 0) fun Δ σ μ l hl => by
    have c₁ := isIndex_comp K μ hc
    have d := isIndex_pair K c₁ hl
    have p := polynomial_family_pullback_apply K μ hF d
    have t₁ := is_index_comp K μ t'
    have q₁ := flattenMatrix K μ hq
    have a := is_formula_eq_zero K (isScalar_eval K t₁ p q₁)
    exact a
theorem isFormula_chart_equations_vanish (t : IsPrimrecBoundedIndex Γ ι) (t' : IsPrimrecBoundedIndex Γ κ) (t'' : IsPrimrecBoundedIndex Γ ν) (hP : IsDefinablePolynomialFamily Γ P) (hA : HasIndexedScaledHomogeneousExpansion Γ A) (hF : HasIndexedScaledHomogeneousExpansion Γ F) :
    IsFormula Γ fun a => hTotalLe (P a) (A a) (F a) := by
  refine isFormula_forall_vector K t (Φ := fun a z => ∀ c q, IsNormalizedChartPoint (P a) (A a) z c q → satisfiesChartEquations (F a) c q) fun Δ₁ σ₁ m₁ z hz => ?_
  have y₁ := is_index_comp K m₁ t'
  refine isFormula_forall_index K y₁ (Φ := fun u c => ∀ q, IsNormalizedChartPoint (P (σ₁ u)) (A (σ₁ u)) (z u) c q → satisfiesChartEquations (F (σ₁ u)) c q) fun Δ₂ σ₂ m₂ c hc => ?_
  have y₂ := is_index_comp K m₂ y₁
  refine isFormula_forall_vector K y₂ (Φ := fun u q => IsNormalizedChartPoint (P (σ₁ (σ₂ u))) (A (σ₁ (σ₂ u))) (z (σ₂ u)) (c u) q → satisfiesChartEquations (F (σ₁ (σ₂ u))) (c u) q)
    fun Δ σ m₃ q hq => ?_
  have M₂ := computable_comp3 K m₂ m₃
  have M := computable_comp3 K m₁ M₂
  have t₁ := is_index_comp K M t
  have t₂ := is_index_comp K M t'
  have t₃ := is_index_comp K M t''
  have P₁ := is_polynomial_comp K M hP
  have A₁ := polynomial_family_pullback K M hA
  have F₁ := polynomial_family_pullback K M hF
  have z₁ := flattenMatrix K M₂ hz
  have c₁ := isIndex_comp K m₃ hc
  have a1 := hSubCompl K t₁ t₂ P₁ A₁ z₁ c₁ hq
  have a2 := isFormula_satisfies_chart_equations K t₂ t₃ F₁ c₁ hq
  have a := isFormula_imp K a1 a2
  exact a
theorem isFormula_chart_tangent (t' : IsPrimrecBoundedIndex Γ κ) (t'' : IsPrimrecBoundedIndex Γ ν) (hF : HasIndexedScaledHomogeneousExpansion Γ F) (hc : Datum2 Γ c) (hq : Vec2 Γ q) (hw : Vec2 Γ w) :
    IsFormula Γ fun a => isChartTangent (F a) (c a) (q a) (w a) :=
  isFormula_forall_index K t'' (Φ := fun a l => ∑ i, w a i * eval (q a) (pderiv i (F a (c a, l))) = 0) fun Δ σ μ l hl => by
    have c₁ := isIndex_comp K μ hc
    have d := isIndex_pair K c₁ hl
    have p := polynomial_family_pullback_apply K μ hF d
    have t₁ := is_index_comp K μ t'
    have s := isScalar_sum K t₁ (Φ := fun u i => w (σ u) i * eval (q (σ u)) (pderiv i (F (σ u) (c (σ u), l u)))) fun Θ θ μ' i hi => by
      have M := computable_comp3 K μ μ'
      have t₂ := is_index_comp K M t'
      have p₂ := is_polynomial_comp K μ' p
      have p₃ := isPolyFamily_pderiv K t₂ p₂ hi
      have q₂ := flattenMatrix K M hq
      have e₁ := isScalar_apply_comp K M hw hi
      have a := isScalar_mul K e₁ (isScalar_eval K t₂ p₃ q₂)
      exact a
    have a := is_formula_eq_zero K s
    exact a
theorem isFormula_tangent_determined (t' : IsPrimrecBoundedIndex Γ κ) (t'' : IsPrimrecBoundedIndex Γ ν) (hn : bigN Γ n) (hF : HasIndexedScaledHomogeneousExpansion Γ F) (hc : Datum2 Γ c) (hq : Vec2 Γ q) :
    IsFormula Γ fun a => Target3 (F a) (n a) (c a) (q a) := by
  have y := isType_fin_arrow2 K t' hn
  refine isFormula_exists_index K y (Φ := fun a J => ∀ w : κ a → ℂ, isChartTangent (F a) (c a) (q a) w → (∀ j, w (J j) = 0) → w = 0) fun Δ σ μ J hInd => ?_
  have y₁ := is_index_comp K μ t'
  refine isFormula_forall_vector K y₁ (Φ := fun u w => isChartTangent (F (σ u)) (c (σ u)) (q (σ u)) w → (∀ j, w (J u j) = 0) → w = 0) fun Θ θ μ' w hw => ?_
  have M := computable_comp3 K μ μ'
  have t₂ := is_index_comp K M t'
  have t₃ := is_index_comp K M t''
  have F₁ := polynomial_family_pullback K M hF
  have c₁ := isIndex_comp K M hc
  have q₁ := flattenMatrix K M hq
  have J₁ := isIndex_comp K μ' hInd
  have n₁ := isType_fin K (is_nat_comp K M hn)
  have a1 := isFormula_chart_tangent K t₂ t₃ F₁ c₁ q₁ hw
  have a2 := isFormula_forall_index K n₁ (Φ := fun u j => w u (J (θ u) j) = 0) fun _ _ m j hj => by
    have J₂ := isIndex_comp K m J₁
    have d := isIndex_fin_apply2 K J₂ hj
    have a := is_formula_eq_zero K (isScalar_apply_comp K m hw d)
    exact a
  have a3 := isFormula_vector_eq_zero K t₂ hw
  have a := isFormula_imp K a1 (isFormula_imp K a2 a3)
  exact a
theorem isFormula_bounded_tangent_dimension (t' : IsPrimrecBoundedIndex Γ κ) (t'' : IsPrimrecBoundedIndex Γ ν) (hn : bigN Γ n) (hF : HasIndexedScaledHomogeneousExpansion Γ F) : IsFormula Γ fun a => hasBoundedTangentDimension (F a) (n a) := by
  refine isFormula_forall_index K t' (Φ := fun a c => ∀ q, satisfiesChartEquations (F a) c q → Target3 (F a) (n a) c q) fun Δ σ μ c hc => ?_
  have y := is_index_comp K μ t'
  refine isFormula_forall_vector K y (Φ := fun u q => satisfiesChartEquations (F (σ u)) (c u) q → Target3 (F (σ u)) (n (σ u)) (c u) q) fun Θ θ μ' q hq => ?_
  have M := computable_comp3 K μ μ'
  have t₂ := is_index_comp K M t'
  have t₃ := is_index_comp K M t''
  have F₁ := polynomial_family_pullback K M hF
  have c₁ := isIndex_comp K μ' hc
  have n₁ := is_nat_comp K M hn
  have a1 := isFormula_satisfies_chart_equations K t₂ t₃ F₁ c₁ hq
  have a2 := isFormula_tangent_determined K t₂ t₃ n₁ F₁ c₁ hq
  have a := isFormula_imp K a1 a2
  exact a
theorem isFormula_bounded_chart_data (t : IsPrimrecBoundedIndex Γ ι) (t' : IsPrimrecBoundedIndex Γ κ) (t'' : IsPrimrecBoundedIndex Γ ν) (hb : bigN Γ b) (hn : bigN Γ n) (hP : IsDefinablePolynomialFamily Γ P) (hA : HasIndexedScaledHomogeneousExpansion Γ A) (hc : Datum2 Γ c) :
    IsFormula Γ fun a => hasBoundedChartData (P a) (A a) (ν a) (b a) (n a) (c a) := by
  have o := isType_option2 K t
  have p := isType_prod K t' t''
  have a1 := isFormula_exists_bounded_polynomials K t' o hb (Φ := fun a Q => HasNonvanishingChartPoint (P a) (A a) Q (c a) ∧ hVolumeBound (P a) (A a) Q (c a)) fun Δ σ μ Q hQ => by
    have t₁ := is_index_comp K μ t
    have t₂ := is_index_comp K μ t'
    have P₁ := is_polynomial_comp K μ hP
    have A₁ := polynomial_family_pullback K μ hA
    have c₁ := isIndex_comp K μ hc
    have hAnalytic50 := isFormula_exists_chart_point K t₁ t₂ P₁ A₁ hQ c₁
    have hFormula10 := isFormula_recovers_coordinates K t₁ t₂ P₁ A₁ hQ c₁
    have a := isFormula_and2 K hAnalytic50 hFormula10
    exact a
  have a2 := isFormula_exists_bounded_polynomials K t' p hb (Φ := fun a F => hTotalLe (P a) (A a) F ∧ hasBoundedTangentDimension F (n a)) fun Δ σ μ F hF => by
    have t₁ := is_index_comp K μ t
    have t₂ := is_index_comp K μ t'
    have t₃ := is_index_comp K μ t''
    have P₁ := is_polynomial_comp K μ hP
    have A₁ := polynomial_family_pullback K μ hA
    have n₁ := is_nat_comp K μ hn
    have hAnalytic50 := isFormula_chart_equations_vanish K t₁ t₂ t₃ P₁ A₁ hF
    have hFormula10 := isFormula_bounded_tangent_dimension K t₂ t₃ n₁ hF
    have a := isFormula_and2 K hAnalytic50 hFormula10
    exact a
  have a := isFormula_and2 K a1 a2
  exact a
theorem isFormula_admits_bounded_chart (t : IsPrimrecBoundedIndex Γ ι) (t' : IsPrimrecBoundedIndex Γ κ) (t'' : IsPrimrecBoundedIndex Γ ν) (hb : bigN Γ b) (hn : bigN Γ n) (hP : IsDefinablePolynomialFamily Γ P) (hc : Datum2 Γ c) :
    IsFormula Γ fun a => admitsBoundedChart (P a) (ν a) (b a) (n a) (c a) :=
  isFormula_exists_bounded_polynomials K t t' hb (Φ := fun a A => hasBoundedChartData (P a) A (ν a) (b a) (n a) (c a)) fun Δ σ μ A hA => by
    have t₁ := is_index_comp K μ t
    have t₂ := is_index_comp K μ t'
    have t₃ := is_index_comp K μ t''
    have b₁ := is_nat_comp K μ hb
    have n₁ := is_nat_comp K μ hn
    have P₁ := is_polynomial_comp K μ hP
    have c₁ := isIndex_comp K μ hc
    have a := isFormula_bounded_chart_data K t₁ t₂ t₃ b₁ n₁ P₁ hA c₁
    exact a
end UniformPoints2.BoundedPolynomialCharts

open Complexes.FirstOrder3 SmoothHypersurfaces2.Vojta.Definable2 in
theorem UniformPoints2.BoundedPolynomialCharts.isFormula_bounded_chart_criterion (K : Complexes.FirstOrder3.GaloisBasis) : UniformPoints2.boundedModelUltraproduct := by
  intro Γ b n P hb hn hP
  have t := is_index_fin_succ K hn
  have a1 := ((K.right_base_of_compatible_forms Γ _ t).2 P hP).2.2
  have a2 := is_formula_exists_nat_le K hb (Φ := fun a M => UniformPoints2.BoundedPolynomialCharts.admitsBoundedChart (P a) (Fin (b a)) (b a) (n a) (0 : Fin (M + 1))) fun Δ σ μ M hM => by
    have t₁ := is_index_comp K μ t
    have t₂ := is_index_fin_succ K hM
    have b₁ := is_nat_comp K μ hb
    have t₃ := isType_fin K b₁
    have n₁ := is_nat_comp K μ hn
    have P₁ := is_polynomial_comp K μ hP
    have z : Datum2 Δ fun u => (0 : Fin (M u + 1)) := (isIndex_fin_iff K).2 (constants6 0)
    have a := UniformPoints2.BoundedPolynomialCharts.isFormula_admits_bounded_chart K t₁ t₂ t₃ b₁ n₁ P₁ z
    exact a
  have a := isFormula_imp K a1 (isFormula_congr a2 fun a => UniformPoints2.BoundedPolynomialCharts.exists_bounded_chart_iff (b a) (n a) (P a))
  exact a
