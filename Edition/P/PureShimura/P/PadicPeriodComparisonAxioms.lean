/- Reading edition
Defines p-adic valued field data, Galois representations with continuity, and axiom
packages for a comparison map, cyclotomic characters, Galois descent of fixed fields, and
existence of tangent frames.
-/

import P.PureShimura.F.FrobeniusAndCartanCoreStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.AdicBranch
open Matrix Filter Topology
open Transfer4 (RulePiece)

abbrev IsIntegralAutomorph := ℂ ≃+* ℂ
structure Upper (p : ℕ) [Fact p.Prime] where
  v : RulePiece p
  K : Subfield ℂ
  W : Subring ℂ
  j : ℚ_[p] →+* ℂ
  hW : ∀ a, a ∈ W ↔ a ∈ K ∧ v.ν a ≤ 1
  hj : ∀ a, j a ∈ K ∧ v.ν (j a) = ‖a‖
  torsion_bound_of_projection_inputs : ∀ x : ℕ → ℂ, Tendsto (fun i => v.ν (x (i + 1) - x i)) atTop (𝓝 0) →
    ∃ a, Tendsto (fun i => v.ν (x i - a)) atTop (𝓝 0) ∧ ((∀ i, x i ∈ K) → a ∈ K)
  exists_poly_derivation_extends : (∀ a ∈ K, v.ν a < 1 → v.ν a ≤ (p : ℝ)⁻¹) ∧ ∀ a, v.ν a ≤ 1 → ∃ b ∈ K, v.ν (a - b) < 1
  den : ∀ a (ε : ℝ), 0 < ε → ∃ b, IsAlgebraic K b ∧ v.ν (a - b) < ε
  hTransfer5 : ∀ a, v.σ a ∈ K ↔ a ∈ K
variable {p n : ℕ} [Fact p.Prime] (u : Upper p)
def Upper.G (b : Finset ℂ) : Set IsIntegralAutomorph := {σ | (∀ a, u.v.ν (σ a) = u.v.ν a) ∧ (∀ a ∈ u.K, σ a = a) ∧ ∀ a ∈ b, σ a = a}
def Upper.AllAlgebraic (b : Finset ℂ) : Prop := ∀ a ∈ b, IsAlgebraic u.K a
def IsCompatibleRepresentation (G : Set IsIntegralAutomorph) (AllAlgebraic : Finset ℂ → Prop) (ρ : IsIntegralAutomorph → SquareMatrix n ℤ_[p]) : Prop := ρ 1 = 1 ∧ (∀ σ ∈ G, ∀ τ ∈ G, ρ (σ * τ) = ρ σ * ρ τ) ∧
  ∀ ε : ℝ, 0 < ε → ∃ b, AllAlgebraic b ∧ ∀ σ ∈ G, (∀ a ∈ b, σ a = a) → ∀ i i', ‖(ρ σ - 1) i i'‖ < ε
def Upper.DegreeCompatible (b : Finset ℂ) (ρ : IsIntegralAutomorph → SquareMatrix n ℤ_[p]) : Prop := u.AllAlgebraic b ∧ IsCompatibleRepresentation (u.G b) u.AllAlgebraic ρ
def cartan_form_lie_y (A : SquareMatrix n ℤ_[p]) : SquareMatrix n ℚ_[p] := A.map (↑)
abbrev ArithmeticCompatibleForms (n : ℕ) (R : Type) [CommRing R] := MvPolynomial (Fin n × Fin n) R
def ev {R : Type} [CommRing R] (j : ℚ_[p] →+* R) (Q : ArithmeticCompatibleForms n ℚ_[p]) (A : SquareMatrix n R) : R := MvPolynomial.eval₂ j (fun i => A i.1 i.2) Q
def AnnihilatesExpSeries (j : ℚ_[p] →+* ℂ) (Q : ArithmeticCompatibleForms n ℚ_[p]) (Θ : SquareMatrix n ℂ) : Prop := ∀ N, Polynomial.X ^ N ∣ ev (Polynomial.C.comp j) Q
  (∑ i ∈ Finset.range N, (Polynomial.X : Polynomial ℂ) ^ i • (((i.factorial : ℂ)⁻¹ • Θ ^ i).map Polynomial.C))
def IsCyclotomicCharacter2 (σ : IsIntegralAutomorph) (z : ℤ_[p]ˣ) : Prop := ∀ (i : ℕ) (ζ : ℂ), ζ ^ p ^ i = 1 → σ ζ = ζ ^ z.1.appr i
def TransportCompatible (O : Subring ℂ) (s : O →+* ℂ) (G G' : Set IsIntegralAutomorph) (ρ ρ' : IsIntegralAutomorph → SquareMatrix n ℤ_[p]) : Prop := ∀ σ ∈ G, ∀ σ' ∈ G',
  (∀ a a' : O, σ a = a' → σ' (s a) = s a') → ρ' σ' = ρ σ
structure LocalModelGrowth (e : PowerSeries u.W →+* ℂ) (O : Subring ℂ) : Prop where
  inj : Function.Injective e
  alg : ∀ a : ℂ, IsAlgebraic e.range a
  int : ∀ a, a ∈ O ↔ IsIntegral e.range a
def fixingAutomorphisms {A : Type} [CommRing A] (e : A →+* ℂ) : Set IsIntegralAutomorph := {σ | ∀ f, σ (e f) = e f}
def ReductionCompatible2 (e : PowerSeries u.W →+* ℂ) (u' : Upper p) (s : ℂ →+* ℂ) : Prop :=
  ∀ f, s (e f) ∈ u'.W ∧ (u'.v.ν (s (e f)) < 1 ↔ (p : PowerSeries u.W) ∣ f)
structure MainAssembly2 (S : Upper p → (IsIntegralAutomorph → SquareMatrix n ℤ_[p]) → SquareMatrix n ℂ) : Prop where
  exists_integral_conjugate : ∀ (u : Upper p) b ρ ρ' (h : SquareMatrix n ℚ_[p]), u.DegreeCompatible b ρ → u.DegreeCompatible b ρ' → (∀ σ ∈ u.G b, h * cartan_form_lie_y (ρ σ) = cartan_form_lie_y (ρ' σ) * h) →
    h.map u.j * S u ρ = S u ρ' * h.map u.j
  nat : ∀ (u u' : Upper p) (s : ℂ →+* ℂ) b b' ρ ρ', (∀ a, u'.v.ν (s a) = u.v.ν a) → (∀ a ∈ u.K, s a ∈ u'.K) → u.DegreeCompatible b ρ →
    u'.DegreeCompatible b' ρ' → TransportCompatible ⊤ (s.comp (Subring.subtype ⊤)) (u.G b) (u'.G b') ρ ρ' → S u' ρ' = (S u ρ).map s
  continuous_eval3 : ∀ (u : Upper p) b ρ, u.DegreeCompatible b ρ → ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ ρ', u.DegreeCompatible b ρ' →
    (∀ σ ∈ u.G b, ∀ i i', ‖(ρ' σ - ρ σ) i i'‖ < η) → ∀ i i', u.v.ν ((S u ρ' - S u ρ) i i') < ε
  loc : ∀ (u : Upper p) b ρ Q, u.DegreeCompatible b ρ → (∀ σ ∈ u.G b, ev (RingHom.id _) Q (cartan_form_lie_y (ρ σ)) = 0) → AnnihilatesExpSeries u.j Q (S u ρ)
  cyc : ∀ (u : Upper p) b ρ (w : Fin n → ℤ), u.DegreeCompatible b ρ → (∀ σ ∈ u.G b, ∀ z : ℤ_[p]ˣ, IsCyclotomicCharacter2 σ z → ρ σ = diagonal fun i => (z ^ w i).1) →
    S u ρ = diagonal fun i => (w i : ℂ)
  arithmetic_action_preserves_curve : ∀ (u : Upper p) (e : PowerSeries u.W →+* ℂ) (O : Subring ℂ) (s₀ : O →+* ℂ) ρ ρ₀ (Q : ArithmeticCompatibleForms n ℚ_[p]), LocalModelGrowth u e O → IsCompatibleRepresentation (fixingAutomorphisms e) (fun _ => True) ρ →
    (∀ V : ValuationSubring ℂ, (∀ f, e f ∈ V) → (p : ℂ)⁻¹ ∈ V → ∀ σ ∈ fixingAutomorphisms e, (∀ a ∈ V, V.valuation (σ a - a) < 1) → ρ σ = 1) →
    (∀ f (a : O), a.1 = e f → s₀ a = (PowerSeries.constantCoeff f : u.W).1) → u.DegreeCompatible ∅ ρ₀ → TransportCompatible O s₀ (fixingAutomorphisms e) (u.G ∅) ρ ρ₀ →
    (∀ (u' : Upper p) (s : ℂ →+* ℂ) ρ', ReductionCompatible2 u e u' s → u'.DegreeCompatible ∅ ρ' → TransportCompatible ⊤ (s.comp (Subring.subtype ⊤)) (fixingAutomorphisms e) (u'.G ∅) ρ ρ' → ev u'.j Q (S u' ρ') = 0) →
    ev u.j Q (S u ρ₀) = 0
def PadicComparisonExists : Prop := ∀ (p n : ℕ) [Fact p.Prime], 2 < p → ∃ S, MainAssembly2 (p := p) (n := n) S
def GaloisFixedFieldDescent : Prop := ∀ (p : ℕ) [Fact p.Prime] (u : Upper p) (a : ℂ), 2 < p → ((∀ σ ∈ u.G ∅, σ a = a) → a ∈ u.K) ∧
  (a ∈ u.K → u.v.σ a = a → a ∈ u.j.range)

def IsAdmissible14 (D : Datum2) (Q : MvPolynomial (Fin D.n) ℚ) : Prop := ∀ x : Vec2 D.n ℚ,
  ∑ i, MvPolynomial.pderiv i Q * ((ad D.L ℚ x).map MvPolynomial.C *ᵥ MvPolynomial.X) i = 0
def CombinedMaskIndex {D : Datum2} (C : D.ThetaFamilyData) (σ : IsIntegralAutomorph) (y y' : Vec2 D.n ℝ) (a : SquareMatrix D.n ℤ_[p]) : Prop := ∃ w, C.GaloisCompatibleData σ y y' w ∧
  ∀ j i i', (p : ℤ_[p]) ^ j ∣ a i i' - (w (p ^ j) i i' : ℤ_[p])
def TangentFrameCondition (S : Scheme2) : Prop := ∀ D, Top.IsVariableOrZero D → ∀ y k, (S.C D).Support2 k y → ∀ r : ℕ, 0 < r → ∃ (p : ℕ) (_ : Fact p.Prime) (j : ℚ_[p] →+* ℂ)
  (θ : Vec2 D.n ℂ) (ε : ℤˣ), ¬ p ∣ r ∧ (∀ Q, IsAdmissible14 D Q → MvPolynomial.aeval θ Q = MvPolynomial.aeval (ε • Complex.I • permutationTags D.y₀) Q) ∧
    ∀ (k' : Top.TriBits) (Q : ArithmeticCompatibleForms D.n ℚ_[p]), FiniteDimensional ℚ k' →
      (∀ σ a, (∀ z ∈ k', σ z = z) → CombinedMaskIndex (S.C D) σ y y a → ev (RingHom.id _) Q (cartan_form_lie_y a) = 0) → AnnihilatesExpSeries j Q (ad D.L ℂ θ)

end PureShimura2.AdicBranch
