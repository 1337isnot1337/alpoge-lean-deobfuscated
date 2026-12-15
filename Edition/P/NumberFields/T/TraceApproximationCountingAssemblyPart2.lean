/- Reading edition
P.M89471 · One multiplier that detects every good approximation to a trace dual lattice

Notation for this chain. F is a number field of degree d with discriminant Δ, and
L = log|Δ|/d. The house of x is the largest |σ(x)| over the embeddings σ of F in ℂ. For
algebraic integers b₁, …, b_d let b* be the set of g with Tr(g·bᵢ) ∈ ℤ for all i. Taking all
algebraic integers in place of the bᵢ gives the codifferent, which lies in b*.

The goal is traceDualMultiplierStatement, stated in P.M67895. Its hypotheses are G ≥ 1,
house bᵢ ≤ 2G, a dual basis b'ⱼ for the trace form with G · house b'ⱼ ≤ 4, the bound
D ≥ 2 log(2dG) + 2(log(3c) + L) + 5 with c = 2d²·e^L, and 0 < ε ≤ e^(−9D).

It gives one algebraic integer s of house at most R = e^(7D) with this property. Whenever g
lies in b* and s·g is within ε of b* (the distance is measured by the house), there is a y in
F for which the algebraic integers x with x·y in the codifferent form a nonzero ideal I, and
log N(I) + Σ m_w log⁺(R |g − y|_w / ε) ≤ d·D. Here w runs over the infinite places, and m_w
is 1 for a real and 2 for a complex place.

Six inputs are stated here (source lines 7–40), each proved in its own module:
- a nonzero element of the codifferent has house at least e^(−L) (P.M70444);
- hence all small s with s·g near the codifferent share one y and one ideal (P.M00156);
- approximations to b* are counted by approximations to the codifferent (P.M16530);
- an ideal has few elements in a box (P.M10523);
- b* is covered by few cosets of the codifferent (P.M65762);
- there are many algebraic integers of bounded house (P.M34405).

P.M28774 compares the two sides of the count and finds s. The theorem of this file only
applies that result to the six inputs (lines 45–48).
-/

import P.NumberFields.I.IntegralPresentationsAndPolynomialJets

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module

def traceDualHouseLowerBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F),
  hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) x → x ≠ 0 → Real.exp (-logRootDiscriminant F) ≤ house x

def commonTraceDualApproximationStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F) (R ε : ℝ),
  0 ≤ R → 0 ≤ ε → 4 * R * ε < Real.exp (-logRootDiscriminant F) →
  ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
    (∀ s : 𝓞 F, s ∈ I ↔ hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
    ∀ s : 𝓞 F, house (s : F) ≤ R →
      (∃ η, hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ ε) →
      s ∈ I ∧ house ((s : F) * (g - y)) ≤ ε

def commonTraceDualApproximationReduction : Prop := traceDualHouseLowerBound → commonTraceDualApproximationStatement

def houseBallCardLowerBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (R : ℝ), 0 ≤ R →
  (R / (4 * idealApproximationConstant F)) ^ finrank ℚ F ≤
    (({x : 𝓞 F | house (x : F) ≤ R}.ncard : ℕ) : ℝ)

def traceDualCosetRepresentatives : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ), hasBoundedTraceDualFrame b G →
  ∃ T : Finset F, (T.card : ℝ) ≤ (2 * finrank ℚ F * G) ^ finrank ℚ F ∧ (∀ t ∈ T, hasIntegralTracePairings b t) ∧
    ∀ g, hasIntegralTracePairings b g → ∃ t ∈ T, hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) (g - t)

def idealBoxCardUpperBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F))
  (ρ : InfinitePlace F → ℝ), I ≠ ⊥ → (∀ w, 0 ≤ ρ w) →
  (({s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w}.ncard : ℕ) : ℝ) ≤
    (1 + 4 * ((∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ)) ^ ((finrank ℚ F : ℝ)⁻¹)) ^
      finrank ℚ F

def traceDualApproximationCountBound : Prop := ∀ (F : Type) [Field F] [NumberField F] {ι : Type}
  (b : ι → 𝓞 F) (T : Finset F) (g : F) (R ε : ℝ),
  (∀ l, hasIntegralTracePairings b l → ∃ t ∈ T, hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) (l - t)) →
  (({s : 𝓞 F | house (s : F) ≤ R ∧ nearTraceDual b ((s : F) * g) ε}.ncard : ℕ) : ℝ) ≤
    T.card * (({s : 𝓞 F | house (s : F) ≤ 2 * R ∧
      ∃ η, hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ 2 * ε}.ncard : ℕ) : ℝ)

def traceDualMultiplierReduction : Prop := houseBallCardLowerBound → traceDualCosetRepresentatives → idealBoxCardUpperBound →
  traceDualApproximationCountBound → commonTraceDualApproximationStatement → traceDualMultiplierStatement

theorem bounded_multiplier_of_counting_bounds (hl : traceDualHouseLowerBound) (hlo : commonTraceDualApproximationReduction)
    (hb : houseBallCardLowerBound) (hc : traceDualCosetRepresentatives) (hi : idealBoxCardUpperBound) (hn :
        traceDualApproximationCountBound)
    (h : traceDualMultiplierReduction) : traceDualMultiplierStatement :=
  h hb hc hi hn (hlo hl)

end ArithmeticCore.NumberFields
