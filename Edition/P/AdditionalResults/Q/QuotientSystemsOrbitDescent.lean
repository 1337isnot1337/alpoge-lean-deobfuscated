/- Reading edition
Builds quotient dynamical systems from orbit points with algebraicity constraints,
extracts uniform quotient data along non-sparse index sets, and lifts quotient points to
finitely many integral orbit representatives.
-/

import P.AdditionalResults.C.ChowFormsAndQuotientExtraction
import P.AdditionalResults.Q.QuotientCorrespondencesAndOrbitFiniteness
import P.AdditionalResults.P.ProjectiveCoordinateValueComparison
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext
open MvPolynomial IntermediateField Filter ArithmeticBackground
noncomputable section
variable {k Ψ Ω L ι : Type} [Field k] [Field Ψ] [Field Ω] [Field L] [Fintype ι]

theorem exists_finite_exceptions_for_value_coverage [IsAlgClosed k] [Algebra k Ω] (E : IntermediateField k Ω) [PerfectField E] (y : ι → Ω) (n : ℕ)
    (hn : translateWitt k ((E : Set Ω) ∪ Set.range y) = (n + 1 : ℕ)) : ∃ s : Finset Ω, (∀ a ∈ s, a ∈ E ∧ a ≠ 0) ∧
    ∀ (y' : ι → Ω) (O : ValuationSubring Ω) (D), defectIdeal E y' = defectIdeal E y → IsValuationCenter O y' D →
      Algebra.trdeg k (MvPolynomial ι k ⧸ D) = n → (∀ a ∈ s, O.valuation a = 1) →
      (∃ a ∈ E, a ≠ 0 ∧ O.valuation a ≠ 1) → ∀ a ∈ E ⊔ adjoin k (Set.range y'),
        ∃ (r : ℕ) (b : Ω), b ∈ E ∧ O.valuation a ^ ringExpChar k ^ r = O.valuation b :=
  preimage4.exists_finite_exceptions_for_value_coverage E y n hn

variable [IsAlgClosed k] [CharZero k]

theorem exists_scheme_of_valuation_scaling2 [Algebra k Ω] (φ : Ω →ₐ[k] Ω) (a : ι → Ω) (ha : a ≠ 0) (g : Ω) (hg : g ≠ 0) (d : ℕ) (hd : 2 ≤ d)
    [FiniteDimensional (adjoin k (embed2 a)) Ω]
    (h : ∀ O : ValuationSubring Ω, Over k O → maxValuation2 O (φ ∘ a) = maxValuation2 O a ^ d * O.valuation g) :
    ∃ (T : Scheme2 k) (q : T.ι → Ω) (r : ℕ), T.d = d ∧ 0 < r ∧ adjoin k (embed2 q) = ⊤ ∧
      (∀ (m : ℕ) (P : T.R), P.IsHomogeneous m → (P ∈ T.I ↔ aeval q P = 0)) ∧ φ ∘ q = g ^ r • T.map_mem2 q ∧
      ∀ s : Ω, s ∈ Submodule.span k (Set.range q) ↔
        ∀ O : ValuationSubring Ω, Over k O → O.valuation s ≤ maxValuation2 O a ^ r :=
  exists_scheme_of_valuation_scaling φ a ha g hg d hd h

namespace Scheme2
variable (S : Scheme2 k) [Algebra k Ω]
theorem pairModel_property : S.ShiftChainCondition := fun p hp h => absurd (Nat.cast_eq_zero.1 h) hp.ne_zero

theorem exists_quotient_frame {y : S.ι → Ω} (hy : S.GeneralPosition2 y) (φ : S.kerFixedField y →ₐ[k] Ω)
    (hφ : ∀ i, φ ⟨y i, subset_adjoin _ _ ⟨i, rfl⟩⟩ = S.map_mem2 y i) (s : Finset Ω) (hs : ↑s ⊆ (adjoin k (embed2 y) : Set Ω))
    (hst : ∀ a : S.kerFixedField y, (a : Ω) ∈ s → IsAlgebraic (adjoin k (s : Set Ω)) (φ a)) :
    ∃ (Q : Quot S) (q : Q.T.ι → Ω), Q.b = 1 ∧ q ≠ 0 ∧ Q.D ≤ defectIdeal k (Sum.elim y q) ∧ translateWitt k (s : Set Ω) + 1 = Q.T.n ∧
      translateWitt k (embed2 q) + 1 = Q.T.n ∧ ∀ a ∈ embed2 q, IsAlgebraic (adjoin k (s : Set Ω)) a :=
  ProjectiveIncidence.exists_quotient_frame S hy φ hφ s hs hst

theorem exists_quotient_on_nonsparse_set [IsAlgClosed Ω] (w : ℕ → S.ι → Ω) (hw : ∀ u, S.On2 (w u) ∧ w u ≠ 0 ∧ S.map_mem2 (w (u + 1)) = w u)
    (hZeroSet4 : ∀ (e : ℕ) (P : S.R), P.IsHomogeneous e → P ∉ S.I → IsNegligible {u | aeval (w u) P = 0})
    (s : Set ℕ) (hs : ¬ IsNegligible s) (E : ℕ → IntermediateField k Ω) (m β : ℕ)
    (hTransDegEq : ∀ u ∈ s, translateWitt (E u) (embed2 (w u)) = m)
    (hClosureEq2 : ∀ u ∈ s, ∀ a ∈ E u ⊔ adjoin k (embed2 (w u)), IsAlgebraic (E u) a → a ∈ E u)
    (hb : ∀ u ∈ s, ∀ e, Module.rank (E u) (Submodule.span (E u)
      {a | ∃ P : S.R, P.IsHomogeneous e ∧ a = aeval (w u) P}) ≤ ((β * e + m).choose m : ℕ))
    (hle : ∀ b, IsNegligible {u | u ∈ s ∧ u + b ∈ s ∧ ¬ E u ≤ E (u + b)}) :
    ∃ (Q : Quot S) (s' : Set ℕ), Q.m = m ∧ s' ⊆ s ∧ ¬ IsNegligible s' ∧ ∀ u ∈ s', ∃ q : Q.T.ι → Ω, q ≠ 0 ∧
      Q.D ≤ defectIdeal k (Sum.elim (w u) q) ∧ (∀ a ∈ embed2 q, IsAlgebraic (E u) a) ∧ (S.GeneralPosition2 (w u) → embed2 q ⊆ E u) :=
  ProjectiveIncidence.exists_quotient_on_nonsparse_set S w hw hZeroSet4 s hs E m β hTransDegEq hClosureEq2 hb hle
end Scheme2

namespace Quot
variable {S : Scheme2 k} (Q : Quot S)
theorem exists_finite_orbit_representatives2 {x : S.ι → k} (hx : S.HasDenseRange x) : ∃ (A : Finset (ℕ × (Q.T.ι → k))) (n₀ : ℕ), (∀ p ∈ A, Q.T.HasDenseRange p.2) ∧
    ∀ n ≥ n₀, ∀ q : Q.T.ι → k, q ≠ 0 → Q.D ≤ defectIdeal k (Sum.elim (S.map_mem2^[n] x) q) →
      ∃ p ∈ A, ∃ (j : ℕ) (c : k), n = p.1 + Q.b * j ∧ q = c • Q.T.map_mem2^[j] p.2 :=
  QuadraticHeightLaws.exists_finite_orbit_representatives2 Q hx

theorem exists_finite_exceptions_for_value_coverage : ∃ C : Set (Ideal S.R), C.Finite ∧ ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : Q.T.ι → Ω)
    (O : ValuationSubring Ω) (D), defectIdeal k (Sum.elim y q) = Q.D → S.IsPrimeDivisor D → D ∉ C → IsValuationCenter O y D →
    (∃ a ∈ adjoin k (embed2 q), a ≠ 0 ∧ O.valuation a ≠ 1) →
      valuesCoveredBy O (S.kerFixedField y) (adjoin k (embed2 q)) ∧ valuesCoveredBy O (adjoin k (embed2 q)) (S.kerFixedField y) :=
  preimage4.mutual_value_coverage_off_finite_set Q

end Quot

end
end BoundContext
