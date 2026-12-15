/- Reading edition
Packages a backward orbit over the algebraic closure of ℚ with transcendence data, dual
derivations and filtered spans, then defines growing field towers, places, valuation
growth conditions, and a subfield family with binomial rank bounds.
-/

import P.AdditionalResults.P.PlacesValuationsAndZeroDensity
import P.AdditionalResults.I.IteratedIndexedDerivation
set_option autoImplicit false
set_option maxSynthPendingDepth 3


namespace BoundContext
open MvPolynomial IntermediateField Filter ArithmeticBackground ENNReal
noncomputable section

structure OrbitDerivationData (S : Scheme2 Qbar) (Ω : Type) [Field Ω] [Algebra Qbar Ω] where
  w : ℕ → S.ι → Ω
  on : ∀ u, S.On2 (w u)
  app : ∀ u, S.map_mem2 (w (u + 1)) = w u
  hom : ∀ u, Hom (defectIdeal Qbar (w u))
  alg : Algebra.IsAlgebraic (S.kerFixedField (w 0)) Ω
  Z : Finset Ω
  algebraic2 : ∀ z ∈ Z, IsAlgebraic (adjoin Qbar (embed2 (w 0))) z
  t : ℕ
  hTPos26 : 0 < t
  trdeg : translateWitt Qbar (embed2 (w 0)) = t
  null : ∀ (e : ℕ) (P : S.R), P.IsHomogeneous e → P ∉ S.I → IsNegligible {u | aeval (w u) P = 0}
  s : ℕ → Fin (t + 1) → Ω
  sMemSpan : ∀ u a, s u a ∈ Submodule.span Qbar (Set.range (w u))
  integral4 : ∀ u i, IsIntegral (Algebra.adjoin Qbar (Set.range (s u))) (w u i)
  D : ℕ → Fin (t + 1) → Derivation Qbar Ω Ω
  dual : ∀ u a b, D u a (s u b) = if a = b then 1 else 0

namespace OrbitDerivationData
variable {S : Scheme2 Qbar} {Ω : Type} [Field Ω] [Algebra Qbar Ω] (T : OrbitDerivationData S Ω)
def Φ (u : ℕ) : IntermediateField Qbar Ω := adjoin Qbar (embed2 (T.w u) ∪ T.Z)
def fullField (u : ℕ) : IntermediateField Qbar Ω := adjoin Qbar (Set.range (T.w u) ∪ T.Z)
def scaledMem (u : ℕ) (g : Ω) (m : ℤ) : Prop := g / T.s u 0 ^ m ∈ T.Φ u
def Int (u : ℕ) (g : Ω) : Prop := IsIntegral (Algebra.adjoin Qbar (Set.range (T.s u))) g
def A (u n : ℕ) : Submodule Qbar Ω := Submodule.span Qbar {x | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ),
  (∀ p ∈ L, T.Int u p.2.1 ∧ T.scaledMem u p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ n ∧
    (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (n : ℤ) ∧ x = (L.map fun p => shiftDerivation (T.D u) p.1 p.2.1).prod}
def SeparatedByPoints (u β : ℕ) : Prop := ∃ c, ∀ n (a : (Fin T.t →₀ ℕ) →₀ Ω), (∀ α ∈ a.support, α.degree + c ≤ β * n) →
  (∀ g ∈ T.A u n, (a.sum fun α r => r * shiftDerivation (fun i => T.D u i.succ) α.toMultiset.toList g) = 0) → a = 0
structure DenseSubfieldFamily (s : Set ℕ) (E : ℕ → IntermediateField Qbar Ω) (m β : ℕ) : Prop where
  adjoin_ratios_eq_top3 : ¬ IsNegligible s
  pos : 0 < m
  le : ∀ u ∈ s, E u ≤ T.Φ u
  tr : ∀ u ∈ s, translateWitt (E u) (embed2 (T.w u)) = m
  closed : ∀ u ∈ s, ∀ a ∈ T.Φ u, IsAlgebraic (E u) a → a ∈ E u
  rank : ∀ u ∈ s, ∀ n, Module.rank (E u) (Submodule.span (E u) (T.A u n : Set Ω)) ≤ ((β * n + m).choose m : ℕ)
  mono : ∀ b, IsNegligible {u | u ∈ s ∧ u + b ∈ s ∧ ¬ E u ≤ E (u + b)}

theorem aeval_div_homogeneous {ι : Type} [Fintype ι] (P : MvPolynomial ι Qbar) (d : ℕ)
    (hP : P.IsHomogeneous d) (y : ι → Ω) (c : Ω) (hc : c ≠ 0) :
    aeval (fun i => y i / c) P * c ^ d = aeval y P := by
  rw [aeval_eq_eval₂Hom, aeval_eq_eval₂Hom, coe_eval₂Hom, coe_eval₂Hom, eval₂_eq', eval₂_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hDegSum : ∑ i, m i = d := by
    have := hP (mem_support_iff.mp hm)
    have h2 : m.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact this
    rw [← h2, Finsupp.degree_eq_sum]
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hDegSum]
  field_simp

theorem aeval_mem_intermediateField3 {ι : Type} (E : IntermediateField Qbar Ω)
    (P : MvPolynomial ι Qbar) (y : ι → Ω) (hy : ∀ i, y i ∈ E) : aeval y P ∈ E := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact E.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact E.add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact E.mul_mem hp (hy i)

theorem baseField_mono_succ (u : ℕ) : T.Φ u ≤ T.Φ (u + 1) := by
  unfold Φ
  rw [adjoin_le_iff]
  rintro a (⟨i, j, rfl⟩ | ha)
  · set y := T.w (u + 1) with hy
    have hw : ∀ l, T.w u l = aeval y (S.F l) := fun l => by rw [← T.app u]; rfl
    by_cases hj : T.w u j = 0
    · rw [hj, _root_.div_zero]; exact zero_mem _
    obtain ⟨k, hk⟩ : ∃ k, y k ≠ 0 := by
      by_contra h
      push Not at h
      apply hj
      rw [hw j, show y = 0 from funext h, aeval_zero]
      have := (S.mapFilt j).coeff_eq_zero (d := 0) (by have := S.two_le; simp; omega)
      rw [constantCoeff, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at *
      simp [this]
    have hmem : ∀ l, (fun l => y l / y k) l ∈ adjoin Qbar (embed2 y ∪ T.Z) :=
      fun l => subset_adjoin _ _ (Or.inl ⟨l, k, rfl⟩)
    rw [hw i, hw j, ← aeval_div_homogeneous (S.F i) S.d (S.mapFilt i) y (y k) hk,
      ← aeval_div_homogeneous (S.F j) S.d (S.mapFilt j) y (y k) hk,
      _root_.mul_div_mul_right _ _ (_root_.pow_ne_zero _ hk)]
    exact div_mem (aeval_mem_intermediateField3 _ _ _ hmem) (aeval_mem_intermediateField3 _ _ _ hmem)
  · exact subset_adjoin _ _ (Or.inr ha)

theorem fullField_mono_succ (u : ℕ) : T.fullField u ≤ T.fullField (u + 1) := by
  unfold fullField
  rw [adjoin_le_iff]
  rintro a (⟨i, rfl⟩ | ha)
  · have hw : T.w u i = aeval (T.w (u + 1)) (S.F i) := by rw [← T.app u]; rfl
    rw [hw]
    exact aeval_mem_intermediateField3 _ _ _ fun l => subset_adjoin _           _ (Or.inl ⟨l, rfl⟩)
  · exact subset_adjoin _ _ (Or.inr ha)

theorem baseField_mono {u u' : ℕ} (h : u ≤ u') : T.Φ u ≤ T.Φ u' :=
  Nat.le_induction le_rfl (fun n _ ih => ih.trans (T.baseField_mono_succ n)) u' h
theorem fullField_mono {u u' : ℕ} (h : u ≤ u') : T.fullField u ≤ T.fullField u' :=
  Nat.le_induction le_rfl (fun n _ ih => ih.trans (T.fullField_mono_succ n)) u' h
theorem baseField_le_fullField (u : ℕ) : T.Φ u ≤ T.fullField u := by
  unfold Φ fullField
  rw [adjoin_le_iff]
  rintro a (⟨i, j, rfl⟩ | ha)
  · exact div_mem (subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)) (subset_adjoin _ _ (Or.inl ⟨j, rfl⟩))
  · exact subset_adjoin _ _ (Or.inr ha)
theorem coord_mem_fullField (u a) : T.s u a ∈ T.fullField u := by
  have h : Submodule.span Qbar (Set.range (T.w u)) ≤ (T.fullField u).toSubalgebra.toSubmodule := by
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    exact subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)
  exact h (T.sMemSpan u a)
def coordElem2 (u : ℕ) (a : Fin (T.t + 1)) : T.fullField u := ⟨T.s u a, T.coord_mem_fullField u a⟩
def IsDivisorialWithNontrivialRestriction (u : ℕ) (v : IndexSet Qbar (T.fullField u)) : Prop := isDivisorialOver (T.coordElem2 u) v ∧ ∃ a : T.fullField u, (a : Ω) ∈ T.Φ u ∧ v.ord2 a ≠ 0
def Good (u J e₀ θ : ℕ) (v : IndexSet Qbar (T.fullField u)) : Prop := T.IsDivisorialWithNontrivialRestriction u v ∧
  (∀ n (g : T.fullField u), (g : Ω) ∈ T.A u n → v.OrderGE g (-(θ * n : ℕ))) ∧
  ∃ (s : Finset (IndexSet Qbar (T.fullField (u + J)))) (e f : IndexSet Qbar (T.fullField (u + J)) → ℕ),
    (∀ w ∈ s, liesOverWithRamification (inclusion (T.fullField_mono (Nat.le_add_right u J))) w v (e w) ∧ 2 ≤ e w ∧ e w ≤ e₀ ∧
      ∃ ψ : ControlData v →ₐ[Qbar] ControlData w, (∀ a, ψ (reduce2 v a) = reduce2 w (inclusion (T.fullField_mono (Nat.le_add_right u J)) a)) ∧
        growthRate ψ = f w) ∧ (T.fullField u).relfinrank (T.fullField (u + J)) ≤ e₀ * ∑ w ∈ s, e w * f w
def noSmallValuation (c : ℕ) : Prop := ∀ (u n q : ℕ) (a : Finset Ω) (g : Ω) (m : ℤ), (∀ x ∈ a, x ∈ T.A u n) → 0 < n → 0 < q → g ≠ 0 →
  T.scaledMem u g m → ¬ ∀ O : ValuationSubring Ω, Over Qbar O →
    O.valuation g * maxValuation2 O (T.s u) ^ (c * n * q) ≤ a.sup O.valuation ^ q
end OrbitDerivationData

end
end BoundContext
