/- Reading edition
Restricts Witt addition to coordinates outside a downward-closed set and proves the
weighted shear conditions and the formula for its coefficients as Witt derivatives.
-/

import P.Elimination.W.WittPolynomialEliminationAssemblyPart2
import P.CoordinateModels.W.WittPolynomialEvaluationAndDerivatives

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials

private theorem coeff_kill_compl {R σ τ : Type} [CommRing R] {f : σ → τ} (hf : Function.Injective f)
    (β : σ →₀ ℕ) (G : MvPolynomial τ R) : (killCompl hf G).coeff β = G.coeff (β.mapDomain f) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial s c =>
    by_cases hs : ↑s.support ⊆ Set.range f
    · rw [← mapDomain_comapDomain f hf s hs, killCompl_monomial_mapDomain, coeff_monomial, coeff_monomial]
      simp only [(mapDomain_injective hf).eq_iff]
    · have hNonzero : s ≠ β.mapDomain f := by
        rintro rfl
        refine hs fun x hx => ?_
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hx)
        exact ⟨y, rfl⟩
      rw [killCompl_monomial_eq_zero_of_not_subset hf c hs, coeff_monomial]
      simp [hNonzero]
  | add G H hG hH => simp [hG, hH]

private theorem weight_map_domain2 {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (β : σ →₀ ℕ) :
    weight w (β.mapDomain g) = weight (w ∘ g) β := by
  rw [weight_apply, weight_apply, sum_mapDomain_index (by simp) (by simp [add_mul])]
  rfl

private theorem weight_eq_sum_coordinate_weights (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (a : WittMultiIndex dep) :
    weight (fun v : CoordIndex dep => p ^ v.1.2) a = ∑ l, slotDegree p a l := by
  simp only [slotDegree, weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

private theorem weight_add_of_slot_degree_add (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {a b c : WittMultiIndex dep}
    (h : slotDegree p b = slotDegree p a + slotDegree p c) :
    weight (fun v : CoordIndex dep => p ^ v.1.2) b =
      weight (fun v : CoordIndex dep => p ^ v.1.2) a + weight (fun v : CoordIndex dep => p ^ v.1.2) c := by
  rw [weight_eq_sum_coordinate_weights, weight_eq_sum_coordinate_weights, weight_eq_sum_coordinate_weights, h, ← Finset.sum_add_distrib]
  rfl

private theorem coord_weight_le_slot_degree (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {a : WittMultiIndex dep} {u : CoordIndex dep}
    (hu : a u ≠ 0) : p ^ u.1.2 ≤ slotDegree p a u.1.1 := by
  have h := le_weight_of_ne_zero' (fun v : CoordIndex dep => if v.1.1 = u.1.1 then p ^ v.1.2 else 0) hu
  simpa [slotDegree] using h

private theorem coordinate_weight_single (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (v : CoordIndex dep) (l : ι) :
    slotDegree p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 := by
  simp [slotDegree, weight_single]

private theorem slot_degree_derivative_X {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
    {I a : WittMultiIndex dep} {v : CoordIndex dep} (ha : a ∈ (D p K I (X v)).support) :
    slotDegree p (Finsupp.single v 1) = slotDegree p a + slotDegree p I := by
  obtain ⟨b, hb, e⟩ := slot_degree_of_mem_diff_support ha
  rw [support_X, Finset.mem_singleton] at hb
  rwa [hb] at e

private def complementWittShear (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} {dep : ι → ℕ} (S : Set (CoordIndex dep)) :
    CoordPolynomial K dep →ₐ[K] MvPolynomial {v // v ∉ S} (CoordPolynomial K dep) :=
  ((killCompl (R := CoordPolynomial K dep) Subtype.val_injective).restrictScalars K).comp (wittAdditionPullback p dep K)

private theorem coeff_complement_witt_shear {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
    (S : Set (CoordIndex dep)) (Q : CoordPolynomial K dep) (β : {v // v ∉ S} →₀ ℕ) :
    (complementWittShear p K S Q).coeff β = D p K (β.mapDomain Subtype.val) Q :=
  coeff_kill_compl _ _ _

theorem translationOnComplement : ComplementDerivativeShear := by
  intro p _ K _ r n S hS
  classical
  refine ⟨complementWittShear p K S, ⟨fun v hV => ?_, fun v β hβ => ?_, fun Q y hQ β a ha => ?_⟩, coeff_complement_witt_shear S⟩
  · have hVMem : v ∈ S := by
      by_contra h
      exact hV ⟨⟨v, h⟩, rfl⟩
    ext β : 1
    rw [coeff_complement_witt_shear, coeff_C]
    split_ifs with h0
    · subst h0
      rw [mapDomain_zero, D_zero]
      rfl
    · by_contra hNonzero
      obtain ⟨a, ha⟩ := ne_zero_iff.1 hNonzero
      obtain ⟨u, hu⟩ : ∃ u, β u ≠ 0 := by
        by_contra h
        push Not at h
        exact h0 (Finsupp.ext fun u => (h u).symm)
      have e := congrFun (slot_degree_derivative_X (MvPolynomial.mem_support_iff.2 ha)) u.1.1.1
      have h1 := coord_weight_le_slot_degree p (a := β.mapDomain Subtype.val) (u := u.1)
        (by rwa [mapDomain_apply_of_injective Subtype.val_injective])
      rw [coordinate_weight_single, Pi.add_apply] at e
      have hp := (Fact.out : p.Prime).one_lt
      split_ifs at e with ht
      · have hlt : v.1.2 < u.1.1.2 := by
          by_contra hle
          exact u.2 (hS v hVMem u.1 ht.symm (not_lt.1 hle))
        have := Nat.pow_lt_pow_right hp hlt
        omega
      · have : 0 < p ^ u.1.1.2 := Nat.pow_pos (by omega)
        omega
  · simp only [Function.Embedding.coe_subtype] at hβ ⊢
    rw [MvPolynomial.mem_support_iff, coeff_sub, coeff_complement_witt_shear] at hβ
    rw [← weight_map_domain2]
    by_cases hb : β = Finsupp.single v 1
    · subst hb
      rw [mapDomain_single, (diff_single_X_triangular (p := p) (K := K) v.1 v.1).1 rfl, coeff_X] at hβ
      simp at hβ
    · have hX : (X v : MvPolynomial {v // v ∉ S} (CoordPolynomial K (constantDepth r n))).coeff β = 0 := by
        rw [coeff_X]
        simp [Ne.symm hb]
      rw [hX, sub_zero] at hβ
      have hI : β.mapDomain Subtype.val ≠ Finsupp.single v.1 1 := by
        rw [← mapDomain_single]
        exact fun h => hb (mapDomain_injective Subtype.val_injective h)
      obtain ⟨a, ha⟩ := ne_zero_iff.1 hβ
      have e := weight_add_of_slot_degree_add p (slot_degree_derivative_X (MvPolynomial.mem_support_iff.2 ha))
      rw [weight_single, smul_eq_mul, one_mul] at e
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [← constantCoeff_eq, constant_coeff_diff, coeff_X] at ha
        simp [Ne.symm hI] at ha
      obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.2 ha0
      have h1 := le_weight_of_ne_zero' (fun v : CoordIndex (constantDepth r n) => p ^ v.1.2) (Finsupp.mem_support_iff.1 hu)
      have : 0 < p ^ u.1.2 := Nat.pow_pos (Fact.out : p.Prime).pos
      beta_reduce at h1 e ⊢
      omega
  · simp only [Function.Embedding.coe_subtype]
    rw [coeff_complement_witt_shear] at ha
    obtain ⟨b, hb, e⟩ := slot_degree_of_mem_diff_support ha
    rw [← weight_map_domain2, ← weight_add_of_slot_degree_add p e]
    exact hQ b hb

end ArithmeticCore.PolynomialElimination
