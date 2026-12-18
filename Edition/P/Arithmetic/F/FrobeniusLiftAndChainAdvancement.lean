/- Reading edition
Bounds Frobenius lifts by total degree and uses an augmented graph relation and a
geometric series identity to advance chain stages whose indices are not congruent to one
modulo three.
-/

import P.Arithmetic.F.ForwardChainParameterBounds

noncomputable section
namespace ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.NumberFields
open ArithmeticCore.V.PeriodRepresentation (evalSpace)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

namespace TaylorSpanEstimate
open ArithmeticCore.V.QuotientClosure.Construction14 ArithmeticCore.UniformSelection.HasSmallRelation3

variable {p : ℕ} [Fact p.Prime]

theorem frobeniusLift_mem_weightAtMost7 {ι : Type} {n : ℕ} (hn : 0 < n) (F : MvPolynomial ι (PrimeFieldClosure p)) :
    wittFrobeniusSubstitution p (fun _ : ι => n) (PrimeFieldClosure p) F ∈ weightAtMost p _ (PrimeFieldClosure p) 1 F.totalDegree := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using frobenius_lift_weight_bound (p := p) (K := PrimeFieldClosure p) m F 1 1 zero_le_one (fun _ _ => le_rfl)

theorem coeff_zero_pow_eq_frobeniusLift2 {α : Type} {n : ℕ} (hn : 0 < n) (P : MvPolynomial α (ResidueClosureWittVectors p)) :
    (evalWittPolynomial p (PrimeFieldClosure p) (wittVariables p (fun _ : α => n) (PrimeFieldClosure p)) P).coeff 0 ^ p ^ (n - 1) =
      wittFrobeniusSubstitution p (fun _ : α => n) (PrimeFieldClosure p) (map (iteratedFrobeniusCoeff (PrimeFieldClosure p) (n - 1)) P) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := frobeniusCoeff_eval_eq_frobeniusLift (p := p) (K := PrimeFieldClosure p) m (id : α → α) P
  rw [rename_id, iteratedFrobeniusCoeff_apply] at h
  rw [Nat.add_sub_cancel]
  exact h

theorem inverse_relation_mem_relationSpace {α β κ : Type} {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (den : MvPolynomial α (ResidueClosureWittVectors p))
    (num : β → MvPolynomial α (ResidueClosureWittVectors p)) (ρ : κ → MvPolynomial α (ResidueClosureWittVectors p)) :
    wittFrobeniusSubstitution p (fun _ : (α ⊕ β) ⊕ Bool => n) (PrimeFieldClosure p) (X (.inr true)) -
            (1 + wittFrobeniusSubstitution p (fun _ : (α ⊕ β) ⊕ Bool => n) (PrimeFieldClosure p) (X (.inr false)) *
              wittFrobeniusSubstitution p (fun _ : (α ⊕ β) ⊕ Bool => n) (PrimeFieldClosure p)
                (rename (Sum.inl ∘ Sum.inl) (map (iteratedFrobeniusCoeff (PrimeFieldClosure p) (n - 1)) den))) ∈
      relationSpace p (PrimeFieldClosure p) n k (fun i => eval₂ (WittVector.map C) (wittVariables p (fun _ : (α ⊕ β) ⊕ Bool => n) (PrimeFieldClosure p))
        (augmentedGraphEquations den num ρ i)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := frobeniusLift_rel_mem_relationSpace (p := p) (K := PrimeFieldClosure p) m k hk (augmentedGraphEquations den num ρ) (fun _ => id) none
  simp only [augmentedGraphEquations, rename_id, map_sub, map_add, map_one, map_mul, map_X, map_rename] at h
  rw [Nat.add_sub_cancel]
  exact h

theorem split {R : Type} [CommRing R] (B S C U w D : R) (E g : ℕ) (h1 : (1 - U) * S = 1 - U ^ g)
    (h2 : 1 - (1 - U ^ g) ^ E = U ^ g * C) :
    B = D ^ E * B * (S ^ E * w ^ E) + ((1 - U) ^ E - (w * D) ^ E) * (S ^ E * B) + U ^ g * (C * B) := by
  have hPowMul : (1 - U) ^ E * S ^ E = (1 - U ^ g) ^ E := by rw [← mul_pow, h1]
  linear_combination (-B) * hPowMul + B * h2

end TaylorSpanEstimate

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : Data2 p α β κ)

open ArithmeticCore.V.QuotientClosure.Construction14 ArithmeticCore.UniformSelection.HasSmallRelation3 TaylorSpanEstimate in
theorem mem_scaledGerm_succ_of_mul_mem {j E K : ℕ} (hj : j % 3 ≠ 1) (hE : E ≤ D.c) (hK : K ≤ 2 * D.c ^ 2)
    {B : UniformCoordPolynomial (PrimeFieldClosure p) D.n ((α ⊕ β) ⊕ Bool)} (hB : B ∈ weightAtMost p _ (PrimeFieldClosure p) 1 D.c) (hBWeight : B ∈ weightAtMost p _ (PrimeFieldClosure p) D.τ D.c)
    (h : D.pullLeft D.denominatorFrobeniusPower2 ^ E * B ∈ (D.scaledGermValuation j ⊔ D.relationSubmodule3) * weightAtMost p _ (PrimeFieldClosure p) 1 K) :
    B ∈ D.scaledGermValuation (j + 1) := by
  classical
  have hDAux := D.four_le_c
  have hDHeight := D.four_mul_c_sq_le_kPrime
  have hNLeC : D.N + 1 ≤ D.c := by
    have h0 := D.transfer_bound_le_c
    have h1 : D.N + 1 ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.globalWeightBound + D.n * D.N + D.N + 1 := by omega
    exact h1.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos D.t)).trans h0)
  have hn := D.bitsBound
  have hKPos : 1 ≤ D.k' := by nlinarith
  have hFourLeC : (4 : ℝ) ≤ D.c := by exact_mod_cast hDAux
  have hCSqLeK : 4 * (D.c : ℝ) ^ 2 ≤ D.k' := by exact_mod_cast hDHeight
  have hELeC : (E : ℝ) ≤ D.c := by exact_mod_cast hE
  have hKLeC : (K : ℝ) ≤ 2 * (D.c : ℝ) ^ 2 := by exact_mod_cast hK
  have hNLeCReal : (D.N : ℝ) + 1 ≤ D.c := by exact_mod_cast hNLeC
  have hENonneg : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have hNNonneg : (0 : ℝ) ≤ D.N := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  set frobTrue := wittFrobeniusSubstitution p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (PrimeFieldClosure p) (X (.inr true)) with hUNondeg
  set frobFalse := wittFrobeniusSubstitution p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (PrimeFieldClosure p) (X (.inr false)) with hab
  set g := D.c + 1 with hg
  set S := ∑ i ∈ Finset.range g, frobTrue ^ i with hS
  set C := ∑ i ∈ Finset.range E, (1 - frobTrue ^ g) ^ i with hC
  have hFrobEq : D.pullLeft D.denominatorFrobeniusPower2 = wittFrobeniusSubstitution p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (PrimeFieldClosure p)
      (rename (Sum.inl ∘ Sum.inl) (map (iteratedFrobeniusCoeff (PrimeFieldClosure p) (D.n - 1)) D.den)) := by
    rw [pullLeft, denominatorFrobeniusPower2, coeff_zero_pow_eq_frobeniusLift2 hn]
    exact (D.split_gadget_property_all_levels _ (Sum.inl_injective.comp Sum.inl_injective)).2.2.2.1 _
  have hrel : frobTrue - (1 + frobFalse * D.pullLeft D.denominatorFrobeniusPower2) ∈ D.relationSubmodule3 := by
    rw [hFrobEq]
    exact inverse_relation_mem_relationSpace hn hKPos D.den D.num D.ρ
  have hX1 : ∀ l, wittFrobeniusSubstitution p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (PrimeFieldClosure p) (X l) ∈ weightAtMost p _ (PrimeFieldClosure p) 1 1 := fun l => by
    simpa using frobeniusLift_mem_weightAtMost7 (p := p) hn (X l : MvPolynomial ((α ⊕ β) ⊕ Bool) (PrimeFieldClosure p))
  have hDN : D.pullLeft D.denominatorFrobeniusPower2 ∈ weightAtMost p _ (PrimeFieldClosure p) 1 D.N := by
    rw [hFrobEq]
    refine weight_at_most_mono9 ?_ (frobeniusLift_mem_weightAtMost7 hn _)
    exact_mod_cast (totalDegree_rename_le _ _).trans ((total_degree_map_le8 _ D.den).trans D.denLe)
  have hUg : frobTrue ^ g ∈ weightAtMost p _ (PrimeFieldClosure p) 1 g := by
    simpa using pow_mem_weight_le (hX1 (.inr true)) g
  have hSMem : S ∈ weightAtMost p _ (PrimeFieldClosure p) 1 g := by
    refine Submodule.sum_mem _ fun i hi => weight_at_most_mono9 ?_ (pow_mem_weight_le (hX1 (.inr true)) i)
    have : (i : ℝ) ≤ g := by exact_mod_cast (Finset.mem_range.1 hi).le
    linarith
  have hCMem : C ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (E * g) := by
    have hY : 1 - frobTrue ^ g ∈ weightAtMost p _ (PrimeFieldClosure p) 1 g := sub_mem (one_mem_weight_at_most7 (by positivity)) hUg
    refine Submodule.sum_mem _ fun i hi => weight_at_most_mono9 ?_ (pow_mem_weight_le hY i)
    have : (i : ℝ) ≤ E := by exact_mod_cast (Finset.mem_range.1 hi).le
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h1U : 1 - frobTrue ∈ weightAtMost p _ (PrimeFieldClosure p) 1 D.c :=
    sub_mem (one_mem_weight_at_most7 (by positivity)) (weight_at_most_mono9 (by linarith) (hX1 _))
  have hNegMem : -frobFalse * D.pullLeft D.denominatorFrobeniusPower2 ∈ weightAtMost p _ (PrimeFieldClosure p) 1 D.c :=
    weight_at_most_mono9 (by linarith) (mul_mem_weightAtMost (neg_mem (hX1 (.inr false))) hDN)
  have hGCast : ((g : ℕ) : ℝ) = D.c + 1 := by rw [hg]; push_cast; ring
  have e1 : (1 - frobTrue) * S = 1 - frobTrue ^ g := by
    have := geom_sum_mul frobTrue g
    linear_combination (-1 : UniformCoordPolynomial (PrimeFieldClosure p) D.n ((α ⊕ β) ⊕ Bool)) * this
  have e2 : 1 - (1 - frobTrue ^ g) ^ E = frobTrue ^ g * C := by
    have := geom_sum_mul (1 - frobTrue ^ g) E
    rw [← hC] at this
    linear_combination this
  have hIndexTrue : D.stageFactor j = .inr true := by simp [stageFactor, hj]
  have hex : D.to_exp_poly j = D.c + 1 := by simp [to_exp_poly, hj]
  have hBoundEq : D.bound j = D.c := by simp [bound, hj]
  unfold scaledGermValuation wittNullSpace
  refine ArithmeticCore.UniformSelection.HasSmallRelation3.mem_null_succ4 (weight_at_most_mono9 ?_ hB) (by rw [hBoundEq]; exact hBWeight) fun _ => ?_
  · have : (D.c : ℝ) ≤ 4 * (D.c : ℝ) ^ 2 := by nlinarith
    linarith
  show B ∈ (Submodule.span (PrimeFieldClosure p) {wittFrobeniusSubstitution p _ (PrimeFieldClosure p) (X (D.stageFactor j)) ^ D.to_exp_poly j} ⊔ D.relationSubmodule3 ⊔ D.scaledGermValuation j) *
    weightAtMost p _ (PrimeFieldClosure p) 1 D.k'
  rw [hIndexTrue, hex, split B S C frobTrue (-frobFalse) (D.pullLeft D.denominatorFrobeniusPower2) E g e1 e2]
  refine add_mem (add_mem ?_ ?_) ?_
  ·
    have h3 := mul_mem_submodule_mul_weight_at_most6 h (mul_mem_weightAtMost (pow_mem_weight_le hSMem E) (pow_mem_weight_le (neg_mem (hX1 (.inr false))) E))
    refine mem_mul_weightAtMost_mono (sup_le le_sup_right (le_sup_right.trans le_sup_left)) ?_ h3
    rw [hGCast]
    nlinarith
  ·
    have hxy : (1 - frobTrue) - -frobFalse * D.pullLeft D.denominatorFrobeniusPower2 ∈ D.relationSubmodule3 := by
      have := neg_mem hrel
      convert this using 1
      ring
    have h3 := mul_mem_submodule_mul_weight_at_most6 (pow_sub_pow_mem_mul_weight_at_most3 (by positivity) h1U hNegMem hxy E) (mul_mem_weightAtMost (pow_mem_weight_le hSMem E) hB)
    refine mem_mul_weightAtMost_mono (le_sup_right.trans le_sup_left) ?_ h3
    rw [hGCast]
    nlinarith
  ·
    have hCB := mul_mem_weightAtMost hCMem hB
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _))) (weight_at_most_mono9 ?_ hCB)
    rw [hGCast]
    nlinarith

end Data2
end ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction
