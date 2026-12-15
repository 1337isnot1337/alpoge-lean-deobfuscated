import RationalAbc.ProductCutoff
import RationalAbc.Membership.Evaluation

/-!
# Weights of the lifted factors and substituted relations

A homogeneous form of degree d lifts to a polynomial of weight d.
A relation of degree at most k increases monomial weights by a factor
of at most k under substitution. The original slots have unchanged
depth, so embedding either kind of polynomial preserves total weight.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.LocalEstimate RationalAbcReading.WeightedPoint
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary

-- Project 11 · P.M87160 · lines 128–138
def ProductWeights : Prop :=
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime], 0 < n → (∀ c, (ρ c).totalDegree ≤ k) →
    (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
  (∀ j, j < s → ∀ f, embedPolynomial (κ := κ) (φ := φ) (s := s) p n
      (liftForm p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f))) ∈
      weightAtMost p (slotDepth ι κ φ n s) (PrimeFieldClosure p) 1 k) ∧
  ∀ B : WittMultiIndex (fun _ : κ => n), embedPolynomial (κ := κ) (φ := φ) (s := s) p n
      (evalWitt (PrimeFieldClosure p) (fun _ : κ => n)
          (fun c => aeval (wittVariables p (fun _ : ι => n) (PrimeFieldClosure p)) (ρ c)) (monomial B 1)) ∈
    weightAtMost p (slotDepth ι κ φ n s) (PrimeFieldClosure p) 1 (k * indexWeight p 1 B)

-- Project 11 · P.M99057 · line 13
variable {ι κ φ : Type} {n s : ℕ} {p : ℕ} [Fact p.Prime]

-- Project 11 · P.M13230 · lines 17–35 · adapted
-- The forward implication uses injectivity to find the renamed monomial
-- in the support. The reverse implication is P.M99057 lines 15–18.
theorem embedPolynomial_totalWeight_iff [Fintype ι] [Fintype κ] [Fintype φ]
    {Q : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι => n} {x : ℝ} :
    embedPolynomial (κ := κ) (φ := φ) (s := s) p n Q ∈ weightAtMost p (slotDepth ι κ φ n s)
        _ 1 x ↔ Q ∈ weightAtMost p _ _ 1 x := by
  classical
  refine ⟨fun hQ => mem_weightAtMost_iff.2 fun a ha => ?_, fun hQ => embedPolynomial_weight (ω := 1) hQ⟩
  have h := mem_weightAtMost_iff.1 hQ (Finsupp.mapDomain (originalCoordinate n) a) (by
    rw [embedPolynomial, support_rename_of_injective originalCoordinate_injective]
    exact Finset.mem_image_of_mem _ ha)
  rw [indexWeight_originalCoordinate] at h
  exact h

-- Project 11 · P.M99057 · lines 20–53 · adapted
private theorem liftForm_weight [Finite ι] (hn : 0 < n) {k : ℕ} {P : MvPolynomial ι (PrimeFieldClosure p)}
    (hP : P.totalDegree ≤ k) :
    liftForm p (fun _ : ι => n) (PrimeFieldClosure p) P ∈ weightAtMost p (fun _ : ι => n) (PrimeFieldClosure p) 1 k := by
  classical
  cases nonempty_fintype ι
  -- Bound each homogeneous component separately.
  rw [← sum_homogeneousComponent P, map_sum]
  refine Submodule.sum_mem _ fun δ hδ => mem_weightAtMost_iff.2 fun a ha => ?_
  rw [mem_exactWeight_iff.1 (homogeneous_lift_exactWeight (fun _ => hn) (homogeneousComponent_isHomogeneous δ P)) a ha]
  exact_mod_cast (Finset.mem_range_succ_iff.1 hδ).trans hP

private theorem relation_monomial_weight [Finite ι] [Finite κ] (ρ : κ → MvPolynomial ι ℤ) {k : ℕ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k) (hn : 0 < n) (B : WittMultiIndex fun _ : κ => n) :
    evalWitt (PrimeFieldClosure p) (fun _ : κ => n)
        (fun c => aeval (wittVariables p (fun _ : ι => n) (PrimeFieldClosure p)) (ρ c)) (monomial B 1) ∈
      weightAtMost p (fun _ : ι => n) (PrimeFieldClosure p) 1 (k * indexWeight p 1 B) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  -- Use digits 0 through m, where n = m + 1.
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu (l : ι) : DegreeBound (Membership.digitFiltration p (fun _ : ι => m + 1) (PrimeFieldClosure p) (m + 1) Finset.univ)
      1 m (wittVariables p (fun _ : ι => m + 1) (PrimeFieldClosure p) l) := by
    simpa using Membership.variableWeight (p := p) (dep := fun _ : ι => m + 1) (K := PrimeFieldClosure p)
      (n := m + 1) Finset.univ l m
  -- Substitute the integer relations in the digit filtration first,
  -- then convert the resulting bound back to a normalized weight.
  have hz (c : κ) : DegreeBound (Membership.digitFiltration p (fun _ : ι => m + 1) (PrimeFieldClosure p) (m + 1) Finset.univ)
      (k : ℤ) m (aeval (wittVariables p (fun _ : ι => m + 1) (PrimeFieldClosure p)) (ρ c)) := by
    simpa using Membership.weight_of_totalDegree (Membership.filtration_mono (p := p)) zero_le_one hu (hρ c)
  refine Membership.weight_of_substitution (fun _ => le_rfl) hz (mem_weightAtMost_iff.2 fun a ha => ?_)
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

theorem product_weights : ProductWeights := by
  intro ι κ φ _ _ _ n s k ρ u p _ hn hρ hu
  refine ⟨fun j hj f => embedPolynomial_totalWeight_iff.2 (liftForm_weight hn ?_),
    fun B => embedPolynomial_totalWeight_iff.2 (relation_monomial_weight ρ hρ hn B)⟩
  exact (Finset.sup_mono (support_map_subset _ _)).trans (hu j hj f)

end RationalAbcReading.Preliminary
