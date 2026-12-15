/- Reading edition
Shows functions with pairwise distinct orders at a place are linearly independent, and
combines this with vanishing order estimates to bound the genus of a weighted plane curve
by its singular points.
-/

import P.Arithmetic.P.PolesAndSingularPlaces
import P.Arithmetic.R.RiemannRochSpaceFunctionals
import P.Arithmetic.W.WeightedLatticePointCount

namespace ArithmeticCore.ValuedFunctionFields.curve2

open ArithmeticCore.ValuedFunctionFields PlaneCurveGenus

theorem PlaneCurveGenus.linearIndependent_of_distinct_orders2 {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    (hL : FunctionFieldInputs) (P : Place5 k F) {ι : Type} [Fintype ι] (w : ι → F) (hw : ∀ i, w i ≠ 0)
    (hinj : Function.Injective fun i => P.order3 (w i)) : LinearIndependent k w := by
  classical
  have hM := hL.existence3
  have hC := hL.valZero
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hNonzero
  push Not at hNonzero
  obtain ⟨witnessIdx, hi1⟩ := hNonzero
  have hs : (Finset.univ.filter fun i => g i ≠ 0).Nonempty := ⟨witnessIdx, by simpa using hi1⟩
  obtain ⟨i0, hi0Mem, hi0Min⟩ := (Finset.univ.filter fun i => g i ≠ 0).exists_min_image
    (fun i => P.order3 (w i)) hs
  have hg0 : g i0 ≠ 0 := by simpa using hi0Mem
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => g i • w i) (Finset.mem_univ i0)
  rw [hg] at hsplit
  have hTailVal : P.OrderAtLeast3 (P.order3 (w i0) + 1) (∑ i ∈ Finset.univ.erase i0, g i • w i) := by
    refine P.bounded_sum27 hL.dualSpan _ _ _ fun i hi => ?_
    by_cases hgi : g i = 0
    · exact Or.inl (by simp [hgi])
    · right
      rw [Algebra.smul_def, P.order_const_mul hM hC hgi]
      have h1 := hi0Min i (by simpa using hgi)
      have h2 : P.order3 (w i) ≠ P.order3 (w i0) := fun h => (Finset.mem_erase.mp hi).1 (hinj h)
      omega
  have e : g i0 • w i0 = -(∑ i ∈ Finset.univ.erase i0, g i • w i) :=
    eq_neg_of_add_eq_zero_left hsplit
  have hneg := P.bounded_neg7 hM hTailVal
  rw [← e] at hneg
  rcases hneg with h | h
  · exact smul_ne_zero hg0 (hw i0) h
  · rw [Algebra.smul_def, P.order_const_mul hM hC hg0] at h
    omega

theorem plane_curve_genus_bound_holds : PlaneGenusStep := by
  unfold PlaneGenusStep GenusSingularPointBound
  intro hL k F _ _ _ _ a b c x y P ha hb hab hIs Z hZSpec
  classical
  have hM := hL.existence3
  have hA := hL.dualSpan
  have hC := hL.valZero
  have hxa : P.order3 x < 0 := by rw [hIs.pole.1]; omega
  have hyb : P.order3 y < 0 := by rw [hIs.pole.2]; omega
  have hx0 : x ≠ 0 := fun h => by rw [h, P.valuation_order_zero] at hxa; exact lt_irrefl _ hxa
  have hy0 : y ≠ 0 := fun h => by rw [h, P.valuation_order_zero] at hyb; exact lt_irrefl _ hyb
  have hLocalApprox : ∀ (p : Fin 2 → k) (Q : Place5 k F), (∀ i, Q.OrderAtLeast3 1 (![x, y] i - algebraMap k F (p i))) →
      Q ≠ P := by
    rintro p Q hQ rfl
    exact not_regular_of_pole Q hxa (regular_of_close_to_const hL Q zero_le_one (by simpa using hQ 0))
  have hPairApprox : ∀ (p q : Fin 2 → k) (Q : Place5 k F),
      (∀ i, Q.OrderAtLeast3 1 (![x, y] i - algebraMap k F (p i))) →
      (∀ i, Q.OrderAtLeast3 1 (![x, y] i - algebraMap k F (q i))) → p = q := by
    intro p q Q hp hq
    funext i
    have h := Q.bounded_sub8 hM hA (hq i) (hp i)
    have e : ![x, y] i - algebraMap k F (q i) - (![x, y] i - algebraMap k F (p i)) =
        algebraMap k F (p i - q i) := by rw [map_sub]; ring
    rw [e] at h
    exact sub_eq_zero.mp (Q.eq_zero_of_const_upperTail_one hC h)
  have hloc := fun p (hp : p ∈ Z) => exists_adjoint_functional hL P ![x, y] p
    (singular_point_unique_place_order_two hL ha hb hab hIs p (hZSpec p hp)) (fun Q hQ => hLocalApprox p Q hQ)
  choose! S τ hExistsUnique hτ hLocal66 using hloc
  set unionSet := Z.biUnion S with hSetBound3
  have hPNotMem : P ∉ unionSet := by
    intro h
    obtain ⟨p, hp, hPp⟩ := Finset.mem_biUnion.mp h
    exact hLocalApprox p P (hExistsUnique p hp P hPp) rfl
  have happ := fun p => hL.weightEnergy k F unionSet P
    (fun Q => if Q ∈ S p then τ p Q else 0) (fun _ => 2) hPNotMem
  choose hf hf1 hf2 using happ
  have hdisj : ∀ p ∈ Z, ∀ q ∈ Z, ∀ Q ∈ S p, Q ∈ S q → p = q := fun p hp q hq Q hQp hQq =>
    hPairApprox p q Q (hExistsUnique p hp Q hQp) (hExistsUnique q hq Q hQq)
  have hValZero : ∀ p ∈ Z, ∀ Q : Place5 k F, Q ≠ P → Q.OrderAtLeast3 0 (hf p) := by
    intro p hp Q hQ
    by_cases hQMem25 : Q ∈ unionSet
    · have h1 := hf1 p Q hQMem25
      have ht : Q.OrderAtLeast3 0 (if Q ∈ S p then τ p Q else 0) := by
        split_ifs with h
        · exact hτ p hp Q h
        · exact Or.inl rfl
      have e : hf p = (hf p - if Q ∈ S p then τ p Q else 0) + if Q ∈ S p then τ p Q else 0 := by
        ring
      rw [e]
      exact hA k F Q 0 _ _ (Q.bounded_mono232 (by norm_num) h1) ht
    · exact hf2 p Q hQMem25 hQ
  set t := b + 2 * genus2 k F + ∑ p ∈ Z, (P.order3 (hf p)).natAbs with ht
  set E : Divisor2 k F := Finsupp.single P ((a * t : ℕ) : ℤ) with hDivisorEq2
  have hE : ∀ Q, Q ≠ P → E Q = 0 := fun Q hQ => by
    simp [hDivisorEq2, Ne.symm hQ]
  have hEAtP : E P = ((a * t : ℕ) : ℤ) := by rw [hDivisorEq2, Finsupp.single_eq_same]
  have hEDegree : E.indexWeight = ((a * t : ℕ) : ℤ) := by
    rw [hDivisorEq2, Divisor2.indexWeight, Finsupp.sum_single_index rfl]
  have hMemOfOrder : ∀ h : F, (∀ Q, Q ≠ P → Q.OrderAtLeast3 0 h) → P.OrderAtLeast3 (-((a * t : ℕ) : ℤ)) h → h ∈ riemannRochSpace2 k E := by
    intro h h1 h2
    rw [hL.spaceMono k F E h]
    intro Q
    by_cases hQ : Q = P
    · rw [hQ, hEAtP]; exact h2
    · rw [hE Q hQ, neg_zero]; exact h1 Q hQ
  have htLeAT : t ≤ a * t := Nat.le_mul_of_pos_left t (by omega)
  have hMonomialOrder : ∀ i j : ℕ, P.order3 (x ^ i * y ^ j) = -((a * i + b * j : ℕ) : ℤ) := by
    intro i j
    rw [hM k F P _ _ (pow_ne_zero _ hx0) (pow_ne_zero _ hy0), P.order_pow18 hM hx0,
      P.order_pow18 hM hy0, hIs.pole.1, hIs.pole.2]
    push_cast
    ring
  have hMonomialMem2 : ∀ m ∈ boundedWeightExponents a b t, x ^ m.1 * y ^ m.2 ∈ riemannRochSpace2 k E := by
    intro m hm
    have hm' := (Finset.mem_filter.mp hm).2
    refine hMemOfOrder _ (fun Q hQ => ?_) (Or.inr ?_)
    · have e : x ^ m.1 * y ^ m.2 = MvPolynomial.aeval ![x, y]
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ m.1 * MvPolynomial.X 1 ^ m.2) := by simp
      rw [e]
      refine regular_aeval_of_regular hL Q ![x, y] (fun i => ?_) _
      fin_cases i
      · exact (hIs.reg Q hQ).1
      · exact (hIs.reg Q hQ).2
    · rw [hMonomialOrder]
      have : a * m.1 + b * m.2 ≤ a * t := hm'
      omega
  have hfMem : ∀ p ∈ Z, hf p ∈ riemannRochSpace2 k E := by
    intro p hp
    refine hMemOfOrder _ (hValZero p hp) ?_
    by_cases h0 : hf p = 0
    · exact Or.inl h0
    · right
      have h1 : (P.order3 (hf p)).natAbs ≤ t := by
        rw [ht]
        have := Finset.single_le_sum (f := fun p => (P.order3 (hf p)).natAbs)
          (fun _ _ => Nat.zero_le _) hp
        omega
      omega
  let w : (boundedWeightExponents a b t) ⊕ Z → riemannRochSpace2 k E := fun i => match i with
    | Sum.inl m => ⟨x ^ m.1.1 * y ^ m.1.2, hMonomialMem2 m.1 m.2⟩
    | Sum.inr p => ⟨hf p.1, hfMem p.1 p.2⟩
  have hMonomialIndependent : LinearIndependent k fun m : boundedWeightExponents a b t => x ^ m.1.1 * y ^ m.1.2 := by
    refine linearIndependent_of_distinct_orders2 hL P _ (fun m => mul_ne_zero (pow_ne_zero _ hx0)
      (pow_ne_zero _ hy0)) ?_
    rintro ⟨⟨i, j⟩, hm⟩ ⟨⟨i', j'⟩, hm'⟩ h
    simp only [hMonomialOrder, neg_inj, Nat.cast_inj] at h
    have hj := (Finset.mem_product.mp (Finset.mem_filter.mp hm).1).2
    have hj' := (Finset.mem_product.mp (Finset.mem_filter.mp hm').1).2
    obtain ⟨h1, h2⟩ := coprime_weighted_sum_inj hab (Finset.mem_range.mp hj) (Finset.mem_range.mp hj') h
    subst h1 h2
    rfl
  have hind : LinearIndependent k w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    have hβ : ∀ q : Z, g (Sum.inr q) = 0 := by
      intro q
      obtain ⟨lam, hk, hz, ho⟩ := hLocal66 q.1 q.2 E hE
      have h := congrArg lam hg
      rw [map_add, map_sum, map_sum, map_zero] at h
      have h1 : ∑ m : boundedWeightExponents a b t, lam (g (Sum.inl m) • w (Sum.inl m)) = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [map_smul, hk _ ⟨(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ m.1.1 * MvPolynomial.X 1 ^ m.1.2,
          by simp [w]⟩,
          smul_zero]
      have h2 : ∑ p : Z, lam (g (Sum.inr p) • w (Sum.inr p)) = g (Sum.inr q) := by
        rw [Finset.sum_eq_single q]
        · rw [map_smul, ho _ fun Q hQ => ?_, smul_eq_mul, mul_one]
          have := hf1 q.1 Q (Finset.mem_biUnion.mpr ⟨q.1, q.2, hQ⟩)
          simpa [w, hQ] using this
        · intro p _ hpq
          rw [map_smul, hz _ fun Q hQ => ?_, smul_zero]
          have hQp : Q ∉ S p.1 := fun h' => hpq (Subtype.ext (hdisj p.1 p.2 q.1 q.2 Q h' hQ))
          have := hf1 p.1 Q (Finset.mem_biUnion.mpr ⟨q.1, q.2, hQ⟩)
          simpa [w, hQp] using this
        · simp
      rw [h1, h2, zero_add] at h
      exact h
    have hα : ∀ m : boundedWeightExponents a b t, g (Sum.inl m) = 0 := by
      have h0 : ∑ m : boundedWeightExponents a b t, g (Sum.inl m) • (x ^ m.1.1 * y ^ m.1.2) = 0 := by
        have h := congrArg (fun u : riemannRochSpace2 k E => (u : F)) hg
        simpa [hβ, w] using h
      exact Fintype.linearIndependent_iff.mp hMonomialIndependent _ h0
    rintro (m | q)
    · exact hα m
    · exact hβ q
  have := hL.finiteDim k F E
  have hcard := hind.fintype_card_le_finrank
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at hcard
  have hWeight := hL.weightData k F E (by rw [hEDegree]; push_cast; omega)
  rw [hEDegree] at hWeight
  have hAux := card_weighted_points_formula (a := a) (b := b) (t := t) (by omega) (by omega) hab (by omega)
  generalize (a - 1) * (b - 1) = D at hAux ⊢
  generalize a * t = n at hAux hWeight hcard ⊢
  omega

end ArithmeticCore.ValuedFunctionFields.curve2
