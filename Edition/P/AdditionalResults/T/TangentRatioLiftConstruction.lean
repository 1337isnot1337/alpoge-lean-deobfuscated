/- Reading edition
Builds ratios of values of basic forms at points of a dense set, shows they are
multiplicatively independent and compatible with lifts, and uses them to derive frame
gluing from a Jacobian basis.
-/

import P.AdditionalResults.T.TranscendenceOfHomogeneousQuotients
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace SupplementaryConditions.TraceForms
open MvPolynomial hiding funext
open IntermediateField ArithmeticBackground
open BoundContext (embed2 translateWitt card_le_trdeg_of_indep_algebraic trdeg_set_le_card)
open SupplementaryConditions.ThetaHeights (Lift SpecializationProperty CancelsOnSteps opt exists_eq_of_isIntegralElem)
noncomputable section
variable {κ Ω τ : Type} [Field κ] [Field Ω] [Algebra κ Ω] {x : Fin 3 → Ω}

structure InvariantPairWitness (f : HomogeneousSelfMap κ 2) (Y : Set (PointParamIndex → κ)) : Type where
  A : ArithmeticCompatibleForms κ 2
  B : ArithmeticCompatibleForms κ 2
  z : PointParamIndex → κ
  hBasicA : hasBasicBound f A
  pB : hasBasicBound f B
  deg : A.totalDegree = B.totalDegree
  mem : z ∈ Y
  evalA_ne_zero : eval (z ∘ .inl) A ≠ 0
  hEvalNeZero35 : eval (z ∘ .inl) B ≠ 0
namespace InvariantPairWitness
variable {f : HomogeneousSelfMap κ 2} {Y : Set (PointParamIndex → κ)}
def a (t : InvariantPairWitness f Y) : ArithmeticCompatibleForms κ 2 := t.A * C (eval (t.z ∘ .inl) t.B)
def b (t : InvariantPairWitness f Y) : ArithmeticCompatibleForms κ 2 := t.B * C (eval (t.z ∘ .inl) t.A)
def v (f : HomogeneousSelfMap κ 2) (Y : Set (PointParamIndex → κ)) (x : Fin 3 → Ω) (t : InvariantPairWitness f Y) : Ω := aeval x t.a / aeval x t.b
theorem a_ne_zero3 (t : InvariantPairWitness f Y) : t.a ≠ 0 := mul_ne_zero t.hBasicA.1.1 (C_ne_zero.2 t.hEvalNeZero35)
theorem selectedCoordinates (t : InvariantPairWitness f Y) : t.a.IsHomogeneous t.A.totalDegree ∧ t.b.IsHomogeneous t.A.totalDegree ∧ t.b ≠ 0 :=
  ⟨t.hBasicA.1.2.mul (isHomogeneous_C _ _), by rw [t.deg]; exact t.pB.1.2.mul (isHomogeneous_C _ _),
    mul_ne_zero t.pB.1.1 (C_ne_zero.2 t.evalA_ne_zero)⟩
theorem ex (hDense10 : AvoidsForms Y) {A B : ArithmeticCompatibleForms κ 2} (p : hasBasicBound f A) (q : hasBasicBound f B) (e : A.totalDegree = B.totalDegree) :
    ∃ t : InvariantPairWitness f Y, t.A = A ∧ t.B = B := by
  obtain ⟨z, hRoot26, topGram⟩ := hDense10 _ (p.1.mul q.1)
  rw [map_mul] at topGram
  exact ⟨⟨A, B, z, p, q, e, hRoot26, left_ne_zero_of_mul topGram, right_ne_zero_of_mul topGram⟩, rfl, rfl⟩
theorem eval_pairing_cancels [IsAlgClosed κ] (wittAdditionPullback : PullbackPrimeFacts) (hDense10 : AvoidsForms Y) {φ : Ω →ₐ[κ] Ω} (l : Lift f.F x φ) : CancelsOnSteps κ (v f Y x) φ := fun t => by
  obtain ⟨s, eA, eB⟩ := ex hDense10 (hasBasicBound_pull wittAdditionPullback t.hBasicA) (hasBasicBound_pull wittAdditionPullback t.pB) (by
    rw [(f.pull_form_and_total_degree t.hBasicA.1).2, (f.pull_form_and_total_degree t.pB.1).2, t.deg])
  refine ⟨s, eval (t.z ∘ .inl) t.B / eval (t.z ∘ .inl) t.A * (eval (s.z ∘ .inl) s.A / eval (s.z ∘ .inl) s.B), ?_⟩
  have s1 := (map_ne_zero (algebraMap κ Ω)).2 s.evalA_ne_zero
  have s2 := (map_ne_zero (algebraMap κ Ω)).2 s.hEvalNeZero35
  have hAlgMapTNe := (map_ne_zero (algebraMap κ Ω)).2 t.evalA_ne_zero
  have hAevalBNe : aeval x s.B ≠ 0 := (map_ne_zero_iff _ l.ind).2 s.pB.1.1
  have hPhiA : φ (aeval x t.A) = aeval x s.A := (l.ev _).trans (congrArg (aeval x) eA.symm)
  have hPhiB : φ (aeval x t.B) = aeval x s.B := (l.ev _).trans (congrArg (aeval x) eB.symm)
  simp only [v, a, b, map_div₀, map_mul, aeval_C, AlgHom.commutes, Algebra.smul_def, hPhiA, hPhiB]
  field_simp
theorem indicator2 (hx : AlgebraicIndependent κ x) (many : ManyInvariantPrimes f) (hDense10 : AvoidsForms Y) : ∃ s : Fin 3 → InvariantPairWitness f Y,
    ∀ (n : Fin 3 → ℤ) (c : κ), ∏ i, v f Y x (s i) ^ n i = algebraMap κ Ω c → n = 0 := by
  obtain ⟨E, e1, e2⟩ := exists_sequence_of_distinct_primes many
  have hPowProps : ∀ i n, hasBasicBound f (E i ^ n) ∧ (E i ^ n).totalDegree = (E i).totalDegree * n := fun i n =>
    have := CoordDual.of_homogeneous_ne_zero ((e1 i).2.1.2.pow n) (pow_ne_zero n (e1 i).1.ne_zero)
    ⟨⟨this.1, fun E' p q => (e1 i).2.2 E' p (p.dvd_of_dvd_pow q)⟩, this.2⟩
  choose s hA hB using fun i : Fin 3 => ex hDense10 (hPowProps (i.1 + 1) (E 0).totalDegree).1 (hPowProps 0 (E (i.1 + 1)).totalDegree).1
    (by rw [(hPowProps _ _).2, (hPowProps _ _).2, mul_comm])
  have d0 : (E 0).totalDegree ≠ 0 := fun z => (e1 0).1.2.1 (by
    have z0 := (e1 0).1.ne_zero
    obtain ⟨c, hc⟩ : ∃ c, E 0 = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 z⟩
    rw [hc] at z0 ⊢
    exact (C_ne_zero.1 z0).isUnit.map C)
  have le := exponent_nonpos_of_constant_product hx (fun i => (s i).a) (fun i => (s i).b) (fun i => E (i.1 + 1)) (fun i => ⟨(s i).a_ne_zero3, (e1 _).1, by
      have : E (i.1 + 1) ∣ (s i).A := by rw [hA]; exact dvd_pow_self _ d0
      exact this.mul_right _⟩) fun i j => ⟨fun z => by
      have : E (i.1 + 1) ∣ (s j).A := ((s j).hEvalNeZero35.isUnit.map C).dvd_mul_right.1 z
      rw [hA] at this
      exact Fin.ext (Nat.succ_injective (e2 _ _ ((e1 _).1.dvd_of_dvd_pow this))), fun z => by
      have : E (i.1 + 1) ∣ (s j).B := ((s j).evalA_ne_zero.isUnit.map C).dvd_mul_right.1 z
      rw [hB] at this
      exact Nat.succ_ne_zero _ (e2 _ _ ((e1 _).1.dvd_of_dvd_pow this))⟩
  refine ⟨s, fun n c e => funext fun i => le_antisymm (le n c e i) (neg_nonpos.1 (le (-n) c⁻¹ ?_ i))⟩
  simp only [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, map_inv₀]
  exact congrArg Inv.inv e
theorem periodPoints2 (hx : AlgebraicIndependent κ x) {kt : Subfield κ} (hDense10 : AvoidsForms Y) (tt : RatiosInSubfield f kt Y) : SpecializationProperty kt (v f Y x) := fun P Q p q => by
  obtain ⟨N, D, n, -, a2, a3, hCostLeSize, hSizeLeTwoPow⟩ := exists_homogeneous_clearing_denominator hx a b _ selectedCoordinates P
  obtain ⟨N', D', n', hScaledLe, hTagCapacity, hIndexCardLe, hCostLeSizeQ, hSizeLeTwoPowQ⟩ := exists_homogeneous_clearing_denominator hx a b _ selectedCoordinates Q
  replace hCostLeSize : aeval (v f Y x) P * aeval x D = aeval x N := hCostLeSize
  replace hCostLeSizeQ : aeval (v f Y x) Q * aeval x D' = aeval x N' := hCostLeSizeQ
  obtain rfl : N = 0 := hx (by rw [← hCostLeSize, p, zero_mul, map_zero])
  have d0 : aeval x D' ≠ 0 := (map_ne_zero_iff _ hx).2 hIndexCardLe
  have n0 : N' ≠ 0 := fun z => mul_ne_zero q d0 (by rw [hCostLeSizeQ, z, map_zero])
  obtain ⟨z, hRoot26, topGram⟩ := hDense10 _ (CoordDual.of_homogeneous_ne_zero ((a2.mul hTagCapacity).mul hScaledLe) (mul_ne_zero (mul_ne_zero a3 hIndexCardLe) n0)).1
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at topGram
  refine ⟨_, fun t => ?_, (mul_eq_zero.1 ((hSizeLeTwoPow _ topGram.1.1).trans (map_zero _))).resolve_right topGram.1.1,
    left_ne_zero_of_mul ((hSizeLeTwoPowQ _ topGram.1.2).trans_ne topGram.2)⟩
  simp only [a, b, map_mul, eval_C]
  exact tt _ _ t.hBasicA t.pB t.deg z hRoot26 _ t.mem
end InvariantPairWitness

theorem frameGluing_from_jacobian_basis : FrameGluingFromJacobianBasis := fun wittAdditionPullback log expTerm κ _ _ _ f d2 kt Y hc many hDense10 tt => by
  obtain ⟨Ω, _, _, _, x, hx, alg⟩ := exists_algClosed_with_independent_triple κ
  obtain ⟨φ, -, hφ⟩ := wittAdditionPullback.2 κ Ω f d2 x hx alg
  have l1 := hφ 1
  rw [pow_one] at l1
  have l : Lift f.F x φ := by
    have hL1 := l1
    rw [show (f.pow 1).F = f.F from funext fun i => HomogeneousSelfMap.one_pull _] at hL1
    exact hL1
  obtain ⟨W, ternaryWeights, hScaleLe, baseIndicator⟩ := exists_trdeg_two_field_of_quotients (κ := κ) (hx.ne_zero 0)
  have hTangentLift := InvariantPairWitness.eval_pairing_cancels wittAdditionPullback hDense10 l
  obtain ⟨s, ind⟩ := InvariantPairWitness.indicator2 hx many hDense10
  have pt := InvariantPairWitness.periodPoints2 hx hDense10 tt
  have v0 : ∀ t, InvariantPairWitness.v f Y x t ≠ 0 := fun t =>
    div_ne_zero ((map_ne_zero_iff _ hx).2 t.a_ne_zero3) ((map_ne_zero_iff _ hx).2 t.selectedCoordinates.2.2)
  have hAdjoinLe : adjoin κ (Set.range (InvariantPairWitness.v f Y x)) ≤ W := adjoin_le_iff.2 (by
    rintro _ ⟨t, rfl⟩
    exact baseIndicator _ _ _ t.selectedCoordinates.1 t.selectedCoordinates.2.1)
  generalize InvariantPairWitness.v f Y x = v at hTangentLift ind pt v0 hAdjoinLe
  have fin : ∀ u ∈ adjoin κ (Set.range v), Transcendental κ u → IsAlgebraic κ⟮u⟯ (φ u) → HasInvariantPencil f := fun u u1 hTransBound hTransc6 =>
    expTerm κ Ω f d2 1 x φ u one_pos ⟨l1, isAlgebraic_algebraMap (⟨u, ternaryWeights (hAdjoinLe u1)⟩ : adjoin κ (embed2 x)), hTransBound, hTransc6⟩ (ternaryWeights (hAdjoinLe u1))
  by_cases c : ∀ r ∈ embed2 x, IsAlgebraic (adjoin κ (Set.range v)) r
  · exact (log κ _ _ Ω kt f.d f.F x φ v hc ⟨d2, f.hom, f.hSolutions⟩ l c pt hTangentLift
      ((trdeg_le_of_injective (inclusion hAdjoinLe) (inclusion_injective hAdjoinLe)).trans hScaleLe) ⟨s, fun i => v0 _, ind⟩).imp_right
      fun ⟨u, u1, hTransBound, hTransc6, _⟩ => fin u u1 hTransBound hTransc6
  push Not at c
  obtain ⟨_, ⟨i, j, rfl⟩, c⟩ := c
  have u1 : v (s 0) ∈ adjoin κ (Set.range v) := subset_adjoin _ _ ⟨_, rfl⟩
  have hTransBound : φ (v (s 0)) ∈ adjoin κ (Set.range v) := by
    obtain ⟨t, c, e⟩ := hTangentLift (s 0)
    rw [e]
    exact IntermediateField.smul_mem _ (subset_adjoin κ (Set.range v) (Set.mem_range_self t))
  have hTransc6 : Transcendental κ (v (s 0)) := fun z => by
    obtain ⟨c, e⟩ := exists_eq_of_isIntegralElem (algebraMap κ Ω) z.isIntegral
    simpa using congrFun (ind ![1, 0, 0] c (by simp [Fin.prod_univ_three, e])) 0
  generalize v (s 0) = u at u1 hTransBound hTransc6
  refine .inr (fin _ u1 hTransc6 (by_contra fun n => ?_))
  have hAlgIndep : AlgebraicIndependent κ fun o : Option Unit => o.elim (φ u) fun _ => u :=
    opt (y := fun _ : Unit => u) ((algebraicIndependent_singleton_iff ()).2 hTransc6) (by rwa [Set.range_const])
  have le : adjoin κ (Set.range fun o : Option Unit => o.elim (φ u) fun _ => u) ≤ adjoin κ (Set.range v) :=
    adjoin_le_iff.2 (by rintro _ ⟨_ | _, rfl⟩; exacts [hTransBound, u1])
  have r : x i / x j ∈ W := by simpa only [aeval_X] using baseIndicator _ _ _ (isHomogeneous_X κ i) (isHomogeneous_X κ j)
  refine not_algebraicIndependent_of_trdeg_le_two W hScaleLe _ (by simp) ?_ (opt (a := x i / x j) hAlgIndep fun q => c (IsAlgebraic.tower_top_of_subalgebra_le
    (A := (adjoin κ (Set.range fun o : Option Unit => o.elim (φ u) fun _ => u)).toSubalgebra)
    (B := (adjoin κ (Set.range v)).toSubalgebra) le q))
  rintro (_ | _ | _)
  exacts [r, hAdjoinLe hTransBound, hAdjoinLe u1]

end
end SupplementaryConditions.TraceForms
