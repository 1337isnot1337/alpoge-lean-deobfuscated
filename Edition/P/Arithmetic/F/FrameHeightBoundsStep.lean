/- Reading edition
Proves a height bound step for frames by comparing two sets of lifted derivation data and
their pole conditions, assuming the curve, coefficient and lifting axioms.
-/

import P.Arithmetic.C.CoefficientFunctionalsAtPlaces

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open scoped Classical NNReal

theorem good_approx_comparison_of_pole_data : FrameHeightStep := by
  intro cl co la en hBase k F _ _ _ _ X d u a a' D D' z z' N N' ha ha' hp hp' hd hPairingNeZero
  have nm : ∀ P ∈ D', P ∉ D := fun P h => Finset.disjoint_right.1 hd h
  have hz : ∀ P ∈ D ∪ D', P.order3 (if P ∈ D then z P else z' P) = 1 := fun P hP => by
    split_ifs with h
    exacts [(hp.1 P h).1, (hp'.1 P (by simpa [h] using hP)).1]
  obtain ⟨p1, e1⟩ := en k F X d a D (D ∪ D') z _ N (N + N' + 1) ha hp Finset.subset_union_left (by omega)
    (fun P h => if_pos h) hz
  obtain ⟨p2, e2⟩ := en k F X _ a' D' (D ∪ D') z' _ N' (N + N' + 1) ha' hp' Finset.subset_union_right (by omega)
    (fun P h => if_neg (nm P h)) hz
  obtain ⟨f, hf⟩ : ∃ f, scaledDerivation2 X f = a' + algebraMap k F (-u) • a := ⟨_, by
    rw [map_neg, neg_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq']
    exact (((la k F X).2.2.2 _ _ (good_approx_smul ha u)).1 a' ha').symm⟩
  obtain ⟨σ, hσ⟩ := hBase k F X f _ _ _ (hPairingNeZero.mono Finset.subset_union_right) (hf ▸ p2.add cl (p1.smul cl _))
  refine ⟨σ, fun n hn r q τ τ' hq ⟨e, he, h⟩ ⟨e', heMem, h'⟩ => ?_⟩
  have hDivisor : ∀ P ∈ D ∪ D', IsPrincipalPartFamily X n P (if P ∈ D then z P else z' P) (if P ∈ D then e P else e' P) := fun P hP => by
    split_ifs with c
    exacts [he P c, heMem P (by simpa [c] using hP)]
  have hqMem : ∀ i, q i ∈ X.R n 0 := fun i => hq.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨m, m1, hmSpec⟩ := e1 n e _ r q τ (fun P h => if_pos h) hDivisor hqMem h
  obtain ⟨m', hmOne, hmRest⟩ := e2 n e' _ r q τ' (fun P h => if_neg (nm P h)) hDivisor hqMem h'
  have ap : ∀ g, scaledDerivation2 X f g = a' g + (-u) • a g := fun g => by rw [hf, Algebra.smul_def]; rfl
  have li : ∀ g, weightedLieDerivative X n (scaledDerivation2 X f) g = weightedLieDerivative X n a' g + (-u) • weightedLieDerivative X n a g := fun g => by
    simp only [weightedLieDerivative, ap, map_add, X.D.map_smul, smul_add, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    ring
  have lc : ∀ P ∈ D ∪ D', ∀ i g, differentialCoeff X n (if P ∈ D then z P else z' P) P i (weightedLieDerivative X n (scaledDerivation2 X f) g) = _ :=
    fun P hP i g => by rw [li, ← coeffLinear_apply X co (hz P hP), map_add, map_smul, coeffLinear_apply, coeffLinear_apply, smul_eq_mul]
  refine eq_add_of_sub_eq' (Eq.trans (by ring) (hσ n hn r q (τ' + -u * τ) hq ⟨_, hDivisor, m' + (-u) • m, fun i => ?_, ?_⟩))
  · simp only []
    rw [Finset.sum_congr (s₁ := D ∪ D') rfl fun P hP => Finset.sum_congr rfl fun j _ => by rw [lc P hP], li]
    refine (congrArg₂ (fun x y => x + (-u) • y) (hmOne i) (m1 i)).trans ?_
    simp only [smul_add, Finset.smul_sum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib]
    abel
  · rw [hmSpec, hmRest, Matrix.trace_add, Matrix.trace_smul, mul_add, add_add_add_comm, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun P hP => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only []
    rw [lc P hP, ap, (co k F X P _ (hz P hP)).1, (co k F X P _ (hz P hP)).2.1]
    ring

end ArithmeticCore.ValuedFunctionFields.Conjugation
