/- Reading edition
Pulls supportFiberLimit back via embed2 p to fibreInterp on OnePoint (ZMod p). Proves
congruence, a Gram sum lower bound, opposite-pair orthogonality preservation with
single-point shifts, and box additivity under RepresentsWithOpposite on a box cone.
-/

module

public import P.PrimeCoordinates.W.WeightedFamilyTransportAndLineNorms
public import P.PrimeCoordinates.O.OppositeRepresentativesOfConeFunctionals

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ShearSymmetry
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F} {s : OnePoint (ZMod p)}

private theorem inv_fun_prime_field_projective_embedding (v : OnePoint (ZMod p)) : Function.invFun (embed2 (K := PrimeFieldClosure p) p) (embed2 p v) = v :=
  Function.leftInverse_invFun (embed2 p).injective v

private theorem forall_mem_map_invFun {P : OnePoint (ZMod p) → Prop} (h : ∀ v ∈ C, P v) :
    ∀ v ∈ C.map (embed2 (K := PrimeFieldClosure p) p), P (Function.invFun (embed2 p) v) := fun v hWitness => by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hWitness
  rw [inv_fun_prime_field_projective_embedding]
  exact h w hw

theorem projective_op_congr (h : ∀ v ∈ C, z v = z' v) : fibreInterp p C z s = fibreInterp p C z' s :=
  supportFiberLimit_congr p _ _ _ _ (forall_mem_map_invFun h)

theorem sum_gram_le_projective_op_gram (u : M.F) : ∑ v ∈ C, pairing2 u (z v) ≤ pairing2 u (fibreInterp p C z s) := by
  have := sum_gram_le_supportFiberLimit p (C.map (embed2 p)) (fun v => z (Function.invFun (embed2 p) v)) (embed2 p s) u
  simp only [Finset.sum_map, inv_fun_prime_field_projective_embedding, inner_comm _ u] at this
  exact this

open Classical in
theorem fibreInterp_orthogonal_and_box_single {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, MetricCone.PairingSumZero n n' (z v)) :
    MetricCone.PairingSumZero n n' (fibreInterp p C z s) ∧
      ∀ a ∈ C, fibreInterp p C (fun v => if v = a then z v ⊞₂ n else z v) s = fibreInterp p C z s ⊞₂ n := by
  have hPointwiseConsequence := forall_mem_map_invFun fun v hWitness => (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero hn _).2 (hk v hWitness)
  refine ⟨(Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero hn _).1 (support_fiber_cancels_on_steps p _ _ _ hn hPointwiseConsequence), fun a ha => ?_⟩
  have := support_fiber_add_smul p _ _ (embed2 p s) hn hPointwiseConsequence fun v => if Function.invFun (embed2 p) v = a then 1 else 0
  simp only [Finset.sum_map, inv_fun_prime_field_projective_embedding, Finset.sum_ite_eq', ha, ite_true, one_smul] at this
  refine Eq.trans (supportFiberLimit_congr p _ _ _ _ fun v _ => ?_) this
  split_ifs <;> simp [*]

theorem fibreInterp_box_add_of_represents {P : Set M.F} (hP : IsBoxCone P) {x : OnePoint (ZMod p) → M.F}
    {φ : OnePoint (ZMod p) → M.F → ℝ} (hz : ∀ v ∈ C, z v ∈ P) (hx : ∀ v, RepresentsWithOpposite P (x v) (φ v)) {y : M.F}
    (hy : RepresentsWithOpposite P y fun u => ∑ v ∈ C, φ v u) : fibreInterp p C (fun v => z v ⊞₂ x v) s = fibreInterp p C z s ⊞₂ y := by
  classical
  have part : ∀ D ⊆ C, ∃ y, RepresentsWithOpposite P y (fun u => ∑ v ∈ D, φ v u) ∧
      fibreInterp p C (fun v => if v ∈ D then z v ⊞₂ x v else z v) s = fibreInterp p C z s ⊞₂ y := by
    intro D
    induction D using Finset.induction_on with
    | empty => exact fun _ => ⟨0, RepresentsWithOpposite.zero_represents_zero hP, by simp⟩
    | insert a D ha ih =>
      intro hD
      obtain ⟨y, hy, e⟩ := ih ((Finset.subset_insert a D).trans hD)
      obtain ⟨n', hOpp, par⟩ := (hx a).exists_opposite_pairingSumZero
      have mem : ∀ v ∈ C, (if v ∈ D then z v ⊞₂ x v else z v) ∈ P := fun v hWitness => by
        split_ifs
        exacts [hP.box _ (hz v hWitness) _ (hx v).mem, hz v hWitness]
      refine ⟨y ⊞₂ x a, (hy.box hP (hx a)).congr fun u _ => by rw [Finset.sum_insert ha, add_comm], ?_⟩
      rw [← MetricCone.PairingSumZero.box_assoc2 hOpp (fibreInterp_orthogonal_and_box_single hOpp fun v hWitness => par _ (hz v hWitness)).1 (par y hy.mem), ← e,
        ← (fibreInterp_orthogonal_and_box_single hOpp fun v hWitness => par _ (mem v hWitness)).2 a (hD (Finset.mem_insert_self a D))]
      refine projective_op_congr fun v _ => ?_
      by_cases hva : v = a
      · simp [hva, ha]
      · simp [hva]
  obtain ⟨y', hy', e⟩ := part C subset_rfl
  rw [hy.unique2 hy' fun _ _ => rfl, ← e]
  exact projective_op_congr fun v hWitness => (ite_eq_left hWitness).symm

end AuxiliaryTheory.PrimeCoordinates.ShearSymmetry
