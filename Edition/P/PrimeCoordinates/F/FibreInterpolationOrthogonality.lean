/- Reading edition
Shows fibre interpolation preserves orthogonality to a complementary pair, commutes with
adding multiples of a fixed vector, and adds correctly against families represented on a
cone.
-/

module
public import P.PrimeCoordinates.T.TransportedFamilyWeightsAndGramIdentities
public import P.PrimeCoordinates.R.RepresentsWithOppositeAlgebra

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ShearSymmetry
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F} {s : OnePoint (ZMod p)}
theorem projective_op_congr (h : ∀ v ∈ C, z v = z' v) : fibreInterp p C z s = fibreInterp p C z' s :=
  supportFiberLimit_congr p _ _ _ _ (Finset.forall_mem_map.2 fun v hWitness => by simp only [invFun_projective_embedding, h v hWitness])
theorem sum_gram_le_projective_op_gram (u : M.F) : ∑ v ∈ C, pairing2 u (z v) ≤ pairing2 u (fibreInterp p C z s) := by
  simpa [inner_comm u, invFun_projective_embedding, fibreInterp] using
    sum_gram_le_supportFiberLimit p (C.map (embed2 p)) (fun w => z (Function.invFun (embed2 p) w)) (embed2 p s) u
private theorem fibreInterp_orthogonal_and_add_smul {n n' : M.F} (hn : Filtration2.IsOpposite n n') (hk : ∀ v ∈ C, MetricCone.Orthogonal2 n n' (z v))
    (b : OnePoint (ZMod p) → ℝ≥0) : MetricCone.Orthogonal2 n n' (fibreInterp p C z s) ∧
      fibreInterp p C (fun v => z v ⊞₂ b v • n) s = fibreInterp p C z s ⊞₂ (∑ v ∈ C, b v) • n := by
  have hk' : ∀ w ∈ C.map (embed2 p), Filtration2.CancelsOnSteps n n' (z (Function.invFun (embed2 (K := PrimeFieldClosure p) p) w)) :=
    Finset.forall_mem_map.2 fun v hWitness => by rw [invFun_projective_embedding]; exact hn.compatible_iff_params_ok.2 (hk v hWitness)
  have e := support_fiber_add_smul p _ _ (embed2 p s) hn hk' fun w => b (Function.invFun (embed2 (K := PrimeFieldClosure p) p) w)
  simp only [Finset.sum_map, invFun_projective_embedding] at e
  exact ⟨hn.compatible_iff_params_ok.1 (support_fiber_cancels_on_steps p _ _ _ hn hk'), e⟩
open Classical in
theorem fibre_interp_add_const_smul {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, MetricCone.Orthogonal2 n n' (z v)) :
    MetricCone.Orthogonal2 n n' (fibreInterp p C z s) ∧
      ∀ a ∈ C, fibreInterp p C (fun v => if v = a then z v ⊞₂ n else z v) s = fibreInterp p C z s ⊞₂ n := by
  refine ⟨(fibreInterp_orthogonal_and_add_smul hn hk 0).1, fun a ha => ?_⟩
  have e := (fibreInterp_orthogonal_and_add_smul (s := s) hn hk fun v => if v = a then 1 else 0).2
  rw [Finset.sum_ite_eq', ite_eq_left ha, one_smul] at e; rw [← e]
  exact projective_op_congr fun v _ => by split_ifs <;> simp [box_zero]
theorem fibreInterp_box_add {P : Set M.F} (hP : IsBoxCone P) {x : OnePoint (ZMod p) → M.F}
    {φ : OnePoint (ZMod p) → M.F → ℝ} (hz : ∀ v ∈ C, z v ∈ P) (hx : ∀ v, RepresentsWithOpposite P (x v) (φ v))
    {y : M.F} (hy : RepresentsWithOpposite P y fun u => ∑ v ∈ C, φ v u) :
    fibreInterp p C (fun v => z v ⊞₂ x v) s = fibreInterp p C z s ⊞₂ y := by
  classical
  have key : ∀ T ⊆ C, ∃ w, RepresentsWithOpposite P w (fun u => ∑ v ∈ T, φ v u) ∧
      fibreInterp p C (fun v => if v ∈ T then z v ⊞₂ x v else z v) s = fibreInterp p C z s ⊞₂ w := by
    intro T; induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨0, (RepresentsWithOpposite.topPath hP).congr fun u _ => by simp, by simp [box_zero]⟩
    | insert a T ha ih =>
      intro hT; obtain ⟨w, hw, e⟩ := ih ((Finset.subset_insert a T).trans hT)
      obtain ⟨hDecomp9, o, k⟩ := (hx a).exists_opposite_orthogonal_on
      have st := (fibre_interp_add_const_smul (s := s) (z := fun v => if v ∈ T then z v ⊞₂ x v else z v) o
        fun v hWitness => k _ (by split_ifs; exacts [hP.box _ (hz v hWitness) _ (hx v).mem, hz v hWitness])).2 a
        (hT (Finset.mem_insert_self a T))
      rw [e, Orthogonal2.box_assoc2 o (fibre_interp_add_const_smul o fun v hWitness => k _ (hz v hWitness)).1 (k _ hw.mem), ← projective_op_congr] at st
      · exact ⟨w ⊞₂ x a, (hw.box hP (hx a)).congr fun u _ => by rw [Finset.sum_insert ha, add_comm],
          st⟩
      · intro v _; by_cases hva : v = a <;> simp [hva, ha]
  obtain ⟨w, hw, e⟩ := key C subset_rfl
  rw [← RepresentsWithOpposite.unique2 hw hy fun _ _ => rfl, ← e]; exact projective_op_congr fun v hWitness => by rw [ite_eq_left hWitness]
end AuxiliaryTheory.PrimeCoordinates.ShearSymmetry
