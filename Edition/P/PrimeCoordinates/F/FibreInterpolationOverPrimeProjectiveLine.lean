/- Reading edition
Proves basic properties of fibre interpolation over finite sets of prime-field projective
points. These include congruence, the empty and singleton cases, pairing lower bounds,
preservation of cancellation, and shifting by multiples of a fixed element.
-/

module

public import P.PrimeCoordinates.T.TransportedFamilyWeightsAndGramIdentities

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone
variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F}

theorem forall_mem_projective_image {P : OnePoint (ZMod p) → Prop} (h : ∀ v ∈ C, P v) :
    ∀ w ∈ C.map (embed2 (K := PrimeFieldClosure p) p), P (Function.invFun (embed2 p) w) := by
  simpa [invFun_projective_embedding] using h

theorem projective_op_congr (h : ∀ v ∈ C, z v = z' v) (s) : fibreInterp p C z s = fibreInterp p C z' s :=
  supportFiberLimit_congr p _ _ _ _ (forall_mem_projective_image h)

theorem sum_gram_le_projective_op_gram (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) :
    ∑ v ∈ C, pairing2 (z v) u ≤ pairing2 (fibreInterp p C z s) u := by
  simpa [fibreInterp, invFun_projective_embedding] using sum_gram_le_supportFiberLimit p (C.map (embed2 (K := PrimeFieldClosure p) p))
    (fun w => z (Function.invFun (embed2 p) w)) (embed2 p s) u

theorem fibre_interp_empty (z : OnePoint (ZMod p) → M.F) (s) : fibreInterp p ∅ z s = 0 :=
  (supportFiberLimit_congr p _ _ (fun _ => 0) _ (by simp)).trans (supportFiberLimit_zero p _ _)

theorem fibre_interp_eq_of_zero_elsewhere {a : OnePoint (ZMod p)} (ha : a ∈ C) (h0 : ∀ v ∈ C, v ≠ a → z v = 0) (s) :
    fibreInterp p C z s = z a := by
  rw [fibreInterp, supportFiberLimit_subset_zero p _ _ (Finset.singleton_subset_iff.2 (Finset.mem_map_of_mem _ ha)),
    supportFiberLimit_singleton, invFun_projective_embedding]
  simpa [invFun_projective_embedding] using h0

private theorem supportFiberLimit_cancels_and_pairing_sum {n n' : M.F} (hn : Filtration2.IsOpposite n n') {N : Finset (OnePoint (PrimeFieldClosure p))}
    {y : OnePoint (PrimeFieldClosure p) → M.F} (hy : ∀ v ∈ N, Filtration2.CancelsOnSteps n n' (y v)) (t : OnePoint (PrimeFieldClosure p)) :
    Filtration2.CancelsOnSteps n n' (supportFiberLimit p N y t) ∧ pairing2 (supportFiberLimit p N y t) n = ∑ v ∈ N, pairing2 (y v) n := by
  have e : ∑ v ∈ N, (pairing2 (y v) n + pairing2 (y v) n') = 0 :=
    Finset.sum_eq_zero fun v hVMem => (hn.compatible_iff_inner_add_eq_zero _).1 (hy v hVMem)
  rw [Finset.sum_add_distrib] at e
  have := inner_add_nonpos_of_box_eq_zero hn (supportFiberLimit p N y t)
  have := sum_gram_le_supportFiberLimit p N y t n
  have := sum_gram_le_supportFiberLimit p N y t n'
  exact ⟨(hn.compatible_iff_inner_add_eq_zero _).2 (by linarith), by linarith⟩

variable {n n' : M.F} (hn : Filtration2.IsOpposite n n') (hk : ∀ v ∈ C, Filtration2.CancelsOnSteps n n' (z v))
include hn hk

theorem fibre_interp_cancels_on_steps (s) : Filtration2.CancelsOnSteps n n' (fibreInterp p C z s) :=
  (supportFiberLimit_cancels_and_pairing_sum hn (forall_mem_projective_image hk) _).1

theorem fibre_interp_add_const_smul (c : ℝ≥0) (s) :
    fibreInterp p C (fun v => z v ⊞₂ c • n) s = fibreInterp p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  have hy := forall_mem_projective_image hk
  set N := C.map (embed2 (K := PrimeFieldClosure p) p)
  set y : OnePoint (PrimeFieldClosure p) → M.F := fun w => z (Function.invFun (embed2 p) w)
  set η := LocalModels.ProjectiveFiltration.constantLift (LocalModels.FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) (((C.card : ℝ≥0) * c) • n)
  have hip (t) :
      pairing2 ((projectiveLimit p N y).eval2 t) (η.eval2 t) = ((C.card : ℝ≥0) * c : ℝ≥0) * ∑ v ∈ N, pairing2 (y v) n := by
    rw [generic_fiber_projective_limit, LocalModels.ProjectiveFiltration.genericFiber_constantLift, inner_smul_right2, (supportFiberLimit_cancels_and_pairing_sum hn hy t).2]
  have hlim := LocalModels.ProjectiveFiltration.tendsto_gram_genericFiber (projectiveLimit p N y) η
  simp only [hip] at hlim
  show supportFiberLimit p N (fun w => y w ⊞₂ c • n) (embed2 p s) = supportFiberLimit p N y (embed2 p s) ⊞₂ _
  rw [← generic_fiber_projective_limit, projective_limit_add_cancelling_smul p N y hn hy (fun _ => c), Finset.sum_const, Finset.card_map, nsmul_eq_mul,
    LocalModels.ProjectiveFiltration.genericFiber_box_of_gram_le _ _ _ ((hip _).trans (tendsto_const_nhds_iff.1 hlim)).le, generic_fiber_projective_limit, LocalModels.ProjectiveFiltration.genericFiber_constantLift]

theorem gram_fibre_interp_eq_sum (s) : pairing2 n (fibreInterp p C z s) = ∑ v ∈ C, pairing2 n (z v) := by
  simpa [fibreInterp, invFun_projective_embedding, inner_comm n] using
    (supportFiberLimit_cancels_and_pairing_sum hn (forall_mem_projective_image hk) (embed2 p s)).2

end AuxiliaryTheory.PrimeCoordinates
