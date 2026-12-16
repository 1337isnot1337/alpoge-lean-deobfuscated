/- Reading edition
Develops algebra of formal adjoint pairs of operators under sums, scalars and products,
derives norm identities and contraction bounds from anticommutation, and combines these to
verify the model axioms.
-/

import P.Hypersurfaces.O.OperatorModelAndFormMatrixRepSpecs
set_option autoImplicit false

noncomputable section
open MvPolynomial
open scoped InnerProductSpace

namespace SmoothHypersurfaces2.OperatorModel
namespace AdjointPairs
variable {n : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {U U' V V' W W' : Module.End ℂ S}

theorem adjoint_unique (h : IsAdjointPair2 U V) (h' : IsAdjointPair2 U V') : V = V' :=
  LinearMap.ext fun v => ext_inner_left ℂ fun u => (h u v).symm.trans (h' u v)

theorem add (h : IsAdjointPair2 U U') (h' : IsAdjointPair2 V V') : IsAdjointPair2 (U + V) (U' + V') := fun u v => by
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, h, h']

theorem sub2 (h : IsAdjointPair2 U U') (h' : IsAdjointPair2 V V') : IsAdjointPair2 (U - V) (U' - V') := fun u v => by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right, h, h']

theorem smul (a : ℂ) (h : IsAdjointPair2 U U') : IsAdjointPair2 (a • U) (starRingEnd ℂ a • U') := fun u v => by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right, h]

theorem mul (h : IsAdjointPair2 U U') (h' : IsAdjointPair2 V V') : IsAdjointPair2 (U * V) (V' * U') := fun u v => (h (V u) v).trans (h' u (U' v))

theorem adjoint_commutator_eq (h : IsAdjointPair2 U U') (h' : IsAdjointPair2 V V') (h'' : IsAdjointPair2 W W') (e : U * V - V * U = W) : V' * U' - U' * V' = W' :=
  adjoint_unique (e ▸ sub2 (mul h h') (mul h' h)) h''

theorem commute_adjoints (h : IsAdjointPair2 U U') (h' : IsAdjointPair2 V V') (c : Commute U V) : Commute U' V' :=
  adjoint_unique (mul h' h) (c.eq ▸ mul h h')

theorem normSq2 (h : IsAdjointPair2 U U') (u : S) : ((‖U u‖ ^ 2 : ℝ) : ℂ) = ⟪u, (U' * U) u⟫_ℂ := by
  rw [Complex.ofReal_pow]
  exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (U u)).symm.trans (h u (U u))

theorem norm_adjoint_apply_eq_of_commute (h : IsAdjointPair2 U U') (c : Commute U U') (u : S) : ‖U' u‖ = ‖U u‖ := by
  have e := normSq2 h.symm u
  rw [c.eq, ← normSq2 h u, Complex.ofReal_inj] at e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e

theorem norm_apply_le_of_anticommutator_eq_one (h : IsAdjointPair2 U U') (e : U * U' + U' * U = 1) (u : S) : ‖U u‖ ≤ ‖u‖ ∧ ‖U' u‖ ≤ ‖u‖ := by
  have a : ‖U' u‖ ^ 2 + ‖U u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← Complex.ofReal_inj, Complex.ofReal_add, normSq2 h u, normSq2 h.symm u, ← inner_add_right, ← LinearMap.add_apply, e, Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
  exact ⟨abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖U' u‖]) (norm_nonneg u) |>.2, abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖U u‖]) (norm_nonneg u) |>.2⟩

theorem commutator_map_eq_map_pderiv (m : ComplexPolynomial n →ₐ[ℂ] Module.End ℂ S) (i : Fin n) (h : ∀ j, U * m (X j) - m (X j) * U = if i = j then 1 else 0) (g : ComplexPolynomial n) :
    U * m g - m g * U = m (pderiv i g) := by
  induction g using MvPolynomial.induction_on with
  | C a => rw [pderiv_C, map_zero, algHom_C, Algebra.commutes, sub_self]
  | add p q hp hq => rw [map_add, map_add, map_add, ← hp, ← hq]; noncomm_ring
  | mul_X p j hp =>
    have e : m (pderiv i (X j)) = U * m (X j) - m (X j) * U := by
      rw [h]
      split_ifs with q
      · rw [q, pderiv_X_self, map_one]
      · rw [pderiv_X_of_ne (Ne.symm q), map_zero]
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, ← hp, e]
    noncomm_ring

theorem commute_map_of_commute_X (m : ComplexPolynomial n →ₐ[ℂ] Module.End ℂ S) (h : ∀ j, Commute U (m (X j))) (g : ComplexPolynomial n) : Commute U (m g) := by
  induction g using MvPolynomial.induction_on with
  | C a => rw [algHom_C]; exact (Algebra.commutes a U).symm
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | mul_X p j hp => rw [map_mul]; exact hp.mul_right (h j)
end AdjointPairs

open AdjointPairs in
theorem model_axioms_hold : SmoothnessLaws := by
  intro n S _ _ M
  have ad := M.alg.adj
  have hRel := M.mAdjoint
  have hCommLR : ∀ i j, Commute (M.c (.inl i)) (M.c' (.inr j)) := fun i j => sub_eq_zero.1 ((M.alg.anticomm _ _).trans (by simp))
  have hCommRL : ∀ i j, Commute (M.c (.inr i)) (M.c' (.inl j)) := fun i j => sub_eq_zero.1 ((M.alg.anticomm _ _).trans (by simp))
  have hCanonical : ∀ i j, M.c (.inl i) * M.c' (.inl j) - M.c' (.inl j) * M.c (.inl i) = if i = j then 1 else 0 := fun i j => (M.alg.anticomm _ _).trans (by simp)
  have rr : ∀ i j, M.c (.inr j) * M.c' (.inr i) - M.c' (.inr i) * M.c (.inr j) = if i = j then 1 else 0 := fun i j => (M.alg.anticomm _ _).trans (by simp [eq_comm])
  have pa : ∀ i, IsAdjointPair2 (M.p i) (M.p' i) := fun i => by
    have := smul (1 / 2 : ℂ) (sub2 (ad (.inl i)) (ad (.inr i)).symm)
    rwa [map_div₀, map_one, map_ofNat] at this
  have mm : ∀ g h, Commute (M.m g) (M.m h) := fun g h => (Commute.all g h).map M.m
  have c1 : ∀ i g, M.c (.inl i) * M.m g - M.m g * M.c (.inl i) = M.m (pderiv i g) := fun i => commutator_map_eq_map_pderiv M.m i fun j => by
    rw [M.mapX, ← hCanonical, mul_add, add_mul, (M.alg.comm _ _).eq]
    abel
  have c2 : ∀ i g, Commute (M.c (.inr i)) (M.m g) := fun i => commute_map_of_commute_X M.m fun j => M.mapX j ▸ (hCommRL i j).add_right (M.alg.comm _ _)
  have hCommM : ∀ i g, Commute (M.c' (.inl i)) (M.m g) := fun i => commute_map_of_commute_X M.m fun j => M.mapX j ▸ (M.alg.comm' _ _).add_right (hCommRL j i).symm
  have hDerivComm : ∀ i g, M.m g * M.c' (.inr i) - M.c' (.inr i) * M.m g = M.m (pderiv i g) := fun i g => by
    rw [← commutator_map_eq_map_pderiv (U := -M.c' (.inr i)) M.m i (fun j => by
      rw [M.mapX, ← rr, neg_mul, mul_neg, mul_add, add_mul, (M.alg.comm' _ _).eq]
      abel) g]
    noncomm_ring
  have d1 := fun i g => adjoint_commutator_eq (hRel g) (ad (.inr i)).symm (hRel _) (hDerivComm i g)
  have hAdj := fun i g => adjoint_commutator_eq (ad (.inl i)) (hRel g) (hRel _) (c1 i g)
  have hCommMM : ∀ g h, Commute (M.m g) (M.m' h) := fun g h => (commute_map_of_commute_X M.m (fun j => sub_eq_zero.1 (by
    rw [M.mapX, ← sub_self (M.m' (pderiv j h))]
    nth_rw 1 [← hAdj j h]
    rw [← d1 j h]
    noncomm_ring)) g).symm
  have p1 : ∀ i g, M.p i * M.m g - M.m g * M.p i = M.m (pderiv i g) := fun i g => by
    have e : (M.c (.inl i) - M.c' (.inr i)) * M.m g - M.m g * (M.c (.inl i) - M.c' (.inr i)) = M.m (pderiv i g) + M.m (pderiv i g) := by
      nth_rw 1 [← c1 i g]
      rw [← hDerivComm i g]
      noncomm_ring
    rw [SectionHilbertModel.p, smul_mul_assoc, mul_smul_comm, ← smul_sub, e, smul_add, ← add_smul, add_halves, one_smul]
  have p2 : ∀ i g, Commute (M.p' i) (M.m g) := fun i g => ((hCommM i g).sub_left (c2 i g)).smul_left _
  have hCommP : ∀ i j, Commute (M.p i) (M.p j) := fun i j =>
    ((((M.alg.comm _ _).sub_right (hCommLR i j)).sub_left ((hCommLR j i).symm.sub_right (M.alg.comm' _ _))).smul_left _).smul_right _
  have hCommPP : ∀ i j, Commute (M.p i) (M.p' j) := fun i j => by
    have e : Commute (M.c (.inl i) - M.c' (.inr i)) (M.c' (.inl j) - M.c (.inr j)) := sub_eq_zero.1 (by
      rw [← sub_eq_zero.2 ((hCanonical i j).trans (rr i j).symm), mul_sub, sub_mul, sub_mul, mul_sub, sub_mul, sub_mul, (M.alg.comm (.inl i) (.inr j)).eq, (M.alg.comm' (.inr i) (.inl j)).eq]
      abel)
    exact (e.smul_left _).smul_right _
  have e1 : ∀ s g, Commute (M.e s) (M.m g) := fun s => commute_map_of_commute_X M.m fun j => M.mapX j ▸ (M.eCommute s _).2.1.add_right (M.eCommute s _).1
  have hCommE : ∀ s g, Commute (M.e' s) (M.m g) := fun s => commute_map_of_commute_X M.m fun j => M.mapX j ▸ (M.eCommute s _).2.2.2.add_right (M.eCommute s _).2.2.1
  exact
    { adjointsP := pa
      add' := fun g h => adjoint_unique (hRel _) (map_add M.m g h ▸ add (hRel g) (hRel h))
      mConjSmul := fun a g => adjoint_unique (hRel _) (map_smul M.m a g ▸ smul a (hRel g))
      mul' := fun g h => adjoint_unique (hRel _) (by rw [mul_comm g, map_mul]; exact mul (hRel h) (hRel g))
      one' := adjoint_unique (hRel _) (by rw [map_one]; exact fun _ _ => rfl)
      X' := fun i => adjoint_unique (hRel _) (M.mapX i ▸ add (ad _).symm (ad _))
      mm := fun g h => ⟨mm g h, hCommMM g h, commute_adjoints (hRel g) (hRel h) (mm g h)⟩
      cm := fun i g => ⟨c1 i g, c2 i g, hCommM i g, hDerivComm i g⟩
      cCommutator := fun i g => ⟨d1 i g, commute_adjoints (ad _).symm (hRel g) (hCommM i g), commute_adjoints (ad _) (hRel g) (c2 i g), hAdj i g⟩
      pm := fun i g => ⟨p1 i g, p2 i g, commute_adjoints (pa i).symm (hRel g) (p2 i g), adjoint_commutator_eq (pa i) (hRel g) (hRel _) (p1 i g)⟩
      pp := fun i j => ⟨hCommP i j, hCommPP i j, commute_adjoints (pa i) (pa j) (hCommP i j)⟩
      em := fun s g => ⟨e1 s g, commute_adjoints (M.isActiveSlot.adj s).symm (hRel g) (hCommE s g), hCommE s g, commute_adjoints (M.isActiveSlot.adj s) (hRel g) (e1 s g)⟩
      ep_commute := fun s i => ⟨((M.eCommute s _).1.sub_right (M.eCommute s _).2.1).smul_right _, ((M.eCommute s _).2.1.sub_right (M.eCommute s _).1).smul_right _,
        ((M.eCommute s _).2.2.1.sub_right (M.eCommute s _).2.2.2).smul_right _, ((M.eCommute s _).2.2.2.sub_right (M.eCommute s _).2.2.1).smul_right _⟩
      enorm := fun s => norm_apply_le_of_anticommutator_eq_one (M.isActiveSlot.adj s) ((M.isActiveSlot.isActiveSlot s s).trans (by simp))
      mNormEq := fun g => norm_adjoint_apply_eq_of_commute (hRel g) (hCommMM g g)
      pNormEq := fun i => norm_adjoint_apply_eq_of_commute (pa i) (hCommPP i i) }

end SmoothHypersurfaces2.OperatorModel
