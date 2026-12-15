/- Reading edition
Combines a bounded slope input with local hypotheses to bound nonzero sections of a model
at a place, after extracting explicit witnesses from the local statement.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem local_section_bound : GenusOneDegreeStep := by
  intro cl hK hN hI hF k F _ _ _ _ X hg E E' i s hs hs0
  obtain ⟨hloc, hKSpec⟩ := hK k F X
  obtain ⟨r, u, q, hu, hq, hNFirst, hNSecond, rfl⟩ := hN k F F _ _ s hs.1
  have := cl.liftExt k F
  obtain ⟨l₀, -⟩ := Finset.nonempty_of_sum_ne_zero hs0
  obtain ⟨Q, hQ⟩ := (Set.finite_iUnion fun l => cl.finiteSupport2 k F _ (hq.ne_zero l)).exists_notMem
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_not] at hQ
  have hg0 : ∑ l, Q.val (q l) • u l ≠ 0 := fun h =>
    (Q.val_ne_zero_iff2 cl (hq.ne_zero l₀) (Or.inr (hQ l₀).ge)).2 (hQ l₀) (Fintype.linearIndependent_iff.1 hu _ h l₀)
  obtain ⟨P, hP⟩ := (((Set.finite_iUnion fun l => cl.finiteSupport2 k F _ (hu.ne_zero l)).union
    (cl.finiteSupport2 k F _ hg0)).insert Q).exists_notMem
  simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists, not_not] at hP
  obtain ⟨σ, hσ, T, hT, hfix⟩ := hI k F X hg P Q hP.1
  have hProductMap : Algebra.TensorProduct.productMap (AlgHom.id k F) (σ : F →ₐ[k] F) (∑ l, u l ⊗ₜ[k] q l) =
      ∑ l, u l * σ (q l) := by simp
  have h0 : ∑ l, u l * σ (q l) ≠ 0 := fun h => by
    have : P.OrderAtLeast3 1 (∑ l, u l * σ (q l) - ∑ l, Q.val (q l) • u l) := by
      rw [← Finset.sum_sub_distrib]
      refine P.bounded_sum27 cl.dualSpan _ _ _ fun l _ => ?_
      have h1 : P.OrderAtLeast3 1 (σ (q l - algebraMap k F (Q.val (q l)))) :=
        (Q.sub_val_upperTail_one cl (Or.inr (hQ l).ge)).imp (fun h => by rw [h, map_zero]) fun h => by rwa [hσ]
      have h2 := P.bounded_mul67 cl.existence3 (Or.inr (hP.2.1 l).ge) h1
      rwa [zero_add, map_sub, σ.commutes, mul_sub, mul_comm _ (algebraMap k F _), ← Algebra.smul_def] at h2
    rw [h, zero_sub, P.upperTail_iff_of_ne_zero (neg_ne_zero.2 hg0), P.order_neg10 cl.existence3, hP.2.2] at this
    omega
  let φ : SemilinearFieldIso k F F := ⟨σ.toRingEquiv, .refl k, σ.commutes⟩
  let τ := Equiv.ofBijective _ (Place5.transport_bijective φ)
  have tr : ∀ R f, (τ R).order3 (σ f) = R.order3 f := fun R f => (cl.inertiaBase k F F φ R f).1
  have mem : ∑ l, u l * σ (q l) ∈ riemannRochSpace2 k (E + E'.equivMapDomain τ) := sum_mem fun l _ =>
    (hKSpec E).2.1 _ _ (hNFirst l) _ ((cl.spaceMono k F _ _).2 fun R => by
      obtain ⟨R, rfl⟩ := τ.surjective R
      rw [Finsupp.equivMapDomain_apply, τ.symm_apply_apply]
      exact Or.inr (tr R _ ▸ (R.upperTail_iff_of_ne_zero (hq.ne_zero l)).1 ((cl.spaceMono k F _ _).1 (hNSecond l) R)))
  have bound := (hKSpec _).2.2.2.2.2.1 _ mem h0 T
  have deg : Divisor2.indexWeight (E'.equivMapDomain τ) = E'.indexWeight := Finsupp.sum_equivMapDomain _ _ _
  rw [degree_add3, deg] at bound
  refine le_trans ?_ ((Finset.card_nsmul_le_sum T _ (i : ℤ) fun R hR => ?_).trans bound)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (by positivity)
  · have e : τ R = R := place_ext (by
      ext f
      obtain ⟨f, rfl⟩ := σ.surjective f
      rw [cl.hMemIff, cl.hMemIff, Place5.OrderAtLeast3, Place5.OrderAtLeast3, tr, hfix R hR])
    have := hF k F X σ R (-E R) (-E' R) i (hfix R hR) _ ⟨box_mono
      (fun f hf => (hloc _ _ _).2 ((cl.spaceMono k F _ _).1 hf R))
      (fun f hf => (hloc _ _ _).2 ((cl.spaceMono k F _ _).1 hf R)) hs.1, hs.2⟩
    rw [hProductMap, R.upperTail_iff_of_ne_zero h0] at this
    rw [Finsupp.add_apply, Finsupp.equivMapDomain_apply, τ.symm_apply_eq.2 e.symm]
    omega

end ArithmeticCore.ValuedFunctionFields.riemannRoch
