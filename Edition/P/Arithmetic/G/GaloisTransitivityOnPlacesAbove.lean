/- Reading edition
Proves that Galois automorphisms act transitively on the places of an extension lying
above a fixed place, arguing by contradiction with an approximation element and
multiplicativity of orders.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

section Transport

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] [FiniteDimensional F E] [IsCurveFunctionField k F] [IsCurveFunctionField k E]

omit [IsCurveFunctionField k E] in
private theorem restrict_galois_conj_eq (Q : Place5 k E) (σ : E ≃ₐ[F] E) :
    (Q.mapPlace (SemilinearFieldIso.ofAlgEquiv2 (k := k) σ)).le_ack_five_factorial_add F = Q.le_ack_five_factorial_add F := by
  apply Place5.ext_of_valuation_subring_eq
  ext a
  simp [Place5.le_ack_five_factorial_add, Place5.mapPlace, SemilinearFieldIso.ofAlgEquiv2, ValuationSubring.mem_comap]

omit [FiniteDimensional F E] [IsCurveFunctionField k F] in
private theorem galois_conj_symm_cancel (Q : Place5 k E) (σ : E ≃ₐ[F] E) :
    (Q.mapPlace (SemilinearFieldIso.ofAlgEquiv2 (k := k) σ.symm)).mapPlace (SemilinearFieldIso.ofAlgEquiv2 σ) = Q := by
  apply Place5.ext_of_valuation_subring_eq
  ext a
  simp [Place5.mapPlace, SemilinearFieldIso.ofAlgEquiv2, ValuationSubring.mem_comap]

omit [Algebra k F] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IsCurveFunctionField k F] in
private theorem order_prod4 (hM : OrderMul) (Q : Place5 k E) {ι : Type} (s : Finset ι) (g : ι → E)
    (hg : ∀ i ∈ s, g i ≠ 0) : Q.order3 (∏ i ∈ s, g i) = ∑ i ∈ s, Q.order3 (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [Q.order_one13 hM]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      hM k E Q _ _ (hg j (Finset.mem_insert_self j s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

end Transport

theorem galois_transitive_on_places : GaloisTransitivityStep := by
  intro hSumAux hRadical exists_place_approximation hTRpow hGSize hM hA _ hMZero k F E _ _ _ _ _ _ _ _ _ _ _ Q Q' hQ
  by_contra hNonzero
  simp only [not_exists] at hNonzero
  let galoisPlaces : Finset (Place5 k E) :=
    Finset.univ.image fun σ : E ≃ₐ[F] E => Q.mapPlace (SemilinearFieldIso.ofAlgEquiv2 σ)
  have hmem : ∀ σ : E ≃ₐ[F] E, Q.mapPlace (SemilinearFieldIso.ofAlgEquiv2 σ) ∈ galoisPlaces :=
    fun σ => Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩
  have hbelow : ∀ R ∈ galoisPlaces, R.le_ack_five_factorial_add F = Q.le_ack_five_factorial_add F := by
    intro R hR
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hR
    exact restrict_galois_conj_eq Q σ
  have hQNotMem2 : Q' ∉ galoisPlaces := by
    intro h
    obtain ⟨σ, -, hσ⟩ := Finset.mem_image.mp h
    exact hNonzero σ hσ
  obtain ⟨S, hS, -⟩ := hSumAux k F E (Q.le_ack_five_factorial_add F)
  obtain ⟨f, hf⟩ := exists_place_approximation k E S (fun R => if R ∈ galoisPlaces then 1 else 0) (fun _ => 1)
  have hApproxOne : ∀ R ∈ galoisPlaces, R.OrderAtLeast3 1 (f - 1) := fun R hR => by
    simpa [hR] using hf R ((hS R).1 (hbelow R hR))
  have hQApproxZero : Q'.OrderAtLeast3 1 f := by simpa [hQNotMem2] using hf Q' ((hS Q').1 hQ.symm)
  have hApproxOutside : ∀ R, R.le_ack_five_factorial_add F = Q.le_ack_five_factorial_add F → R ∉ galoisPlaces → R.OrderAtLeast3 1 f := fun R hR hR' => by
    simpa [hR'] using hf R ((hS R).1 hR)
  have hfNeZero : f ≠ 0 := by
    intro h0
    rcases hApproxOne _ (hmem 1) with h | h
    · rw [h0] at h
      norm_num at h
    · rw [h0, zero_sub, Place5.order_neg10 _ hM, Place5.order_one13 _ hM] at h
      omega
  have hR1 : ∀ R : Place5 k E, R.OrderAtLeast3 0 (1 : E) := fun R => Or.inr (by rw [R.order_one13 hM])
  have hOrderZero2 : ∀ R ∈ galoisPlaces, R.order3 f = 0 := by
    intro R hR
    have h0 : R.OrderAtLeast3 0 f := by
      have := hA k E R 0 _ _ (R.bounded_mono232 (by norm_num) (hApproxOne R hR)) (hR1 R)
      rwa [sub_add_cancel] at this
    have hJointNonneg : 0 ≤ R.order3 f := h0.resolve_left hfNeZero
    by_contra hNeZero
    have h1 : R.OrderAtLeast3 1 f := Or.inr (by omega)
    have h2 := R.bounded_sub8 hM hA h1 (hApproxOne R hR)
    rw [sub_sub_cancel] at h2
    rcases h2 with h | h
    · exact one_ne_zero h
    · rw [R.order_one13 hM] at h
      omega
  have hJointNonnegAll : ∀ R : Place5 k E, R.le_ack_five_factorial_add F = Q.le_ack_five_factorial_add F → 0 ≤ R.order3 f := by
    intro R hR
    by_cases hRMem14 : R ∈ galoisPlaces
    · rw [hOrderZero2 R hRMem14]
    · have := (hApproxOutside R hR hRMem14).resolve_left hfNeZero
      omega
  have hNormNeZero : Algebra.norm F f ≠ 0 := Algebra.norm_ne_zero_iff.mpr hfNeZero
  obtain ⟨S', hS', hPN⟩ := hGSize k F E (Q.le_ack_five_factorial_add F) f hfNeZero
  have hNormJointGe : 1 ≤ (Q.le_ack_five_factorial_add F).order3 (Algebra.norm F f) := by
    rw [hPN]
    calc (1 : ℤ) ≤ Q'.order3 f := hQApproxZero.resolve_left hfNeZero
      _ ≤ ∑ R ∈ S', R.order3 f :=
        Finset.single_le_sum (f := fun R => R.order3 f) (fun R hR => hJointNonnegAll R ((hS' R).2 hR))
          ((hS' Q').1 hQ.symm)
  have hJointZero : Q.order3 (algebraMap F E (Algebra.norm F f)) = 0 := by
    rw [Algebra.norm_eq_prod_automorphisms, order_prod4 hM Q _ _ fun σ _ => (map_ne_zero σ).mpr hfNeZero]
    apply Finset.sum_eq_zero
    intro σ _
    have h := (hTRpow k E E (SemilinearFieldIso.ofAlgEquiv2 σ) (Q.mapPlace (SemilinearFieldIso.ofAlgEquiv2 σ.symm)) f).1
    rw [galois_conj_symm_cancel] at h
    have hσ : (SemilinearFieldIso.ofAlgEquiv2 (k := k) σ).σ f = σ f := rfl
    rw [hσ] at h
    rw [h]
    exact hOrderZero2 _ (hmem σ.symm)
  have hQNeZero : Q.ramificationIndex F ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ : ∃ a : F, a ∉ (Q.le_ack_five_factorial_add F).R := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact (Q.le_ack_five_factorial_add F).ne_top (eq_top_iff.mpr fun a _ => h a)
    have hPa : ¬ (Q.le_ack_five_factorial_add F).OrderAtLeast3 0 a := fun h => ha ((hMZero k F _ a).2 h)
    have ha0 : a ≠ 0 := fun h => hPa (Or.inl h)
    have hQa : ¬ Q.OrderAtLeast3 0 (algebraMap F E a) :=
      fun h => ha (ValuationSubring.mem_comap.mpr ((hMZero k E Q _).2 h))
    have h2 := hRadical k F E Q a ha0
    rw [h0] at h2
    exact hQa (Or.inr (by simp at h2; omega))
  rw [hRadical k F E Q _ hNormNeZero] at hJointZero
  have h1 : (1 : ℤ) ≤ Q.ramificationIndex F := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hQNeZero
  nlinarith

end ArithmeticCore.ValuedFunctionFields
