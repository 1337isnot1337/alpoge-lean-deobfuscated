/- Reading edition
Proves the syzygy lifting statement by casting integer matrices, killing integer relations
of the specialised values, and transferring bounded syzygies through specialisation.
-/

module
public import P.AbelianHeights.E.ExplicitPresentationStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.WittVectors2

open MvPolynomial Matrix ArithmeticCore.V.Vojta ArithmeticCore.Specialization12
open scoped Nat

private theorem bounded_rename_of_injective31 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h ↦ Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

private theorem aeval_castMap_eq_specialise {c ι B : Type} [CommRing B] (w : ι → B)
    (P : MvPolynomial (c ⊕ ι) ℤ) :
    aeval (Sum.elim X (C ∘ w)) (castPoly2 B P) = specializeRight3 c w P := by
  rw [aeval_def, eval₂_map, specializeRight3, coe_eval₂Hom]
  congr 1

private theorem specialise_rename_eq_zero {c ι B : Type} [CommRing B] (w : ι → B)
    (hRelation38 : kernelSpecialiseStatement) {F : MvPolynomial ι ℤ} (hF : aeval w F = 0) :
    specializeRight3 c w (rename Sum.inr F) = 0 := by
  rw [← RingHom.mem_ker, hRelation38 c ι B w]
  exact Ideal.mem_map_of_mem _ hF

private theorem castMap_rename_mem_span {c ι κ B : Type} [CommRing B] {n : ℕ} {w : ι → B}
    {h : κ → MvPolynomial ι ℤ} (hn : IsUnit (n : B))
    (hrel : ∀ F : MvPolynomial ι ℤ, aeval w F = 0 → ∃ e : ℕ, n ^ e • F ∈ Ideal.span (Set.range h))
    {F : MvPolynomial ι ℤ} (hF : aeval w F = 0) :
    castPoly2 B (rename (Sum.inr (α := c)) F) ∈ castIdeal B fun j ↦ rename Sum.inr (h j) := by
  obtain ⟨e, he⟩ := hrel F hF
  have hmem := Ideal.mem_map_of_mem (castPoly2 B)
    (Ideal.mem_map_of_mem (rename (Sum.inr (α := c))) he)
  rw [Ideal.map_span, Ideal.map_span, ← Set.range_comp, ← Set.range_comp, map_nsmul, map_nsmul,
    nsmul_eq_mul] at hmem
  have hu : IsUnit ((n : MvPolynomial (c ⊕ ι) B) ^ e) := by
    simpa only [map_natCast] using (hn.map (C : B →+* MvPolynomial (c ⊕ ι) B)).pow e
  rw [Nat.cast_pow] at hmem
  exact (Ideal.unit_mul_mem_iff_mem _ hu).1 hmem

theorem syzygy_lift_holds : syzygyLiftReduction := by
  intro heightLemma2 hRelation38 G hG c ι κ B _ _ _ _ N n g a b w h A hgen hN hn hunit hκ hh hrel hA
  obtain ⟨m, A', hA', hASpec, hlift⟩ := hG g (c ⊕ ι) (Fin a) (Fin b) κ A
    (fun j ↦ rename Sum.inr (h j)) hA hκ fun j ↦
      bounded_rename_of_injective31 Sum.inr_injective (hh j).2
  refine ⟨m, A', hA', fun v ↦ ⟨fun hV ↦ ?_, ?_⟩⟩
  · choose k P hP using fun l ↦ heightLemma2 c ι B N w hgen (v l)
    set K := ∑ l, k l
    set x : Fin b → MvPolynomial (c ⊕ ι) ℤ := fun l ↦ (N : MvPolynomial (c ⊕ ι) ℤ) ^ (K - k l) * P l
    have hx : specializeRight3 c w ∘ x = (N : MvPolynomial c B) ^ K • v := by
      ext1 l
      simp only [x, Function.comp_apply, map_mul, map_pow, map_natCast, ← hP, ← mul_assoc,
        ← pow_add, Pi.smul_apply, smul_eq_mul]
      rw [Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l))]
    have hAx : ∀ i, castPoly2 B ((A *ᵥ x) i) ∈ castIdeal B fun j ↦ rename Sum.inr (h j) := by
      intro i
      have hi : (A *ᵥ x) i ∈ RingHom.ker (specializeRight3 c w) := by
        rw [RingHom.mem_ker, RingHom.map_mulVec, hx, mulVec_smul, hV, smul_zero, Pi.zero_apply]
      rw [hRelation38 c ι B w] at hi
      have hle : (RingHom.ker (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] B)).map
          (rename Sum.inr : MvPolynomial ι ℤ →ₐ[ℤ] MvPolynomial (c ⊕ ι) ℤ) ≤
          (castIdeal B fun j ↦ rename Sum.inr (h j)).comap (castPoly2 B) :=
        Ideal.map_le_iff_le_comap.2 fun F hF ↦ castMap_rename_mem_span hn hrel hF
      exact hle hi
    obtain ⟨z, hz⟩ := hlift B hunit (castPoly2 B ∘ x) fun i ↦ by
      rw [← RingHom.map_mulVec]
      exact hAx i
    set ψ : MvPolynomial (c ⊕ ι) B →+* MvPolynomial c B :=
      (aeval (Sum.elim X (C ∘ w)) : MvPolynomial (c ⊕ ι) B →ₐ[B] MvPolynomial c B).toRingHom
    have hψ : A'.map (specializeRight3 c w) *ᵥ (ψ ∘ z) = (N : MvPolynomial c B) ^ K • v := by
      ext1 l
      have hMapEq : (A'.map (castPoly2 B)).map ψ = A'.map (specializeRight3 c w) := by
        rw [Matrix.map_map]
        exact congrArg A'.map (funext fun P ↦ aeval_castMap_eq_specialise w P)
      rw [← hMapEq, ← RingHom.map_mulVec, hz, ← hx]
      exact aeval_castMap_eq_specialise w (x l)
    obtain ⟨u, hu⟩ := ((hN.map (C : B →+* MvPolynomial c B)).pow K)
    refine ⟨(↑u⁻¹ : MvPolynomial c B) • (ψ ∘ z), ?_⟩
    rw [mulVec_smul, hψ, smul_smul, ← map_natCast (C : B →+* MvPolynomial c B) N, ← hu,
      Units.inv_mul, one_smul]
  · rintro ⟨z, rfl⟩
    have hProdZero : (A * A').map (specializeRight3 c w) = 0 := by
      have hle : Ideal.span (Set.range fun j ↦ rename Sum.inr (h j)) ≤
          RingHom.ker (specializeRight3 c w) := by
        refine Ideal.span_le.2 ?_
        rintro _ ⟨l, rfl⟩
        exact specialise_rename_eq_zero w hRelation38 (hh l).1
      exact Matrix.ext fun i j ↦ RingHom.mem_ker.1 (hle (hASpec i j))
    rw [mulVec_mulVec, ← Matrix.map_mul, hProdZero, zero_mulVec]

end ArithmeticCore.AbelianHeights2.WittVectors2
