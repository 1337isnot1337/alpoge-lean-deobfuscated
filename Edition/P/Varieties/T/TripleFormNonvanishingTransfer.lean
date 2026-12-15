/- Reading edition
Specializes algebraic relations to algebraically closed fields, expresses the triple form
via a coordinate form and a determinant of derivations, and assembles nonvanishing of the
model triple form.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.I.IntegralLiftsAndNondegenerateSpreading

set_option autoImplicit false
noncomputable section

open MvPolynomial SmoothHypersurfaces2

namespace ProjectiveVarieties2.TripleFormNonvanishing2

theorem exists_specialization_of_relations {E L I : Type} [Field E] [Field L] [Algebra E L] [Finite I] (z : I → L) : ∃ T : Set E, T.Finite ∧ ∀ (A : Type) [CommRing A] (ι : A →+* E),
    Function.Injective ι → T ⊆ Set.range ι → ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : A →+* k), ∃ w : I → k,
      ∀ P : MvPolynomial I A, eval₂ ((algebraMap E L).comp ι) z P = 0 → eval₂ φ w P = 0 := by
  obtain ⟨M, hM, le⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top (aeval z : MvPolynomial I E →ₐ[E] L))
  obtain ⟨z', rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal (AlgebraicClosure E) hM
  obtain ⟨T, f, h⟩ := SpreadingOut3.spec z'
  refine ⟨T, f, fun A _ ι inj s k _ _ φ => (h A ι inj s k φ).imp fun w hw P e => hw P ?_⟩
  rw [← eval₂_map] at e ⊢
  exact (mem_vanishingIdeal_singleton_iff _ _).1 (le e)

theorem chain_of_normal {k A L I : Type} [CommRing k] [CommRing A] [CommRing L] [Algebra k L] [Fintype I] (ψ : A →+* L) (D : Derivation k L L)
    (h : ∀ c, D (ψ c) = 0) (z : I → L) (f : MvPolynomial I A) : D (eval₂ ψ z f) = ∑ i, eval₂ ψ z (pderiv i f) * D (z i) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [h]
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul, eval₂_add, hp, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    congr 1
    rw [Finset.sum_eq_single i (fun b _ n => by rw [pderiv_X_of_ne n.symm, eval₂_zero, zero_mul, mul_zero]) (by simp), pderiv_X_self, eval₂_one, one_mul]

variable {σ : ChartIndexData} {A : Type} [CommRing A] (P : PatchPolynomials σ A) (β : Fin σ.q)

def scaledJacobianDet {K : Type} [CommRing K] (φ : A →+* K) (x : Fin σ.N' → K) (w : Fin σ.r × Fin σ.n → Fin σ.N' → K) (s : K) : K := eval₂ φ x (P.u β) * s *
  (Matrix.of fun a b : Fin σ.r × Fin σ.n => ∑ m, eval₂ φ x (P.h β * pderiv m (P.ψ β b.1 (σ.S β b.1 b.2)) -
    P.ψ β b.1 (σ.S β b.1 b.2) * pderiv m (P.h β)) * s ^ 2 * w a m).det

theorem map_coordForm {K K' : Type} [CommRing K] [CommRing K'] (g : K →+* K') (φ : A →+* K) (x : Fin σ.N' → K) (w : Fin σ.r × Fin σ.n → Fin σ.N' → K) (s : K) :
    g (scaledJacobianDet P β φ x w s) = scaledJacobianDet P β (g.comp φ) (g ∘ x) (fun a m => g (w a m)) (g s) := by
  rw [scaledJacobianDet, scaledJacobianDet, map_mul, map_mul, eval₂_comp_left, g.map_det]
  refine congrArg _ (congrArg _ (Matrix.ext fun a b => ?_))
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul g, map_pow, eval₂_comp_left]

theorem chartValue_eq_scaledJacobianDet {K : Type} [Field K] (φ : A →+* K) (x : Fin σ.N' → K) (w : Fin σ.r × Fin σ.n → Fin σ.N' → K) :
    P.liftValue φ β x w = scaledJacobianDet P β φ x w (eval₂ φ x (P.h β))⁻¹ := by
  simp only [PatchPolynomials.liftValue, scaledJacobianDet, div_eq_mul_inv, inv_pow]

theorem tripleForm_eq_det_derivations {k L : Type} [CommRing k] [Field L] [Algebra k L] (ψ : A →+* L) (D : Fin σ.r × Fin σ.n → Derivation k L L) (h : ∀ a c, D a (ψ c) = 0)
    (z : Fin σ.N' → L) : P.liftValue ψ β z (fun a m => D a (z m)) = eval₂ ψ z (P.u β) / eval₂ ψ z (P.h β) *
      (Matrix.of fun u v : Fin σ.r × Fin σ.n => D u (P.point2 ψ β z v.1 (σ.S β v.1 v.2))).det := by
  refine congrArg _ (congrArg _ (Matrix.ext fun a b => ?_))
  simp only [Matrix.of_apply, PatchPolynomials.point2, Derivation.leibniz_div, chain_of_normal ψ _ (h a), smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, eval₂_sub, eval₂_mul]
  exact Finset.sum_congr rfl fun m _ => by ring

theorem pass {K K' : Type} [Field K] [Field K'] (φ : A →+* K) (φ' : A →+* K') (I : Ideal (Poly2 σ.N' A))
    (v : Fin σ.N' ⊕ (Fin σ.r × Fin σ.n) × Fin σ.N' ⊕ Bool → K) (v' : Fin σ.N' ⊕ (Fin σ.r × Fin σ.n) × Fin σ.N' ⊕ Bool → K')
    (H : ∀ Q, eval₂ φ v Q = 0 → eval₂ φ' v' Q = 0) (m : Fin σ.N') (on : ∀ f ∈ I, eval₂ φ (v ∘ .inl) f = 0)
    (hMem132 : ∀ a, (fun i => v (.inr (.inl (a, i)))) ∈ tangent2 I φ (v ∘ .inl)) (h1 : eval₂ φ (v ∘ .inl) (P.h β) * v (.inr (.inr true)) = 1)
    (h2 : v (.inl m) * P.liftValue φ β (v ∘ .inl) (fun a i => v (.inr (.inl (a, i)))) * v (.inr (.inr false)) = 1) :
    ∃ x w, On2 I φ' x ∧ (∀ a, w a ∈ tangent2 I φ' x) ∧ P.liftValue φ' β x w ≠ 0 := by
  have hEvalZero := H (rename .inl (P.h β) * X (.inr (.inr true)) - 1) (by rw [eval₂_sub, eval₂_mul, eval₂_rename, eval₂_X, eval₂_one, h1, sub_self])
  rw [eval₂_sub, eval₂_mul, eval₂_rename, eval₂_X, eval₂_one, sub_eq_zero] at hEvalZero
  have e : ∀ {K : Type} [Field K] (φ : A →+* K) (v : Fin σ.N' ⊕ (Fin σ.r × Fin σ.n) × Fin σ.N' ⊕ Bool → K), eval₂ φ (v ∘ .inl) (P.h β) * v (.inr (.inr true)) = 1 →
      eval₂ φ v (X (.inl m) * scaledJacobianDet P β C (X ∘ .inl) (fun a i => X (.inr (.inl (a, i)))) (X (.inr (.inr true))) * X (.inr (.inr false)) - 1) =
        v (.inl m) * P.liftValue φ β (v ∘ .inl) (fun a i => v (.inr (.inl (a, i)))) * v (.inr (.inr false)) - 1 := fun φ v h => by
    rw [eval₂_sub, eval₂_mul, eval₂_mul, eval₂_X, eval₂_X, eval₂_one, chartValue_eq_scaledJacobianDet, ← eq_inv_of_mul_eq_one_right h, ← coe_eval₂Hom, map_coordForm, eval₂Hom_comp_C]
    simp only [Function.comp_def, eval₂Hom_X']
  have hEqChain := (e φ' v' hEvalZero).symm.trans (H _ ((e φ v h1).trans (sub_eq_zero.2 h2)))
  have hFactorsNe := mul_ne_zero_iff.1 (left_ne_zero_of_mul_eq_one (sub_eq_zero.1 hEqChain))
  refine ⟨_, _, ⟨fun z => hFactorsNe.1 (congrFun z m), fun f q => ?_⟩, fun a f q => ?_, hFactorsNe.2⟩
  · rw [← eval₂_rename]
    exact H _ ((eval₂_rename _ _ _ _).trans (on f q))
  · have := H (∑ i, rename .inl (pderiv i f) * X (.inr (.inl (a, i)))) (by
      simp only [eval₂_sum, eval₂_mul, eval₂_rename, eval₂_X]
      exact hMem132 a f q)
    simpa only [eval₂_sum, eval₂_mul, eval₂_rename, eval₂_X] using this

end ProjectiveVarieties2.TripleFormNonvanishing2

namespace ProjectiveVarieties2
open TripleFormNonvanishing2

theorem model_triple_form_nonvanishing : DirectionsIncluded → SaturationDescends → ModelTripleFormNonvanishing := by
  intro o _ k E L J _ _ _ _ _ _ _ _ _ N n d a b e r m p κ τ δ y A₀ G G₀ γ γ₀ l₀ S₀ x D ω _ hOmega _ _ _ _ _ ga N' d' q e' q' l S G' P z pa
  have _ : CharZero k := (algebraMap k ℂ).charZero
  have kill : ∀ u c, D (.inr u) (algebraMap E L c) = 0 := fun u c => by
    rw [((o.latticeInput k L).2.2 E).2 p τ δ hOmega.basis hOmega.dual]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ((ga.dual (.inr u) (.inl i)).trans (ite_eq_right Sum.inr_ne_inl))
  have hGVanish : ∀ j, aeval z (G' j) = 0 := fun j => (pa.exists_generic_point4.2 _ _ (pa.weightedColumnBlocks.1 j)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)⟩
  have on : ∀ {A : Type} [CommRing A] (ψ : A →+* L) (F : Fin q' → Poly2 N' A), (∀ j, eval₂ ψ z (F j) = 0) → ∀ f ∈ gen F, eval₂ ψ z f = 0 := fun ψ F h =>
    show gen F ≤ RingHom.ker (eval₂Hom ψ z) from Ideal.span_le.2 (Set.range_subset_iff.2 h)
  obtain ⟨β, -⟩ := pa.cover L (algebraMap E L) z ⟨pa.exists_generic_point4.1, on _ G' hGVanish⟩
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 pa.exists_generic_point4.1
  obtain ⟨h0, -, hω, -⟩ := pa.val β
  obtain ⟨T, hTProp, hT⟩ := exists_specialization_of_relations (E := E) (Sum.elim z (Sum.elim (fun c : (Fin r × Fin n) × Fin N' => D (.inr c.1) (z c.2)) fun c : Bool =>
    cond c (aeval z (P.h β))⁻¹ (z i₀ * ω)⁻¹))
  refine ⟨T, hTProp, fun A _ _ _ G₁ P₁ _ hSTrans _ _ _ hGEq avoidanceProduct φ => ?_⟩
  subst hGEq avoidanceProduct
  obtain ⟨w, hw⟩ := hT A (A.val : A →+* E) Subtype.val_injective (fun c h => ⟨⟨c, hSTrans h⟩, rfl⟩) ℂ (φ : A →+* ℂ)
  simp only [PatchPolynomials.quarterMin, PatchPolynomials.point2, quarterMin, aeval_def, eval₂_map] at hGVanish h0 hω hw
  have z0 := on _ G₁ hGVanish
  have hKillConst : ∀ u c, D (.inr u) (((algebraMap E L).comp (A.val : A →+* E)) c) = 0 := fun u c => kill u _
  obtain ⟨x', w', h⟩ := TripleFormNonvanishing2.pass P₁ β _ _ (gen G₁) _ w hw i₀ z0 (fun u f q => (chain_of_normal _ (D (.inr u)) (hKillConst u) z f).symm.trans (by rw [z0 f q, map_zero]))
    (mul_inv_cancel₀ h0) ((congrArg (z i₀ * · * (z i₀ * ω)⁻¹) ((tripleForm_eq_det_derivations P₁ β _ (fun u => D (.inr u)) hKillConst z).trans hω)).trans
      (mul_inv_cancel₀ (mul_ne_zero hi ga.ne)))
  exact ⟨x', β, w', h⟩

end ProjectiveVarieties2
