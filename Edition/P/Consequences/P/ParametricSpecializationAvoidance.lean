/- Reading edition
Uses curried multivariate evaluation to show that specializing a base tuple extends to
arbitrary constant substitutions of independent parameters and that nonvanishing
polynomials stay nonzero at some base-field parameter tuple.
-/

module
public import P.Consequences.L.LogCotangentSpecializationStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.DifferentialRelationSpecialisation
open MvPolynomial

private theorem aeval_sum_elim_eq_eval2 {E A : Type} [CommRing E] [CommRing A] [Algebra E A] {m n : ℕ}
    (a : Fin m → A) (b : Fin n → A) (G : MvPolynomial (Fin m ⊕ Fin n) E) :
    aeval (Sum.elim a b) G = eval₂ (aeval (R := E) b).toRingHom a (sumAlgEquiv E (Fin m) (Fin n) G) := by
  induction G using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p s hp => cases s <;> simp [hp]

private theorem ringHom_comp_aeval2 {E K₀ K₂ : Type} [CommRing E] [CommRing K₀] [CommRing K₂] [Algebra E K₀]
    [Algebra E K₂] {n : ℕ} (i : K₀ →ₐ[E] K₂) (ζ : Fin n → K₀) :
    (i : K₀ →+* K₂).comp (aeval (R := E) ζ).toRingHom = (aeval (R := E) fun l => i (ζ l)).toRingHom := by
  apply MvPolynomial.ringHom_ext <;> intros <;> simp

theorem aeval_sum_const_eq_zero_of_spec {E K₀ K₂ L : Type} [Field E] [Field K₀] [Field K₂] [Field L] [Algebra E K₀]
    [Algebra E K₂] [Algebra E L] {m n : ℕ} (i : K₀ →ₐ[E] K₂) (t : Fin m → K₂)
    (hinj : Function.Injective (eval₂Hom (i : K₀ →+* K₂) t)) (ζ : Fin n → K₀) (x : Fin n → L)
    (hx : SpecializesPolynomialRelations E ζ x) (c : Fin m → E) (G : MvPolynomial (Fin m ⊕ Fin n) E)
    (hG : aeval (Sum.elim t fun l => i (ζ l)) G = 0) :
    aeval (Sum.elim (fun s => algebraMap E L (c s)) x) G = 0 := by
  have h1 : map (aeval (R := E) ζ).toRingHom (sumAlgEquiv E (Fin m) (Fin n) G) = 0 := by
    apply hinj
    rw [map_zero, coe_eval₂Hom, eval₂_map, ringHom_comp_aeval2, ← aeval_sum_elim_eq_eval2]
    exact hG
  have h2 : map (aeval (R := E) x).toRingHom (sumAlgEquiv E (Fin m) (Fin n) G) = 0 := by
    ext d
    have hd := congrArg (·.coeff d) h1
    simp only [coeff_map] at hd ⊢
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hd ⊢
    rw [hx _ (by simpa using hd)]
    simp
  have h3 := eval₂_map (aeval (R := E) x).toRingHom (fun s => algebraMap E L (c s)) (RingHom.id L)
    (sumAlgEquiv E (Fin m) (Fin n) G)
  rw [h2, eval₂_zero, RingHom.id_comp] at h3
  rw [aeval_sum_elim_eq_eval2]
  exact h3.symm

theorem exists_const_aeval_sum_ne_zero {E K₀ K₂ : Type} [Field E] [Infinite E] [Field K₀] [Field K₂] [Algebra E K₀]
    [Algebra E K₂] {m n : ℕ} (i : K₀ →ₐ[E] K₂) (t : Fin m → K₂) (ζ : Fin n → K₀)
    (G : MvPolynomial (Fin m ⊕ Fin n) E) (hG : aeval (Sum.elim t fun l => i (ζ l)) G ≠ 0) :
    ∃ c : Fin m → E, aeval (Sum.elim (fun s => algebraMap E K₀ (c s)) ζ) G ≠ 0 := by
  have hF : map (aeval (R := E) ζ).toRingHom (sumAlgEquiv E (Fin m) (Fin n) G) ≠ 0 := by
    intro h
    apply hG
    rw [aeval_sum_elim_eq_eval2, ← ringHom_comp_aeval2, ← eval₂_map, h, eval₂_zero]
  by_contra hc
  push_neg at hc
  apply hF
  refine funext_set (fun _ => Set.range (algebraMap E K₀))
    (fun _ => Set.infinite_range_of_injective (algebraMap E K₀).injective) ?_
  intro y hy
  have hy' : ∀ s, ∃ e, algebraMap E K₀ e = y s := fun s => hy s (Set.mem_univ _)
  choose c hc' using hy'
  have hyc : y = fun s => algebraMap E K₀ (c s) := funext fun s => (hc' s).symm
  subst hyc
  rw [eval_map, map_zero, ← aeval_sum_elim_eq_eval2]
  exact hc c

end ArithmeticResults.LogCotangent2.DifferentialRelationSpecialisation
