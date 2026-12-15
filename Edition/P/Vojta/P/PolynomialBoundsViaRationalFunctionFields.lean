/- Reading edition
Embeds integer polynomials into a rational function field and uses bounded relations for
their images to transfer estimates back to polynomials.
-/

module
public import P.Vojta.A.AlgebraicSizeEstimateAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Size2
open MvPolynomial

private theorem coeff_abs_sum_add_le3 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  calc ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs
      ≤ ∑ a ∈ (P + Q).support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by
          have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
          rw [h]; exact Int.natAbs_add_le _ _
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum_of_subset support_add
    _ = ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
        rw [Finset.sum_add_distrib]
        congr 1
        · symm
          refine Finset.sum_subset Finset.subset_union_left fun a _ ha => ?_
          rw [notMem_support_iff] at ha
          simp [ha]
        · symm
          refine Finset.sum_subset Finset.subset_union_right fun a _ ha => ?_
          rw [notMem_support_iff] at ha
          simp [ha]

private theorem bounded_X_sub_rename {ι : Type} {g : ℕ} {p : MvPolynomial ι ℤ} (hp : Bounded2 g p) :
    Bounded2 (g + 1) (X none - rename some p : MvPolynomial (Option ι) ℤ) := by
  classical
  refine ⟨?_, ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]; omega
    · exact (totalDegree_rename_le _ _).trans (hp.1.trans (Nat.le_succ g))
  · rw [sub_eq_add_neg]
    refine (coeff_abs_sum_add_le3 _ _).trans ?_
    have hX : ∑ a ∈ (X none : MvPolynomial (Option ι) ℤ).support,
        ((X none : MvPolynomial (Option ι) ℤ).coeff a).natAbs = 1 := by
      rw [support_X]; simp
    have hr : ∑ a ∈ (-rename some p).support, ((-rename some p).coeff a).natAbs =
        ∑ a ∈ p.support, (p.coeff a).natAbs := by
      rw [support_neg, support_rename_of_injective (Option.some_injective ι),
        Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective (Option.some_injective ι) h]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [MvPolynomial.coeff_neg, Int.natAbs_neg, coeff_rename_mapDomain _ (Option.some_injective ι)]
    rw [hX, hr, pow_succ]
    have := hp.2
    have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    omega

private theorem bounded_mono82 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem growth_succ_le_iterate {G : ℕ → ℕ} (hG : Good G) (g : ℕ) : G (g + 1) ≤ G^[99] g := by
  have auxiliaryBlockCompatibility : ∀ b, b + 1 ≤ G b := fun b =>
    (Nat.le_succ _).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))
  have hmono : Monotone fun m => G^[m] g :=
    fun m n h => Function.monotone_iterate_of_id_le (fun b => (Nat.le_succ b).trans (auxiliaryBlockCompatibility b)) h g
  calc G (g + 1) ≤ G^[2] g := by
        rw [Function.iterate_succ_apply', Function.iterate_one]; exact hG.1 (auxiliaryBlockCompatibility g)
    _ ≤ G^[99] g := hmono (by norm_num)

private def RatFunctionField (ι : Type) : Type := FractionRing (MvPolynomial ι ℚ)

private instance (ι : Type) : Field (RatFunctionField ι) := inferInstanceAs (Field (FractionRing (MvPolynomial ι ℚ)))

private def ratPolynomialEmbedding (ι : Type) : MvPolynomial ι ℚ →+* RatFunctionField ι :=
  algebraMap (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ))

private theorem rat_polynomial_embedding_injective (ι : Type) : Function.Injective (ratPolynomialEmbedding ι) :=
  IsFractionRing.injective (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ))

private instance (ι : Type) : CharZero (RatFunctionField ι) := charZero_of_injective_ringHom (rat_polynomial_embedding_injective ι)

private def intPolynomialEmbedding (ι : Type) : MvPolynomial ι ℤ →+* RatFunctionField ι :=
  (ratPolynomialEmbedding ι).comp (MvPolynomial.map (Int.castRingHom ℚ))

private theorem quotient_fraction_map_injective (ι : Type) : Function.Injective (intPolynomialEmbedding ι) :=
  (rat_polynomial_embedding_injective ι).comp (MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int)

private theorem aeval_comp_ring_hom7 {A B σ : Type} [CommRing A] [CommRing B] (φ : A →+* B) (v : σ → A)
    (P : MvPolynomial σ ℤ) : aeval (φ ∘ v) P = φ (aeval v P) :=
  (comp_aeval_apply v φ.toIntAlgHom P).symm

private abbrev rationalFunctionFrame (ι : Type) [Fintype ι] : IndependentParameterField where
  K := RatFunctionField ι
  τ := ι
  y := intPolynomialEmbedding ι ∘ X
  indep := by
    have := (algebraicIndependent_X ι ℚ).map' (f := (ratPolynomialEmbedding ι).toRatAlgHom) (rat_polynomial_embedding_injective ι)
    convert this using 1
    funext i
    simp [intPolynomialEmbedding]

private theorem X_sub_rename_ne_zero {ι : Type} (p : MvPolynomial ι ℤ) :
    (X none - rename some p : MvPolynomial (Option ι) ℤ) ≠ 0 := by
  classical
  intro h0
  have h1 : (X none : MvPolynomial (Option ι) ℤ) = rename some p := sub_eq_zero.mp h0
  have h2 : none ∈ (rename some p).vars := by rw [← h1, vars_X]; exact Finset.mem_singleton_self _
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (vars_rename _ _ h2)
  exact Option.some_ne_none i hi

theorem polynomial_bound_of_lift : PolynomialDependenceOfCount := by
  intro G G' hL hC g ι _ f hι hf
  classical
  have hFrameCond : (rationalFunctionFrame ι).StructuralData (g + 1) (fun o => intPolynomialEmbedding ι (f o)) := by
    refine ⟨hι.trans (Nat.le_succ g), ?_, fun o => ?_⟩
    · rw [Fintype.card_option]; omega
    · refine ⟨X none - rename some (f o), X_sub_rename_ne_zero _, bounded_X_sub_rename (hf o), ?_⟩
      change aeval (fun o' : Option ι => o'.elim (intPolynomialEmbedding ι (f o)) (intPolynomialEmbedding ι ∘ X))
        (X none - rename some (f o)) = 0
      rw [map_sub, aeval_X, aeval_rename, sub_eq_zero]
      exact ((aeval_comp_ring_hom7 (intPolynomialEmbedding ι) X (f o)).trans
        (congrArg _ (aeval_X_left_apply _))).symm
  obtain ⟨H, hHNonneg, hErrorBound, hEstimate11⟩ := hC (rationalFunctionFrame ι) (g + 1) (Option ι) _ hFrameCond (by
    change Fintype.card ι < Fintype.card (Option ι)
    rw [Fintype.card_option]; omega)
  refine ⟨H, hHNonneg, bounded_mono82 hErrorBound ((growth_succ_le_iterate hL.1 g).trans (hL.2 g)), ?_⟩
  apply quotient_fraction_map_injective ι
  rw [map_zero]
  exact (aeval_comp_ring_hom7 (intPolynomialEmbedding ι) f H).symm.trans hEstimate11

end ArithmeticCore.V.Vojta.Size2
