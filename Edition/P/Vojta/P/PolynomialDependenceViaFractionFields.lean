/- Reading edition
Embeds integer polynomials into the fraction field of rational polynomials, proves the variable
images algebraically independent, and, assuming a bounded-dependence statement for
independent-parameter fields together with growth comparisons between `G` and `G'`, transfers it
back: from polynomials bounded by `g` it produces an integer relation bounded by `G' g`, using
injectivity of the embedding to pull the vanishing back. Warning: `hErrorBound` is the boundedness
bound on the relation polynomial; no error term appears.
-/

module

public import P.Vojta.A.AlgebraicSizeEstimateAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Size2
open MvPolynomial

variable {σ : Type}

private theorem bounded_of_le {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem sum_nat_abs_coeff_eq_sum_support {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) :
    ∑ a ∈ s, (P.coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs :=
  (Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]).symm

private theorem coeff_abs_sum_sub_le (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [← sum_nat_abs_coeff_eq_sum_support (support_sub σ P Q),
    ← sum_nat_abs_coeff_eq_sum_support (s := P.support ∪ Q.support) Finset.subset_union_left,
    ← sum_nat_abs_coeff_eq_sum_support (s := P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_sub_le _ _

private theorem sum_nat_abs_coeff_rename_of_injective {τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    ∑ a ∈ (rename f P).support, ((rename f P).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

private theorem bounded_X_none_sub_rename_some {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    Bounded2 (g + 1) (X none - rename some P : MvPolynomial (Option σ) ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le ?_ ?_), (coeff_abs_sum_sub_le _ _).trans ?_⟩
  · rw [totalDegree_X]
    omega
  · exact (totalDegree_rename_le _ _).trans (hP.1.trans (Nat.le_succ g))
  · classical
    rw [sum_nat_abs_coeff_rename_of_injective (Option.some_injective σ), support_X, Finset.sum_singleton,
      coeff_X]
    simp only [ite_true, Int.natAbs_one, pow_succ]
    have := hP.2
    have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    omega

private theorem X_none_sub_rename_some_ne_zero (P : MvPolynomial σ ℤ) :
    (X none - rename some P : MvPolynomial (Option σ) ℤ) ≠ 0 := by
  intro h
  have := congrArg (aeval fun o : Option σ => o.elim (P + 1) X) h
  rw [map_sub, aeval_X, aeval_rename] at this
  simp [Function.comp_def] at this

private def intPolynomialToFractionField (σ : Type) :
    MvPolynomial σ ℤ →+* FractionRing (MvPolynomial σ ℚ) :=
  (algebraMap (MvPolynomial σ ℚ) _).comp (map (Int.castRingHom ℚ))

private theorem int_polynomial_to_fraction_injective : Function.Injective (intPolynomialToFractionField σ) :=
  (IsFractionRing.injective (MvPolynomial σ ℚ) _).comp
    (map_injective _ (Int.castRingHom ℚ).injective_int)

private theorem aeval_int_comp_ring_hom {ι A B : Type} [CommRing A] [CommRing B] {_ : Algebra ℤ A}
    {_ : Algebra ℤ B} (φ : A →+* B) (w : ι → A) (H : MvPolynomial ι ℤ) :
    aeval (fun i => φ (w i)) H = φ (aeval w H) := by
  simp only [aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private def rationalFunctionFieldModel (σ : Type) [Fintype σ] : IndependentParameterField where
  K := FractionRing (MvPolynomial σ ℚ)
  τ := σ
  y i := intPolynomialToFractionField σ (X i)
  indep := by
    let e : MvPolynomial σ ℚ →ₐ[ℚ] FractionRing (MvPolynomial σ ℚ) :=
      { algebraMap (MvPolynomial σ ℚ) _ with
        commutes' := fun r => DFunLike.congr_fun (RingHom.ext_rat
          ((algebraMap (MvPolynomial σ ℚ) _).comp (algebraMap ℚ _)) (algebraMap ℚ _)) r }
    have hinj : Function.Injective e := IsFractionRing.injective (MvPolynomial σ ℚ) _
    convert (algebraicIndependent_X σ ℚ).map' hinj
    simp only [intPolynomialToFractionField, RingHom.comp_apply, map_X]
    rfl

private theorem alg_of_size_aeval_of_bounded2 {τ K : Type} [CommRing K] {g : ℕ} (y : τ → K)
    {P : MvPolynomial τ ℤ} (hP : Bounded2 g P) : AlgOfSize2 (g + 1) y (aeval y P) := by
  refine ⟨X none - rename some P, X_none_sub_rename_some_ne_zero P, bounded_X_none_sub_rename_some hP, ?_⟩
  rw [map_sub, aeval_X, aeval_rename]
  simp [Function.comp_def]

private theorem self_le_growth {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b :=
  calc b ≤ (b + 2) ^ (b + 2) := (Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)
    _ ≤ G b := hG.2 b

theorem polynomial_bound_of_lift : PolynomialDependenceOfCount := by
  intro G G' hGG' hAssumedDependence g ι _ f hcard hf
  have hz : (rationalFunctionFieldModel ι).StructuralData (g + 1) fun o => intPolynomialToFractionField ι (f o) := by
    refine ⟨hcard.trans (Nat.le_succ g), by simpa using hcard, fun o => ?_⟩
    have h : aeval (rationalFunctionFieldModel ι).y (f o) = intPolynomialToFractionField ι (f o) :=
      (aeval_int_comp_ring_hom (intPolynomialToFractionField ι) X (f o)).trans
        (congrArg _ (aeval_X_left_apply _))
    change AlgOfSize2 (g + 1) _ (intPolynomialToFractionField ι (f o))
    exact h ▸ alg_of_size_aeval_of_bounded2 (rationalFunctionFieldModel ι).y (hf o)
  obtain ⟨H, hHNonneg, hErrorBound, hH⟩ := hAssumedDependence _ (g + 1) _ _ hz
    ((Fintype.card_congr' rfl : Fintype.card (rationalFunctionFieldModel ι).τ = Fintype.card ι).trans_lt
      (by simp))
  refine ⟨H, hHNonneg, bounded_of_le ?_ hErrorBound, int_polynomial_to_fraction_injective ?_⟩
  · have hG := hGG'.1
    calc G (g + 1) ≤ G^[2] g := hG.1 ((Nat.lt_succ_self _).trans_le
        ((Nat.le_self_pow (by omega) _).trans (hG.2 g))).le
      _ ≤ G^[99] g := Function.monotone_iterate_of_id_le (self_le_growth hG) (by norm_num) g
      _ ≤ G' g := hGG'.2 g
  · rw [map_zero]
    exact (aeval_int_comp_ring_hom _ f H).symm.trans hH

end Size2
end ArithmeticCore.V.Vojta
