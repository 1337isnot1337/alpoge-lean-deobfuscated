/- Reading edition
Shows that a rational function fixed by a translation endomorphism takes equal values at a
specialization and its normalized translate when both denominators are nonzero.
-/

module
public import P.Consequences.S.StabilizersDifferentialsAndArithmeticDescent
public import P.Consequences.S.SpecialisationLocusInterface

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.IntegralSelfStepsReduction
open MvPolynomial importedLogForms

private theorem aeval_smul_of_isHomogeneous4 {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hDegSum : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hDegSum]
  ring

theorem specialized_ratio_eq_of_translation (S : ProductCompatibility) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] {P : S.G.RationalPoint2 K}
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (hHas : P.Has2 ξ) (hNormalized9 : ξ o = 1) {s : S.G.RationalPoint2 S.E}
    (τ : K →ₐ[S.E] K) (hτ : S.G.map S.homogeneous (τ.restrictScalars S.k) P = P + S.const K s)
    {a b : MvPolynomial (Fin (S.r + 1)) S.E} (hab : τ (aeval ξ a / aeval ξ b) = aeval ξ a / aeval ξ b)
    {p : S.G.RationalPoint2 S.E} {x y : Fin (S.r + 1) → S.E} (hp : p.Has2 x)
    (hrel : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q = 0 → eval x q = 0) (hy : (p + s).Has2 y)
    (hyo : y o = 1) (hbx : eval x b ≠ 0) (hby : eval y b ≠ 0) :
    eval x a / eval x b = eval y a / eval y b := by
  classical
  have hbEvalNeZero : aeval ξ b ≠ 0 := fun h => hbx (hrel b h)
  have hxo : x o = 1 := by
    have h := hrel (X o - 1) (by simp [hNormalized9])
    simpa [sub_eq_zero] using h
  let A := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  obtain ⟨φ, hφ⟩ := SpecialisationsClosedUnderSubAdd.exists_lift_of_relations (E := S.E) ξ x fun q hq => hrel q hq
  obtain ⟨J, hJSpec, hc⟩ := S.exists_coupling A.val Subtype.val_injective φ
  let xiSubalgebra : Fin (S.r + 1) → A := fun l => ⟨ξ l, X l, aeval_X ξ l⟩
  have hPhiXi : (fun l => φ (xiSubalgebra l)) = x := funext hφ
  have hPp : (P, p) ∈ J := (hJSpec P p).2 ⟨xiSubalgebra, hHas, by rw [hPhiXi]; exact hp⟩
  have hconst : S.const S.E s = s :=
    (S.G.map_has_coords S.homogeneous _ (RationalPoint2.has_rep s)).ext (by simpa using RationalPoint2.has_rep s)
  have hs : (P + S.const K s, p + s) ∈ J := by
    have h := J.add_mem hPp (hc s)
    rwa [Prod.mk_add_mk, hconst] at h
  obtain ⟨z, hzMem, hz2⟩ := (hJSpec _ _).1 hs
  have hHasPoint : (P + S.const K s).Has2 fun l => τ (ξ l) := by
    rw [← hτ]; exact S.G.map_has_coords S.homogeneous (τ.restrictScalars S.k) hHas
  obtain ⟨u, hu, hzu⟩ := hHasPoint.exists_finite_approx_smul hzMem
  obtain ⟨v, hvNeZero, hvApprox⟩ := hy.exists_finite_approx_smul hz2
  have hTauAeval : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval (fun l => τ (ξ l)) q = τ (aeval ξ q) :=
    fun q => (comp_aeval_apply ξ τ q).symm
  have hbTauNeZero : aeval (fun l => τ (ξ l)) b ≠ 0 := by
    rw [hTauAeval]; exact (map_ne_zero τ).2 hbEvalNeZero
  have hK : aeval ξ a * aeval (fun l => τ (ξ l)) b = aeval (fun l => τ (ξ l)) a * aeval ξ b := by
    rw [map_div₀, ← hTauAeval, ← hTauAeval, div_eq_div_iff hbTauNeZero hbEvalNeZero] at hab
    rw [hab]
  obtain ⟨a', haDeg, ha'⟩ := exists_homogeneous_chart_extension a o (max a.totalDegree b.totalDegree) (le_max_left _ _)
  obtain ⟨b', hbDeg, hb'⟩ := exists_homogeneous_chart_extension b o (max a.totalDegree b.totalDegree) (le_max_right _ _)
  have hTauXiOne : τ (ξ o) = 1 := by rw [hNormalized9, map_one]
  have hA : aeval xiSubalgebra a' * aeval z b' - aeval z a' * aeval xiSubalgebra b' = 0 := by
    apply Subtype.val_injective
    have e1 : ∀ w : Fin (S.r + 1) → A, ∀ q : MvPolynomial (Fin (S.r + 1)) S.E,
        ((aeval w q : A) : K) = aeval (fun l => A.val (w l)) q := fun w q => comp_aeval_apply w A.val q
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, ZeroMemClass.coe_zero, e1]
    have hValXi : (fun l => A.val (xiSubalgebra l)) = ξ := rfl
    rw [hValXi, hzu, aeval_smul_of_isHomogeneous4 hbDeg, aeval_smul_of_isHomogeneous4 haDeg,
      ha' K ξ hNormalized9, hb' K ξ hNormalized9, ha' K _ hTauXiOne, hb' K _ hTauXiOne]
    linear_combination u ^ max a.totalDegree b.totalDegree * hK
  have hE := congrArg φ hA
  have e2 : ∀ w : Fin (S.r + 1) → A, ∀ q : MvPolynomial (Fin (S.r + 1)) S.E,
      φ (aeval w q) = aeval (fun l => φ (w l)) q := fun w q => comp_aeval_apply w φ q
  rw [map_sub, map_mul, map_mul, map_zero, e2, e2, e2, e2, hPhiXi, hvApprox, aeval_smul_of_isHomogeneous4 hbDeg,
    aeval_smul_of_isHomogeneous4 haDeg, ha' S.E x hxo, hb' S.E x hxo, ha' S.E y hyo, hb' S.E y hyo] at hE
  have hvPowNeZero : v ^ max a.totalDegree b.totalDegree ≠ 0 := pow_ne_zero _ hvNeZero
  rw [div_eq_div_iff hbx hby]
  apply mul_left_cancel₀ hvPowNeZero
  change v ^ _ * (aeval x a * aeval y b) = v ^ _ * (aeval y a * aeval x b)
  linear_combination hE

end ArithmeticResults.LogCotangent2.IntegralSelfStepsReduction
