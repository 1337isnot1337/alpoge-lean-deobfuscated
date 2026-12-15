/- Reading edition
Proves from the imported assumptions that every destabilizing subfoliation of a germ atlas
satisfies a zero estimate with order linear in the degree.
-/

import P.Varieties.I.ImportedAssumptionsAndReductions
import P.Varieties.D.DerivationWordHeightBounds
set_option autoImplicit false
namespace ProjectiveVarieties2.K
theorem zero_estimate_of_subfoliation : ImportedAssumptions → LocalAlgebraicityStatement := by
  intro o k E _ _ _ _ n z D μ X _ _ r l η c ε x h
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  refine ⟨⌈2 * X.absoluteLogHeight2 x / ε⌉₊, fun N J _ a b hab h0 => ?_⟩
  suffices s : ∀ m, ∀ w : List (Fin r), w.length = m → iteratedCorrection η a b w = 0 from fun w => s _ w rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro w hw
  by_contra ne
  have T := o.tensor E _ (Fin r) X.A c h.tensorPower2 Unit (fun _ => ()) (fun _ => -ε) m (fun _ => ())
    (fun I => iteratedCorrection η a b (List.ofFn I)) (fun _ _ _ e => (e rfl).elim) (fun _ s S p _ => h.slope s S p fun _ q => (q trivial).elim)
    (fun e => ne (by
      subst hw
      have := congrFun e w.get
      rwa [List.ofFn_get] at this)) fun _ _ => rfl
  have hk : ∀ p (d : k), X.A.v p (algebraMap E _ (algebraMap k E d)) ≤ 1 := fun p d => by
    obtain ⟨u, i, _, _, q, -⟩ := (X.germ p).frame
    have := ((X.germ p).val (algebraMap k E d) 1).2 (by
      rcases eq_or_ne d 0 with rfl | d0
      · simp
      · have := q.2.2 (MvPolynomial.C d) (by simpa using d0) (by simp)
        rw [MvPolynomial.aeval_C] at this
        rw [this, map_one])
    simpa using this
  have le := fun p i => le_ciSup (f := fun i => X.A.v p (algebraMap E _ (SmoothHypersurfaces2.one2 x i))) (Set.finite_range _).bddAbove i
  have h1 : ∀ p, 1 ≤ ⨆ i, X.A.v p (algebraMap E _ (SmoothHypersurfaces2.one2 x i)) := fun p => by simpa [SmoothHypersurfaces2.one2] using le p 0
  have ex := fun p => exists_eq_ciSup_of_finite (f := fun i => X.A.v p (algebraMap E _ (SmoothHypersurfaces2.one2 x i)))
  have B := DerivationWordHeightBounds.finsum_log_le_of_bound (fun p => ⨆ I, X.A.v p (act2 (c p) (X.A.e p ∘ fun I : Fin m → Fin r => iteratedCorrection η a b (List.ofFn I)) I)) _ N
    (fun p => Real.iSup_nonneg fun I => (X.A.v p).nonneg _) h1 (fun p => Real.iSup_le (fun I => by
      rw [X.emb]
      exact DerivationWordHeightBounds.abs_derivation_combination_le_sup_pow (X.A.hNonarch3 p) (X.F p) (X.ξ p) (X.germ p).sub (X.germ p).keep η (c p) (h.tensorPower2.1 p) (h.lattice p) (hk p) _ (h1 p) a b hab
        m (fun w q => ih _ q w rfl) I) (sq_nonneg _))
    ((Set.finite_iUnion fun i => X.A.fin (SmoothHypersurfaces2.one2 x i)).subset fun p q => by
      obtain ⟨i, e⟩ := ex p
      refine Set.mem_iUnion.2 ⟨i, ?_⟩
      show 1 < X.A.v p (X.A.e p _)
      rw [X.emb]
      exact lt_of_lt_of_eq q e.symm)
  refine DerivationWordHeightBounds.false_of_ceil_bound (H := X.absoluteLogHeight2 x) (N := N) (m := m) h.pos (not_le.1 fun q => ne (h0 w (hw ▸ q))) ?_
  simp only [logHeight5, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at T
  unfold ValuationGermData.absoluteLogHeight2
  linarith
end ProjectiveVarieties2.K
