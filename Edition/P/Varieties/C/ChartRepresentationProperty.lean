/- Reading edition
Shows, assuming the imported foundations, that a chart representation property holds for
the coordinate data and polynomial presentations. The property is an undefined predicate,
so it is stated here only as given.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.D.DerivationJacobianDensityBounds

set_option autoImplicit false
noncomputable section
open MvPolynomial Topology SmoothHypersurfaces2 MeasureTheory
open Filter hiding map
namespace ProjectiveVarieties2.B

theorem chart_representation_holds : ImportedFoundations → reembeddingRegularPowers := by
  intro o k E L J _ _ _ _ _ _ _ _ _ n r m p κ τ δ y A₀ η D ω hb hr hg N d N' d' q e' q' l S G x x₂ G' P P₂ z _ hp hp₂
  have hOrbitFirst := o.eq_zero_of_bounded_coefficients
  have hOrbitSecond := o.jacobianData
  clear hp₂
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨T, hTSpec, hT⟩ := o.hLocalModel _ _ _ _ _ E _ G' hp.weightedColumnBlocks
  refine ⟨T, hTSpec, fun A τ₁ y₁ G₁ hGSpec P₁ P₃ fg hFgAux hτ hy _ hG' hP _ => ?_⟩
  have inj : Function.Injective (A.val : A →+* E) := Subtype.val_injective
  have hRegular := (hT A _ hGSpec inj (fun t ht => ⟨⟨t, hFgAux ht⟩, rfl⟩) hG').2.1
  subst hP hG'
  let j : A →ₐ[k] L := (IsScalarTower.toAlgHom k E L).comp A.val
  have hEvalMap (f : Poly2 N' A) : eval₂ (algebraMap E L) z (map (A.val : A →+* E) f) = eval₂ (j : A →+* L) z f := eval₂_map _ _ _ _
  have hA0Le : A₀ ≤ A := hr.gen ▸ Algebra.adjoin_le (Set.range_subset_iff.2 fun i => hy i ▸ (y₁ i).2)
  have hTranscBasis : IsTranscendenceBasis k (Sum.elim (fun i => algebraMap E L (τ i)) η) := by
    convert (isTranscendenceBasis_equiv (Equiv.sumComm _ _)).2 (hb.basis.sumElim_comp hg.basis) using 1
    ext (i | i) <;> rfl
  have one' (β : Fin q) (t : Fin (m + 1)) : ∃ c : NNReal, ∀ (U : Set (Fin p → ℂ)) (Φ : (Fin p → ℂ) → A →ₐ[k] ℂ) (V : ℕ → Set ((Fin p → ℂ) × (Fin r × Fin n → ℂ)))
      (w : ℕ → (Fin p → ℂ) × (Fin r × Fin n → ℂ) → Fin N' → ℂ), IsLocalSection τ₁ U Φ →
      (∀ i, MeasurableSet (V i) ∧ ∀ s ∈ V i, s.1 ∈ U ∧ AnalyticAt ℂ (w i) s ∧ eval₂ (Φ s.1 : A →+* ℂ) (w i s) (P₁.h β) ≠ 0 ∧
        (∀ᶠ s' in 𝓝 s, On2 (gen hGSpec) (Φ s'.1 : A →+* ℂ) (w i s')) ∧ ∀ i', ∀ s' ∈ V i', ∀ u : ℂ, s'.1 = s.1 → w i' s' = u • w i s → i' = i ∧ s' = s) →
      ∑' i, ∫⁻ s in V i, ‖P₁.liftValue (Φ s.1 : A →+* ℂ) β (w i s) (fun a => fderiv ℂ (w i) s (0, Pi.single a 1)) * Φ s.1 (one2 y₁ t ^ κ)‖ₑ ^ 2 ≤ c := by
    by_cases hz : P₁.h β = 0
    · refine ⟨0, fun U Φ V w _ hV => ?_⟩
      have : ∀ i, V i = ∅ := fun i => Set.eq_empty_of_forall_notMem fun s hs => ((hV i).2 s hs).2.2.1 (by rw [hz, eval₂_zero])
      simp [this]
    obtain ⟨h1, h2, h3⟩ := hp.hom β
    obtain ⟨v1, -, v3⟩ := hp.val β fun u => hz (map_injective _ inj (u.trans (map_zero _).symm))
    have e0 : 0 < e' := hp.pos
    let ψ : Fin r × Fin n → Poly2 N' A := fun v => P₁.ψ β v.1 (S β v.1 v.2)
    have hh : (P₁.h β).IsHomogeneous e' := .of_map inj h1
    have hgm : ∀ s, (JacobianDensityBounds.generatorFamily3 e' (P₁.u β) ψ s).IsHomogeneous e' := by
      rintro (s | _ | s)
      · have := (isHomogeneous_X A s.1).mul (isHomogeneous_X_pow (R := A) s.2 (e' - 1))
        rwa [Nat.add_sub_cancel' e0] at this
      · exact .of_map inj h2
      · exact .of_map inj ((h3 s.1).2 _)
    have h0 : eval₂ (j : A →+* L) z (P₁.h β) ≠ 0 := hEvalMap _ ▸ v1
    let ρ₀ : MvPolynomial _ A →ₐ[k] L := aevalTower j fun s => eval₂ (j : A →+* L) z (JacobianDensityBounds.generatorFamily3 e' (P₁.u β) ψ s) / eval₂ (j : A →+* L) z (P₁.h β)
    have hRhoC (c : A) : ρ₀ (C c) = j c := aevalTower_C _ _ _
    have hRhoX (s) : ρ₀ (X s) = eval₂ (j : A →+* L) z (JacobianDensityBounds.generatorFamily3 e' (P₁.u β) ψ s) / eval₂ (j : A →+* L) z (P₁.h β) := aevalTower_X _ _ _
    have sj := ρ₀.rangeRestrict_surjective
    have fr : IsFractionRing ρ₀.range L := by
      refine JacobianDensityBounds.rescaleUnit _ (fun u => ?_) _ ?_ hp.top
      · have := hr.rescaleUnit
        obtain ⟨a', b', -, rfl⟩ := IsFractionRing.div_surjective A₀ u
        exact ⟨_, ⟨_, hRhoC ⟨a', hA0Le a'.2⟩⟩, _, ⟨_, hRhoC ⟨b', hA0Le b'.2⟩⟩, map_div₀ _ _ _⟩
      · rintro _ ⟨i, i', rfl⟩
        refine ⟨_, ⟨_, hRhoX (.inl (i, i'))⟩, _, ⟨_, hRhoX (.inl (i', i'))⟩, ?_⟩
        simp only [JacobianDensityBounds.generatorFamily3, Sum.elim_inl, eval₂_mul, eval₂_pow, eval₂_X]
        by_cases z0 : z i' = 0
        · simp [z0]
        · field_simp
    have hRangeFG : ρ₀.range.FG := by
      have f1 : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType _).1 fg
      have f2 : Algebra.FiniteType k (MvPolynomial (Fin N' × Fin N' ⊕ Option (Fin r × Fin n)) A) := f1.trans inferInstance
      exact (Subalgebra.fg_iff_finiteType _).2 (.of_surjective _ sj)
    let ζ : Fin p ⊕ Fin r × Fin n → ρ₀.range := fun s => ρ₀.rangeRestrict (Sum.elim (fun i => C (τ₁ i)) (fun v => X (.inr (some v))) s)
    have hZetaInl (i) : (ζ (.inl i) : L) = algebraMap E L (τ i) := (hRhoC _).trans (congrArg _ (hτ i))
    have hZetaInr (v) : (ζ (.inr v) : L) = (P₁.quarterMin (A.val : A →+* E)).point2 (algebraMap E L) β z v.1 (S β v.1 v.2) := (hRhoX _).trans (congrArg₂ _ (hEvalMap _).symm (hEvalMap _).symm)
    have dt : ρ₀ (X (.inr none)) * (Matrix.of fun s s' => D s (ζ s')).det = ω := by
      rw [JacobianDensityBounds.det_eq_block_det _ fun s i => (congrArg (D s) (hZetaInl i)).trans (hg.dual s (.inl i)), ← v3]
      exact congrArg₂ _ ((hRhoX _).trans (congrArg₂ _ (hEvalMap _).symm (hEvalMap _).symm)) (congrArg _ (Matrix.ext fun s s' => congrArg (D _) (hZetaInr s')))
    have d0 := right_ne_zero_of_mul (dt ▸ hg.ne)
    obtain ⟨D', d1, d2⟩ := JacobianDensityBounds.exists_dual_derivations8 D (fun s => ζ s) d0
    have hjEq : j (one2 y₁ t) = algebraMap E L (one2 y t) := by
      refine Fin.cases ((map_one j).trans (map_one _).symm) (fun i => ?_) t
      exact congrArg (algebraMap E L) (hy i)
    obtain ⟨c, hc⟩ := hOrbitSecond k L _ ρ₀.range ζ D' (ρ₀.rangeRestrict (X (.inr none) * C (one2 y₁ t ^ κ))) hRangeFG (JacobianDensityBounds.exists_isTranscendenceBasis2 (o.latticeInput k L).1 D _ _ hTranscBasis hg.dual d0) d1 fun O hO => by
      obtain ⟨u, u1, hRegEq⟩ := hg.reg t O hO
      refine ⟨u, u1, ?_⟩
      rw [← d2, ← dt, mul_right_comm, map_mul, map_mul O.valuation (Matrix.det _)] at hRegEq
      refine le_of_eq_of_le (congrArg _ ?_) (le_of_mul_le_mul_right hRegEq (zero_lt_iff.2 ((map_ne_zero _).2 d0)))
      change ρ₀ _ = _
      rw [map_mul, hRhoC, map_pow, hjEq]
    refine ⟨c, JacobianDensityBounds.jacobian_density_bound (e := e') (P₁.h β) (P₁.u β) ψ τ₁ _ (On2 (gen hGSpec)) (fun _ _ g => g.1) _ sj (fun φ w g hgMem Q hQMem => ?_) c hc⟩
    obtain ⟨s, f, f1, f2⟩ := JacobianDensityBounds.exists_homogeneous_clearing hh hgm Q
    have hEvalZero : eval₂ (j : A →+* L) z f = 0 := (f2 L _ z h0).symm.trans (mul_eq_zero_of_left (congrArg Subtype.val hQMem) _)
    have hAnalytic := hOrbitFirst _ _ A E _ _ hGSpec f inj hRegular ((hp.exists_generic_point4.2 _ _ (f1.map _)).2 ((hEvalMap f).trans hEvalZero)) ℂ φ w g
    exact (mul_eq_zero.1 ((f2 ℂ φ w hgMem).trans hAnalytic)).resolve_right (pow_ne_zero _ hgMem)
  choose c hc using one'
  obtain ⟨B, hB⟩ := JacobianDensityBounds.exists_weighted_integral_bound (X := (Fin p → ℂ) × (Fin r × Fin n → ℂ)) κ c
  refine ⟨B, fun U Φ V w β hU hV => le_of_eq_of_le ?_ (hB V β (fun b i s => P₁.liftValue (Φ s.1 : A →+* ℂ) b (w i s) fun a => fderiv ℂ (w i) s (0, Pi.single a 1))
    (fun t s => Φ s.1 (one2 y₁ t)) (fun i t => ?_) fun b t => ?_)⟩
  · simp only [one2, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, map_one, norm_one, one_pow]
  · refine (ContinuousOn.aemeasurable (fun s hs => ContinuousAt.continuousWithinAt ?_) (hV i).1).enorm.pow_const 2
    obtain ⟨a1, a2, a3, -⟩ := (hV i).2 s hs
    have hAnalyticC (c : A) : AnalyticAt ℂ (fun u : (Fin p → ℂ) × (Fin r × Fin n → ℂ) => (Φ u.1 : A →+* ℂ) c) s :=
      AnalyticAt.comp (g := fun u => Φ u c) (hU.2.1 c _ a1) analyticAt_fst
    exact (JacobianDensityBounds.continuousAt_coordForm hAnalyticC a2 _ _ _ a3 _).mul ((hAnalyticC _).continuousAt.pow κ)
  · simp only [← map_pow]
    refine hc b t U Φ (fun i => {s ∈ V i | β i = b}) w hU fun i => ⟨(hV i).1.inter (.const _), fun s hs => ?_⟩
    obtain ⟨a1, a2, a3, hFourth, hRestrict⟩ := (hV i).2 s hs.1
    exact ⟨a1, a2, hs.2 ▸ a3, hFourth, fun i' s' h' => hRestrict i' s' h'.1⟩

end ProjectiveVarieties2.B
