/- Reading edition
Combines growth-function lifts and specialization hypotheses to produce a point congruent
modulo a uniform-frame subgroup to a given point and fixed by a bounded-order iterate of
an arithmetic automorphism.
-/

module
public import P.Consequences.C.ChartTransferAndExceptionalCoordinates
public import P.Consequences.L.LiftingSpecialisedCoordinateAutomorphisms
public import P.Consequences.S.SubgroupRelationsAndLogDerivativeSums
public import P.Consequences.C.CompanionMatrixActionOnLogDerivatives
public import P.Consequences.T.TransportOfFramesToSpecialisedCoordinates
public import P.Consequences.B.BoundedBasisForLogDerivativeImages
public import P.Consequences.F.FactorialFixityOfSpecialisedBasisEntries
public import P.Consequences.A.AlgebraicityOverLogDerivativeBasisEntries
public import P.Consequences.B.BoundedUnivariateAlgebraicRelations
public import P.Consequences.C.CompositionOfAlgebraicSizeBounds
public import P.Consequences.F.FactorialAutomorphismPeriodOfRoots
public import P.Consequences.B.BoundedRationalFunctionSpecialisation
public import P.Consequences.F.FactorialPeriodsModuloSubgroups

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.FramePeriodReduction
open MvPolynomial ArithmeticCore.V.Vojta

theorem exists_periodic_rep_mod_subgroup (hUsesSteps : UsesStepsOfStabilizerClosure) (hBaseInput19 : InvariantDifferentialDecomposition) {G G' G'' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G')
    (hJ' : IteratedLift 1 G' G'') (hT : QuantitativeInputs G) (hGrowthCompare2 : BoundedGenericLift G G') (hSpecialisation2 : BoundedRelationsGiveSpecialisation G) (hSpecialisation : SpecialisationSizeBound G)
    (hBoundedComb : BoundedIntegerPointCombination G) (hStability : FactorialAutomorphismStability G) (S : ProductCompatibility) (g : ℕ) (θ : S.k) (hS : S.DataAndLawsOfSize g θ)
    (Ω : Type) [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    (P : S.G.RationalPoint2 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω) (T : Finset (Fin (S.r + 1)))
    (Ψ : S.SpecialisationSubgroupData g P o ξ T) (σ : S.E ≃ₐ[S.k] S.E) (hFixesV : ∀ t ∈ Ψ.V, σ t = t)
    (Φ : Polynomial ℤ) (hn : 1 ≤ Φ.natDegree) (h0 : Φ.coeff 0 ≠ 0)
    (hΦs : BoundedIntPolynomial g Φ) (x : S.G.RationalPoint2 S.E) (w : Fin (S.r + 1) → S.E) (hxw : x.Has2 w)
    (hgen : ImportedGeneralCase (G'' g) ξ T w) (hAevalMem10 : Polynomial.aeval (S.act2 σ) Φ x ∈ Ψ.H) :
    ∃ (q : S.G.RationalPoint2 S.E) (N : ℕ), x - q ∈ Ψ.H ∧ N ≠ 0 ∧ N ∣ (G'' g).factorial ∧ (S.act2 σ ^ N) q = q := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have hG : Good G := hIndexJ.1
  have hG' : Good G' := hJ'.1
  have hGG' : ∀ b, G b ≤ G' b := fun b => (hG.le_jump b).trans (by simpa using hIndexJ.2 b)
  obtain ⟨_, ⟨hMuMem, hμ, -, hMuSpec, -, hMuBound, -, -⟩, -⟩ := id hS
  set n := Φ.natDegree with hnDef
  have hng : n ≤ g := hΦs.1
  have hpg : Ψ.p ≤ g := Ψ.constants.2.1
  let generator : Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1)) → S.E := fun j =>
    j.elim (algebraMap S.k S.E θ) (Sum.elim (fun pair2 => Ψ.lam pair2.1 pair2.2) fun pairIdx10 => (σ ^ (pairIdx10.1 : ℕ)) (w pairIdx10.2))
  have hCardEq : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) =
      Ψ.p * S.ω.g + (n + 1) * (S.r + 1) + 1 := by simp
  obtain ⟨m, Ω₁, _, _, _, W, T', hgm, hTCard, hspec, hbasis, hsize, hCardLe⟩ :=
    hGrowthCompare2 (2 * Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) + g) _ S.E generator (by omega)
  let _ : Algebra S.k Ω₁ := ((algebraMap S.E Ω₁).comp (algebraMap S.k S.E)).toAlgebra
  have : IsScalarTower S.k S.E Ω₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharZero Ω₁ := charZero_of_injective_algebraMap (algebraMap S.E Ω₁).injective
  have hCardLeM2 : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) ≤ m := by omega
  have hGLeM : g ≤ m := by omega
  have hrm : S.r + 1 ≤ m := by omega
  have hTCardLe : Fintype.card T' ≤ m := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ T').trans hCardLeM2
  have hTwoCardLe : 2 * Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) + g ≤ G'^[6] g := by
    rw [hCardEq]
    have h1 : Ψ.p * S.ω.g ≤ G'^[1] g := hG'.val_prod_le_add (i := 0) hpg hMuBound
    have h2 : (n + 1) * (S.r + 1) ≤ G'^[2] g :=
      hG'.val_prod_le_add (i := 1) (by have := hG'.add_le_iterate 1 g; omega) (by have := hG'.add_le_iterate 1 g; omega)
    have h3 : Ψ.p * S.ω.g + (n + 1) * (S.r + 1) ≤ G'^[3] g := hG'.val_add_le (hG'.up h1 (by norm_num)) h2
    have h4 : Ψ.p * S.ω.g + (n + 1) * (S.r + 1) + 1 ≤ G'^[4] g :=
      hG'.val_add_le h3 (by have := hG'.add_le_iterate 3 g; omega)
    have h5 : 2 * (Ψ.p * S.ω.g + (n + 1) * (S.r + 1) + 1) ≤ G'^[5] g :=
      hG'.val_prod_le_add (by have := hG'.add_le_iterate 4 g; omega) h4
    exact hG'.val_add_le h5 (hG'.le_growth_iterate 5 g)
  have hMLeG : m ≤ G'^[7] g := by
    have h1 := hG.le_growth_iterate 50 m
    have h2 : G' (2 * Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) + g) ≤
        G'^[7] g := by
      have := hG'.1 hTwoCardLe
      rwa [← Function.iterate_succ_apply' G' 6 g] at this
    omega
  have hIterLe : ∀ k b, G^[k] b ≤ G'^[k] b := by
    intro k
    induction k with
    | zero => intro b; exact le_rfl
    | succ k ih =>
      intro b
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hGG' _).trans (hG'.1 (ih b))
  have hbound : ∀ k, k ≤ 80 → G^[k] m ≤ G'' g := by
    intro k hk
    have h1 : G^[k] m ≤ G'^[k + 7] g := by
      rw [Function.iterate_add_apply]; exact (hIterLe k m).trans (hG'.iterate_growth_le_tower le_rfl hMLeG)
    have h2 : G'^[k + 7] g ≤ ArithmeticCore.V.Vojta.jump2 G' g :=
      hG'.iterate_le_jump (by have := hG'.add_le_iterate 99 g; have := hG'.le_growth_iterate 99 g; omega)
    exact h1.trans (h2.trans (by simpa using hJ'.2 g))
  have hrel : ∀ h : MvPolynomial _ ℤ, Bounded2 (G^[50] m) h → aeval generator h = 0 → aeval W h = 0 :=
    fun h hb h0 => by_contra fun hNeg => hCardLe h hb hNeg h0
  have hIndepE : AlgebraicIndependent S.E fun t : T' => W t := hbasis.1
  have hIndepQ : AlgebraicIndependent ℚ fun t : T' => W t := (S.algebraic_independent_iff_rat _).1 hIndepE
  have hgLeIterate2 : g ≤ G^[50] m := hGLeM.trans (hG.le_growth_iterate 50 m)
  have hWNone : W none = algebraMap S.k Ω₁ θ := by
    rw [eq_algebraMap_of_exceptional_coord W generator hspec hrel none (by
      obtain ⟨μ, hμ0, hMuEstimate, hMuRest⟩ := hμ
      refine ⟨μ, hμ0, hMuEstimate.mono hgLeIterate2, ?_⟩
      change aeval (algebraMap S.k S.E ∘ fun _ : Unit => θ) μ = 0
      rw [aeval_algebraMap_apply, hMuRest, map_zero])]
    exact (IsScalarTower.algebraMap_apply S.k S.E Ω₁ θ).symm
  have hWLam : ∀ b a, W (some (Sum.inl (b, a))) = algebraMap S.E Ω₁ (Ψ.lam b a) := fun b a =>
    eq_algebraMap_of_exceptional_coord W generator hspec hrel _
      ((Ψ.constants.1.2 _ (Ψ.constants.2.2 b a)).mono hgLeIterate2)
  let boxCoord : Fin (n + 1) → Fin (S.r + 1) → Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1)) :=
    fun i l => some (Sum.inr (i, l))
  have hwo : S.ω.InChart2 o w := in_chart_of_specialisation S Ψ.sized.1 hgen.1
  have hOmegaVal : ∀ i, S.ω.InChart2 o fun l => generator (boxCoord i l) := fun i => in_chart_map_aut S (σ ^ (i : ℕ)) hwo
  have hOmegaW : ∀ i, S.ω.InChart2 o fun l => W (boxCoord i l) := fun i =>
    in_chart_of_bounded_relations S hS W generator (by have := hG.add_le_iterate 50 m; omega) hrel none hWNone rfl (boxCoord i) (hOmegaVal i)
  have hWBoxPoints : ∀ i, ∃ Z : S.G.RationalPoint2 Ω₁, Z.Has2 fun l => W (boxCoord i l) := fun i =>
    importedLogForms.RationalPoint2.exists_point_of_equations S.homogeneous (hOmegaW i).2.2 ⟨o, (hOmegaW i).1, by rw [(hOmegaW i).2.1]; exact one_ne_zero⟩
  choose CoordinateFamily hWitt3 using hWBoxPoints
  have hSigmaVal : ∀ i : Fin (n + 1), ((S.act2 σ ^ (i : ℕ)) x).Has2 fun l => generator (boxCoord i l) := fun i => by
    rw [arithmetic_action_pow_eq_action_pow]; exact has_arithmetic_action S _ hxw
  have hCombMem2 : ∑ i : Fin (n + 1), Φ.coeff i • (S.act2 σ ^ (i : ℕ)) x ∈ Ψ.H := by
    have e : Polynomial.aeval (S.act2 σ) Φ x = ∑ i : Fin (n + 1), Φ.coeff i • (S.act2 σ ^ (i : ℕ)) x := by
      rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, Fin.sum_univ_eq_sum_range
        (fun i => Φ.coeff i • (S.act2 σ ^ i) x)]
      simp only [LinearMap.smul_apply]
      rfl
    exact e ▸ hAevalMem10
  have hDerivRel : ∀ (D : Derivation S.E Ω₁ Ω₁) (b : Fin Ψ.p),
      ∑ i : Fin (n + 1), (Φ.coeff i : Ω₁) * ∑ a, Ψ.lam b a • S.logDerivative D (CoordinateFamily i) a = 0 :=
    fun D b => log_deriv_sum_zero_of_sum_mem_subgroup hUsesSteps hG hSpecialisation hBoundedComb S g θ hS Ψ W T' generator m hIndepE hsize hspec hCardLe hCardLeM2 hGLeM
      (by omega) CoordinateFamily (fun i => (S.act2 σ ^ (i : ℕ)) x) boxCoord hWitt3 hSigmaVal (fun i => Φ.coeff i)
      (fun i => (hΦs.2 i).trans hGLeM) hCombMem2 D b
  let a : Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1)) →
      Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1)) :=
    Option.map (Sum.map id fun pairIdx10 => (pairIdx10.1.castSucc, pairIdx10.2))
  let b : Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1)) →
      Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1)) :=
    Option.map (Sum.map id fun pairIdx10 => (pairIdx10.1.succ, pairIdx10.2))
  have hab : ∀ j, generator (b j) = σ.toRingEquiv (generator (a j)) := by
    rintro (_ | (pair2 | pairIdx10))
    · exact (σ.commutes θ).symm
    · exact (hFixesV _ (Ψ.constants.2.2 _ _)).symm
    · change (σ ^ ((pairIdx10.1.succ : Fin (n + 1)) : ℕ)) (w pairIdx10.2) = σ ((σ ^ ((pairIdx10.1.castSucc : Fin (n + 1)) : ℕ)) (w pairIdx10.2))
      rw [Fin.val_succ, Fin.val_castSucc, pow_succ', AlgEquiv.mul_apply]
  have hCardLeM : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1))) ≤ m := by
    have : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1))) =
        Ψ.p * S.ω.g + n * (S.r + 1) + 1 := by simp
    rw [this]; rw [hCardEq] at hCardLeM2; nlinarith
  obtain ⟨s₀, hs₀⟩ := exists_shift_weighted_dist_le hG hSpecialisation2 W T' hIndepQ m hsize hTCardLe hCardLeM generator hspec hrel σ.toRingEquiv a b hab
  have hFixTheta : s₀ (algebraMap S.k Ω₁ θ) = algebraMap S.k Ω₁ θ := by rw [← hWNone]; exact hs₀ none
  have hFixBase2 : ∀ c : S.k, s₀ (algebraMap S.k Ω₁ c) = algebraMap S.k Ω₁ c := by
    intro c
    have hc : c ∈ IntermediateField.adjoin ℚ {θ} := hMuMem ▸ IntermediateField.mem_top
    induction hc using IntermediateField.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact hFixTheta
    | algebraMap x => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  let s : Ω₁ ≃ₐ[S.k] Ω₁ := AlgEquiv.ofRingEquiv (f := s₀) hFixBase2
  obtain ⟨τ, hτ⟩ := exists_restriction_to_algebraic_closure (E := S.E) s₀
  have hTauFixLam : ∀ b a, τ (Ψ.lam b a) = Ψ.lam b a := fun b' a' => (algebraMap S.E Ω₁).injective (by
    rw [← hτ, ← hWLam]; exact hs₀ (some (Sum.inl (b', a'))))
  have hshift : ∀ i : Fin n, S.G.map S.homogeneous (s : Ω₁ →ₐ[S.k] Ω₁) (CoordinateFamily i.castSucc) = CoordinateFamily i.succ := fun i =>
    importedLogForms.RationalPoint2.Has2.ext (S.G.map_has_coords S.homogeneous _ (hWitt3 i.castSucc)) (by
      convert hWitt3 i.succ using 1
      funext l
      exact hs₀ (some (Sum.inr (i, l))))
  have hV := log_deriv_span_maps_to_companion_image S Ψ.lam Φ hn CoordinateFamily s τ hτ hTauFixLam hshift hDerivRel
  obtain ⟨baseMap, Q₀, hQIn, hChartData, hPointMem, hVanish, hframe, hIndep, hBaseMapSize⟩ := exists_transferred_frame_of_spec hG hT hSpecialisation S g Ψ W T' generator m
    hIndepE hsize hspec hCardLe hCardLeM2 hGLeM hrm (boxCoord 0) (CoordinateFamily 0) (hWitt3 0) (hOmegaW 0) x w hxw (fun l => by simp [generator, boxCoord])
    (hbound 1 (by norm_num)) hgen
  obtain ⟨q, e, hMatrix, hCombMem, hKronecker, hSpan, hquot⟩ := exists_bounded_log_deriv_image_basis hG hT S hS (W ∘ a) (fun t : T' => W t) hIndepQ m
    hGLeM (by
      have h1 : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1))) ≤
          Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) := by
        rw [hCardEq]; simp
      have h2 : Fintype.card T' ≤ Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) := by
        rw [Fintype.card_coe]; exact Finset.card_le_univ T'
      omega) (fun j => hsize (a j)) none hWNone Ψ.lam (fun b' a' => some (Sum.inl (b', a'))) (fun b' a' => hWLam b' a')
    o (fun i : Fin n => CoordinateFamily i.castSucc) (fun i l => some (Sum.inr (i, l))) (fun i => hWitt3 i.castSucc)
    (fun i => hOmegaW i.castSucc)
  have hCastZero : (⟨0, hn⟩ : Fin n).castSucc = 0 := Fin.ext rfl
  have hBaseMapAlgebraic : ∀ l, IsAlgebraic (gen fun pair : Fin q × (Fin n × Fin Ψ.p) => e pair.1 pair.2) (baseMap l) := fun l =>
    is_algebraic_over_log_basis_entries hBaseInput19 S hn Ψ.lam (fun i : Fin n => CoordinateFamily i.castSucc) (by simpa [hCastZero] using hframe) e hMatrix hCombMem
      hSpan (baseMap l) fun D hD => hVanish D (by simpa [hCastZero] using hD) l
  obtain ⟨hasLocalProduct_zeroSet, M, hxq, hMBound, hMSpec, hMq⟩ := exists_periodic_coset_representative hG hT hStability S W T' generator m hIndepQ hsize hspec hCardLe hCardLeM2
    hrm σ s₀ a b hab hs₀ (ArithmeticPeriodReduction.companionBlockMatrix Φ Ψ.p) (ArithmeticPeriodReduction.isUnit_companionMatrix Ψ.p h0) _ hV e
    hMatrix hCombMem hKronecker hSpan hquot (boxCoord 0) (CoordinateFamily 0) (hWitt3 0) baseMap Q₀ hQIn hChartData Ψ.H hPointMem T hIndep hGLeM hBaseMapSize hBaseMapAlgebraic x
    (by simpa [generator, boxCoord] using hxw)
  refine ⟨hasLocalProduct_zeroSet, M, hxq, hMBound, hMSpec.trans ?_, hMq⟩
  have hCardLeIter : Fintype.card (Fin n × Fin Ψ.p) ≤ G^[1] m := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hG.val_prod_le_add (i := 0) (hng.trans hGLeM) (hpg.trans hGLeM)
  have h1 : G (Fintype.card (Fin n × Fin Ψ.p)) ≤ G^[30] m := hG.up (hG.growth_le_step hCardLeIter) (by norm_num)
  have h2 : G (Fintype.card (Fin n × Fin Ψ.p)) + G^[30] m ≤ G'' g :=
    (hG.val_add_le h1 le_rfl).trans (hbound 31 (by norm_num))
  exact (Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial h2)

end ArithmeticResults.LogCotangent2.FramePeriodReduction
