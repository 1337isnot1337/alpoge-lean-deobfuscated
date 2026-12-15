/- Reading edition
Establishes closure under finite sums for points Zariski dominated by a subgroup and uses
bounded difference equations to obtain an invariant point with bounded coordinates.
-/

module
public import P.Consequences.B.BoundedSpecializationAndFrameMonotonicity
public import P.Consequences.A.AlgebraicSizeOfPolynomialRootsPart3
public import P.Consequences.I.IntegralityFromArithmeticTranslates
public import P.Consequences.Z.ZariskiDominationUnderSubtractionPart2

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.PolynomialQuotientMapStatement
open MvPolynomial ArithmeticCore.V.Vojta

private theorem zariski_dominated_finset_sum {S : ProductCompatibility} {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M]
    [IsScalarTower S.k S.E M] {H : AddSubgroup (S.G.RationalPoint2 S.E)} {ι : Type} (s : Finset ι) (f : ι → S.G.RationalPoint2 M)
    {a₀ : S.G.RationalPoint2 M} (h₀ : S.zariskiDominated (H : Set (S.G.RationalPoint2 S.E)) a₀)
    (hf : ∀ i ∈ s, S.zariskiDominated (H : Set (S.G.RationalPoint2 S.E)) (f i)) :
    S.zariskiDominated (H : Set (S.G.RationalPoint2 S.E)) (∑ i ∈ s, f i) := by
  have h0 : S.zariskiDominated (H : Set (S.G.RationalPoint2 S.E)) (0 : S.G.RationalPoint2 M) := by
    simpa using IntegralApproximationReduction.ZariskiDominationSubtraction.zariskiDominated_sub S H h₀ h₀
  refine Finset.sum_induction f (fun a => S.zariskiDominated (H : Set (S.G.RationalPoint2 S.E)) a) (fun a b ha hb => ?_) h0 hf
  simpa using IntegralApproximationReduction.ZariskiDominationSubtraction.zariskiDominated_sub S H ha
    (IntegralApproximationReduction.ZariskiDominationSubtraction.zariskiDominated_sub S H h0 hb)

theorem exists_descended_point {G : ℕ → ℕ} (hG : Good G) (hT : QuantitativeInputs G) (diffEquations : BoundedDifferenceEquations G) (S : ProductCompatibility) {g : ℕ} {θ : S.k}
    (hS : S.DataAndLawsOfSize g θ) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    {Z : S.G.RationalPoint2 K₀} {chartIndex4 : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K₀} {T₀ : Finset (Fin (S.r + 1))}
    (hDataZ : S.PointOfSize g Z chartIndex4 ζ T₀) (hFull6 : S.specialisations Z = Set.univ) {L : Type} [Field L] [Algebra S.k L]
    [Algebra S.E L] [IsScalarTower S.k S.E L] {δ : S.G.RationalPoint2 L} {o : Fin (S.r + 1)} {b : Fin (S.r + 1) → L}
    {T : Finset (Fin (S.r + 1))} (hδ : S.PointOfSize g δ o b T) {H : AddSubgroup (S.G.RationalPoint2 S.E)}
    (hH : S.specialisations δ = H) (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Algebra K₀ Ω] [IsScalarTower S.E K₀ Ω] [IsScalarTower S.k K₀ Ω] :
    ∃ (n : ℕ) (Ψ : S.G.RationalPoint2 Ω) (o' : Fin (S.r + 1)) (y : Fin (S.r + 1) → Ω), 0 < n ∧ n ≤ G^[5] g ∧
      S.zariskiDominated (H : Set (S.G.RationalPoint2 S.E))
        (n • S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z - Ψ) ∧
      (∀ (σ : Ω ≃ₐ[S.E] Ω) (s : S.G.RationalPoint2 S.E), s ∈ H →
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k)
            (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z) =
          S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z + S.const Ω s →
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ = Ψ) ∧
      S.ω.InChart2 o' y ∧ Ψ.Has2 y ∧ ∀ l, AlgOfSize2 (G^[3 * n + 10] g) (fun t : T₀ => algebraMap K₀ Ω (ζ t)) (y l) := by
  classical
  obtain ⟨_, hD, -⟩ := id hS
  have hRLeG : S.r + 1 ≤ g := hD.2.2.2.1
  have hSizeG : Size2.QuotientClosure G := hT.1.2.1
  have hSizeAux : Size2.SpecialisationVanishingBound G := hT.1.2.2.2.2.2.2.2.2.1
  set mappedZ := S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z
  set x : Fin (S.r + 1) → Ω := fun l => algebraMap K₀ Ω (ζ l) with hxDef
  have hx : mappedZ.Has2 x := S.G.map_has_coords S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) hDataZ.2.1
  have hxo : x chartIndex4 = 1 := by simp [hxDef, hDataZ.1.2.1]
  have hAevalMap : ∀ p : MvPolynomial (Fin (S.r + 1)) ℤ, aeval x p = algebraMap K₀ Ω (aeval ζ p) := fun p =>
    (IntegralApproximationReduction.map_aeval_int5 (algebraMap K₀ Ω) ζ p).symm
  obtain ⟨R, K₁, _, _, _, κ, hR, hKappa⟩ := diffEquations S g θ hS K₀ Z chartIndex4 ζ T₀ hDataZ hFull6 L δ o b T hδ
  have hlc : ∀ l, aeval x (R l).leadingCoeff ≠ 0 := fun l => by
    rw [hAevalMap]
    exact (map_ne_zero _).2 (hR l).2
  obtain ⟨hRSpec, hex⟩ := hKappa Ω mappedZ x hx hxo
  have hMapNe : ∀ l, (R l).map (aeval x).toRingHom ≠ 0 := fun l h0 => by
    have hlm := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (aeval x).toRingHom (hlc l)
    rw [h0, Polynomial.leadingCoeff_zero] at hlm
    exact hlc l hlm.symm
  set A : Set (S.G.RationalPoint2 Ω) :=
    {η | κ.Specialises2 S.E η ∧ δ.Specialises2 S.E (mappedZ - η) ∧ ∃ y, η.Has2 y ∧ y chartIndex4 = 1}
  set U : Finset (Fin (S.r + 1) → Ω) :=
    Fintype.piFinset fun l => ((R l).map (aeval x).toRingHom).roots.toFinset with hU
  have hyU : ∀ η ∈ A, ∀ y, η.Has2 y → y chartIndex4 = 1 → y ∈ U := by
    rintro η ⟨hκη, hMemSet3, -⟩ y hy hyo
    rw [Fintype.mem_piFinset]
    intro l
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hMapNe l), Polynomial.IsRoot, Polynomial.eval_map]
    exact hRSpec η y hκη hMemSet3 hy hyo l
  have hAProp : ∀ η ∈ A, ∃ y, η.Has2 y ∧ y chartIndex4 = 1 := fun η hη => hη.2.2
  choose! hChainY2 hNeZero83 hFamilySpec14 using hAProp
  have hmaps : Set.MapsTo hChainY2 A U := fun η hη => hyU η hη _ (hNeZero83 η hη) (hFamilySpec14 η hη)
  have hinj : Set.InjOn hChainY2 A := fun η hη η' hMem180 e =>
    importedLogForms.RationalPoint2.Has2.ext (hNeZero83 η hη) (e ▸ hNeZero83 η' hMem180)
  have hAFinite : A.Finite := Set.Finite.of_injOn hmaps hinj U.finite_toSet
  set Af := hAFinite.toFinset
  set Ψ := ∑ η ∈ Af, η
  have hCardAf : Af.card ≤ (G g) ^ (S.r + 1) := by
    calc Af.card = A.ncard := (Set.ncard_eq_toFinset_card A hAFinite).symm
      _ ≤ (U : Set (Fin (S.r + 1) → Ω)).ncard := Set.ncard_le_ncard_of_injOn hChainY2 hmaps hinj U.finite_toSet
      _ = U.card := Set.ncard_coe_finset U
      _ ≤ (G g) ^ (S.r + 1) := by
        rw [hU, Fintype.card_piFinset]
        refine (Finset.prod_le_pow_card _ _ _ fun l _ =>
          (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
            (Polynomial.natDegree_map_le.trans (hR l).1.1))).trans ?_
        simp
  have hPowLeIter : (G g) ^ (S.r + 1) ≤ G^[5] g := by
    have h1 : g ≤ G g := (hG.lowerTail g).le
    calc (G g) ^ (S.r + 1) ≤ (G g + 2) ^ (G g + 2) :=
          (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (G g) := hG.2 _
      _ = G^[2] g := rfl
      _ ≤ G^[5] g := hG.iterate_growth_le_tower (by norm_num) le_rfl
  obtain ⟨baseMap, y₀, hKappaPos, hDeltaNonneg, hy0, hYNe⟩ := hex inferInstance hlc
  have hBaseMem : baseMap ∈ Af := hAFinite.mem_toFinset.2 ⟨hKappaPos, hDeltaNonneg, y₀, hy0, hYNe⟩
  have hn : 0 < Af.card := Finset.card_pos.2 ⟨baseMap, hBaseMem⟩
  have hDiffSpec : ∀ η ∈ Af, S.zariskiDominated (H : Set (S.G.RationalPoint2 S.E)) (mappedZ - η) := fun η hη => by
    have h1 := (S.locus_vanishing_iff_specialises δ (mappedZ - η)).2 (hAFinite.mem_toFinset.1 hη).2.1
    rwa [hH] at h1
  have hSumSpec : S.zariskiDominated (H : Set (S.G.RationalPoint2 S.E)) (Af.card • mappedZ - Ψ) := by
    have e : Af.card • mappedZ - Ψ = ∑ η ∈ Af, (mappedZ - η) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const]
    rw [e]
    exact zariski_dominated_finset_sum Af _ (hDiffSpec baseMap hBaseMem) hDiffSpec
  have hinv : ∀ (σ : Ω ≃ₐ[S.E] Ω) (s : S.G.RationalPoint2 S.E), s ∈ H →
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) mappedZ = mappedZ + S.const Ω s →
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ = Ψ := by
    intro σ s hs hSigmaSpec
    set φ : Ω →ₐ[S.k] Ω := (σ : Ω →ₐ[S.E] Ω).restrictScalars S.k
    have hspec : ∀ P : S.G.RationalPoint2 Ω, P.Specialises2 S.E (S.G.map S.homogeneous φ P) := fun P =>
      importedLogForms.RationalPoint2.specialises_of_common_coordinates (AlgHom.id S.E Ω) Function.injective_id (σ : Ω →ₐ[S.E] Ω) P.1.rep
        (importedLogForms.RationalPoint2.has_rep P) (S.G.map_has_coords S.homogeneous φ (importedLogForms.RationalPoint2.has_rep P))
    have hφA : ∀ η ∈ Af, S.G.map S.homogeneous φ η ∈ Af := by
      intro η hη
      obtain ⟨hκη, hMemSet3, y, hy, hyo⟩ := hAFinite.mem_toFinset.1 hη
      rw [hAFinite.mem_toFinset]
      have hMappedMem : S.zariskiDominated (H : Set (S.G.RationalPoint2 S.E)) (S.G.map S.homogeneous φ (mappedZ - η)) := by
        have h1 := (S.locus_vanishing_iff_specialises δ _).2 (hMemSet3.trans (hspec (mappedZ - η)))
        rwa [hH] at h1
      have hShiftMem := ClosedSubgroupFiniteIndexModel.zariski_dominated_add_const S H hMappedMem (H.neg_mem hs)
      have e : S.G.map S.homogeneous φ (mappedZ - η) + S.const Ω (-s) = mappedZ - S.G.map S.homogeneous φ η := by
        rw [map_sub, hSigmaSpec, map_neg]
        abel
      rw [e] at hShiftMem
      refine ⟨hκη.trans (hspec η), (S.locus_vanishing_iff_specialises δ _).1 (by rw [hH]; exact hShiftMem),
        fun l => φ (y l), S.G.map_has_coords S.homogeneous φ hy, by simp [hyo]⟩
    have hImageEq : Af.image (S.G.map S.homogeneous φ) = Af :=
      Finset.eq_of_subset_of_card_le (fun a ha => by
          obtain ⟨η, hη, rfl⟩ := Finset.mem_image.1 ha
          exact hφA η hη)
        (by rw [Finset.card_image_of_injective _ (S.G.map_injective3 S.homogeneous φ)])
    calc S.G.map S.homogeneous φ Ψ = ∑ η ∈ Af, S.G.map S.homogeneous φ η := map_sum _ _ _
      _ = ∑ η ∈ Af.image (S.G.map S.homogeneous φ), η :=
          (Finset.sum_image (f := fun a => a) fun a _ a' _ e => S.G.map_injective3 S.homogeneous φ e).symm
      _ = Ψ := by rw [hImageEq]
  set liftCoord : T₀ → Ω := fun t => algebraMap K₀ Ω (ζ t)
  have hind : AlgebraicIndependent ℚ liftCoord := by
    have h1 : AlgebraicIndependent S.E liftCoord :=
      hDataZ.2.2.1.map' (f := IsScalarTower.toAlgHom S.E K₀ Ω) (IsScalarTower.toAlgHom S.E K₀ Ω).toRingHom.injective
    exact (ProductCompatibility.algebraic_independent_iff_rat S liftCoord).1 h1
  let liftedData : IndependentParameterField := { K := Ω, τ := T₀, y := liftCoord, indep := hind }
  have hxs : ∀ l, AlgOfSize2 g liftCoord (x l) := fun l => by
    obtain ⟨P, hP0, hPb, hPz⟩ := hDataZ.2.2.2 l
    refine ⟨P, hP0, hPb, ?_⟩
    have e : (fun o : Option T₀ => o.elim (x l) liftCoord) =
        fun o => algebraMap K₀ Ω (o.elim (ζ l) fun t : T₀ => ζ t) := by
      funext o
      cases o <;> rfl
    change aeval (fun o : Option T₀ => o.elim (x l) liftCoord) P = 0
    rw [e]
    exact (IntegralApproximationReduction.map_aeval_int5 (algebraMap K₀ Ω) _ P).symm.trans (by rw [hPz, map_zero])
  have hb1 : Bounded2 (G g) (1 : MvPolynomial (Fin (S.r + 1)) ℤ) := by
    have := (polynomial_bound_properties2 (Fin (S.r + 1)) (Fin (S.r + 1)) (G g) (G g) 0 0).2.2.2.1 1
      (by simp [Nat.one_le_two_pow])
    simpa using this
  have hCoeffSize : ∀ l i, AlgOfSize2 (G (G g)) liftCoord (((R l).map (aeval x).toRingHom).coeff i) := fun l i => by
    rw [Polynomial.coeff_map]
    exact (hSizeG liftedData (G g) (Fin (S.r + 1))).1 x _ (fun j => (hxs j).mono (hG.lowerTail g).le)
      ⟨(R l).coeff i, 1, (hR l).1.2 i, hb1, by simp, by simp⟩
  have hEntrySize : ∀ η ∈ Af, ∀ l, AlgOfSize2 (G^[4] g) liftCoord (hChainY2 η l) := fun η hη l => by
    have hMem180 := hAFinite.mem_toFinset.1 hη
    have hr : ((R l).map (aeval x).toRingHom).eval (hChainY2 η l) = 0 := by
      rw [Polynomial.eval_map]
      exact hRSpec η _ hMem180.1 hMem180.2.1 (hNeZero83 η hMem180) (hFamilySpec14 η hMem180) l
    have hNatDegreeLe : ((R l).map (aeval x).toRingHom).natDegree ≤ G (G g) :=
      Polynomial.natDegree_map_le.trans ((hR l).1.1.trans (hG.lowerTail (G g)).le)
    have h1 := algOfSize_root_of_bounded_coeffs hSizeAux liftedData (hMapNe l) hNatDegreeLe (hCoeffSize l) hr
    refine h1.mono ?_
    have hm : 2 * G (G g) + 2 ≤ G (G (G g)) :=
      le_trans (by nlinarith) ((Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ G (G g) + 2)).trans (hG.2 _))
    exact hG.1 hm
  have hBoundAtFour : S.DataAndLawsOfSize (G^[4] g) θ := hS.mono (hG.le_growth_iterate 4 g)
  obtain ⟨o', z, hz, hzSpec, hzs⟩ := ProductCompatibility.exists_chart_sum_bounded S hSizeG hG hBoundAtFour hind hn
    (fun i => (Af.equivFin.symm i : S.G.RationalPoint2 Ω)) (fun i => hChainY2 (Af.equivFin.symm i))
    (fun i => hNeZero83 _ (hAFinite.mem_toFinset.1 (Af.equivFin.symm i).2))
    (fun i l => hEntrySize _ (Af.equivFin.symm i).2 l)
  have hSumEq : ∑ i, (Af.equivFin.symm i : S.G.RationalPoint2 Ω) = Ψ := by
    rw [Equiv.sum_comp Af.equivFin.symm (fun a : Af => (a : S.G.RationalPoint2 Ω))]
    exact Finset.sum_coe_sort Af id
  rw [hSumEq] at hzSpec
  refine ⟨Af.card, Ψ, o', z, hn, hCardAf.trans hPowLeIter, hSumSpec, hinv, hz, hzSpec, fun l => (hzs l).mono ?_⟩
  rw [← Function.iterate_add_apply]
  exact hG.iterate_growth_le_tower (by omega) le_rfl

end ArithmeticResults.LogCotangent2.PolynomialQuotientMapStatement
