/- Reading edition
Constructs a function field from a pointed Laurent series model and uses reduction of
filtrations to preserve the degree of a chosen parameter.
-/

import P.GeometricBounds.F.FunctionFieldReconstructionCriteria
import P.GeometricBounds.V.ValuationCriteriaAndGenusReduction
import P.GeometricBounds.L.LaurentSeriesScalarIdentities
import P.GeometricBounds.F.FinitePlaceBranchDifferentialEstimates

noncomputable section

open NumberField Module IntermediateField IsLocalRing IsDedekindDomain.HeightOneSpectrum
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Field.PoleBoundedDimension
open Genus2 Genus2.LaurentFiltrations PlaneCurveHeights.SizeBounds3

section
variable {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S)

private def seriesMapHom : R⸨X⸩ →+* S⸨X⸩ where
  toFun y := y.map ρ
  map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul ρ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private theorem map_algebra_map (a : R) : (algebraMap R R⸨X⸩ a).map ρ = algebraMap S S⸨X⸩ (ρ a) := by
  rw [algebraMap_eq_single_zero, algebraMap_eq_single_zero]
  ext n
  by_cases h : n = 0 <;> simp [h]
end

private theorem is_integrally_closed_iff_of_denominator {R K : Type} [CommRing R] [Field K] [Algebra R K] {S : Subalgebra R K} :
    IsIntegrallyClosed S ↔ ∀ y : K, IsIntegral S y → (∃ a ∈ S, a ≠ 0 ∧ a * y ∈ S) → y ∈ S := by
  let j : FractionRing S →ₐ[S] K := IsFractionRing.liftAlgHom (g := Algebra.ofId S K) Subtype.val_injective
  have hj : Function.Injective j := j.toRingHom.injective
  rw [isIntegrallyClosed_iff (FractionRing S)]
  refine ⟨fun H y hy ⟨a, ha, ha0, hay⟩ => ?_, fun H z hz => ?_⟩
  · have e : j (algebraMap S _ ⟨_, hay⟩ / algebraMap S _ ⟨a, ha⟩) = y := by
      rw [map_div₀, j.commutes, j.commutes]
      exact mul_div_cancel_left₀ y ha0
    obtain ⟨c, hc⟩ := H ((isIntegral_algHom_iff j hj).1 (e ▸ hy))
    rw [← e, ← hc, j.commutes]
    exact c.2
  · obtain ⟨b, a, ha, rfl⟩ := IsFractionRing.div_surjective (A := S) z
    have ha0 : a.1 ≠ 0 := fun e => nonZeroDivisors.ne_zero ha (Subtype.ext e)
    refine ⟨⟨_, H _ (hz.map j) ⟨a, a.2, ha0, ?_⟩⟩, hj (j.commutes _)⟩
    rw [map_div₀, j.commutes, j.commutes]
    exact (mul_div_cancel₀ b.1 ha0).symm ▸ b.2

variable {k K : Type} [Field k] [Field K] {g : ℕ}

private theorem is_integrally_closed_of_map (basis : BasisReduction) (ρ : k →+* K) {C : SaturatedFiltration k g} (hC : C.IsStandard)
    (h : IsIntegrallyClosed (C.map ρ).ring) : IsIntegrallyClosed C.ring := by
  obtain ⟨hC', -, -, mem, -⟩ := (basis k g C hC).2.2.2.2.2.1 K ρ
  refine is_integrally_closed_iff_of_denominator.2 fun y hy ⟨a, ha, ha0, hay⟩ => ?_
  let φ : C.ring →+* (C.map ρ).ring := ((seriesMapHom ρ).comp C.ring.val.toRingHom).codRestrict _ fun z => mem _ z.2
  have h₁ : seriesMapHom ρ y ∈ (C.map ρ).ring := is_integrally_closed_iff_of_denominator.1 h _
    (hy.map_of_comp_eq φ (seriesMapHom ρ) (RingHom.ext fun _ => rfl))
    ⟨seriesMapHom ρ a, mem a ha, (map_ne_zero _).2 ha0, by rw [← map_mul]; exact mem _ hay⟩
  rw [(basis k g C hC).1]
  refine (seriesMapHom ρ).injective ((((basis K g _ hC').1 _).1 h₁).trans (Eq.symm ?_))
  refine ((seriesMapHom ρ).toAddMonoidHom.map_finsum_of_preimage_zero (fun x hx => (map_eq_zero (seriesMapHom ρ)).1 hx) _).trans
    (finsum_congr fun l => ?_)
  ext n
  exact map_mul ρ (y.coeff _) ((C.f l).coeff n)

variable [Algebra k K]

private abbrev intermediateFieldAlgebra (L : IntermediateField k K) : Algebra k L := inferInstance

private theorem IsFractionFieldExpansion.lift {j : K →ₐ[k] k⸨X⸩} {A : Subalgebra k k⸨X⸩} (h : IsFractionFieldExpansion j A) :
    ∃ ψ : A →ₐ[k] K, (∀ a, j (ψ a) = a) ∧ Function.Injective ψ ∧ ∀ f, ∃ a b, f = ψ a / ψ b := by
  let ψ : A →ₐ[k] K := (AlgEquiv.ofInjectiveField j).symm.toAlgHom.comp (Subalgebra.inclusion h.1)
  have hψ : ∀ a, j (ψ a) = a := fun a =>
    congrArg Subtype.val ((AlgEquiv.ofInjectiveField j).apply_symm_apply (Subalgebra.inclusion h.1 a))
  refine ⟨ψ, hψ, fun a b e => Subtype.ext (by rw [← hψ a, e, hψ]), fun f => ?_⟩
  obtain ⟨c, hc, hc0, hcf⟩ := h.2 f
  refine ⟨⟨_, hcf⟩, ⟨c, hc⟩, j.toRingHom.injective ?_⟩
  change j f = j _
  rw [map_div₀, hψ, hψ]
  exact (mul_div_cancel_left₀ _ hc0).symm

private theorem finrank_adjoin_eq_finrank_of_fractions {A : Type} [CommRing A] [IsDomain A] [Algebra k A] (ψ : A →ₐ[k] K)
    (inj : Function.Injective ψ) (div : ∀ f, ∃ a b, f = ψ a / ψ b) (y : A) [Module.Finite (Algebra.adjoin k {y}) A] :
    finrank k⟮ψ y⟯ K = finrank (Algebra.adjoin k {y}) A := by
  have image : (Algebra.adjoin k {y}).map ψ = Algebra.adjoin k {ψ y} := ψ.map_adjoin_singleton y
  have mem : ∀ r : Algebra.adjoin k {y}, ψ r ∈ k⟮ψ y⟯ := fun r =>
    algebra_adjoin_le_adjoin k {ψ y} (image.le ⟨r, r.2, rfl⟩)
  letI : Algebra A K := ψ.toRingHom.toAlgebra
  letI : Algebra (Algebra.adjoin k {y}) k⟮ψ y⟯ :=
    ((ψ.toRingHom.comp (Algebra.adjoin k {y}).val.toRingHom).codRestrict _ mem).toAlgebra
  haveI : IsScalarTower (Algebra.adjoin k {y}) k⟮ψ y⟯ K := .of_algebraMap_eq fun _ => rfl
  haveI : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  haveI : FaithfulSMul (Algebra.adjoin k {y}) k⟮ψ y⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
  haveI : IsFractionRing A K := .of_field _ _ div
  haveI : IsFractionRing (Algebra.adjoin k {y}) k⟮ψ y⟯ := .of_field _ _ fun z => by
    obtain ⟨r, hr, s, hs, e⟩ := mem_adjoin_iff_div.1 z.2
    obtain ⟨a, ha, rfl⟩ := image.ge hr
    obtain ⟨b, hb, rfl⟩ := image.ge hs
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext e⟩
  exact congrArg Cardinal.toNat (Algebra.IsAlgebraic.rank_of_isFractionRing (Algebra.adjoin k {y}) k⟮ψ y⟯ A K)

private theorem finrank_adjoin_eq_twice_genus (s : FiltrationProperties) (hg : 0 < g) {j : K →ₐ[k] k⸨X⸩} {C : SaturatedFiltration k g} (hC : C.IsStandard)
    (h : IsFractionFieldExpansion j C.ring) {φ : K} (hφ : j φ = C.f (2 * g)) : finrank k⟮φ⟯ K = 2 * g := by
  obtain ⟨ψ, hψ, inj, div⟩ := h.lift
  let y : C.ring := ⟨C.f (2 * g), Algebra.subset_adjoin ⟨_, rfl⟩⟩
  obtain ⟨fin, rank⟩ := ((s.hMinimalVectors k g _).2 C hC rfl).2.2 (2 * g) y ((s.hReduce k g C hC).2.1 _ le_rfl) (by omega)
  obtain rfl : φ = ψ y := j.toRingHom.injective (hφ.trans (hψ y).symm)
  rw [finrank_adjoin_eq_finrank_of_fractions ψ inj div, rank]

private theorem good_genus_reduction_of_closed_residue (s : FiltrationProperties) (centeredComb : ReductionValuationExists) (riemann_roch_genus_realization : RiemannRochGenusRealization) (hg : 0 < g) (O : ValuationSubring k)
    [PerfectField (ResidueField O)] {w : AbsoluteValue k ℝ} (hO : ∀ a, a ∈ O ↔ w a ≤ 1) {D : SaturatedFiltration O g} (hD : D.IsStandard)
    (closed : IsIntegrallyClosed (D.map (residue O)).ring) {j : K →ₐ[k] k⸨X⸩}
    (hFractions : IsFractionFieldExpansion j (D.map O.subtype).ring) : HasGoodGenusReduction K g w := by
  obtain ⟨ψ, hψ, inj, div⟩ := hFractions.lift
  have hj : Function.Injective j := j.toRingHom.injective
  letI : Algebra (D.map O.subtype).ring K := ψ.toRingHom.toAlgebra
  haveI : FaithfulSMul (D.map O.subtype).ring K := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  haveI : IsFractionRing (D.map O.subtype).ring K := .of_field _ _ div
  obtain ⟨V, red, ker, H⟩ := centeredComb k K O g D hD
  obtain ⟨valid, -, -, mem, -⟩ := (s.hReduce O g D hD).2.2.2.2.2.1 k O.subtype
  obtain ⟨valid', -, -, mem', -⟩ := (s.hReduce O g D hD).2.2.2.2.2.1 _ (residue O)
  have lift : ∀ y ∈ D.ring, ∃ h : V, j h = y.map O.subtype ∧ red h = y.map (residue O) := fun y hy => by
    obtain ⟨h, e, e'⟩ := (H ⟨_, mem y hy⟩).2.1 y hy rfl
    exact ⟨h, (congrArg j e).trans (hψ _), e'⟩
  have const : ∀ a, algebraMap k K a ∈ V ↔ a ∈ O := fun a => by
    rw [← ψ.commutes]
    refine (H (algebraMap k _ a)).1.trans ?_
    change SupportedIn O (algebraMap k k⸨X⸩ a) ↔ _
    rw [algebraMap_eq_single_zero]
    exact ⟨fun h => by simpa using h 0, fun h n => by by_cases e : n = 0 <;> simp [e, h]⟩
  have hRedConst : ∀ c : O, red ⟨_, (const c).2 c.2⟩ = algebraMap _ _ (residue O c) := fun c => by
    obtain ⟨h, e, e'⟩ := lift _ (D.ring.algebraMap_mem c)
    rw [map_algebra_map] at e e'
    rw [← e']
    exact congrArg red (Subtype.ext (hj ((j.commutes _).trans e.symm)))
  have inv : ∀ h : V, red h ≠ 0 → h.1 ≠ 0 ∧ h.1⁻¹ ∈ V := fun h e => by
    refine ⟨fun e₀ => e (by rw [show h = 0 from Subtype.ext e₀, map_zero]), ?_⟩
    rw [← V.valuation_le_one_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ (not_lt.1 (mt (ker h).2 e))
  let L : IntermediateField (ResidueField O) (ResidueField O)⸨X⸩ := Subfield.toIntermediateField
    { red.range with
      inv_mem' := by
        rintro _ ⟨h, rfl⟩
        by_cases e : red h = 0
        · exact ⟨0, by rw [e, inv_zero, map_zero]⟩
        · refine ⟨⟨_, (inv h e).2⟩, eq_inv_of_mul_eq_one_left ?_⟩
          rw [← map_mul, ← red.map_one]
          exact congrArg red (Subtype.ext (inv_mul_cancel₀ (inv h e).1)) }
    fun c => by
      obtain ⟨c, rfl⟩ := residue_surjective c
      exact ⟨_, hRedConst c⟩
  letI := intermediateFieldAlgebra L
  have exists_generic_point_field : IsFractionFieldExpansion L.val (D.map (residue O)).ring := by
    refine ⟨Algebra.adjoin_le ?_, ?_⟩
    · rintro _ ⟨l, rfl⟩
      obtain ⟨h, -, e⟩ := lift (D.f l) (Algebra.subset_adjoin ⟨l, rfl⟩)
      exact ⟨⟨_, h, e⟩, rfl⟩
    rintro ⟨_, h, rfl⟩
    change ∃ c ∈ (D.map (residue O)).ring, c ≠ 0 ∧ c * red h ∈ (D.map (residue O)).ring
    by_cases e : red h = 0
    · exact ⟨1, one_mem _, one_ne_zero, by rw [e, mul_zero]; exact zero_mem _⟩
    obtain ⟨a, b, hab⟩ := div h.1
    obtain ⟨ha, hb⟩ := div_ne_zero_iff.1 (hab.symm.trans_ne (inv h e).1)
    have split : ∀ y, ψ y ≠ 0 → ∃ (c : k) (u : V), red u ≠ 0 ∧ red u ∈ (D.map (residue O)).ring ∧
        ψ y = algebraMap k K c * u := fun y hy => by
      obtain ⟨c, y₀, hy₀, ne, e⟩ := (H y).2.2 fun e => hy (by rw [e, map_zero])
      obtain ⟨u, e₁, e₂⟩ := lift y₀ hy₀
      exact ⟨c, u, e₂.trans_ne ne, e₂ ▸ mem' _ hy₀,
        hj (by rw [hψ, map_mul, j.commutes, e₁, e, smul_eq_algebraMap_mul])⟩
    obtain ⟨α, u, hu, hu', hEvalA⟩ := split a ha
    obtain ⟨β, v, hv2, hv', ev⟩ := split b hb
    have hβ : algebraMap k K β ≠ 0 := left_ne_zero_of_mul (ev.symm.trans_ne hb)
    have key : v.1 * h.1 = algebraMap k K (α / β) * u := by
      have := (inv v hv2).1
      rw [hab, hEvalA, ev, map_div₀]
      field_simp
    have hc : α / β ∈ O := by
      rw [← const, ← mul_div_cancel_right₀ (algebraMap k K (α / β)) (inv u hu).1, ← key, div_eq_mul_inv]
      exact mul_mem (mul_mem v.2 h.2) (inv u hu).2
    refine ⟨red v, hv', hv2, ?_⟩
    rw [← map_mul, show v * h = ⟨_, (const _).2 hc⟩ * u from Subtype.ext key, map_mul, hRedConst ⟨_, hc⟩]
    exact mul_mem (Subalgebra.algebraMap_mem _ _) hu'
  obtain ⟨φ, hφ, hφ'⟩ := lift (D.f (2 * g)) (Algebra.subset_adjoin ⟨_, rfl⟩)
  have hValid := (s.hMinimalVectors _ g _).2 _ valid' rfl
  refine ⟨V, ResidueField O, L, inferInstance, inferInstance, inferInstance, red.codRestrict L fun h => ⟨h, rfl⟩, φ,
    fun a => (const a).trans (hO a), fun ⟨_, h, e⟩ => ⟨h, Subtype.ext e⟩, Set.ext fun x => ⟨?_, ?_⟩,
    (riemann_roch_genus_realization _ L g L.val _ ⟨hValid.1, hValid.2.1⟩ closed exists_generic_point_field).1, fun ⟨c, e⟩ => ?_,
    (finrank_adjoin_eq_twice_genus s hg valid' exists_generic_point_field (φ := ⟨_, φ, rfl⟩) hφ').trans (finrank_adjoin_eq_twice_genus s hg valid hFractions hφ).symm⟩
  · rintro ⟨⟨_, h⟩, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, Subtype.ext (hRedConst ⟨a, (const a).1 h⟩).symm⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨c, rfl⟩ := residue_surjective c
    exact ⟨_, ⟨_, rfl⟩, Subtype.ext (hRedConst c)⟩
  · have e' : algebraMap _ _ c = (D.map (residue O)).f (2 * g) := (congrArg Subtype.val e).trans hφ'
    have one := ((s.hReduce _ g _ valid').2.1 _ le_rfl).1
    rw [← e', algebraMap_eq_single_zero, HahnSeries.coeff_single_of_ne (by omega)] at one
    exact zero_ne_one one

theorem pointed_curve_realization_of_field (cells : CellDecomposition) (centeredComb : ReductionValuationExists) (riemann_roch_genus_realization : RiemannRochGenusRealization) : PointedCurveFieldRealization := by
  intro F _ _ g A hg hA
  have s := cells.order_zero_constant_coeff
  obtain ⟨C, Φ, hC, -, -, discr, -, hΦ, good⟩ := cells.hModelReduction F g A hg hA
  letI := intermediateFieldAlgebra (adjoin F (A : Set F⸨X⸩))
  have hFractions : IsFractionFieldExpansion (adjoin F (A : Set F⸨X⸩)).val A := by
    refine ⟨fun y hy => ⟨⟨y, subset_adjoin _ _ hy⟩, rfl⟩, fun f => ?_⟩
    obtain ⟨a, ha, b, hb, e⟩ := mem_adjoin_iff_div.1 f.2
    rw [Algebra.adjoin_eq] at ha hb
    change ∃ c ∈ A, c ≠ 0 ∧ c * f.1 ∈ A
    by_cases h : b = 0
    · exact ⟨1, one_mem _, one_ne_zero, by simp [e, h]⟩
    · exact ⟨b, hb, h, by rwa [e, mul_div_cancel₀ _ h]⟩
  have closed : IsIntegrallyClosed A := by
    have h := is_integrally_closed_of_map s.hReduce _ hC ((discr _ (algebraMap F (AlgebraicClosure F))).1 ⟨(), by simp⟩)
    rw [← hΦ] at h
    exact .of_equiv (Φ.subalgebraMap A).symm.toRingEquiv
  obtain ⟨hSpec, order, regular⟩ := riemann_roch_genus_realization F _ g _ A hA.2 closed hFractions
  refine ⟨_, inferInstance, inferInstance, _, hSpec, order, regular, fun w hw => ?_⟩
  obtain ⟨O, D, μ, Ψ, hO, hD, discriminant_estimate_holds, iso⟩ := good w hw
  let τ : O →+* valuationSubringAtPrime F w.maximalIdeal :=
    O.subtype.codRestrict _ fun a => (mem_valuation_subring_iff_place_le_one w _).2 ((hO _).1 a.2)
  have valid := ((s.hReduce O g D hD).2.2.2.2.2.1 _ τ).1
  haveI := finite_residue_field2 w
  let κ := ResidueField (valuationSubringAtPrime F w.maximalIdeal)
  refine good_genus_reduction_of_closed_residue s centeredComb riemann_roch_genus_realization hg _ (mem_valuation_subring_iff_place_le_one w) valid (is_integrally_closed_of_map s.hReduce
    (algebraMap κ (AlgebraicClosure κ)) ((s.hReduce _ g _ valid).2.2.2.2.2.1 _ _).1
      ((discriminant_estimate_holds _ (((algebraMap κ (AlgebraicClosure κ)).comp (residue _)).comp τ)).1
        ⟨(), (map_one _).trans_ne one_ne_zero⟩)) (j := (Φ.trans Ψ).toAlgHom.comp (adjoin F (A : Set F⸨X⸩)).val) ?_
  have ring : ((D.map τ).map (valuationSubringAtPrime F w.maximalIdeal).subtype).ring =
      A.map (Φ.trans Ψ).toAlgHom := by
    refine iso.2.symm.trans ?_
    rw [← hΦ, Subalgebra.map_map]
    rfl
  rw [ring]
  refine ⟨?_, fun f => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨⟨y, subset_adjoin _ _ hy⟩, rfl⟩
  · obtain ⟨c, hc, hc0, hcf⟩ := hFractions.2 f
    exact ⟨_, ⟨c, hc, rfl⟩, (map_ne_zero _).2 hc0, _, hcf, map_mul _ _ _⟩

end ArithmeticCore.MilnorWood2.Field.PoleBoundedDimension
