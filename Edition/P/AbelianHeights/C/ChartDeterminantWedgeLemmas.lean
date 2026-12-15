/- Reading edition
Proves wedge identities for Kähler differentials. Integral linear combinations change a
top wedge by an integral factor, and regular forms are integral multiples of a coordinate
wedge. Compositum base change yields a differential basis, and affine rescaling multiplies
the wedge by rᵍ.
-/

module
public import P.AbelianHeights.T.ThetaChartPlaceStatements
public import P.AbelianHeights.D.DifferentialFormIntegrality
public import P.AbelianHeights.P.PlaceOrderValuationLemmas
public import P.AbelianHeights.P.PlaceOrdersInComposita

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2.thetaFormIdealBound.SmoothMultiplierValuationBound
open NumberField IsDedekindDomain Module KaehlerDifferential DifferentialFormIntegrality
open scoped Nat

section Approximation3
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

theorem wedge_integral_combination_mem (O : Subring K) (v : Fin n → V) (α : Fin n → Fin n → K)
    (hα : ∀ i k, α i k ∈ O) : ∃ F ∈ O,
    exteriorPower.ιMulti K n (fun i => ∑ k, α i k • v k) = F • exteriorPower.ιMulti K n v := by
  classical
  have hsum := (exteriorPower.ιMulti K n (M := V)).toMultilinearMap.map_sum (fun i k => α i k • v k)
  simp only [AlternatingMap.coe_multilinearMap] at hsum
  have key : ∀ s : Fin n → Fin n, ∃ F ∈ O,
      exteriorPower.ιMulti K n (fun i => α i (s i) • v (s i)) = F • exteriorPower.ιMulti K n v := by
    intro s
    rw [AlternatingMap.map_smul_univ]
    by_cases hs : Function.Injective s
    · let σ : Equiv.Perm (Fin n) := Equiv.ofBijective s (Finite.injective_iff_bijective.1 hs)
      have hCompEq : (fun i => v (s i)) = v ∘ σ := rfl
      refine ⟨(∏ i, α i (s i)) * ((Equiv.Perm.sign σ : ℤ) : K),
        O.mul_mem (O.prod_mem fun i _ => hα _ _) (intCast_mem O _), ?_⟩
      rw [hCompEq, AlternatingMap.map_perm, Units.smul_def, ← Int.cast_smul_eq_zsmul K, smul_smul]
    · have hNotInj : ¬Function.Injective (fun i => v (s i)) := fun h => hs h.of_comp
      exact ⟨0, O.zero_mem, by
        rw [AlternatingMap.map_eq_zero_of_not_injective _ _ hNotInj, smul_zero, zero_smul]⟩
  choose F hF heq using key
  exact ⟨∑ s, F s, O.sum_mem fun s _ => hF s, by
    rw [hsum, Finset.sum_smul]; exact Finset.sum_congr rfl fun s _ => heq s⟩

end Approximation3

theorem regular_form_eq_mul_wedge {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}
    (O : Subring K) (T : Fin g → K)
    (hSpanTop7 : ∀ f ∈ O, ∃ a : Fin g → K, (∀ i, a i ∈ O) ∧ D L K f = ∑ i, a i • D L K (T i))
    (ω : ⋀[K]^g Ω[K⁄L]) (h : RegularOn2 L (O : Set K) ω) :
    ∃ F ∈ O, ω = F • exteriorPower.ιMulti K g (fun i => D L K (T i)) := by
  obtain ⟨n, a, f, hmem, rfl⟩ := h
  have key : ∀ j, ∃ F ∈ O, exteriorPower.ιMulti K g (fun i => D L K (f j i)) =
      F • exteriorPower.ιMulti K g (fun i => D L K (T i)) := by
    intro j
    choose α hα hD using fun i => hSpanTop7 (f j i) ((hmem j).2 i)
    obtain ⟨F, hF, hRegular⟩ := wedge_integral_combination_mem O (fun i => D L K (T i)) α hα
    refine ⟨F, hF, ?_⟩
    rw [← hRegular]
    congr 1
    funext i
    exact hD i
  choose F hF heq using key
  refine ⟨∑ j, a j * F j, O.sum_mem fun j _ => O.mul_mem (hmem j).1 (hF j), ?_⟩
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => by rw [heq j, smul_smul]

section ValuationExtension8
variable {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K']
  [Algebra K K']

theorem compositum_adjoin_range_eq_top (j : L →+* L')
    (hj : IsCompositum2 j (algebraMap L K) (algebraMap L' K') (algebraMap K K')) :
    IntermediateField.adjoin L' (Set.range (algebraMap K K')) = ⊤ := by
  set A := IntermediateField.adjoin L' (Set.range (algebraMap K K'))
  have hsub : Subfield.closure (Set.range (algebraMap L' K') ∪ Set.range (algebraMap K K')) ≤
      A.toSubfield := by
    refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨l, rfl⟩
      exact A.algebraMap_mem l
    · rintro _ ⟨x, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩
  rw [hj.2.2] at hsub
  exact eq_top_iff.mpr fun z _ => hsub (Subfield.mem_top z)

theorem coord_differentials_basis_of_compositum [NumberField L] [NumberField L'] {g : ℕ}
    (m₀ : ImportedTopFormModel L K g) (j : L →+* L')
    (hj : IsCompositum2 j (algebraMap L K) (algebraMap L' K') (algebraMap K K'))
    (halg : ∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) :
    ∃ B : Basis (Fin g) K' Ω[K'⁄L'], ∀ i, B i = D L' K' (algebraMap K K' (m₀.coord i : K)) := by
  letI : Algebra L L' := j.toAlgebra
  letI : Algebra L K' := ((algebraMap K K').comp (algebraMap L K)).toAlgebra
  haveI : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => RingHom.congr_fun hj.1 x
  haveI : FiniteDimensional L L' := FiniteDimensional.right ℚ L L'
  have htop := compositum_adjoin_range_eq_top j hj
  have hAlg := PlaceOrderCompositum.isField_tensor_of_closed (K := L) (E := K) (F := L')
    fun x hx => halg x hx.isAlgebraic
  have hinj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
      (IsScalarTower.toAlgHom L L' K')) :=
    PlaceOrderCompositum.ring_hom_injective_of_is_field hAlg (Algebra.TensorProduct.productMap _ _).toRingHom
  have hx := isTranscendenceBasis_base_change (fun i => (m₀.coord i : K)) m₀.isTranscendenceBasis
    hinj htop
  exact exists_kaehler_basis_of_trdeg _ hx.1
    (isAlgebraic_compositum (fun i => (m₀.coord i : K)) m₀.isTranscendenceBasis.isAlgebraic_field
      htop)

end ValuationExtension8

theorem wedge_D_affine_rescale {L' K' : Type} [Field L'] [Field K'] [Algebra L' K'] {g : ℕ}
    (u : Fin g → K') (u₀ : Fin g → L') (r : ℕ) (hr : (r : K') ≠ 0 ∨ g = 0) :
    exteriorPower.ιMulti K' g (fun i => D L' K' (u i)) = ((r : K') ^ g) •
      exteriorPower.ιMulti K' g (fun i => D L' K' ((u i - algebraMap L' K' (u₀ i)) / r)) := by
  rcases hr with hr | rfl
  · have hinv : ((r : K'))⁻¹ = algebraMap L' K' ((r : L'))⁻¹ := by rw [map_inv₀, map_natCast]
    have hT : (fun i => D L' K' (u i)) =
        fun i => (r : K') • D L' K' ((u i - algebraMap L' K' (u₀ i)) / r) := by
      funext i
      rw [div_eq_mul_inv, hinv, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, zero_add,
        map_sub, Derivation.map_algebraMap, sub_zero, smul_smul, ← hinv, mul_inv_cancel₀ hr,
        one_smul]
    rw [hT, AlternatingMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [pow_zero, one_smul]
    congr 1
    funext i
    exact i.elim0

theorem chart_energy_determinant_bound : thetaFormIdealBound.SmoothMultiplierValuationBound := by
  intro hFormTransfer g M hM L _ _ y F _ _ ρ m m₀ a N₁ δ hy hInt hCorrelation halg L' K' _ _ _ _ _ j hj w'
    ⟨basisElems, u₀, r, O, hdvd, haLe, hx0, hIntegral15, hChart14⟩ c hc
  letI : Algebra L L' := j.toAlgebra
  letI : Algebra L K' :=
    ((algebraMap (thetaFunctionField hM ρ) K').comp (algebraMap L (thetaFunctionField hM ρ))).toAlgebra
  haveI : IsScalarTower L (thetaFunctionField hM ρ) K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => RingHom.congr_fun hj.1 x
  haveI : CharZero K' := charZero_of_injective_algebraMap (algebraMap L' K').injective
  have hAlgebraMapEq : ∀ x : L, algebraMap L K' x = algebraMap L' K' (j x) := fun x => RingHom.congr_fun hj.1 x
  obtain ⟨B, hB⟩ := coord_differentials_basis_of_compositum m₀ j hj halg
  have he : exteriorPower.ιMulti K' g B ≠ 0 := exterior_power_basis_ne_zero B
  set κ := algebraMap (thetaFunctionField hM ρ) K' (m₀.coeff : thetaFunctionField hM ρ) with hKappaDef
  have hκ : κ ≠ 0 := by
    rw [hKappaDef]
    refine (map_ne_zero_iff _ (algebraMap (thetaFunctionField hM ρ) K').injective).2 ?_
    intro h
    exact m₀.coeff_ne_zero (by simpa using h)
  have hFormEq : m₀.formIn2 L' K' = κ • exteriorPower.ιMulti K' g B := by
    rw [ImportedTopFormModel.formIn2]
    congr 2
    funext i
    exact (hB i).symm
  have hFormNeZero : m₀.formIn2 L' K' ≠ 0 := by
    rw [hFormEq]
    exact smul_ne_zero hκ he
  set u : Fin g → K' := fun i => linearThetaCombination hM ρ (basisElems i.succ) / linearThetaCombination hM ρ (basisElems 0)
    with huDef
  set T : Fin g → K' := fun i => (u i - algebraMap L' K' (u₀ i)) / r with hTDef2
  have hr : (r : K') ≠ 0 ∨ g = 0 := by
    rcases Nat.eq_zero_or_pos g with hg | hg
    · exact Or.inr hg
    · refine Or.inl (Nat.cast_ne_zero.2 ?_)
      rintro rfl
      rw [zero_pow hg.ne'] at hdvd
      exact pow_ne_zero _ (Nat.factorial_ne_zero δ) (zero_dvd_iff.1 hdvd)
  have hUnit := wedge_D_affine_rescale u u₀ r hr
  set τ := B.det fun i => D L' K' (T i) with hTau4
  have hWedgeEq : exteriorPower.ιMulti K' g (fun i => D L' K' (T i)) = τ • exteriorPower.ιMulti K' g B :=
    iotaMulti_eq_det_smul B _
  have hreg : RegularOn2 L' (O : Set K') (algebraMap L' K' c • m.formIn2 L' K') :=
    hc O hChart14.smooth fun x => O.algebraMap_mem x
  obtain ⟨restIndex, hFc, hRestSpec⟩ := regular_form_eq_mul_wedge O.toSubring T hChart14.span _ hreg
  have hTransferAt := hFormTransfer g L (thetaFunctionField hM ρ) m m₀ a L' K' hCorrelation
  have hCoeffEq : algebraMap L' K' c * algebraMap L' K' (j a) * κ = restIndex * τ := by
    apply smul_left_injective K' he
    simp only
    rw [hTransferAt, hFormEq, hWedgeEq, smul_smul, smul_smul, hAlgebraMapEq] at hRestSpec
    rw [smul_smul] at hRestSpec
    rw [← hRestSpec, mul_assoc]
  have hy' : (fun b => j (y b)) ≠ 0 := by
    intro h
    apply hy
    funext b
    exact j.injective (by simpa using congrFun h b)
  obtain ⟨b, hyb, -, hNorm⟩ := exists_max_coord_at_place w' (fun b => j (y b)) hy'
  have hjyNeZero : j (y b) ≠ 0 := hyb
  have hyNeZero : y b ≠ 0 := fun h => hjyNeZero (by simp [h])
  set Y := algebraMap L' K' (j (y b)) with hY6
  have hY : Y ≠ 0 := (map_ne_zero_iff _ (algebraMap L' K').injective).2 hyb
  set β := (r : K') ^ g * τ / (Y ^ 2 * κ) with hBeta7
  have hβ : exteriorPower.ιMulti K' g (fun i => D L' K' (u i)) =
      β • (algebraMap L K' (y b ^ 2) • m₀.formIn2 L' K') := by
    rw [hUnit, hWedgeEq, hFormEq, smul_smul, smul_smul, smul_smul, hAlgebraMapEq, map_pow, map_pow]
    congr 1
    rw [hBeta7, ← hY6]
    field_simp
  have hI := hInt L' K' b basisElems β hyNeZero hx0 hFormNeZero hβ
  let valuationRing3 : ValuationSubring K' := { O.toSubring with mem_or_inv_mem' := hChart14.smooth.1 }
  have hcst : ∀ e : L', w'.valuation L' e ≤ 1 → algebraMap L' K' e ∈ valuationRing3 :=
    fun e he => (hChart14.above e).2 he
  have hScaledMem : (N₁ : K') * β ∈ valuationRing3 := by
    refine mem_of_isIntegral_adjoin2 valuationRing3 _ ?_ _ hI
    rintro t ((((⟨e, rfl⟩ | ⟨elem4, rfl⟩) | ⟨c', rfl⟩) | ⟨c', rfl⟩))
    · exact hcst _ (w'.valuation_le_one ⟨(e : L'), e.2⟩)
    · exact hcst _ (haLe _ _)
    · show algebraMap L K' (y c' / y b) ∈ valuationRing3
      rw [hAlgebraMapEq, map_div₀]
      exact hcst _ (by simpa using hNorm c')
    · exact hIntegral15 c'
  have hz : algebraMap L' K' (c * j a * ((N₁ * r ^ g : ℕ) : L') / j (y b) ^ 2) =
      restIndex * ((N₁ : K') * β) := by
    rw [hBeta7]
    simp only [map_div₀, map_mul, map_pow, map_natCast, Nat.cast_mul, Nat.cast_pow, ← hY6]
    field_simp
    linear_combination ((N₁ : K') * (r : K') ^ g) * hCoeffEq
  have hValLeOne : w'.valuation L' (c * j a * ((N₁ * r ^ g : ℕ) : L') / j (y b) ^ 2) ≤ 1 :=
    (hChart14.above _).1 (hz ▸ O.mul_mem hFc hScaledMem)
  obtain ⟨q, hq⟩ := hdvd
  have hqValLeOne : w'.valuation L' (q : L') ≤ 1 := by simpa using w'.valuation_le_one (q : 𝓞 L')
  refine ⟨b, ?_⟩
  have hsplit : c * j (a * ((N₁ * δ ! ^ (6 * g) : ℕ) : L)) =
      (c * j a * ((N₁ * r ^ g : ℕ) : L') / j (y b) ^ 2) * (q : L') * j (y b) ^ 2 := by
    rw [hq]
    simp only [map_mul, map_pow, map_natCast, Nat.cast_mul, Nat.cast_pow]
    field_simp <;> ring
  rw [hsplit, map_mul, map_mul]
  calc _ ≤ 1 * 1 * w'.valuation L' (j (y b)) ^ 2 := by
        rw [map_pow]; exact mul_le_mul' (mul_le_mul' hValLeOne hqValLeOne) le_rfl
    _ = _ := by rw [one_mul, one_mul]

end ArithmeticCore.AbelianHeights2.Neron2.thetaFormIdealBound.SmoothMultiplierValuationBound
