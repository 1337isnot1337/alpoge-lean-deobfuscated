/- Reading edition
Constructs base change of top exterior differentials and proves the multiplier ideal of a
form is nonzero, using denominators, integrality over valuation rings and theta-chart
covers.
-/

module
public import P.AbelianHeights.H.HeightProofStatementsAndReductions

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Neron2

open NumberField IsDedekindDomain

namespace formNonzeroAssembly

variable {g : ℕ}

section Transport

variable (L K L' K' : Type) [Field L] [Field K] [Field L'] [Field K'] [Algebra L K]
  [Algebra L L'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private def kaehlerAlternatingMap : Ω[K⁄L] [⋀^Fin g]→ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  AlternatingMap.compLinearMap
    { (exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K with
      map_eq_zero_of_eq' := fun v _ _ h hij =>
        (exteriorPower.ιMulti K' g).map_eq_zero_of_eq v h hij }
    (KaehlerDifferential.map L L' K K')

private def exteriorPowerBaseChange2 : ⋀[K]^g Ω[K⁄L] →ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  exteriorPower.alternatingMapLinearEquiv (kaehlerAlternatingMap L K L' K')

private lemma exteriorPowerBaseChange_iMulti (v : Fin g → Ω[K⁄L]) :
    exteriorPowerBaseChange2 L K L' K' (exteriorPower.ιMulti K g v) =
      exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.map L L' K K' (v i)) := by
  simp only [exteriorPowerBaseChange2, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private lemma exteriorPowerBaseChange_smul (k : K) (x : ⋀[K]^g Ω[K⁄L]) :
    exteriorPowerBaseChange2 L K L' K' (k • x) = algebraMap K K' k • exteriorPowerBaseChange2 L K L' K' x := by
  rw [map_smul, algebraMap_smul]

end Transport

private lemma exists_integral_multiple4 {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] {x : K} (hx : IsAlgebraic L x) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ ((algebraMap L K).comp (algebraMap (𝓞 L) L)).IsIntegralElem
      (algebraMap L K (algebraMap (𝓞 L) L d) * x) := by
  let _ : Algebra (𝓞 L) K := ((algebraMap L K).comp (algebraMap (𝓞 L) L)).toAlgebra
  have : IsScalarTower (𝓞 L) L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨⟨d, hd⟩, hint⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors (𝓞 L)) x
      hx.isIntegral
  refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
  rw [Submonoid.smul_def, Algebra.smul_def] at hint
  exact hint

private lemma exists_denominator_mul_mem_adjoin {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] (S : Subring K)
    (hO : ∀ d : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L d) ∈ S) {s : Set K}
    (hs : ∀ x ∈ s, ∃ d : 𝓞 L, d ≠ 0 ∧ algebraMap L K (algebraMap (𝓞 L) L d) * x ∈ S)
    {x : K} (hx : x ∈ Algebra.adjoin L s) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ algebraMap L K (algebraMap (𝓞 L) L d) * x ∈ S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap r =>
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) r
    have hq' : algebraMap (𝓞 L) L q ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
    refine ⟨q, nonZeroDivisors.ne_zero hq, ?_⟩
    rw [← map_mul, mul_div_cancel₀ _ hq']
    exact hO p
  | add x y _ _ hx hy =>
    obtain ⟨d₁, h₁, m₁⟩ := hx
    obtain ⟨d₂, h₂, m₂⟩ := hy
    refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, ?_⟩
    have e : algebraMap L K (algebraMap (𝓞 L) L (d₁ * d₂)) * (x + y) =
        algebraMap L K (algebraMap (𝓞 L) L d₂) * (algebraMap L K (algebraMap (𝓞 L) L d₁) * x) +
          algebraMap L K (algebraMap (𝓞 L) L d₁) *
            (algebraMap L K (algebraMap (𝓞 L) L d₂) * y) := by
      simp only [map_mul]; ring
    rw [e]
    exact add_mem (mul_mem (hO d₂) m₁) (mul_mem (hO d₁) m₂)
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, h₁, m₁⟩ := hx
    obtain ⟨d₂, h₂, m₂⟩ := hy
    refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, ?_⟩
    have e : algebraMap L K (algebraMap (𝓞 L) L (d₁ * d₂)) * (x * y) =
        (algebraMap L K (algebraMap (𝓞 L) L d₁) * x) *
          (algebraMap L K (algebraMap (𝓞 L) L d₂) * y) := by
      simp only [map_mul]; ring
    rw [e]
    exact mul_mem m₁ m₂

private lemma mem_of_isIntegral_over_ringOfIntegers {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (O : ValuationSubring K) (hO : ∀ a : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L a) ∈ O) {x : K}
    (hx : ((algebraMap L K).comp (algebraMap (𝓞 L) L)).IsIntegralElem x) : x ∈ O := by
  let φ : 𝓞 L →+* O := ((algebraMap L K).comp (algebraMap (𝓞 L) L)).codRestrict O.toSubring hO
  obtain ⟨p, hp, hpx⟩ := hx
  have hint : IsIntegral O x := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpx
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hy]
  exact y.2

private lemma formIdealNonzero_of_cover {L K ι : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : ImportedTopFormModel L K g) (c : L) (hc : c ≠ 0) (S : ι → Subring K)
    (hcover : ∀ O : ValuationSubring K, (∀ a : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L a) ∈ O) →
      ∃ k, S k ≤ O.toSubring)
    (hSpanTop7 : ∀ k, RegularOn2 L (S k : Set K) (algebraMap L K c • m.formIn2 L K)) :
    formIdealNonzero m := by
  refine ⟨L, inferInstance, inferInstance, RingHom.id L, ?_⟩
  intro L' K' _ _ _ _ _ b hb
  obtain ⟨hsq, -, -⟩ := hb
  have hAlgebraMapEq : ∀ x : L, algebraMap K K' (algebraMap L K x) = algebraMap L' K' (b x) :=
    fun x => RingHom.congr_fun hsq x
  letI : Algebra L L' := b.toAlgebra
  letI : Algebra L K' := ((algebraMap K K').comp (algebraMap L K)).toAlgebra
  haveI : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => hAlgebraMapEq x
  refine ⟨b c, ?_, (map_ne_zero b).2 hc⟩
  simp only [smoothMultipliers2, Set.mem_setOf_eq]
  intro O hO hR
  let V : ValuationSubring K' := { O.toSubring with mem_or_inv_mem' := hO.1 }
  have hV : ∀ a : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L a) ∈ V.comap (algebraMap K K') := by
    intro a
    rw [ValuationSubring.mem_comap, hAlgebraMapEq]
    exact hR (RingOfIntegers.mapRingHom b a)
  obtain ⟨k, hk⟩ := hcover _ hV
  obtain ⟨N, a, f, haf, hω⟩ := hSpanTop7 k
  have h1 : exteriorPowerBaseChange2 L K L' K' (m.formIn2 L K) = m.formIn2 L' K' := by
    rw [ImportedTopFormModel.formIn2, ImportedTopFormModel.formIn2, exteriorPowerBaseChange_smul, exteriorPowerBaseChange_iMulti]
    simp only [KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply]
  have h2 := congrArg (exteriorPowerBaseChange2 L K L' K') hω
  rw [exteriorPowerBaseChange_smul, h1, map_sum, hAlgebraMapEq] at h2
  unfold RegularOn2
  refine ⟨N, fun j => algebraMap K K' (a j), fun j i => algebraMap K K' (f j i),
    fun j => ⟨?_, fun i => ?_⟩, ?_⟩
  · exact ValuationSubring.mem_comap.1 (hk (haf j).1)
  · exact ValuationSubring.mem_comap.1 (hk ((haf j).2 i))
  · rw [h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [exteriorPowerBaseChange_smul, exteriorPowerBaseChange_iMulti]
    simp only [KaehlerDifferential.map_D]

private lemma formIdealNonzero_of_thetaCharts {M : ℕ} (hM : 0 < M) {L F : Type} [Field L] [NumberField L] [Field F]
    [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F)
    (m : ImportedTopFormModel L (thetaFunctionField hM ρ) g)
    (hcov : ∀ O : ValuationSubring (thetaFunctionField hM ρ), ∃ b, ∀ c,
      thetaRatio2 hM ρ c / thetaRatio2 hM ρ b ∈ O)
    (hSpanTop7 : ∀ b, ∃ (n : ℕ) (a : Fin n → thetaFunctionField hM ρ)
      (I : Fin n → Fin g → ThetaCharacteristic g M), (∀ j, a j ∈ chartRing hM ρ b) ∧
        m.formIn2 L (thetaFunctionField hM ρ) = ∑ j, a j • chartDifferentialWedge hM ρ b (I j)) :
    formIdealNonzero m := by
  choose n a I ha hScaledEq2 using hSpanTop7
  have hsub : ∀ b, (Set.range fun c => thetaRatio2 hM ρ c / thetaRatio2 hM ρ b) ⊆
      (integralChartRing hM ρ b : Set (thetaFunctionField hM ρ)) :=
    fun b => Set.subset_union_right.trans Subring.subset_closure
  have hint : ∀ b (d : 𝓞 L), algebraMap L (thetaFunctionField hM ρ) (algebraMap (𝓞 L) L d) ∈
      integralChartRing hM ρ b :=
    fun b d => Subring.subset_closure (Or.inl (RingHom.isIntegralElem_map _))
  have hgen : ∀ b, ∀ x ∈ ({k | IsAlgebraic L k} ∪
      Set.range fun c => thetaRatio2 hM ρ c / thetaRatio2 hM ρ b),
      ∃ d : 𝓞 L, d ≠ 0 ∧
        algebraMap L (thetaFunctionField hM ρ) (algebraMap (𝓞 L) L d) * x ∈
          integralChartRing hM ρ b := by
    rintro b x (hx | hx)
    · obtain ⟨d, hd, hdx⟩ := exists_integral_multiple4 hx
      exact ⟨d, hd, Subring.subset_closure (Or.inl hdx)⟩
    · exact ⟨1, one_ne_zero, by simpa using hsub b hx⟩
  choose d hDeriv27 hdmem using fun p : (Σ b, Fin (n b)) =>
    exists_denominator_mul_mem_adjoin (integralChartRing hM ρ p.1) (hint p.1) (hgen p.1)
      (ha p.1 p.2)
  have hD : algebraMap (𝓞 L) L (∏ p, d p) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2
      (Finset.prod_ne_zero_iff.2 fun p _ => hDeriv27 p)
  have hProdEq : ∀ b j, algebraMap L (thetaFunctionField hM ρ) (algebraMap (𝓞 L) L (∏ p, d p)) *
      a b j ∈ integralChartRing hM ρ b := by
    intro b j
    rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ ⟨b, j⟩), map_mul, map_mul,
      mul_comm (algebraMap L _ (algebraMap (𝓞 L) L (d ⟨b, j⟩))), mul_assoc]
    exact mul_mem (hint b _) (hdmem ⟨b, j⟩)
  refine formIdealNonzero_of_cover m _ hD (integralChartRing hM ρ) ?_ ?_
  · intro O hO
    obtain ⟨b, hb⟩ := hcov O
    refine ⟨b, Subring.closure_le.2 (Set.union_subset (fun x hx => mem_of_isIntegral_over_ringOfIntegers O hO hx) ?_)⟩
    rintro _ ⟨c, rfl⟩
    exact hb c
  · intro b
    unfold RegularOn2
    refine ⟨n b, fun j => algebraMap L _ (algebraMap (𝓞 L) L (∏ p, d p)) * a b j,
      fun j k => thetaRatio2 hM ρ (I b j k) / thetaRatio2 hM ρ b,
      fun j => ⟨hProdEq b j, fun k => hsub b ⟨I b j k, rfl⟩⟩, ?_⟩
    rw [hScaledEq2 b, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [chartDifferentialWedge, smul_smul]

end formNonzeroAssembly

open formNonzeroAssembly in
public theorem form_nonzero_assembly : formNonzeroAssembly := by
  unfold formNonzeroAssembly
  intro hPeriod hSpan3 hLevel hCompat28 hBase hThreshold
  unfold formIdealNonzeroUniform uniformHeightStatement2
  intro n K _ A hpp S hSpan2 m hm
  obtain ⟨σ, Ω, hOmegaPos, hCard⟩ := hpp
  obtain ⟨M₀, hM2, hSpanM⟩ := hSpan3 A.dim
  have hM : 0 < 8 * M₀ := by omega
  have hEightDvd : 8 ∣ 8 * M₀ := dvd_mul_right 8 M₀
  obtain ⟨D, -, hL⟩ := hLevel (8 * M₀) hM hEightDvd A.dim (Module.finrank ℚ K)
  obtain ⟨L, _, _, _, j, i, y, -, -, hi, hy, -, hSum, -⟩ := hL K A σ Ω S rfl rfl hOmegaPos hCard hSpan2
  obtain ⟨F, _, _, ρ, φ, hcone, hcomp⟩ :=
    hCompat28 (8 * M₀) hM hEightDvd K A σ Ω hOmegaPos hCard L j i y hi hy hSum
  obtain ⟨m', hCoord, hcoeff, hCoeffRel⟩ :=
    hBase A.dim K L A.functionField2 (thetaFunctionField hM ρ) φ hcomp m
  refine (hThreshold A.dim K L A.functionField2 (thetaFunctionField hM ρ) φ m m' hcomp hCoord hcoeff
    hCoeffRel).1.1 ?_
  have hm' : m'.Regular2 := by
    intro s
    rw [hCoeffRel s]
    exact hm _
  exact formIdealNonzero_of_thetaCharts hM ρ m' (hPeriod A.dim (8 * M₀) hM Ω hOmegaPos L i F ρ hcone)
    (hSpanM (8 * M₀) hM (dvd_mul_left M₀ 8) Ω hOmegaPos L i y hy F ρ hcone m' hm')

end ArithmeticCore.AbelianHeights2.Neron2
