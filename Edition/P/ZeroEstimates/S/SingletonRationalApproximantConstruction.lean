/- Reading edition
Constructs a rational approximant family from singleton approximation hypotheses and
enlarges its modular tolerance using residue approximations and an explicit error
correction.
-/

module
public import P.ZeroEstimates.P.ProfileCertificateDropAndExtraction
public import P.ZeroEstimates.B.BalancedSplittingIntoResiduesAndQuotients
public import P.ZeroEstimates.E.EntropyBoundsForPartitionPerturbations
public import P.ZeroEstimates.R.ResidueConeCombinationLaws
public import P.ZeroEstimates.C.ConeCombinationMomentAndDistanceLaws
public import P.ZeroEstimates.R.RationalApproximantFamilyStability
import P.PrimeCoordinates.W.WeightedSupportSystemOrthogonality
import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates
import P.PrimeCoordinates.F.ForwardGridAndOrbitApproximation
import P.PrimeCoordinates.B.BoundedFiltrationNormEstimates
import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

attribute [-instance] EffectiveMixedShimuraModelForm.instNeZeroNatHPowValPrime_p

private theorem nondegenerate_unit_family4 {Γ : Type} [Fintype Γ] {E : SampleDomain → Γ} (h : Uniform2 E) : Uniform2 fun o (_ : Unit) => E o := by
  have h' := Locality.nondegenerate_comp_equiv h (Equiv.funUnique Unit Γ).symm
  convert h' using 1
  funext o u
  rfl

private theorem bounds_unit_of_approximate_reduction {m : ℕ} [NeZero m] {τ : ℝ} {E : SampleDomain → ZMod m} {V : SampleDomain → ℤ} (h : IsApproximateReduction τ E V) :
    Bounds5 τ (fun _ : Unit => E) (fun _ => V) :=
  ⟨nondegenerate_unit_family4 h.1, fun _ => h.2⟩

private theorem Setup2.unit_family_cone_eq (w : Setup2) (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0)
    (E : Unit → SampleDomain → ZMod ((P : ℕ) ^ n)) : w.coneSum2 P n (fun _ : Unit => a) E = w.cone2 P n a (E ()) := by
  unfold Setup2.coneSum2 coneSum
  simp [Finset.univ_unique, box_zero]

private theorem mod_approx_rename_inv_of_rename {m : ℕ} [NeZero m] {τ : ℝ} {E : SampleDomain → ZMod m} {V : SampleDomain → ℤ} (hV : Loc V) (g : RenamingGroup)
    (h : IsApproximateReduction τ E (rename2 g V)) : IsApproximateReduction τ (rename2 g⁻¹ E) V := by
  refine ⟨h.1.rename2 g⁻¹, ?_⟩
  have hA : Loc fun o => E o ≠ project2 m (rename2 g V) o := by
    obtain ⟨I, hI⟩ := h.1.1
    obtain ⟨J, hDependsJ⟩ := hV.rename2 g
    refine ⟨I ∪ J, fun o o' ho => ?_⟩
    have h1 : E o = E o' := hI fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : rename2 g V o = rename2 g V o' :=
      hDependsJ fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [project2, h1, h2]
  have e : (fun o => rename2 g⁻¹ E o ≠ project2 m V o) = rename2 g⁻¹ (fun o => E o ≠ project2 m (rename2 g V) o) := by
    conv_lhs => rw [← Locality.rename_rename_inv g⁻¹ V, inv_inv]
    rfl
  rw [e, prob_rename g⁻¹ hA]
  exact h.2

private theorem Setup2.encodes_permutation_rename (w : Setup2) {ω : PrimeWeights2} {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : ∀ P ∈ ω.S, IsDecreasingProfile n a) {q : ℕ} [NeZero q] {X : SampleDomain → ZMod q} (hX : Uniform2 X) {x : w.A.M.F}
    {e τ ε : ℝ} (h : w.EncodesPermutation ω n a X x e τ ε) (g : RenamingGroup) : w.EncodesPermutation ω n a (rename2 g X) (g • x) e τ ε := by
  have hV : Loc (lift2 X) := by
    obtain ⟨I, hI⟩ := hX.1
    exact ⟨I, fun o o' ho => by
      have h' : X o = X o' := hI ho
      unfold lift2
      rw [h']⟩
  refine PrimeWeights2.ForMostGoodPrimes.mono ω h le_rfl fun P hP hQ E hE => ?_
  have h7 : 7 ≤ (P : ℕ) := ω.primeGe P hP
  have hRenamed : IsApproximateReduction τ (rename2 g⁻¹ E) (lift2 X) := mod_approx_rename_inv_of_rename hV g hE
  have hU : Uniform2 fun o (_ : Unit) => rename2 g⁻¹ E o := nondegenerate_unit_family4 hRenamed.1
  have hm := w.smul_conePoint_eq_rename P h7 (fun _ : Unit => ha P hP) g hU
  rw [w.unit_family_cone_eq, w.unit_family_cone_eq] at hm
  simp only [Locality.rename_rename_inv] at hm
  rw [reduce_smul_action, ← hm, _root_.dist_smul]
  exact hQ _ hRenamed

private theorem constant_unit_cone_sum_eq_cone (w : Setup2) (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0)
    (E : SampleDomain → ZMod ((P : ℕ) ^ n)) : w.coneSum2 P n (fun _ : Unit => a) (fun _ => E) = w.cone2 P n a E := by
  simp [Setup2.coneSum2, coneSum, box_zero]

private theorem sqrt_error_bound_mono {τ₁ τ₂ h₁ h₂ : ℝ} (hSmallTermBound : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) (hh₀ : 0 ≤ h₁) (hh : h₁ ≤ h₂) :
    hKBound6 τ₁ h₁ ≤ hKBound6 τ₂ h₂ := by
  unfold hKBound6
  apply Real.sqrt_le_sqrt
  have h1 : τ₁ ^ ((3 : ℝ) / 4) ≤ τ₂ ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow hSmallTermBound hτ (by norm_num)
  have h2 : τ₁ * h₁ ≤ τ₂ * h₂ := mul_le_mul hτ hh hh₀ (hSmallTermBound.trans hτ)
  linarith

private theorem norm_le_radius_of_isRat (w : Setup2) {y : w.A.M.F} {R B : ℝ} (hy : IsRat w.d y R B) : norm2 y ≤ R :=
  GenericFiberSampling.norm_le_of_bounded2 w.A.mass (ForwardStep.IsRat.radius_nonneg3 hy) hy.range

theorem Setup2.Has2.exit {w : Setup2} {ω : PrimeWeights2} {S G : ℝ} (hreg : GrowthScale ω S G) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : HasUniformProfileBounds ω S n fun (_ : Nat.Primes) (_ : Unit) => a) {q : ℕ} [NeZero q]
    (hq : SizeParams ω S n fun _ : Unit => q) {B e : ℝ} (hB : B ≤ G) (he₀ : 0 ≤ e) (he : e ≤ 1)
    (h : w.Has2 ω S n (fun (_ : Nat.Primes) (_ : Unit) => a) (fun _ : Unit => q) B e) :
    Nonempty (w.RationalApproximantFamily ω q n a (S ^ 3 + 1) (B + S ^ 30) (Real.sqrt (e + 1 / S) + 1 / S) (tau2 S)
      (Real.sqrt (e + 1 / S) + 1 / S)) := by
  classical
  have hS : 100 ≤ S := hreg.1
  have hSPowFiftyLeG : S ^ 50 ≤ G := hreg.2.1
  by_cases hExistsNondeg : ∃ X₀ : SampleDomain → ZMod q, Uniform2 X₀
  swap
  · have hAllDegenerate : ∀ X₀ : SampleDomain → ZMod q, ¬ Uniform2 X₀ := fun X₀ hX => hExistsNondeg ⟨X₀, hX⟩
    exact ⟨⟨fun _ => 0, fun _ E hE => absurd hE (hAllDegenerate E), fun X hX => absurd hX (hAllDegenerate X),
      fun X hX => absurd hX (hAllDegenerate X), fun X hX => absurd hX (hAllDegenerate X), fun X hX => absurd hX (hAllDegenerate X)⟩⟩
  obtain ⟨X₀, hExistsNondeg⟩ := hExistsNondeg
  have hS0 : (0 : ℝ) < S := by linarith
  have hGNonneg : 0 ≤ G := le_trans (by positivity) hSPowFiftyLeG
  have hU₀ : Uniform2 fun o (_ : Unit) => X₀ o := nondegenerate_unit_family4 hExistsNondeg
  have hat := h (fun _ => X₀) hU₀
  have ht : ShiftChainCondition ω S n (fun (_ : Nat.Primes) (_ : Unit) => a) fun _ => lift2 X₀ :=
    shift_chain_of_integer_lifts (by linarith) ha hq (X := fun _ => X₀) hU₀
  obtain ⟨y, f, hy, hyz, hFixed, hPairingSub, hfd⟩ := hat.exists_uniform_reduction_error_bound hreg ht (by linarith) (by linarith)
  set Z₀ : SampleDomain → Unit → ℤ := fun o _ => lift2 X₀ o with hCoeffZero
  set z := stabilizerProj Z₀ y with hz
  have hZFixed : Invariant2 Z₀ z := by
    exact ForwardStep.fixed_proj Z₀ y
  have hDetermined : determinedBy Z₀ X₀ := fun o o' ho => by
    funext u
    simp only [hCoeffZero, lift2, ho]
  have hfix : Invariant2 X₀ z := hZFixed.mono hDetermined
  have hDistYZLeInvS : dist y z ≤ 1 / S := hyz
  set s := Real.sqrt (e + 1 / S) with hs
  have hPosSum : 0 < e + 1 / S := by positivity
  have hs0 : 0 < s := Real.sqrt_pos.2 hPosSum
  have hss : s * s = e + 1 / S := Real.mul_self_sqrt hPosSum.le
  have hMostGood : ω.ForMostGoodPrimes s fun P => f P ≤ s := by
    unfold PrimeWeights2.ForMostGoodPrimes
    have h1 : ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * s ≤
        ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * f P :=
      Finset.sum_le_sum fun P hP => by
        have hP' := (Finset.mem_filter.1 hP).2
        exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 hP')) (ω.nonneg P)
    have h2 : ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * f P ≤ ∑ P ∈ ω.S, ω.w P * f P :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
        mul_nonneg (ω.nonneg P) (hFixed P)
    rw [← Finset.sum_mul] at h1
    have h3 : (∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P) * s ≤ s * s := by linarith
    exact le_of_mul_le_mul_right h3 hs0
  have hZApproximation : w.EncodesPermutation ω n a X₀ z (s + 1 / S) (tau2 S) (s + 1 / S) := by
    refine PrimeWeights2.ForMostGoodPrimes.mono ω hMostGood (by linarith [one_div_pos.2 hS0]) fun P hP hfP E hE => ?_
    have hd := hfd P hP (fun _ => E) (bounds_unit_of_approximate_reduction hE)
    rw [w.unit_family_cone_eq] at hd
    calc dist (w.A.restrictValue P z) (w.cone2 P n a E)
        ≤ dist (w.A.restrictValue P z) (w.A.restrictValue P y) + dist (w.A.restrictValue P y) (w.cone2 P n a E) := dist_triangle _ _ _
      _ ≤ dist z y + f P := add_le_add (lipschitz_reduce P z y) hd
      _ ≤ 1 / S + s := by rw [dist_comm]; linarith
      _ = s + 1 / S := add_comm _ _
  have hOrbitExtension := orbit_extension_eqv_and_base hExistsNondeg hfix
  refine ⟨⟨orbitExtension X₀ z, hOrbitExtension.1, fun X hX => ?_, fun X hX => hOrbitExtension.1.perm_apply_eq_of_fixes_torsion hX, fun X hX => ?_, fun X hX => ?_⟩⟩
  · obtain ⟨g, rfl⟩ := Uniform2.conj hExistsNondeg hX
    rw [orbit_extension_apply_smul hfix g, (smul_preserves_law_moment g z).2]
    exact ForwardStep.firstMoment_stabilizerProj_eq_zero Z₀ hy.mean
  · obtain ⟨g, rfl⟩ := Uniform2.conj hExistsNondeg hX
    rw [orbit_extension_apply_smul hfix g]
    refine ⟨g • y, IsRat.g w.additionLawsExistIff hy g, ?_⟩
    rw [_root_.dist_smul]
    linarith [hs0.le]
  · obtain ⟨g, rfl⟩ := Uniform2.conj hExistsNondeg hX
    rw [orbit_extension_apply_smul hfix g]
    exact w.encodes_permutation_rename (fun P hP => (ha.1 P hP).1 ()) hExistsNondeg hZApproximation g

theorem Setup2.RationalApproximantFamily.nonempty_of_increase_tolerance {w : Setup2} {ω : PrimeWeights2} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : IsDecreasingProfile n a) {ϱ : ℝ≥0} (hGammaLe10 : ∀ i μ, a i μ ≤ ϱ) {S R B e τ τ' ε : ℝ}
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) (hτ : τ ≤ τ') (hτ' : τ' ≤ 1 / 4)
    (hLiftExists3 : ∀ X : SampleDomain → ZMod q, Uniform2 X → ∀ P ∈ ω.S, ∃ E : SampleDomain → ZMod ((P : ℕ) ^ n), IsApproximateReduction τ E (lift2 X))
    (h : Nonempty (w.RationalApproximantFamily ω q n a R B e τ ε)) :
    Nonempty (w.RationalApproximantFamily ω q n a R B (e + 4 * ϱ * hKBound6 (2 * τ') S) τ' ε) := by
  obtain ⟨ζ⟩ := h
  have hNonnegBound : 0 ≤ 4 * (ϱ : ℝ) * hKBound6 (2 * τ') S := by
    unfold hKBound6
    positivity
  refine ⟨⟨ζ.Y, ζ.eqv, ζ.mean, ζ.fix,
    fun X hX => Setup2.PathApproximation.mono w (ζ.approx X hX) le_rfl le_rfl (by linarith), fun X hX => ?_⟩⟩
  have hN := ζ.names X hX
  unfold Setup2.EncodesPermutation at hN ⊢
  refine PrimeWeights2.ForMostGoodPrimes.mono ω hN le_rfl ?_
  intro P hP hQ E' hRenamed
  obtain ⟨E, hE⟩ := hLiftExists3 X hX P hP
  have d1 := hQ E hE
  have hpr := IsApproximateReduction.disagreement_le_add2 hE hRenamed
  have hp0 : 0 ≤ τ := (Locality.prob_nonneg _).trans hE.2
  have hNLogNonneg : 0 ≤ (n : ℝ) * Real.log P := by
    have : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (P.2.one_lt.le)
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
  have d2 := Setup2.dist_conePoint_le_of_prob_ne w P (a := fun _ : Unit => a) (fun _ => ha) (ϱ := (ϱ : ℝ))
    (fun _ m μ => by exact_mod_cast hGammaLe10 m μ) (nondegenerate_unit_family4 hE.1) (nondegenerate_unit_family4 hRenamed.1)
    (τ' := τ + τ') (by linarith) (by linarith) (fun _ => hpr)
  rw [constant_unit_cone_sum_eq_cone, constant_unit_cone_sum_eq_cone] at d2
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at d2
  have hk : hKBound6 (τ + τ') (n * Real.log P) ≤ hKBound6 (2 * τ') S :=
    sqrt_error_bound_mono (by linarith) (by linarith) hNLogNonneg (hn P hP)
  have hRhoNonneg : (0 : ℝ) ≤ ϱ := ϱ.2
  calc dist (w.A.restrictValue P (ζ.Y X)) (w.cone2 P n a E')
      ≤ dist (w.A.restrictValue P (ζ.Y X)) (w.cone2 P n a E) + dist (w.cone2 P n a E) (w.cone2 P n a E') :=
        dist_triangle _ _ _
    _ ≤ e + 4 * (ϱ : ℝ) * hKBound6 (2 * τ') S := by
        have : 4 * (ϱ : ℝ) * hKBound6 (τ + τ') (n * Real.log P) ≤ 4 * (ϱ : ℝ) * hKBound6 (2 * τ') S :=
          mul_le_mul_of_nonneg_left hk (by positivity)
        linarith

end ZeroEstimates
