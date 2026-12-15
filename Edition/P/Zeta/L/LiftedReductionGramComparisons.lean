/- Reading edition
Proves injectivity of the mixed-radix encoding, nondegeneracy and reduction formulas for
assembled lifts, additivity of exceptional-set bounds, and invariance of Gram pairings and
norms under equidistributed replacements.
-/

module
public import P.Zeta.L.LayeredModuliAndLifts
public import P.Zeta.N.NormBoundsForGatheredProfiles
public import P.Auxiliary.B.BoxMidpointGramIdentities
public import P.Auxiliary.M.MetricConeGramBasics
public import P.Zeta.M.MatrixLiftReductionAndNondegeneracy
public import P.ZeroEstimates.T.TriangularModularRecursion
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
public import P.Zeta.H.HeightTransferSiteEquivariance
public import P.Zeta.M.ModulusAssemblyAndReductionHelpers
public import P.Zeta.M.ModulusReductionAndBalancedLifts
public import P.Zeta.S.ScaleParameterNumericBounds
public import P.Zeta.M.ModularVectorCouplingsAndTranslations

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace Moduli
namespace LiftComparison

theorem val_add_mul_val_lt {k M N : ℕ} [NeZero k] [NeZero M] (hN : k * M = N) (a : ZMod k) (b : ZMod M) :
    a.val + k * b.val < N := by
  have h1 := ZMod.val_lt a
  have h2 := ZMod.val_lt b
  rw [← hN]
  calc a.val + k * b.val < k + k * b.val := by omega
    _ = k * (b.val + 1) := by ring
    _ ≤ k * M := Nat.mul_le_mul_left _ h2

theorem mixedRadix_inj {k M N : ℕ} [NeZero k] [NeZero M] (hN : k * M = N) {x x' : ZMod k} {y y' : ZMod M}
    (h : (((x.val + k * y.val : ℕ)) : ZMod N) = (((x'.val + k * y'.val : ℕ)) : ZMod N)) : x = x' ∧ y = y' := by
  have e := congrArg ZMod.val h
  rw [ZMod.val_cast_of_lt (val_add_mul_val_lt hN x y), ZMod.val_cast_of_lt (val_add_mul_val_lt hN x' y')] at e
  have hx := ZMod.val_lt x
  have hx' := ZMod.val_lt x'
  have hB : 0 < k := Nat.pos_of_ne_zero (NeZero.ne _)
  have hxv : x.val = x'.val := by
    have e2 := congrArg (· % k) e
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx'] at e2
    exact e2
  have hyv : y.val = y'.val := by
    have e2 := congrArg (· / k) e
    simp only [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hx', zero_add] at e2
    exact e2
  exact ⟨ZMod.val_injective _ hxv, ZMod.val_injective _ hyv⟩

theorem assembleLift_nondegenerate (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℤ) (r : ℕ)
    {multiplicity2 : ι → ℕ} [∀ i, NeZero (multiplicity2 i)] (D : ∀ i, SampleDomain → ResidueVector E.w.D (multiplicity2 i)) (H : ι → SampleDomain → ResidueVector E.w.D (E.complementModulus r))
    (hr : r ≤ ⌈E.Z ^ 5⌉₊) (hD : ∀ i, E.P ^ r ∣ multiplicity2 i) (hG : G.det = 1)
    (h : Uniform2 (fun ω => ((fun i => D i ω), (fun i => H i ω)))) : E.jointlyNondegenerate (hGApprox E G r D H) := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  let ρ : (∀ i, ResidueVector E.w.D (multiplicity2 i)) →+ (ι → ResidueVector E.w.D (E.P ^ r)) :=
    { toFun := fun d i j => ZMod.castHom (hD i) (ZMod (E.P ^ r)) (d i j)
      map_zero' := by funext i j; exact (ZMod.castHom (hD i) (ZMod (E.P ^ r))).map_zero
      map_add' := by intro a b; funext i j; exact (ZMod.castHom (hD i) (ZMod (E.P ^ r))).map_add _ _ }
  let shiftMap : (ι → ResidueVector E.w.D (E.P ^ r)) →+ (ι → ResidueVector E.w.D (E.P ^ r)) :=
    { toFun := fun v i j => ∑ l, G i l • v l j
      map_zero' := by funext i j; simp
      map_add' := by intro a b; funext i j; simp [smul_add, Finset.sum_add_distrib] }
  have hρ : Function.Surjective ρ := fun v =>
    ⟨fun i j => (ZMod.ringHom_surjective (ZMod.castHom (hD i) (ZMod (E.P ^ r))) (v i j)).choose,
      funext fun i => funext fun j =>
        (ZMod.ringHom_surjective (ZMod.castHom (hD i) (ZMod (E.P ^ r))) (v i j)).choose_spec⟩
  have hSurj : Function.Surjective shiftMap := by
    intro w
    refine ⟨fun l j => ∑ k, G.adjugate l k • w k j, ?_⟩
    funext i j
    have hAdjRow : ∀ k, (∑ l, G i l * G.adjugate l k) = (1 : Matrix ι ι ℤ) i k := fun k => by
      rw [← Matrix.mul_apply, Matrix.mul_adjugate, hG, one_smul]
    show ∑ l, G i l • ∑ k, G.adjugate l k • w k j = w i j
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, hAdjRow, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  let f := (shiftMap.comp ρ).prodMap (AddMonoidHom.id (ι → ResidueVector E.w.D (E.complementModulus r)))
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    obtain ⟨u, hu⟩ := hSurj y
    obtain ⟨d, hd⟩ := hρ u
    exact ⟨(d, v), by simp [f, hd, hu]⟩
  have h1 := AuxiliaryTheory.PrimeCoordinates.Uniform2.comp h (AuxiliaryTheory.PrimeCoordinates.uniform_fibers_surjective_add_hom f hf)
  let φ : (ι → ResidueVector E.w.D (E.P ^ r)) × (ι → ResidueVector E.w.D (E.complementModulus r)) → (ι → ResidueVector E.w.D E.top) :=
    fun p i j => (((p.1 i j).val + E.P ^ r * (p.2 i j).val : ℕ) : ZMod E.top)
  have hPhiInj2 : Function.Injective φ := by
    intro p p' hp
    have hh := fun i j => mixedRadix_inj (ModulusAssembly.prime_pow_mul_compl_eq_top E hr) (congrFun (congrFun hp i) j)
    exact Prod.ext (funext fun i => funext fun j => (hh i j).1) (funext fun i => funext fun j => (hh i j).2)
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hPhiInj2, ?_⟩
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, ← mul_pow, ModulusAssembly.prime_pow_mul_compl_eq_top E hr]
  have h2 := AuxiliaryTheory.PrimeCoordinates.Uniform2.comp h1 (AuxiliaryTheory.PrimeCoordinates.uniform_fibers_equiv (Equiv.ofBijective φ hφ))
  show Uniform2 (fun o i => hGApprox E G r D H i o)
  convert h2 using 1
  funext ω i j
  have hres : E.matrixCombine G r D i ω j = ∑ l, G i l • ZMod.castHom (hD l) (ZMod (E.P ^ r)) (D l ω j) := by
    simp only [ZeroDensityData2.matrixCombine, Finset.sum_apply, Pi.smul_apply, ModulusAssembly.upper_companion_eq, ZMod.castHom_apply,
      ZMod.cast_eq_val, Int.cast_natCast]
  simp only [hGApprox, hres]
  rfl

theorem reduction_assembleLift (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {multiplicity2 : ι → ℕ}
    [∀ i, NeZero (multiplicity2 i)] (D : ∀ i, SampleDomain → ResidueVector E.w.D (multiplicity2 i)) (H : ι → SampleDomain → ResidueVector E.w.D (E.complementModulus r)) (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (hD : ∀ i, E.P ^ r ∣ multiplicity2 i) (i : ι) : E.upper_companion r (hGApprox E G r D H i) = E.matrixCombine G r D i := by
  have h := matrix_lift_reduction_of_dvd E G r D D H hr hD hD i
  have e : shiftByMatrix E G (hGApprox E G r D H) (fun l => subCastVal (D l) (D l)) = hGApprox E G r D H := by
    funext i' ω j
    simp [shiftByMatrix, subCastVal]
  rwa [e] at h

theorem exception_rate_trans (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] (κ : ℕ) (G : Matrix ι ι ℤ) (r : ℕ)
    {q q' multiplicity2 : ι → ℕ} (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (W : ∀ i, SampleDomain → ResidueVector E.w.D (q' i))
    (D : ∀ i, SampleDomain → ResidueVector E.w.D (multiplicity2 i)) (hcard : (Fintype.card ι : ℝ) ≤ E.Z ^ κ)
    (hW : ∀ i, prob (fun ω => E.upper_companion r (W i) ω ≠ E.matrixCombine G r X i ω) ≤ E.sc.τ / 16)
    (hD : ∀ i, prob (fun ω => E.upper_companion r (D i) ω ≠ E.upper_companion r (X i) ω) ≤ E.sc.τ / (32 * E.Z ^ κ)) (i : ι) :
    prob (fun ω => E.upper_companion r (W i) ω ≠ E.matrixCombine G r D i ω) ≤ E.sc.τ / 8 := by
  have hZPos : (0 : ℝ) < E.Z := by linarith [E.hundred_le]
  have hτ : 0 ≤ E.sc.τ := by
    have := (AuxiliaryTheory.PrimeCoordinates.Locality.prob_nonneg _).trans (hW i)
    linarith
  have hsub : prob (fun ω => E.upper_companion r (W i) ω ≠ E.matrixCombine G r D i ω) ≤
      prob (fun ω => E.upper_companion r (W i) ω ≠ E.matrixCombine G r X i ω) +
        prob (fun ω => ∃ j ∈ (Finset.univ : Finset ι), E.upper_companion r (D j) ω ≠ E.upper_companion r (X j) ω) := by
    refine AuxiliaryTheory.PrimeCoordinates.FiniteProbability.event_measure_le_add_of_imp_or fun ω hB hC hA => hA ?_
    have hB' : E.upper_companion r (W i) ω = E.matrixCombine G r X i ω := not_not.mp hB
    rw [hB']
    unfold ZeroDensityData2.matrixCombine
    refine Finset.sum_congr rfl fun j _ => ?_
    by_contra hNonzero
    exact hC ⟨j, Finset.mem_univ j, fun h => hNonzero (by rw [h])⟩
  have hsum := ZeroEstimates.measure_finset_exists_le_sum (Finset.univ : Finset ι)
    (fun j ω => E.upper_companion r (D j) ω ≠ E.upper_companion r (X j) ω)
  have hbound : ∑ j ∈ (Finset.univ : Finset ι), prob (fun ω => E.upper_companion r (D j) ω ≠ E.upper_companion r (X j) ω) ≤
      (Fintype.card ι : ℝ) * (E.sc.τ / (32 * E.Z ^ κ)) := by
    have := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun j _ => hD j
    simpa using this
  have hκ : (0 : ℝ) < E.Z ^ κ := pow_pos hZPos _
  have hc : (Fintype.card ι : ℝ) * (E.sc.τ / (32 * E.Z ^ κ)) ≤ E.sc.τ / 32 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith [hW i]

theorem gram_le_gram_add_dist_terms {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (x x' y y' : X) :
    pairing2 x y ≤ pairing2 x' y' + dist x x' * norm2 y + norm2 x' * dist y y' := by
  have h1 := AuxiliaryTheory.MetricCone.MetricCone2.inner_four_point_le x x' y 0
  have h2 := AuxiliaryTheory.MetricCone.MetricCone2.inner_four_point_le y y' x' 0
  simp only [AuxiliaryTheory.MetricCone.MetricCone2.inner_zero_right2] at h1 h2
  rw [AuxiliaryTheory.MetricCone.MetricCone2.inner_comm y x', AuxiliaryTheory.MetricCone.MetricCone2.inner_comm y' x'] at h2
  have e1 : dist y 0 = norm2 y := rfl
  have e2 : dist x' 0 = norm2 x' := rfl
  rw [e1] at h1
  rw [e2, mul_comm] at h2
  linarith

theorem nondegenerate_component5 (E : ZeroDensityData2 L) {ν : Type} [Fintype ν] [DecidableEq ν] {q : ν → ℕ} [∀ i, NeZero (q i)]
    (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (h : E.jointlyNondegenerate X) (i : ν) : Uniform2 (X i) :=
  AuxiliaryTheory.PrimeCoordinates.Uniform2.comp h (f := fun x : (∀ j, ResidueVector E.w.D (q j)) => x i)
    (AuxiliaryTheory.PrimeCoordinates.uniform_fibers_surjective_add_hom (Pi.evalAddMonoidHom (fun j => ResidueVector E.w.D (q j)) i) (Function.surjective_eval i))

theorem gram_eq_of_same_distribution : ∃ c₀ : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c₀ →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (G : Matrix ι ι ℤ) (s : GaloisWeightFamily L) (c : ι → GaloisWeightFamily L)
    (multiplicity2 : ι → ℕ) [∀ i, NeZero (multiplicity2 i)] (D D' : ∀ i, SampleDomain → ResidueVector E.w.D (multiplicity2 i))
    (H H' : ι → SampleDomain → ResidueVector E.w.D (E.complementModulus r)), (∀ i, E.SizeParams m s (multiplicity2 i)) → (∀ i, E.SizeParams m (c i) E.top) →
    G.det = 1 → r ≤ ⌈E.Z ^ 5⌉₊ → (∀ i, E.P ^ r ∣ multiplicity2 i) →
    Uniform2 (fun ω => ((fun i => D i ω), (fun i => H i ω))) →
    Uniform2 (fun ω => ((fun i => D' i ω), (fun i => H' i ω))) →
    pairing2 (E.S.reduce2 (E.combinedOutput (fun _ => s) multiplicity2 D)) (E.S.reduce2 (E.combinedOutput c (fun _ => E.top) (hGApprox E G r D H))) =
      pairing2 (E.S.reduce2 (E.combinedOutput (fun _ => s) multiplicity2 D')) (E.S.reduce2 (E.combinedOutput c (fun _ => E.top) (hGApprox E G r D' H'))) := by
  refine ⟨0, fun E _ ι _ _ m r G s c multiplicity2 _ D D' H H' hFs hFc hRel hr hQuotientEq hU hU' => ?_⟩
  obtain ⟨g, hg⟩ := AuxiliaryTheory.PrimeCoordinates.Uniform2.conj hU hU'
  have hD' : D' = fun i => rename2 g (D i) := by
    funext i ω
    exact (congrArg (fun p => p.1 i) (congrFun hg ω)).symm
  have hHRename : H' = fun i => rename2 g (H i) := by
    funext i ω
    exact (congrArg (fun p => p.2 i) (congrFun hg ω)).symm
  subst hD' hHRename
  have hNondegU : E.jointlyNondegenerate D := AuxiliaryTheory.PrimeCoordinates.Uniform2.toPaired hU
  have hApproxValid : E.jointlyNondegenerate (hGApprox E G r D H) := assembleLift_nondegenerate E G r D H hr hQuotientEq hRel hU
  have hImplies : ∀ {a : GaloisWeightFamily L} {q : ℕ}, E.SizeParams m a q → ShiftChainCondition E.w E.sc E.depth6 E.B m a := fun h =>
    ⟨h.1, h.2.1, E.g, E.width_params_exist, E.hAdmit, h.2.2.2.1⟩
  have hs : ∀ i, E.ℛ.evalOrZero s (multiplicity2 i) (rename2 g (D i)) = g • E.ℛ.evalOrZero s (multiplicity2 i) (D i) := fun i =>
    ((E.ℛ.eqv (hImplies (hFs i)) (hFs i).2.2.2.2) g (D i) (nondegenerate_component5 E D hNondegU i)).symm
  have hc : ∀ i, E.ℛ.evalOrZero (c i) E.top (rename2 g (hGApprox E G r D H i)) = g • E.ℛ.evalOrZero (c i) E.top (hGApprox E G r D H i) :=
    fun i => ((E.ℛ.eqv (hImplies (hFc i)) (hFc i).2.2.2.2) g (hGApprox E G r D H i)
      (nondegenerate_component5 E (hGApprox E G r D H) hApproxValid i)).symm
  have hl : hGApprox E G r (fun i => rename2 g (D i)) (fun i => rename2 g (H i)) = fun i => rename2 g (hGApprox E G r D H i) := rfl
  have e1 : E.combinedOutput (fun _ => s) multiplicity2 (fun i => rename2 g (D i)) = g • E.combinedOutput (fun _ => s) multiplicity2 D := by
    unfold ZeroDensityData2.combinedOutput
    rw [AuxiliaryTheory.PrimeCoordinates.smul_finset_box_sum]
    exact congrArg _ (funext hs)
  have e2 : E.combinedOutput c (fun _ => E.top) (fun i => rename2 g (hGApprox E G r D H i)) =
      g • E.combinedOutput c (fun _ => E.top) (hGApprox E G r D H) := by
    unfold ZeroDensityData2.combinedOutput
    rw [AuxiliaryTheory.PrimeCoordinates.smul_finset_box_sum]
    exact congrArg _ (funext hc)
  rw [hl, e1, e2, ZetaTheory.ImportedHeightTransferSite.reduction_smul_renaming E.S, ZetaTheory.ImportedHeightTransferSite.reduction_smul_renaming E.S, AuxiliaryTheory.PrimeCoordinates.inner_smul_smul2]

theorem norm_gather_sum_le : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → GaloisWeightFamily L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.SizeParams m (a i) (q i)) →
      E.jointlyNondegenerate X → norm2 (E.S.reduce2 (E.combinedOutput a q X)) ≤ E.Z ^ (κ + 1) := by
  intro κ
  obtain ⟨c, h⟩ := norm_sum_gather_le (L := L) κ
  refine ⟨c, fun E hE ν _ _ m a q _ X hcard hF hX => ?_⟩
  rw [(E.S.res.degree_reduce _).2]
  exact h E hE m a q X hcard hF (nondegenerate_component5 E X hX)

theorem exists_realization4 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (q multiplicity2 : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (multiplicity2 i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (D₀ : ∀ i, SampleDomain → ResidueVector E.w.D (multiplicity2 i)) (H₀ : ι → SampleDomain → ResidueVector E.w.D (E.complementModulus r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.P ^ r * E.Υ ^ 2 ≤ q i) →
      (∀ i, E.P ^ r ∣ multiplicity2 i) → E.jointlyNondegenerate X → Uniform2 (fun ω => ((fun i => D₀ i ω), (fun i => H₀ i ω))) →
      ∃ (D : ∀ i, SampleDomain → ResidueVector E.w.D (multiplicity2 i)) (H : ι → SampleDomain → ResidueVector E.w.D (E.complementModulus r)),
        Uniform2 (fun ω => ((fun i => D i ω), (fun i => H i ω))) ∧
        ∀ i, prob (fun ω => E.upper_companion r (D i) ω ≠ E.upper_companion r (X i) ω) ≤ E.sc.τ / (32 * E.Z ^ κ) := by
  intro κ
  obtain ⟨c₁, hF⟩ := exists_disjoint_uniform_copy (L := L) κ
  obtain ⟨c₂, hS⟩ := level_moduli_bounds (L := L)
  refine ⟨max c₁ c₂, fun E hE ι _ _ r q multiplicity2 _ _ X D₀ H₀ hcard hr hq hQuotientEq hX _ => ?_⟩
  obtain ⟨liftFamily, -, -, hWitnessSpec, hAgree, -⟩ := hF E (hE.mono (le_max_left _ _)) r q q X X hcard hr hq hX hX
  have hSBound := hS E (hE.mono (le_max_right _ _)) 0 r (by rw [Nat.cast_zero]; linarith [E.hundred_le]) hr
  have hPowDvd : E.P ^ r ∣ levelModulus E 2 := hSBound.2.2.2.1
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hB : 0 < E.P ^ r := Nat.pos_of_ne_zero (NeZero.ne _)
  have hM : ∀ i, NeZero (multiplicity2 i / E.P ^ r) := fun i =>
    ⟨(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (hQuotientEq i)) hB).ne'⟩
  have hN : ∀ i, E.P ^ r * (multiplicity2 i / E.P ^ r) = multiplicity2 i := fun i => Nat.mul_div_cancel' (hQuotientEq i)
  obtain ⟨W, hW, hWProp⟩ := ZetaTheory.RealizationSystem.exists_nondegenerate_indep_family (fun i => liftFamily i)
    (fun i => (nondegenerate_component5 E liftFamily hWitnessSpec i).1)
    ((∀ i, ResidueVector E.w.D (multiplicity2 i / E.P ^ r)) × (ι → ResidueVector E.w.D (E.complementModulus r)))
  have hP : Uniform2 (pair2 (fun o i => liftFamily i o) W) := AuxiliaryTheory.PrimeCoordinates.nondegenerate_pair_iff.mpr ⟨hWitnessSpec, hW, hWProp⟩
  let ρ : (ι → ResidueVector E.w.D (levelModulus E 2)) →+ (ι → ResidueVector E.w.D (E.P ^ r)) :=
    { toFun := fun d i j => ZMod.castHom hPowDvd (ZMod (E.P ^ r)) (d i j)
      map_zero' := by funext i j; exact (ZMod.castHom hPowDvd (ZMod (E.P ^ r))).map_zero
      map_add' := by intro a b; funext i j; exact (ZMod.castHom hPowDvd (ZMod (E.P ^ r))).map_add _ _ }
  have hρ : Function.Surjective ρ := fun v =>
    ⟨fun i j => (ZMod.ringHom_surjective (ZMod.castHom hPowDvd (ZMod (E.P ^ r))) (v i j)).choose,
      funext fun i => funext fun j =>
        (ZMod.ringHom_surjective (ZMod.castHom hPowDvd (ZMod (E.P ^ r))) (v i j)).choose_spec⟩
  let f := ρ.prodMap (AddMonoidHom.id ((∀ i, ResidueVector E.w.D (multiplicity2 i / E.P ^ r)) × (ι → ResidueVector E.w.D (E.complementModulus r))))
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    obtain ⟨d, hd⟩ := hρ y
    exact ⟨(d, v), by simp [f, hd]⟩
  have h1 := AuxiliaryTheory.PrimeCoordinates.Uniform2.comp hP (AuxiliaryTheory.PrimeCoordinates.uniform_fibers_surjective_add_hom f hf)
  let φ : (ι → ResidueVector E.w.D (E.P ^ r)) × ((∀ i, ResidueVector E.w.D (multiplicity2 i / E.P ^ r)) × (ι → ResidueVector E.w.D (E.complementModulus r))) →
      (∀ i, ResidueVector E.w.D (multiplicity2 i)) × (ι → ResidueVector E.w.D (E.complementModulus r)) :=
    fun p => (fun i j => (((p.1 i j).val + E.P ^ r * (p.2.1 i j).val : ℕ) : ZMod (multiplicity2 i)), p.2.2)
  have hPhiInj2 : Function.Injective φ := by
    rintro ⟨a, v, h⟩ ⟨a', v', h'⟩ hp
    have hh := fun i j => mixedRadix_inj (hN i) (congrFun (congrFun (congrArg Prod.fst hp) i) j)
    have h2' : h = h' := congrArg Prod.snd hp
    simp only [Prod.mk.injEq]
    exact ⟨funext fun i => funext fun j => (hh i j).1, funext fun i => funext fun j => (hh i j).2, h2'⟩
  have key : (∏ i, multiplicity2 i ^ Fintype.card E.w.D) =
      ((E.P ^ r) ^ Fintype.card E.w.D) ^ Fintype.card ι * ∏ i, (multiplicity2 i / E.P ^ r) ^ Fintype.card E.w.D := by
    rw [← Finset.card_univ (α := ι), ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [← mul_pow, hN i]
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hPhiInj2, ?_⟩
    simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ]
    rw [key]
    ring
  have h2 := AuxiliaryTheory.PrimeCoordinates.Uniform2.comp h1 (AuxiliaryTheory.PrimeCoordinates.uniform_fibers_equiv (Equiv.ofBijective φ hφ))
  refine ⟨fun i ω => (φ (f ((fun i => liftFamily i ω), W ω))).1 i, fun i ω => (W ω).2 i, h2, fun i => ?_⟩
  have hres : ∀ ω, E.upper_companion r (fun ω => (φ (f ((fun i => liftFamily i ω), W ω))).1 i) ω = E.upper_companion r (liftFamily i) ω := by
    intro ω
    funext j
    rw [ModulusAssembly.upper_companion_eq, ModulusAssembly.upper_companion_eq]
    have hlt := val_add_mul_val_lt (hN i) (ZMod.castHom hPowDvd (ZMod (E.P ^ r)) (liftFamily i ω j)) ((W ω).1 i j)
    show ((((((ZMod.castHom hPowDvd (ZMod (E.P ^ r)) (liftFamily i ω j)).val + E.P ^ r * ((W ω).1 i j).val : ℕ) :
      ZMod (multiplicity2 i)).val : ℕ) : ℤ) : ZMod (E.P ^ r)) = _
    rw [ZMod.val_cast_of_lt hlt, Int.cast_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val, ZMod.castHom_apply, ZMod.cast_eq_val]
  calc prob (fun ω => E.upper_companion r (fun ω => (φ (f ((fun i => liftFamily i ω), W ω))).1 i) ω ≠ E.upper_companion r (X i) ω)
      = prob (fun ω => E.upper_companion r (liftFamily i) ω ≠ E.upper_companion r (X i) ω) := by
        congr 1
        funext ω
        rw [hres ω]
    _ ≤ _ := hAgree i

theorem admissible_top_of_admissible (E : ZeroDensityData2 L) {m r q : ℕ} (h : E.AdmissibleModulus m r q) : E.AdmissibleModulus m r E.top := by
  obtain ⟨h1, h2, h3⟩ := h
  have hOneLe : 1 ≤ E.Υ := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero E.p.1.P.prop.ne_zero)
  have hq : q ≤ E.top := by
    rcases h3 with h3 | h3
    · exact le_trans (Nat.le_mul_of_pos_right q hOneLe) h3
    · exact h3.le
  refine ⟨le_trans h1 (by exact_mod_cast hq), le_trans h2 hq, Or.inr rfl⟩

end LiftComparison
end Moduli

end ZetaTheory.ZeroDensityData2

end
