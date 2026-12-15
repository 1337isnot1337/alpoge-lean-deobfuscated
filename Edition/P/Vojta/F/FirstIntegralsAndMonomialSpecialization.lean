/- Reading edition
Combines invariance of first integrals under equal derivation spans with nonvanishing of
specialized monomials and bounds on growth iterates.
-/

module
public import P.Vojta.P.PreliminaryHeightHypothesisStatements
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Arithmetic.L.LocalPointEvaluationArithmetic

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.Main9
open StatementData Module ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.AbcCriteria ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.stages2
open ArithmeticCore.V.AbcCriteria.Main9 (generated_app power2 IndependentOverConstants)
open Fintype (card)

private theorem bounded_mono57 {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem alg_of_size_mono2 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : AlgOfSize2 g y x) (hg : g ≤ g') : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, bounded_mono57 hb hg, he⟩

private theorem size_mono21 {X : GaussianRayAgreement} {g g' : ℕ} (h : X.Size2 g) (hg : g ≤ g') : X.Size2 g' :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => alg_of_size_mono2 (h.size.1 j) hg,
    fun l => alg_of_size_mono2 (h.size.2.1 l) hg, fun i => alg_of_size_mono2 (h.size.2.2 i) hg⟩

private theorem ht_rat_nonneg3 (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem admissible_mono5 {X : GaussianRayAgreement} {g g' e e' : ℕ} {J : ℝ} (h : X.Admissible4 g e J) (hg : g ≤ g') (he : e' ≤ e) :
    X.Admissible4 g' e' J := by
  obtain ⟨hs, ht, heLeJ, hgen⟩ := h
  have hJNonneg : 0 ≤ J := (Nat.cast_nonneg e).trans heLeJ.1
  have hg' : (g : ℝ) ≤ g' := by exact_mod_cast hg
  have hePrimeLe : (e' : ℝ) ≤ e := by exact_mod_cast he
  refine ⟨size_mono21 hs hg, ⟨fun l => (ht.1 l).trans (mul_le_mul_of_nonneg_right hg' hJNonneg),
    fun i => (ht.2 i).trans (mul_le_mul_of_nonneg_right hg' hJNonneg)⟩,
    ⟨hePrimeLe.trans heLeJ.1, fun k => (mul_le_mul_of_nonneg_right hePrimeLe (ht_rat_nonneg3 _)).trans (heLeJ.2 k)⟩,
    fun f hf => hgen f (alg_of_size_mono2 hf he)⟩

private theorem represents_with_opposite_mono2 {X : GaussianRayAgreement} {g g' : ℕ} {Φ : Finset X.K} (h : X.RepresentsWithOpposite g Φ) (hg : g ≤ g') :
    X.RepresentsWithOpposite g' Φ :=
  ⟨⟨h.1.1.trans hg, fun x hx => alg_of_size_mono2 (h.1.2 x hx) hg⟩, h.2.1, h.2.2⟩

private theorem bounded_independent_derivations_mono {X : GaussianRayAgreement} {g g' : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K}
    (h : X.IndependentVerticalDerivations g v) (hg : g ≤ g') : X.IndependentVerticalDerivations g' v :=
  ⟨h.1, h.2.1, fun a i => alg_of_size_mono2 (h.2.2 a i) hg⟩

private theorem derivation_eq_zero_of_mem_span {K : Type} [Field K] [CharZero K] {s : Set (Derivation ℚ K K)} {x : K}
    (hs : ∀ d ∈ s, d x = 0) {d : Derivation ℚ K K} (hd : d ∈ Submodule.span K s) : d x = 0 := by
  induction hd using Submodule.span_induction with
  | mem d h => exact hs d h
  | zero => simp
  | add d e _ _ hd he => simp [hd, he]
  | smul c d _ hd => simp [hd]

private theorem first_integrals_of_span_eq {X : GaussianRayAgreement} {r g g' : ℕ} {v v' : Fin r → Derivation ℚ X.K X.K}
    (hSpanEq47 : Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v)) (h : X.HasIndependentFirstIntegrals g v')
    (hg : g ≤ g') : X.HasIndependentFirstIntegrals g' v := by
  obtain ⟨b, t, hb, ht, hAlgSize, hSpec⟩ := h
  refine ⟨b, t, hb, ht, fun k => alg_of_size_mono2 (hAlgSize k) hg, fun a k => ?_⟩
  refine derivation_eq_zero_of_mem_span (s := Set.range v') ?_ ?_
  · rintro d ⟨c, rfl⟩
    exact hSpec c k
  · rw [hSpanEq47]
    exact Submodule.subset_span ⟨a, rfl⟩

private theorem derivation_count_le_size {G : ℕ → ℕ} (hvol : LocalVolumeFacts G) {X : GaussianRayAgreement} {E : Finset Nat.Primes}
    {Φ : Finset X.K} {g r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} {J : ℝ} (hr : X.Admissible4 g (G g) J)
    (hΦ : X.RepresentsWithOpposite g Φ) (hWitness : X.IndependentVerticalDerivations g v) : r ≤ g := by
  classical
  obtain ⟨f, hf, hSpec81, -⟩ := ((hvol X E Φ g (Fin r) v J hr hΦ hWitness).1 none).2.1
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hNonzero
    apply hSpec81
    unfold logJacobianDet
    exact Matrix.det_zero_of_column_eq hNonzero (fun i => by simp [hab])
  calc r = (Finset.univ : Finset (Fin r)).card := by simp
    _ ≤ Φ.card := Finset.card_le_card_of_injOn f (fun a _ => (hf a).1) hinj.injOn
    _ ≤ g := hΦ.1.1

private theorem alg_of_size_coordinate_monomial {G : ℕ → ℕ} (additionLawsExistIff : Size2.BoxEstimates G) {X : GaussianRayAgreement} {r k p : ℕ} (hX : X.Size2 p)
    (i : Fin (r + 1) → Fin X.s) (hIndexWeightEq : (r + 1) * k ≤ p) (b : Fin (r + 1) → Fin k) :
    AlgOfSize2 (G p) X.y (power2 (X.T ∘ i) b) := by
  classical
  let E : IndependentParameterField := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hX.indep⟩
  let f : Fin (r + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (b j : ℕ)
  have hT : ∀ l, AlgOfSize2 p E.y ((X.T ∘ i) l) := fun l => hX.size.2.2 (i l)
  refine (additionLawsExistIff.2.1 E p (Fin (r + 1))).1 (X.T ∘ i) _ hT ⟨MvPolynomial.monomial f 1, 1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    calc ∑ j, f j ≤ ∑ _j : Fin (r + 1), k := Finset.sum_le_sum fun j _ => by simp [f, (b j).isLt.le]
      _ = (r + 1) * k := by simp
      _ ≤ p := hIndexWeightEq
  · rw [MvPolynomial.support_monomial]
    simp [Nat.one_le_two_pow]
  · simp
  · simp [Nat.one_le_two_pow]
  · simp
  · simp only [map_one, one_mul, MvPolynomial.aeval_monomial, map_one]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [f, power2]

private theorem wronskian_of_independent_powers {G : ℕ → ℕ} (hIdealShift : GeneralizedWronskianCriterion) (additionLawsExistIff : Size2.BoxEstimates G) (hValEq14 : PlaceResidueProperties G)
    (hIndepBound2 : IteratedDerivationSizeBound G) {X : GaussianRayAgreement} {r k p q : ℕ} {v : Fin r → Derivation ℚ X.K X.K} {i : Fin (r + 1) → Fin X.s}
    {J : ℝ} (hpLeGp : p ≤ G p) (hGpLeGGp : G p ≤ G (G p)) (hX : X.Size2 p) (hWitness : X.IndependentVerticalDerivations p v) (hIndexWeightEq : (r + 1) * k ≤ p)
    (hcard : k ^ (r + 1) ≤ G p) (hq : G (G (G p)) ≤ q) (hGGpLeQ : G (G p) ≤ q) (hqLeGq : q ≤ G q) (hRealizable7 : X.Admissible4 q (G q) J)
    (hind : IndependentOverConstants v (power2 (k := k) (X.T ∘ i))) (y : (Fin (r + 1) → Fin k) → ℚ) (hy : y ≠ 0) :
    ∃ (m : ℕ) (a : Fin m → Fin r), m < k ^ (r + 1) ∧
      ∑ b, y b * X.z.val (generated_app (v ∘ a) (power2 (X.T ∘ i) b)) ≠ 0 := by
  classical
  obtain ⟨mm, a, hmm, hSpec81⟩ := hIdealShift X.K r (Fin (r + 1) → Fin k) v (power2 (X.T ∘ i)) hind
  have hCardFun : card (Fin (r + 1) → Fin k) = k ^ (r + 1) := by simp
  set M : Matrix (Fin (r + 1) → Fin k) (Fin (r + 1) → Fin k) X.K :=
    Matrix.of fun b l => generated_app (v ∘ a b) (power2 (X.T ∘ i) l) with hMDef
  let E : IndependentParameterField := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hX.indep⟩
  have hentry : ∀ b l, AlgOfSize2 (G (G p)) X.y (M b l) := by
    intro b l
    refine hIndepBound2 X (G p) (mm b) (v ∘ a b) _ (size_mono21 hX hpLeGp) ((hmm b).le.trans (hCardFun ▸ hcard)) ?_
      (alg_of_size_coordinate_monomial additionLawsExistIff hX i hIndexWeightEq l)
    intro c
    exact ⟨hWitness.1 (a b c), fun j => alg_of_size_mono2 (hWitness.2.2 _ _) hpLeGp⟩
  have hDetAlgSize : AlgOfSize2 (G (G (G p))) X.y M.det :=
    (additionLawsExistIff.2.1 E (G (G p)) (Fin (r + 1) → Fin k)).2 M (by rw [hCardFun]; exact hcard.trans hGpLeGGp) hentry
  have hDetNeZero : X.z.val M.det ≠ 0 :=
    (((hValEq14 X q J).2 hRealizable7 M.det (alg_of_size_mono2 hDetAlgSize hq)).1) hSpec81
  have hmem : ∀ b l, M b l ∈ X.z.A := fun b l =>
    hRealizable7.2.2.2 _ (alg_of_size_mono2 (hentry b l) (hGGpLeQ.trans hqLeGq))
  rw [ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.val_det8 X.z M hmem] at hDetNeZero
  have hNonzero : (M.map X.z.val).mulVec y ≠ 0 := by
    intro h
    apply hy
    apply Matrix.mulVec_injective_of_det_ne_zero hDetNeZero
    rw [h, Matrix.mulVec_zero]
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hNonzero
  refine ⟨mm b, a b, by rw [← hCardFun]; exact hmm b, fun h => hb ?_⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hMDef, Matrix.of_apply, Pi.zero_apply]
  rw [← h]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

private theorem growth_add_cubic_le_seven_iterates {G : ℕ → ℕ} (hG : Good G) (g : ℕ) :
    G g + (g + 1) * (3 + (g + 1) * g) ≤ G^[7] g := by
  have hc : ∀ c ≤ 1000, ∀ i, 2 ≤ i → c ≤ G^[i] g := fun c hc i hi => hG.up (hc.trans (hG.thousand_le_iterate g)) hi
  have h0 : g ≤ G^[2] g := hG.le_growth_iterate 2 g
  have h1 : g + 1 ≤ G^[3] g := hG.val_add_le h0 (hc 1 (by norm_num) 2 le_rfl)
  have h2 : (g + 1) * g ≤ G^[4] g := hG.val_prod_le_add h1 (hG.up h0 (by norm_num))
  have h3 : 3 + (g + 1) * g ≤ G^[5] g := hG.val_add_le (hc 3 (by norm_num) 4 (by norm_num)) h2
  have h4 : (g + 1) * (3 + (g + 1) * g) ≤ G^[6] g := hG.val_prod_le_add (hG.up h1 (by norm_num)) h3
  have h5 : G g ≤ G^[6] g := hG.up (i := 1) le_rfl (by norm_num)
  exact hG.val_add_le h5 h4

private theorem growth_iterate_le_jump {G : ℕ → ℕ} (hG : Good G) {g g₂ baseLevel5 N : ℕ} (hg₂ : g₂ ≤ G^[7] g) (hBaseEq14 : baseLevel5 = G^[6] g₂)
    (hN : N = 2 ^ G^[2] g₂ * (G baseLevel5 + 1) + 1) : G^[N + 1] baseLevel5 ≤ jump2 G g := by
  have hc : ∀ c ≤ 1000, ∀ i, 2 ≤ i → c ≤ G^[i] g := fun c hc i hi => hG.up (hc.trans (hG.thousand_le_iterate g)) hi
  have a1 : G^[2] g₂ ≤ G^[9] g := hG.up (hG.iterate_mono_step 2 hg₂) (by norm_num)
  have a2 : 2 ^ G^[2] g₂ ≤ G^[10] g := hG.two_pow_le_growth a1
  have a3 : baseLevel5 ≤ G^[13] g := hBaseEq14 ▸ hG.up (hG.iterate_mono_step 6 hg₂) (by norm_num)
  have hGEllLe : G baseLevel5 ≤ G^[14] g := hG.growth_le_step a3
  have hGEllSuccLe : G baseLevel5 + 1 ≤ G^[15] g := hG.val_add_le hGEllLe (hc 1 (by norm_num) 14 (by norm_num))
  have hPowLe : 2 ^ G^[2] g₂ * (G baseLevel5 + 1) ≤ G^[16] g := hG.val_prod_le_add (hG.up a2 (by norm_num)) hGEllSuccLe
  have a7 : 2 ^ G^[2] g₂ * (G baseLevel5 + 1) + 15 ≤ G^[17] g := hG.val_add_le hPowLe (hc 15 (by norm_num) 16 (by norm_num))
  have hNExpand : N + 1 + 13 = 2 ^ G^[2] g₂ * (G baseLevel5 + 1) + 15 := by rw [hN]
  have hNLe : N + 1 + 13 ≤ G^[99] g := hG.up (i := 17) (hNExpand.le.trans a7) (by norm_num)
  exact (hG.iterate_mono_step (N + 1) a3).trans (hG.iterate_le_jump hNLe)

theorem first_integral_bound_of_monomials : FirstIntegralsFromRowTransformsStep := by
  intro hIdealShift G G' hGG' additionLawsExistIff hValEq14 hRankAux4 hIndepBound2 comm indep small independence_of_stage_bound order X E Φ r g v J hRealizable7 hΦ hWitness hJBound
  classical
  have hG : Good G := hGG'.1
  have hLiftLe : ∀ b, jump2 G b ≤ G' b := fun b => by simpa using hGG'.2 b
  have hlift : Lift G G' := IteratedLift.lift (i := 0) hGG'
  have hJ' : (G' g : ℝ) ≤ J := hRealizable7.2.2.1.1
  have hGgLe : G g ≤ G' g := hlift.le (x := G g) (i := 1) le_rfl (by norm_num)
  have hgAddTwoLe : g + 2 ≤ G g := hG.add_two_le_growth g
  have hJPos : 0 < J := lt_of_lt_of_le (by exact_mod_cast (show 0 < G' g by omega)) hJ'
  obtain ⟨g₂, hg₂⟩ : ∃ g₂, g₂ = G g + (g + 1) * (3 + (g + 1) * g) := ⟨_, rfl⟩
  have hgTwoUpper : g₂ ≤ G^[7] g := hg₂ ▸ growth_add_cubic_le_seven_iterates hG g
  have hGgLeG : G g ≤ g₂ := by rw [hg₂]; omega
  have hIterLe : ∀ i ≤ 92, G^[i] g₂ ≤ G' g := fun i hi =>
    hlift.le (hG.iterate_mono_step i hgTwoUpper) (by omega)
  obtain ⟨k, hkle, hOneLeK, hSmall⟩ := small g₂
  obtain ⟨baseLevel5, hBaseEq14⟩ : ∃ baseLevel5, baseLevel5 = G^[6] g₂ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ G^[2] g₂ * (G baseLevel5 + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = G^[N] baseLevel5 := ⟨_, rfl⟩
  have hGeLe : G e ≤ G' g := by
    rw [he, ← Function.iterate_succ_apply' G N baseLevel5]
    exact (growth_iterate_le_jump hG hgTwoUpper hBaseEq14 hN).trans (hLiftLe g)
  have hIterateLeE : ∀ j ≤ N, G^[j] baseLevel5 ≤ e := fun j hj => he ▸ hG.iterate_growth_le_tower hj le_rfl
  have heG : e ≤ G e := (hG.lowerTail e).le
  have hgTwoLeIterate : ∀ j, g₂ ≤ G^[j] baseLevel5 := fun j =>
    (hBaseEq14 ▸ hG.le_growth_iterate 6 g₂ : g₂ ≤ baseLevel5).trans (hG.le_growth_iterate j baseLevel5)
  have hGgLeIterate : ∀ j, G g ≤ G^[j] baseLevel5 := fun j => hGgLeG.trans (hgTwoLeIterate j)
  have hgLeIter2 : ∀ j, g ≤ G^[j] baseLevel5 := fun j => (by omega : g ≤ G g).trans (hGgLeIterate j)
  have hgLeE : g ≤ e := he ▸ hgLeIter2 N
  have hGgLeE : G g ≤ e := he ▸ hGgLeIterate N
  have hrLeG : r ≤ g := derivation_count_le_size hRankAux4 (E := E) (admissible_mono5 hRealizable7 le_rfl hGgLe) hΦ hWitness.1
  obtain ⟨v', hvSpec, hSpanEq47, hcomm, hvBound⟩ := comm X r g e v J hgLeE (admissible_mono5 hRealizable7 le_rfl hGeLe) hWitness
  have hAllExtensions : ∀ Φ', X.RepresentsWithOpposite e Φ' → Φ ⊆ Φ' → X.HasBoundedRowTransform E Φ' v' (-(J / (g + 1))) :=
    fun Φ' h₁ h₂ => hvBound E Φ' _ h₁ (hJBound Φ' (represents_with_opposite_mono2 h₁ (heG.trans hGeLe)) h₂)
  have hGLe : g₂ ≤ G g₂ := (hG.lowerTail g₂).le
  rcases indep X r (G g₂) k v' (size_mono21 hRealizable7.1 ((by omega : g ≤ g₂).trans hGLe))
      (bounded_independent_derivations_mono hvSpec (hGgLeG.trans hGLe)) hkle with hint | ⟨i, hind⟩
  · exact first_integrals_of_span_eq hSpanEq47 hint (hIterLe 2 (by norm_num))
  exfalso
  obtain ⟨y, hy0, hyAuxiliary, hySpec⟩ := hSmall X r v' i J
    (admissible_mono5 hRealizable7 (by omega) (hIterLe 1 (by norm_num))) (bounded_independent_derivations_mono hvSpec hGgLeG) hcomm
  have hkLe : k ≤ G^[1] g₂ := hkle
  have hr1 : r + 1 ≤ G^[1] g₂ := (by omega : r + 1 ≤ g₂).trans hGLe
  have hIndexWeightEq : (r + 1) * k ≤ G^[2] g₂ := hG.val_prod_le_add hr1 hkLe
  have hkPowLe : k ^ (r + 1) ≤ G^[2] g₂ := hG.twice_pow_le hkLe hr1
  have h2g : g ≤ G^[2] g₂ := (by omega : g ≤ g₂).trans (hG.le_growth_iterate 2 g₂)
  have hgLeIter : g ≤ G^[5] g₂ := (by omega : g ≤ g₂).trans (hG.le_growth_iterate 5 g₂)
  obtain ⟨m₀, a₀, hm₀, hNonzero⟩ := wronskian_of_independent_powers hIdealShift additionLawsExistIff hValEq14 hIndepBound2 (p := G^[2] g₂) (q := G^[5] g₂)
    (hG.lowerTail _).le (hG.1 (hG.lowerTail _).le) (size_mono21 hRealizable7.1 h2g)
    (bounded_independent_derivations_mono hvSpec (hGgLeG.trans (hG.le_growth_iterate 2 g₂))) hIndexWeightEq (hkPowLe.trans (hG.lowerTail _).le) le_rfl
    (hG.iterate_growth_le_tower (i := 4) (j := 5) (by norm_num) le_rfl) (hG.lowerTail _).le
    (admissible_mono5 hRealizable7 hgLeIter (hIterLe 6 (by norm_num))) hind y hy0
  have hex : ∃ m, ∃ a : Fin m → Fin r, ∑ b, y b * X.z.val (generated_app (v' ∘ a) (power2 (X.T ∘ i) b)) ≠ 0 :=
    ⟨m₀, a₀, hNonzero⟩
  have hFindLe : Nat.find hex ≤ m₀ := Nat.find_min' hex ⟨a₀, hNonzero⟩
  have hFindLower : g₂ * k ≤ Nat.find hex := by
    by_contra h
    obtain ⟨a, ha⟩ := Nat.find_spec hex
    exact ha (hySpec _ (not_le.mp h) a)
  have hFindUpper : Nat.find hex ≤ G^[2] g₂ := by omega
  have hSumLeEll : r + 1 + k + Nat.find hex ≤ baseLevel5 := by
    have h₁ : r + 1 + k ≤ G^[2] g₂ := hG.val_add_le hr1 hkLe
    have h₂ : r + 1 + k + Nat.find hex ≤ G^[3] g₂ := hG.val_add_le h₁ hFindUpper
    exact h₂.trans (hBaseEq14 ▸ hG.iterate_growth_le_tower (by norm_num) le_rfl)
  have hExistsChain : ∀ j ≤ N, ∃ Ψ : Finset X.K, X.RepresentsWithOpposite (G^[j] baseLevel5) Ψ ∧ Φ ⊆ Ψ ∧
      X.volume3 E Φ v' + j * (J / 2 ^ Nat.find hex) ≤ X.volume3 E Ψ v' := by
    intro j
    induction j with
    | zero => intro _; exact ⟨Φ, represents_with_opposite_mono2 hΦ (hgLeIter2 0), subset_rfl, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨Ψ, hΨ, hsub, hPsiAux11⟩ := ih (by omega)
      have hNextLeGPrime : G (G^[j] baseLevel5) ≤ G' g := by
        rw [← Function.iterate_succ_apply' G j baseLevel5]
        exact (hIterateLeE (j + 1) hj).trans (heG.trans hGeLe)
      obtain ⟨auxMap, hTransform, hSubset, hAux⟩ := order X E Ψ r (r + 1) k (Nat.find hex) (G^[j] baseLevel5) v' i y
        (J / (g + 1)) g J (admissible_mono5 hRealizable7 (hgLeIter2 j) hNextLeGPrime) hΨ (bounded_independent_derivations_mono hvSpec (hGgLeIterate j))
        (hSumLeEll.trans (hG.le_growth_iterate j baseLevel5)) (fun l => hRealizable7.2.1.2 l)
        (hAllExtensions Ψ (represents_with_opposite_mono2 hΨ (hIterateLeE j (by omega))) hsub) hyAuxiliary
        (fun l hl a => by
          by_contra h
          exact Nat.find_min hex hl ⟨a, h⟩) (Nat.find_spec hex)
      refine ⟨auxMap, by rw [Function.iterate_succ_apply']; exact hTransform, hsub.trans hSubset, ?_⟩
      set m := Nat.find hex
      have hMulLe : (g₂ : ℝ) * k ≤ m := by exact_mod_cast hFindLower
      have hGBound : ((g : ℝ) + 1) * (3 + (g + 1) * g) ≤ g₂ := by rw [hg₂]; push_cast; linarith
      have hrLeGReal : (r : ℝ) ≤ g := by exact_mod_cast hrLeG
      have hOneLeKReal : (1 : ℝ) ≤ k := by exact_mod_cast hOneLeK
      have hGIterLeJ : (G (G^[j] baseLevel5) : ℝ) ≤ J := (by exact_mod_cast hNextLeGPrime : (G (G^[j] baseLevel5) : ℝ) ≤ G' g).trans hJ'
      have hg1 : (0 : ℝ) < g + 1 := by positivity
      have hA : (3 + (g + 1) * g) * k * J ≤ m * (J / (g + 1)) := by
        rw [← mul_div_assoc, le_div_iff₀ hg1]
        have h₁ := mul_le_mul_of_nonneg_right hGBound (by positivity : (0 : ℝ) ≤ k * J)
        have h₂ := mul_le_mul_of_nonneg_right hMulLe hJPos.le
        linarith
      have hB : (k : ℝ) * (1 + ((r + 1 : ℕ) : ℝ) * g) * J ≤ k * (1 + (g + 1) * g) * J := by
        push_cast
        have : ((r : ℝ) + 1) * g ≤ (g + 1) * g := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have hkJ : (0 : ℝ) ≤ k * J := by positivity
        have h₃ := mul_le_mul_of_nonneg_left this hkJ
        linarith
      have hkJ : J ≤ (k : ℝ) * J := le_mul_of_one_le_left hJPos.le hOneLeKReal
      have hΔ : J ≤ 2 ^ m * (X.volume3 E auxMap v' - X.volume3 E Ψ v') := by linarith
      have hHeightGap : J / 2 ^ m ≤ X.volume3 E auxMap v' - X.volume3 E Ψ v' := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      push_cast
      linarith
  obtain ⟨Ψ, hΨ, hsub, hPsiAux11⟩ := hExistsChain N le_rfl
  have hRepresents : X.RepresentsWithOpposite e Ψ := he ▸ hΨ
  have hIndep := independence_of_stage_bound X E Ψ r e v' (-(J / (g + 1))) J (admissible_mono5 hRealizable7 hgLeE hGeLe) hRepresents
    (bounded_independent_derivations_mono hvSpec hGgLeE) (hAllExtensions Ψ hRepresents hsub)
  have hGEllLeGPrime : G baseLevel5 ≤ G' g := hBaseEq14 ▸ hIterLe 7 (by norm_num)
  have hRankBound := (hRankAux4 X E Φ baseLevel5 (Fin r) v' J (admissible_mono5 hRealizable7 (hgLeIter2 0) hGEllLeGPrime) (represents_with_opposite_mono2 hΦ (hgLeIter2 0))
    (bounded_independent_derivations_mono hvSpec (hGgLeIterate 0))).2.2.1
  set m := Nat.find hex
  have hGrLeJ : (G r : ℝ) ≤ J := (by exact_mod_cast (hG.1 hrLeG).trans hGgLe : (G r : ℝ) ≤ G' g).trans hJ'
  have hNegTermLe : (r : ℝ) * -(J / (g + 1)) ≤ 0 := by
    have : 0 ≤ J / (g + 1) := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r) (neg_nonpos.mpr this)
  have hAbsLower := (abs_le.mp hRankBound).1
  have ht : 0 < J / 2 ^ m := by positivity
  have hPowDivEq : (2 : ℝ) ^ m * (J / 2 ^ m) = J := by field_simp
  have hPowLePow : (2 : ℝ) ^ m ≤ 2 ^ G^[2] g₂ := pow_le_pow_right₀ (by norm_num) hFindUpper
  have hN' : (2 : ℝ) ^ m * (G baseLevel5 + 1) + 1 ≤ N := by
    rw [hN]
    push_cast
    have : (0 : ℝ) ≤ G baseLevel5 + 1 := by positivity
    gcongr
  have h₁ := mul_le_mul_of_nonneg_right hN' ht.le
  have h₂ : (2 : ℝ) ^ m * (G baseLevel5 + 1) * (J / 2 ^ m) = (G baseLevel5 + 1) * J := by
    calc (2 : ℝ) ^ m * (G baseLevel5 + 1) * (J / 2 ^ m) = (G baseLevel5 + 1) * ((2 : ℝ) ^ m * (J / 2 ^ m)) := by ring
      _ = (G baseLevel5 + 1) * J := by rw [hPowDivEq]
  linarith

end ArithmeticCore.V.Main7.Main9
