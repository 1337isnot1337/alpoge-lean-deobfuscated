/- Reading edition
Establishes size bounds for finite sums and linear combinations of derivations, using
polynomial estimates and independence of the coordinate derivations.
-/

module
public import P.Vojta.E.ExplicitIntermediateStatements
import P.Vojta.S.SymplecticDecompositionOfDerivations
import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.stages2
open StatementData Module MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria ArithmeticCore.V.AbcCriteria.Assumptions2
open ArithmeticCore.V.AbcCriteria.stages2.System
open Fintype (card)

private theorem coeffNorm_add_le4 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have hP : ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero]
  have hQ : ∑ a ∈ Q.support, (Q.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ _ := Finset.sum_le_sum fun a _ => by
      rw [show (P + Q).coeff a = P.coeff a + Q.coeff a from by simp]
      exact Int.natAbs_add_le _ _

private theorem sum_nat_abs_coeff_X {σ : Type} (i : σ) :
    ∑ a ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff a).natAbs = 1 := by
  classical
  rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
  simp

private theorem bounded_mono50 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem algOfSize_mono6 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, bounded_mono50 h hb, he⟩

private theorem bounded_sum_X {ι : Type} [Fintype ι] : Bounded2 (card ι + 1) (∑ i,
    X i : MvPolynomial ι ℤ) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_), ?_⟩
  · rw [MvPolynomial.totalDegree_X]
    omega
  · have key : ∀ s : Finset ι, ∑ a ∈ (∑ i ∈ s, X i : MvPolynomial ι ℤ).support,
        ((∑ i ∈ s, X i : MvPolynomial ι ℤ).coeff a).natAbs ≤ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
        refine (coeffNorm_add_le4 _ _).trans ?_
        rw [sum_nat_abs_coeff_X]
        omega
    have h2 : card ι ≤ 2 ^ (card ι + 1) :=
      (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
    exact (key Finset.univ).trans (by rw [Finset.card_univ]; exact h2)

private theorem bounded_one {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [MvPolynomial.totalDegree_one]; omega, ?_⟩
  rw [show (1 : MvPolynomial σ ℤ) = monomial 0 1 from rfl, MvPolynomial.support_monomial]
  simpa using Nat.one_le_two_pow

private theorem algOfSize_zero3 {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize2 1 y (0 : K) := by
  refine ⟨X none, MvPolynomial.X_ne_zero _, ⟨by rw [MvPolynomial.totalDegree_X], ?_⟩, by simp⟩
  rw [sum_nat_abs_coeff_X]
  norm_num

private abbrev independentFieldOf (S : GaussianRayAgreement) (h : AlgebraicIndependent ℚ S.y) : IndependentParameterField where
  K := S.K
  τ := Fin S.m ⊕ Fin S.s
  y := S.y
  indep := h

private theorem algOfSize_sum {G : ℕ →
    ℕ} (hR : Size2.QuotientClosure G) {S : GaussianRayAgreement} (h : AlgebraicIndependent ℚ S.y)
    {ℓ : ℕ} {ι : Type} [Fintype ι] (t : ι → S.K) (ht : ∀ i,
        AlgOfSize2 ℓ S.y (t i)) (hc : card ι + 1 ≤ ℓ) :
    AlgOfSize2 (G ℓ) S.y (∑ i, t i) :=
  (hR (independentFieldOf S h) ℓ ι).1 t _ ht ⟨∑ i, X i, 1, bounded_mono50 hc bounded_sum_X, bounded_one ℓ,
      by simp, by simp [MvPolynomial.aeval_X]⟩

private theorem derivation_sum_smul_apply3 {K ι : Type} [Field K] [CharZero K] [Fintype ι] (c : ι → K)
    (d : ι → Derivation ℚ K K) (x : K) : (∑ i, c i • d i) x = ∑ i, c i * d i x := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private theorem size_mono15 {S : GaussianRayAgreement} {g g' : ℕ} (h : g ≤ g') (hS : S.Size2 g) : S.Size2 g' :=
  ⟨hS.indep, hS.base, hS.top, hS.card_le.trans h, fun j => algOfSize_mono6 h (hS.size.1 j),
    fun l => algOfSize_mono6 h (hS.size.2.1 l), fun i => algOfSize_mono6 h (hS.size.2.2 i)⟩

private theorem bounded_independent_derivations_mono {S : GaussianRayAgreement} {g g' : ℕ} (h : g ≤ g') {κ : Type} {v : κ →
    Derivation ℚ S.K S.K}
    (hWitness : S.IndependentVerticalDerivations g v) : S.IndependentVerticalDerivations g' v :=
  ⟨hWitness.1, hWitness.2.1, fun a i => algOfSize_mono6 h (hWitness.2.2 a i)⟩

private theorem linearIndependent_derivations (S : GaussianRayAgreement) : LinearIndependent S.K S.D := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrArg (fun d : Derivation ℚ S.K S.K => d (S.T j)) hc
  simp only [derivation_sum_smul_apply3, S.dual, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ,
    ite_true, Derivation.zero_apply] at h
  exact h

theorem derivation_combination_bounds : BracketBasisStatement := by
  intro hComp hBAux _ G G' hL hSL hDL S g n r' v f γ hS hWitness hn hfGamma hinv hGamma hsurj hinj
  classical
  have hG : Good G := hL.1
  obtain ⟨hA, hR, -⟩ := hSL
  set W := Submodule.span S.K (Set.range v) with hCast2
  have hind : AlgebraicIndependent ℚ S.y := hS.indep
  have hsucc : ∀ k, G (G^[k] g) = G^[k + 1] g := fun k => (Function.iterate_succ_apply' G k g).symm
  have up : ∀ {i j : ℕ} {x : S.K}, i ≤ j → AlgOfSize2 (G^[i] g) S.y x → AlgOfSize2 (G^[j] g) S.y x :=
    fun h hx => algOfSize_mono6 (hG.iterate_growth_le_tower h le_rfl) hx
  have hcard : ∀ {i k : ℕ}, 1 ≤ i → k ≤ g → k + 1 ≤ G^[i] g := by
    intro i k hi hk
    have := hG.add_le_iterate i g
    omega
  have add' : ∀ {i : ℕ} {a b : S.K}, AlgOfSize2 (G^[i] g) S.y a → AlgOfSize2 (G^[i] g) S.y b →
      AlgOfSize2 (G^[i + 1] g) S.y (a + b) := fun ha hb => by
    rw [← hsucc]; exact (hA (independentFieldOf S hind) _ _ _ ha hb).1
  have mul' : ∀ {i : ℕ} {a b : S.K}, AlgOfSize2 (G^[i] g) S.y a → AlgOfSize2 (G^[i] g) S.y b →
      AlgOfSize2 (G^[i + 1] g) S.y (a * b) := fun ha hb => by
    rw [← hsucc]; exact (hA (independentFieldOf S hind) _ _ _ ha hb).2.1
  have neg' : ∀ {i : ℕ} {a : S.K}, AlgOfSize2 (G^[i] g) S.y a → AlgOfSize2 (G^[i + 1] g) S.y (-a) :=
    fun ha => by rw [← hsucc]; exact (hA (independentFieldOf S hind) _ _ _ ha ha).2.2.1
  have inv' : ∀ {i : ℕ} {a : S.K}, AlgOfSize2 (G^[i] g) S.y a → AlgOfSize2 (G^[i + 1] g) S.y a⁻¹ :=
    fun ha => by rw [← hsucc]; exact (hA (independentFieldOf S hind) _ _ _ ha ha).2.2.2.1
  have sub' : ∀ {i : ℕ} {a b : S.K}, AlgOfSize2 (G^[i] g) S.y a → AlgOfSize2 (G^[i] g) S.y b →
      AlgOfSize2 (G^[i + 2] g) S.y (a - b) := fun ha hb => by
    rw [sub_eq_add_neg]; exact add' (up (Nat.le_succ _) ha) (neg' hb)
  have div' : ∀ {i : ℕ} {a b : S.K}, AlgOfSize2 (G^[i] g) S.y a → AlgOfSize2 (G^[i] g) S.y b →
      AlgOfSize2 (G^[i + 2] g) S.y (a / b) := fun ha hb => by
    rw [div_eq_mul_inv]; exact mul' (up (Nat.le_succ _) ha) (inv' hb)
  have sum' : ∀ {i k : ℕ} (t : Fin k → S.K), 1 ≤ i → k ≤ g → (∀ j, AlgOfSize2 (G^[i] g) S.y (t j)) →
      AlgOfSize2 (G^[i + 1] g) S.y (∑ j, t j) := fun t hi hk ht => by
    rw [← hsucc]; exact algOfSize_sum hR hind t ht (by simpa using hcard hi hk)
  have hZeroSize : AlgOfSize2 (G^[1] g) S.y 0 :=
    algOfSize_mono6 (by have := hG.add_le_iterate 1 g; omega) (algOfSize_zero3 S.y)
  have hSizeOne : AlgOfSize2 (G^[2] g) S.y 1 := by
    have h := (hA (independentFieldOf S hind) _ _ _ hZeroSize hZeroSize).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
    rw [hsucc] at h
    simpa using h
  have hDTSize : ∀ j i, AlgOfSize2 (G^[2] g) S.y (S.D j (S.T i)) := fun j i => by
    rw [S.dual]
    split_ifs
    · exact hSizeOne
    · exact up (by norm_num) hZeroSize
  have hBoundedDer : S.IndependentVerticalDerivations (G^[2] g) S.D :=
    ⟨fun a x hx => S.vertical a x hx, linearIndependent_derivations S, hDTSize⟩
  have hIterProp : ∀ i, S.Size2 (G^[i] g) := fun i => size_mono15 (hG.le_growth_iterate i g) hS
  have hBoundedV : S.IndependentVerticalDerivations (G^[2] g) v := bounded_independent_derivations_mono (hG.le_growth_iterate 2 g) hWitness
  have expand : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) → d = ∑ j, d (S.T j) • S.D j :=
    fun d hd => hComp S.K S.κ S.s S.T S.D S.basis ⟨fun i x hx => S.vertical i x hx, S.dual⟩ d hd
  obtain ⟨-, -, -, hDLast⟩ := hDL S g (Fin r') v hS hWitness
  obtain ⟨nu, u, hUProp, hUExtra⟩ := hDLast Empty (fun e => e.elim) (fun m => m.elim) (fun m => m.elim)
  set V := Sum.elim v u with hVDef
  have hV2 : S.IndependentVerticalDerivations (G^[2] g) V := bounded_independent_derivations_mono (hG.iterate_growth_le_tower (i :=
      1) (by norm_num) le_rfl) hUProp
  obtain ⟨-, -, hc3, -⟩ := hDL S (G^[2] g) _ V (hIterProp 2) hV2
  have hDSpan : ∀ j, S.D j ∈ Submodule.span S.K (Set.range V) := fun j =>
    (hUExtra (S.D j)).2 ⟨fun x hx => S.vertical j x hx, fun m => m.elim⟩
  choose cf hcf using fun j => (Submodule.mem_span_range_iff_exists_fun S.K).1 (hDSpan j)
  have hCfSize : ∀ j a, AlgOfSize2 (G^[3] g) S.y (cf j a) := fun j a => by
    rw [← hsucc]; exact hc3 (cf j) (fun i => by rw [hcf j]; exact hDTSize j i) a
  obtain ⟨-, hvBound5, -, -⟩ := hDL S (G^[2] g) _ v (hIterProp 2) hBoundedV
  obtain ⟨-, hDBound19, -, -⟩ := hDL S (G^[2] g) _ S.D (hIterProp 2) hBoundedDer
  have hf2 : ∀ i, AlgOfSize2 (G^[2] g) S.y (f i) := fun i => up (Nat.zero_le 2) (hfGamma i).1
  have hGammaSize : ∀ i, AlgOfSize2 (G^[2] g) S.y (γ i) := fun i => up (Nat.zero_le 2) (hfGamma i).2
  have hvf : ∀ a i, AlgOfSize2 (G^[3] g) S.y (v a (f i)) := fun a i =>
      by rw [← hsucc]; exact hvBound5 a _ (hf2 i)
  have hVGammaSize : ∀ a i, AlgOfSize2 (G^[3] g) S.y (v a (γ i)) := fun a i =>
      by rw [← hsucc]; exact hvBound5 a _ (hGammaSize i)
  have hDf : ∀ j i, AlgOfSize2 (G^[3] g) S.y (S.D j (f i)) := fun j i => by
    rw [← hsucc]; exact hDBound19 j _ (hf2 i)
  have hDGammaSize : ∀ j i, AlgOfSize2 (G^[3] g) S.y (S.D j (γ i)) := fun j i => by
    rw [← hsucc]; exact hDBound19 j _ (hGammaSize i)
  have hq : ∀ (d : Derivation ℚ S.K S.K) i, AlgOfSize2 (G^[3] g) S.y (d (f i)) →
      AlgOfSize2 (G^[5] g) S.y (d (f i) / f i) := fun d i h => div' h (up (by norm_num) (hf2 i))
  have hDerivSize : ∀ d : Derivation ℚ S.K S.K, (∀ i, AlgOfSize2 (G^[3] g) S.y (d (f i))) →
      AlgOfSize2 (G^[7] g) S.y (logDerivPairing f γ d) := fun d h =>
    sum' (fun i => γ i * (d (f i) / f i)) (by norm_num) hn fun i =>
        mul' (up (by norm_num) (hGammaSize i)) (hq d i (h i))
  have hPairingSize : ∀ j a, AlgOfSize2 (G^[9] g) S.y (logDifferentialPairing f γ (S.D j) (v a)) := fun j a =>
    sum' (fun i => v a (γ i) * (S.D j (f i) / f i) - S.D j (γ i) *
        (v a (f i) / f i)) (by norm_num) hn fun i =>
      sub' (mul' (up (by norm_num) (hVGammaSize a i)) (hq _ i (hDf j i))) (mul' (up (by norm_num) (hDGammaSize j i))
          (hq _ i (hvf a i)))
  obtain ⟨dCoeff, hBD⟩ : ∃ dCoeff : Fin S.s → Fin r' → S.K, ∀ j a,
      dCoeff j a = logDifferentialPairing f γ (S.D j) (v a) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨sizeTerm, hSizeTermDef⟩ : ∃ sizeTerm : Fin nu → Fin S.s → S.K, ∀ k j, sizeTerm k j = cf j (.inr k) := ⟨_,
      fun _ _ => rfl⟩
  obtain ⟨powers, hPowersDef⟩ : ∃ powers : Fin S.s → S.K, ∀ j, powers j = logDerivPairing f γ (S.D j) := ⟨_, fun _ => rfl⟩
  obtain ⟨pairCoeff, hPairCoeffDef⟩ : ∃ pairCoeff : Fin r' × Fin r' → Fin S.s → S.K, ∀ p j,
      pairCoeff p j = dCoeff j p.1 * logDerivPairing f γ (v p.2) - dCoeff j p.2 * logDerivPairing f γ (v p.1) := ⟨_, fun _ _ =>
          rfl⟩
  have hSizeTermSize : ∀ k j, AlgOfSize2 (G^[12] g) S.y (sizeTerm k j) := fun k j => by
    rw [hSizeTermDef]; exact up (by norm_num) (hCfSize j _)
  have hPowersSize : ∀ j, AlgOfSize2 (G^[12] g) S.y (powers j) := fun j => by
    rw [hPowersDef]; exact up (by norm_num) (hDerivSize _ (hDf j))
  have hPairCoeffSize : ∀ p j, AlgOfSize2 (G^[12] g) S.y (pairCoeff p j) := fun p j => by
    rw [hPairCoeffDef, hBD, hBD]
    exact sub' (mul' (hPairingSize j p.1) (up (by norm_num) (hDerivSize _ (hvf p.2))))
      (mul' (hPairingSize j p.2) (up (by norm_num) (hDerivSize _ (hvf p.1))))

  have hDerivExpand : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) →
      d = ∑ a, (∑ j, cf j a * d (S.T j)) • V a := fun d hd => by
    conv_lhs => rw [expand d hd]
    simp_rw [← hcf, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have hVanishOnKappa : ∀ d ∈ W, ∀ x ∈ S.κ, d x = 0 := fun d hd =>
    ((hUExtra d).1 (Submodule.span_mono
      (Set.range_subset_iff.2 fun a => ⟨Sum.inl a, rfl⟩ : Set.range v ⊆ Set.range V) hd)).1
  have hDerivExpand3 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) →
      (d ∈ W ↔ ∀ k, ∑ j, sizeTerm k j * d (S.T j) = 0) := by
    intro d hd
    simp only [hSizeTermDef]
    constructor
    · intro hW k
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S.K).1 hW
      have h0 : ∑ x, ((∑ j, cf j x * d (S.T j)) - Sum.elim c 0 x) • V x = 0 := by
        simp_rw [sub_smul]
        rw [Finset.sum_sub_distrib, ← hDerivExpand d hd, Fintype.sum_sum_type]
        simp [hVDef, hc]
      have := Fintype.linearIndependent_iff.1 hUProp.2.1 _ h0 (.inr k)
      simpa [sub_eq_zero] using this
    · intro h
      rw [hDerivExpand d hd, Fintype.sum_sum_type]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)) ?_
      simp [h]
  have hDerivExpand4 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) →
      logDerivPairing f γ d = ∑ j, powers j * d (S.T j) := by
    intro d hd
    conv_lhs => rw [expand d hd]
    rw [← pairingMap_apply, map_sum]
    simp only [map_smul, pairingMap_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [hPowersDef, mul_comm]
  have hDerivCoeff : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) → ∀ a,
      bracketCorrectionForm f γ d (v a) = ∑ j, dCoeff j a * d (S.T j) := by
    intro d hd a
    conv_lhs => rw [expand d hd]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, bracketCorrectionForm_apply, hBD, mul_comm]
  have hPairingLinear : ∀ c : Fin r' → S.K, logDerivPairing f γ (∑ a, c a • v a) = ∑ a, c a * logDerivPairing f γ (v a) :=
      fun c => by
    rw [← pairingMap_apply, map_sum]
    simp only [map_smul, pairingMap_apply, smul_eq_mul]
  obtain ⟨i₀, hi₀⟩ := hGamma
  obtain ⟨w₀, hwZeroMem2, hw₀⟩ := hsurj (Pi.single i₀ 1)
  have hPairingOne : logDerivPairing f γ w₀ = 1 := by
    simp only [logDerivPairing, hw₀]
    simp [Pi.single_apply, hi₀]
  obtain ⟨a₀, ha₀⟩ : ∃ a, logDerivPairing f γ (v a) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S.K).1 hwZeroMem2
    rw [← hc, hPairingLinear] at hPairingOne
    simp [hcon] at hPairingOne
  have hDerivPair2 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) → ∀ a b,
      ∑ j, pairCoeff (a, b) j * d (S.T j) =
        bracketCorrectionForm f γ d (v a) * logDerivPairing f γ (v b) - bracketCorrectionForm f γ d (v b) * logDerivPairing f γ (v a) :=
            by
    intro d hd a b
    rw [hDerivCoeff d hd a, hDerivCoeff d hd b, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hPairCoeffDef]; ring
  have hKernelIff : ∀ d ∈ pairingKernel W f γ, ((∀ x ∈ pairingKernel W f γ, bracketCorrectionForm f γ d x = 0) ↔
      ∀ a b, bracketCorrectionForm f γ d (v a) * logDerivPairing f γ (v b) - bracketCorrectionForm f γ d (v b) *
          logDerivPairing f γ (v a) = 0) := by
    intro d _
    constructor
    · intro h a b
      have hx : logDerivPairing f γ (v b) • v a - logDerivPairing f γ (v a) • v b ∈ pairingKernel W f γ := by
        refine mem_pairingKernel.2 ⟨W.sub_mem (W.smul_mem _ (Submodule.subset_span ⟨a, rfl⟩))
          (W.smul_mem _ (Submodule.subset_span ⟨b, rfl⟩)), ?_⟩
        rw [← pairingMap_apply, map_sub, map_smul, map_smul, pairingMap_apply, pairingMap_apply,
            smul_eq_mul,
          smul_eq_mul]
        ring
      have := h _ hx
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
      linear_combination this
    · intro h x hx
      obtain ⟨hxW, hx0⟩ := mem_pairingKernel.1 hx
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun S.K).1 hxW
      rw [hPairingLinear] at hx0
      have key : logDerivPairing f γ (v a₀) * bracketCorrectionForm f γ d (∑ a, c a • v a) = 0 := by
        rw [map_sum, Finset.mul_sum]
        calc ∑ a, logDerivPairing f γ (v a₀) * bracketCorrectionForm f γ d (c a • v a)
            = ∑ a, bracketCorrectionForm f γ d (v a₀) * (c a * logDerivPairing f γ (v a)) :=
              Finset.sum_congr rfl fun a _ => by
                rw [map_smul, smul_eq_mul]
                linear_combination c a * h a a₀
          _ = 0 := by rw [← Finset.mul_sum, hx0, mul_zero]
      exact (mul_eq_zero.1 key).resolve_left ha₀
  have hKernelMem : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) → (d ∈ pairingKernel W f γ ↔
      (∀ k, ∑ j, sizeTerm k j * d (S.T j) = 0) ∧ ∑ j, powers j * d (S.T j) = 0) := fun d hd => by
    rw [mem_pairingKernel, hDerivExpand3 d hd, hDerivExpand4 d hd]
  have hDerivExpand2 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) →
      (d ∈ bilinearRadical (pairingKernel W f γ) (bracketCorrectionForm f γ) ↔ ((∀ k, ∑ j, sizeTerm k j * d (S.T j) = 0) ∧
        ∑ j, powers j * d (S.T j) = 0) ∧ ∀ p, ∑ j, pairCoeff p j * d (S.T j) = 0) := fun d hd => by
    rw [mem_bilinearRadical, ← hKernelMem d hd]
    constructor
    · rintro ⟨hH, h⟩
      exact ⟨hH, fun ⟨a, b⟩ => by rw [hDerivPair2 d hd]; exact (hKernelIff d hH).1 h a b⟩
    · rintro ⟨hH, h⟩
      exact ⟨hH, (hKernelIff d hH).2 fun a b => by rw [← hDerivPair2 d hd]; exact h (a, b)⟩

  obtain ⟨-, -, -, hDLastZero⟩ := hDL S (G^[12] g) (Fin 0) (fun a => a.elim0) (hIterProp 12)
    ⟨fun a => a.elim0, linearIndependent_empty_type, fun a => a.elim0⟩
  obtain ⟨nR, coords, hCoordSpec, hCoordSize⟩ := hDLastZero ((Fin nu ⊕ Unit) ⊕ (Fin r' × Fin r'))
    (Sum.elim (Sum.elim sizeTerm fun _ => powers) pairCoeff)
    (by rintro ((k | _) | p) i; exacts [hSizeTermSize k i, hPowersSize i, hPairCoeffSize p i]) (fun _ a => a.elim0)
  have hCoordSpan : Submodule.span S.K (Set.range coords) = bilinearRadical (pairingKernel W f γ) (bracketCorrectionForm f γ) := by
    have hr : Set.range (Sum.elim (fun a : Fin 0 => a.elim0) coords) = Set.range coords := by
      rw [Set.Sum.elim_range]
      simp
    ext d
    rw [← hr, hCoordSize]
    constructor
    · rintro ⟨hd, h⟩
      exact (hDerivExpand2 d hd).2 ⟨⟨fun k => h (.inl (.inl k)), h (.inl (.inr ()))⟩, fun p => h (.inr p)⟩
    · intro hd
      have hVanish65 : ∀ x ∈ S.κ, d x = 0 := hVanishOnKappa d (mem_pairingKernel.1 (mem_bilinearRadical.1 hd).1).1
      obtain ⟨⟨h1, h2⟩, h3⟩ := (hDerivExpand2 d hVanish65).1 hd
      exact ⟨hVanish65, by rintro ((k | _) | p); exacts [h1 k, h2, h3 p]⟩
  have hCoordBounded : S.IndependentVerticalDerivations (G^[13] g) coords := by
    have hli : LinearIndependent S.K coords := by
      have := (linearIndependent_sum.1 hCoordSpec.2.1).2.1
      rwa [Sum.elim_comp_inr] at this
    have : S.IndependentVerticalDerivations (G (G^[12] g)) coords := ⟨fun a => hCoordSpec.1 (.inr a), hli, fun a i =>
        hCoordSpec.2.2 (.inr a) i⟩
    rwa [hsucc] at this
  have hJointMem2 : ∀ a, coords a ∈ bilinearRadical (pairingKernel W f γ) (bracketCorrectionForm f γ) := fun a =>
    hCoordSpan ▸ Submodule.subset_span ⟨a, rfl⟩
  obtain ⟨-, -, -, exists_bounded_complement⟩ := hDL S (G^[13] g) _ coords (hIterProp 13) hCoordBounded
  obtain ⟨compBasis, h, hFamilySpec, hCompExtra⟩ := exists_bounded_complement (Fin nu ⊕ Unit) (Sum.elim sizeTerm fun _ => powers)
    (by rintro (k | _) i; exacts [up (by norm_num) (hSizeTermSize k i), up (by norm_num) (hPowersSize i)])
    (by
      intro m a
      have := (hKernelMem (coords a) (hCoordBounded.1 a)).1 (mem_bilinearRadical.1 (hJointMem2 a)).1
      rcases m with k | _
      exacts [this.1 k, this.2])
  have hSpanKernel : Submodule.span S.K (Set.range (Sum.elim coords h)) = pairingKernel W f γ := by
    ext d
    rw [hCompExtra]
    constructor
    · rintro ⟨hd, hm⟩
      exact (hKernelMem d hd).2 ⟨fun k => hm (.inl k), hm (.inr ())⟩
    · intro hd
      have hVanish65 := hVanishOnKappa d (mem_pairingKernel.1 hd).1
      obtain ⟨h1, h2⟩ := (hKernelMem d hVanish65).1 hd
      exact ⟨hVanish65, by rintro (k | _); exacts [h1 k, h2]⟩
  have hF0 : S.IndependentVerticalDerivations (G^[14] g) (Sum.elim coords h) := by
    rwa [hsucc] at hFamilySpec
  have hCombinedMem2 : ∀ x, Sum.elim coords h x ∈ pairingKernel W f γ := fun x =>
      hSpanKernel ▸ Submodule.subset_span ⟨x, rfl⟩
  obtain ⟨-, -, -, exists_bounded_family⟩ := hDL S (G^[14] g) _ (Sum.elim coords h) (hIterProp 14) hF0
  obtain ⟨ne, e, heBound5, heSpan⟩ := exists_bounded_family (Fin nu) sizeTerm (fun k i => up (by norm_num) (hSizeTermSize k i))
    (fun k x => (hDerivExpand3 _ (hF0.1 x)).1 (mem_pairingKernel.1 (hCombinedMem2 x)).1 k)
  have hSpanW : Submodule.span S.K (Set.range (Sum.elim (Sum.elim coords h) e)) = W := by
    ext d
    rw [heSpan]
    exact ⟨fun ⟨hd, hm⟩ => (hDerivExpand3 d hd).2 hm, fun hd => ⟨hVanishOnKappa d hd, (hDerivExpand3 d (hVanishOnKappa d hd)).1 hd⟩⟩
  have hDisjointE : Disjoint (pairingKernel W f γ) (Submodule.span S.K (Set.range e)) := by
    have := (linearIndependent_sum.1 heBound5.2.1).2.2
    rwa [Sum.elim_comp_inl, Sum.elim_comp_inr, hSpanKernel] at this
  have hEIndep : LinearIndependent S.K e := by
    have := (linearIndependent_sum.1 heBound5.2.1).2.1
    rwa [Sum.elim_comp_inr] at this
  have hEMem : ∀ k, e k ∈ W := fun k => hSpanW ▸ Submodule.subset_span ⟨.inr k, rfl⟩
  have hne1 : ne ≤ 1 := by
    let φ : (Fin ne → S.K) →ₗ[S.K] S.K := pairingMap f γ ∘ₗ Fintype.linearCombination S.K e
    have hφ : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro t ht
      have hmem : ∑ k, t k • e k ∈ pairingKernel W f γ :=
        mem_pairingKernel.2 ⟨W.sum_mem fun k _ => W.smul_mem _ (hEMem k), by
          rw [← pairingMap_apply]; exact ht⟩
      have hSumMem : ∑ k, t k • e k ∈ Submodule.span S.K (Set.range e) :=
        Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      exact funext (Fintype.linearIndependent_iff.1 hEIndep t
          (Submodule.disjoint_def.1 hDisjointE _ hmem hSumMem))
    have := LinearMap.finrank_le_finrank_of_injective hφ
    simpa using this
  have hNeNeZero : ne ≠ 0 := by
    rintro rfl
    have hr : Set.range (Sum.elim (Sum.elim coords h) e) = Set.range (Sum.elim coords h) := by
      rw [Set.Sum.elim_range (Sum.elim coords h) e]
      simp
    have hwZeroMem : w₀ ∈ pairingKernel W f γ := by
      rw [← hSpanKernel, ← hr, hSpanW]
      exact hwZeroMem2
    rw [(mem_pairingKernel.1 hwZeroMem).2] at hPairingOne
    exact zero_ne_one hPairingOne
  obtain rfl : ne = 1 := by omega
  let b : (Fin nR ⊕ Fin compBasis) ⊕ Unit → Derivation ℚ S.K S.K := Sum.elim (Sum.elim coords h) fun _ => e 0
  have hbEq2 : b = Sum.elim (Sum.elim coords h) e ∘ Sum.map id (fun _ => (0 : Fin 1)) := by
    funext x
    rcases x with x | _ <;> rfl
  have hInjMap : Function.Injective (Sum.map id (fun _ : Unit =>
      (0 : Fin 1)) : (Fin nR ⊕ Fin compBasis) ⊕ Unit → _) :=
    Sum.map_injective.2 ⟨Function.injective_id, fun _ _ _ => rfl⟩
  have hBBounded : S.IndependentVerticalDerivations (G^[15] g) b := by
    have : S.IndependentVerticalDerivations (G (G^[14] g)) b := by
      rw [hbEq2]
      exact ⟨fun x => heBound5.1 _, heBound5.2.1.comp _ hInjMap, fun x i => heBound5.2.2 _ i⟩
    rwa [hsucc] at this
  have hrange : Set.range b = Set.range (Sum.elim (Sum.elim coords h) e) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rcases y with y | _
      exacts [⟨.inl y, rfl⟩, ⟨.inr 0, rfl⟩]
    · rintro ⟨y, rfl⟩
      rcases y with y | k
      · exact ⟨.inl y, rfl⟩
      · exact ⟨.inr (), by rw [Subsingleton.elim k 0]; rfl⟩
  obtain ⟨-, hRangeAux⟩ := radical_finrank_lt_card hi₀ hsurj hinj
  have hRangeLe : Submodule.span S.K (Set.range h) ≤ pairingKernel W f γ :=
    hSpanKernel ▸ Submodule.span_mono (Set.range_subset_iff.2 fun a => ⟨.inr a, rfl⟩)
  obtain ⟨-, hIndepAux⟩ := finrank_add_two_le hi₀ hinj hRangeLe
  have hHIndep : LinearIndependent S.K h := by
    have := (linearIndependent_sum.1 hFamilySpec.2.1).2.1
    rwa [Sum.elim_comp_inr] at this
  rw [← hCoordSpan, finrank_span_eq_card hCoordBounded.2.1, Fintype.card_fin, Fintype.card_fin] at hRangeAux
  rw [finrank_span_eq_card hHIndep, Fintype.card_fin, Fintype.card_fin] at hIndepAux
  have hDisjointH : Disjoint (bilinearRadical (pairingKernel W f γ) (bracketCorrectionForm f γ)) (Submodule.span S.K
      (Set.range h)) := by
    have := (linearIndependent_sum.1 hFamilySpec.2.1).2.2
    rwa [Sum.elim_comp_inl, Sum.elim_comp_inr, hCoordSpan] at this
  have hHLeSup : pairingKernel W f γ ≤
      bilinearRadical (pairingKernel W f γ) (bracketCorrectionForm f γ) ⊔ Submodule.span S.K (Set.range h) := by
    intro x hx
    rw [← hSpanKernel, Set.Sum.elim_range, Submodule.span_union, hCoordSpan] at hx
    exact hx
  have he0 : logDerivPairing f γ (e 0) ≠ 0 := fun h0 =>
    hEIndep.ne_zero 0 (Submodule.disjoint_def.1 hDisjointE _ (mem_pairingKernel.2 ⟨hEMem 0, h0⟩)
      (Submodule.subset_span ⟨0, rfl⟩))
  refine ⟨nR, compBasis, b, hRangeAux, hIndepAux, bounded_independent_derivations_mono ?_ hBBounded, ?_, ?_, ?_, he0, ?_, ?_⟩
  · exact (hG.iterate_growth_le_tower (by norm_num : 15 ≤ 99) le_rfl).trans (hL.2 g)
  · rw [hrange, hSpanW]
  · show IsLieClosed (Submodule.span S.K (Set.range coords))
    rw [hCoordSpan]
    exact radical_bracket_closed hBAux hinv
  · intro x
    exact (mem_pairingKernel.1 (hCombinedMem2 x)).2
  · intro a x
    exact (pairing_bracket_eq_form hBAux (mem_bilinearRadical.1 (hJointMem2 a)).1 (hCombinedMem2 x)).trans
      ((mem_bilinearRadical.1 (hJointMem2 a)).2 _ (hCombinedMem2 x))
  · exact chartMatrix_det_ne_zero hBAux hRangeLe hDisjointH hHLeSup hHIndep rfl

end ArithmeticCore.V.Main7.stages2
