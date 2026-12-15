import EffectiveRoth.WitnessSpecs
import RationalAbc.Membership.FactorMembership
import RationalAbc.Membership.WeightTransfer
import RationalAbc.Membership.Weights

/-!
# Second-stage witness membership via binary-form decompositions

Reading edition of project 11 (`P.M46983`, lines 11–295), Alpöge–Anonymous–Claude.

Uses `BinaryFormDecompProp` together with stage-one witness membership
(`WitnessStageOne`) and the derivative-ideal span lemma (`mem_span_derivative_products`)
to place `liftForm p _ _ (X 0 * X 1) ^ (2 * H)` into stage 2 of `nullFiltration`.
-/

namespace EffectiveRothReading

open MvPolynomial
open RationalAbcReading
open RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates
open RationalAbcReading.Membership
open RationalAbcReading.WeightedCount.Support
open RationalAbcReading.WeightedPoint

noncomputable section

-- Project 11 · P.M46983 · lines 49–128
private theorem liftForm_X_eq {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {dep : ι → ℕ} (l : ι) (hl : 0 < dep l) :
    liftForm p dep K (X l) = X (⟨(l, 0), hl⟩ : WittCoordIdx dep) ^ p ^ (dep l - 1) := by
  rw [liftForm, aeval_X]
  exact congrArg (· ^ p ^ (dep l - 1))
    (Coord.coeff_index (p := p) (K := K) (⟨(l, 0), hl⟩ : WittCoordIdx dep))

private theorem embedTwoToThree_liftForm {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n)
    (g : MvPolynomial (Fin 2) (PrimeFieldClosure p)) :
    embedTwoToThree p n (liftForm p (constantDepth 2 n) (PrimeFieldClosure p) g) =
      liftForm p (constantDepth 3 n) (PrimeFieldClosure p) (rename Fin.castSucc g) := by
  have hn0 : 0 < n := hn
  have h : (embedTwoToThree p n).comp (liftForm p (constantDepth 2 n) (PrimeFieldClosure p)) =
      (liftForm p (constantDepth 3 n) (PrimeFieldClosure p)).comp (rename Fin.castSucc) := by
    refine algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X,
      liftForm_X_eq i hn0, liftForm_X_eq (Fin.castSucc i) hn0]
    exact (map_pow (embedTwoToThree p n) _ _).trans
      (congrArg (· ^ p ^ (n - 1))
        (rename_X (fun v : WittCoordIdx (constantDepth 2 n) =>
          (⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩ : WittCoordIdx (constantDepth 3 n))) _))
  exact DFunLike.congr_fun h g

private theorem indexWeight_single_apply {ι : Type} {p : ℕ} {dep : ι → ℕ} (ω : ι → ℝ)
    (v : WittCoordIdx dep) (m : ℕ) :
    indexWeight p ω (Finsupp.single v m) = m * (ω v.1.1 * coordWeight p v) := by
  rw [indexWeight, Finsupp.weight_apply,
    Finsupp.sum_single_index (h := fun (i : WittCoordIdx dep) (c : ℕ) =>
      c • (ω i.1.1 * coordWeight p i)) (zero_smul _ _),
    nsmul_eq_mul]

private theorem liftForm_X_mem_exactWeight {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n)
    (ω : Fin 3 → ℝ) (l : Fin 3) :
    liftForm p (constantDepth 3 n) (PrimeFieldClosure p) (X l) ∈
      exactWeight p (constantDepth 3 n) (PrimeFieldClosure p) ω (ω l) := by
  have hn0 : 0 < n := hn
  have hb : liftForm p (constantDepth 3 n) (PrimeFieldClosure p) (X l) =
      monomial (Finsupp.single (⟨(l, 0), hn0⟩ : WittCoordIdx (constantDepth 3 n)) (p ^ (n - 1)))
        1 := by
    rw [liftForm_X_eq l hn0]
    exact X_pow_eq_monomial
  refine mem_exactWeight_iff.2 fun a ha => ?_
  rw [hb] at ha
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha)
  refine (indexWeight_single_apply ω _ _).trans ?_
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ]
    congr 1
    omega
  show ((p ^ (n - 1) : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) = ω l
  rw [Nat.cast_pow, zero_add, pow_one, hpn]
  field_simp

private theorem liftForm_mem_weightAtMost_of_totalDegree_le {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hn : 1 ≤ n) {g : MvPolynomial (Fin 2) (PrimeFieldClosure p)} {m : ℕ}
    (hg : g.totalDegree ≤ m) :
    liftForm p (constantDepth 2 n) (PrimeFieldClosure p) g ∈
      weightAtMost p (constantDepth 2 n) (PrimeFieldClosure p) 1 m := by
  rw [← sum_homogeneousComponent g, map_sum]
  refine Submodule.sum_mem _ fun i hi =>
    relax_weight_bound (fun _ => le_rfl) ?_
      (exactWeight_implies_upper_bound
        (homogeneous_lift_exactWeight (fun _ => hn) (homogeneousComponent_isHomogeneous i g)))
  have := Finset.mem_range.1 hi
  exact_mod_cast (by omega : i ≤ m)

private theorem submodule_mul_mono_two {R A : Type} [CommSemiring R] [Semiring A] [Algebra R A]
    {M N P Q : Submodule R A} (h₁ : M ≤ P) (h₂ : N ≤ Q) : M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ hm _ hn => Submodule.mul_mem_mul (h₁ hm) (h₂ hn)

private theorem mul_mem_mul_weightAtMost {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    {M : Submodule K (WittCoordinatePolynomial K (constantDepth 3 n))} {a b : ℝ}
    {N c : WittCoordinatePolynomial K (constantDepth 3 n)}
    (hN : N ∈ M * weightAtMost p (constantDepth 3 n) K 1 a)
    (hc : c ∈ weightAtMost p (constantDepth 3 n) K 1 b) :
    N * c ∈ M * weightAtMost p (constantDepth 3 n) K 1 (a + b) := by
  have h : M * weightAtMost p (constantDepth 3 n) K 1 a *
        weightAtMost p (constantDepth 3 n) K 1 b ≤
      M * weightAtMost p (constantDepth 3 n) K 1 (a + b) := by
    rw [mul_assoc]
    exact submodule_mul_mono_two le_rfl
      (Submodule.mul_le.2 fun _ hx _ hy => mul_mem_weightAtMost hx hy)
  exact h (Submodule.mul_mem_mul hN hc)

private theorem relationSpace_mono_two {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : WittFamily p Unit (WittCoordinatePolynomial K (constantDepth 3 n))) (h : k ≤ k') :
    relationSpace p K n k r ≤ relationSpace p K n k' r := by
  refine Submodule.map_mono (inf_le_inf_left _ fun _ hx =>
    relax_weight_bound (fun _ => le_rfl) ?_ hx)
  exact_mod_cast h

-- Project 11 · P.M46983 · lines 130–295
/-- Stage-two witness membership: lifts the two binary-form decompositions of
`(X₀ X₁)^(2H)` via `BinaryFormDecompProp` and stage-one membership. -/
theorem witness_stage_two (hDecomp : BinaryFormDecompProp) {p : ℕ} [Fact p.Prime]
    {n k K e H δ : ℕ} {c lam s γ₀ : ℝ}
    {F : MvPolynomial (Fin 2) ℤ}
    {Q : WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n)}
    {f : MvPolynomial (Fin 2) (PrimeFieldClosure p)} {τ : Fin 3 → ℝ}
    (hn : 1 ≤ n) (hf0 : f ≠ 0) (hf : f.IsHomogeneous δ) (hδ : δ + K ≤ H) (hk : 5 * H + e ≤ k)
    (hQ : Q ∈ exactWeight p (constantDepth 2 n) (PrimeFieldClosure p) 1 e)
    (hMem : liftForm p (constantDepth 2 n) (PrimeFieldClosure p) f ∈ derivativeIdeal p c Q)
    (hStageOne : ∀ I : WittMultiIndex (constantDepth 2 n), indexWeight p 1 I ≤ c →
      ∃ P ∈ nullFiltration p (PrimeFieldClosure p) n k (valueRelationWitt p n F) τ
          (witnessStageWeight γ₀ (lam * (4 * H * (1 + s))))
          (fun j f => liftForm p _ _ (MvPolynomial.map (Int.castRingHom _) (witnessStageFactor j f)) ^
            witnessStageExponent K (3 * H) j f) 1,
        embedTwoToThree p n
            (liftForm p (constantDepth 2 n) (PrimeFieldClosure p) (X 1) ^ K *
              wittDerivative p (PrimeFieldClosure p) I Q) - P ∈
          relationSpace p (PrimeFieldClosure p) n (K + e) (valueRelationWitt p n F) *
            weightAtMost p (constantDepth 3 n) (PrimeFieldClosure p) 1 (K + e))
    (hτ0 : τ 0 ≤ (1 + s) * lam) (hτ1 : τ 1 ≤ (1 + s) * lam) :
    liftForm p (constantDepth 3 n) (PrimeFieldClosure p) (X 0 * X 1) ^ (2 * H) ∈
      nullFiltration p (PrimeFieldClosure p) n k (valueRelationWitt p n F) τ
        (witnessStageWeight γ₀ (lam * (4 * H * (1 + s))))
        (fun j f => liftForm p _ _ (MvPolynomial.map (Int.castRingHom _) (witnessStageFactor j f)) ^
          witnessStageExponent K (3 * H) j f) 2 := by
  have hk_cast : (5 * H + e : ℝ) ≤ k := by exact_mod_cast hk
  have hH_nonneg : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have he_nonneg : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hProdWeight : ∀ ω : Fin 3 → ℝ,
      liftForm p (constantDepth 3 n) (PrimeFieldClosure p) (X 0 * X 1) ^ (2 * H) ∈
        exactWeight p (constantDepth 3 n) (PrimeFieldClosure p) ω (((2 * H : ℕ) : ℝ) * (ω 0 + ω 1)) :=
    fun ω => by
      rw [map_mul]
      exact exactWeight_pow
        (exactWeight_mul (liftForm_X_mem_exactWeight hn ω 0) (liftForm_X_mem_exactWeight hn ω 1)) _
  have core : ∀ a : MvPolynomial (Fin 2) (PrimeFieldClosure p), a.totalDegree ≤ 4 * H →
      embedTwoToThree p n
          (liftForm p (constantDepth 2 n) (PrimeFieldClosure p) (a * (X 1 ^ (H - δ) * f))) ∈
        (relationSpace p (PrimeFieldClosure p) n k (valueRelationWitt p n F) ⊔
          nullFiltration p (PrimeFieldClosure p) n k (valueRelationWitt p n F) τ
            (witnessStageWeight γ₀ (lam * (4 * H * (1 + s))))
            (fun j f => liftForm p _ _
              (MvPolynomial.map (Int.castRingHom _) (witnessStageFactor j f)) ^
              witnessStageExponent K (3 * H) j f) 1) *
          weightAtMost p (constantDepth 3 n) (PrimeFieldClosure p) 1 k := by
    intro a ha
    have hfe : liftForm p (constantDepth 2 n) (PrimeFieldClosure p) f ∈
        exactWeight p (constantDepth 2 n) (PrimeFieldClosure p) 1 δ :=
      homogeneous_lift_exactWeight (fun _ => hn) hf
    have hSpan := mem_span_derivative_products hQ hfe hMem
    set c₀ := liftForm p (constantDepth 2 n) (PrimeFieldClosure p) (X 1 ^ (H - δ) * a) with hc₀
    have heq : liftForm p (constantDepth 2 n) (PrimeFieldClosure p) (a * (X 1 ^ (H - δ) * f)) =
        c₀ * liftForm p (constantDepth 2 n) (PrimeFieldClosure p) f := by
      rw [hc₀, ← map_mul]
      congr 1
      ring
    rw [heq]
    generalize liftForm p (constantDepth 2 n) (PrimeFieldClosure p) f = B at hSpan ⊢
    induction hSpan using Submodule.span_induction with
    | zero => rw [mul_zero c₀, map_zero (embedTwoToThree p n)]; exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [mul_add c₀ x y, map_add (embedTwoToThree p n)]
      exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      rw [mul_smul_comm r c₀ x, map_smul (embedTwoToThree p n)]
      exact Submodule.smul_mem _ r hx
    | mem x hx =>
      obtain ⟨I, hI, A, hA, rfl⟩ := hx
      obtain ⟨P, hP, hR⟩ := hStageOne I hI
      set C := embedTwoToThree p n
          (liftForm p (constantDepth 2 n) (PrimeFieldClosure p) (X 1 ^ (H - δ - K) * a) * A) with hC
      have hSplitPow : (X 1 : MvPolynomial (Fin 2) (PrimeFieldClosure p)) ^ (H - δ) =
          X 1 ^ K * X 1 ^ (H - δ - K) := by
        rw [← pow_add]
        congr 1
        omega
      have hsplit : embedTwoToThree p n (c₀ * (wittDerivative p (PrimeFieldClosure p) I Q * A)) =
          embedTwoToThree p n
              (liftForm p (constantDepth 2 n) (PrimeFieldClosure p) (X 1) ^ K *
                wittDerivative p (PrimeFieldClosure p) I Q) * C := by
        rw [hC, ← map_mul (embedTwoToThree p n), hc₀, hSplitPow]
        refine congrArg (embedTwoToThree p n) ?_
        simp only [map_mul, map_pow]
        ring
      have hC_weight : C ∈ weightAtMost p (constantDepth 3 n) (PrimeFieldClosure p) 1
          ((5 * H - K : ℕ) : ℝ) := by
        refine rename_mem_weightAtMost (φ := Fin.castSucc) (fun _ => rfl)
          (relax_weight_bound (fun _ => le_rfl) ?_
            (mul_mem_weightAtMost
              (liftForm_mem_weightAtMost_of_totalDegree_le hn (m := H - δ - K + 4 * H) ?_) hA))
        · rw [← Nat.cast_add]
          exact Nat.cast_le.2 (by omega)
        · exact (totalDegree_mul _ _).trans (add_le_add (totalDegree_X_pow _ _).le ha)
      rw [hsplit, ← sub_add_cancel
          (embedTwoToThree p n
            (liftForm p (constantDepth 2 n) (PrimeFieldClosure p) (X 1) ^ K *
              wittDerivative p (PrimeFieldClosure p) I Q)) P,
        add_mul _ P C]
      refine Submodule.add_mem _ ?_ ?_
      · have h1 := mul_mem_mul_weightAtMost hR hC_weight
        have h2 : relationSpace p (PrimeFieldClosure p) n (K + e) (valueRelationWitt p n F) *
              weightAtMost p (constantDepth 3 n) (PrimeFieldClosure p) 1
                ((K : ℝ) + e + ((5 * H - K : ℕ) : ℝ)) ≤
            relationSpace p (PrimeFieldClosure p) n k (valueRelationWitt p n F) *
              weightAtMost p (constantDepth 3 n) (PrimeFieldClosure p) 1 k :=
          submodule_mul_mono_two (relationSpace_mono_two _ (by omega)) fun _ hx =>
            relax_weight_bound (fun _ => le_rfl) (by
              have : K + e + (5 * H - K) ≤ k := by omega
              exact_mod_cast this) hx
        exact submodule_mul_mono_two le_sup_left le_rfl (h2 h1)
      · refine Submodule.mul_mem_mul (Submodule.mem_sup_right hP)
          (relax_weight_bound (fun _ => le_rfl) ?_ hC_weight)
        have : 5 * H - K ≤ k := by omega
        exact_mod_cast this
  obtain ⟨⟨a, b, ha, hb, hab⟩, ⟨a', b', ha', hb', hab'⟩⟩ :=
    hDecomp (PrimeFieldClosure p) f δ H hf0 hf (by omega)
  have place : ∀ (w : Fin 2) (a b : MvPolynomial (Fin 2) (PrimeFieldClosure p)),
      a.totalDegree ≤ 4 * H → b.totalDegree ≤ 4 * H →
      (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * f) + b * X w ^ (3 * H) →
      liftForm p (constantDepth 3 n) (PrimeFieldClosure p) (X 0 * X 1) ^ (2 * H) ∈
        (Submodule.span (PrimeFieldClosure p)
            {liftForm p (constantDepth 3 n) (PrimeFieldClosure p) (X (Fin.castSucc w)) ^ (3 * H)} ⊔
          relationSpace p (PrimeFieldClosure p) n k (valueRelationWitt p n F) ⊔
          nullFiltration p (PrimeFieldClosure p) n k (valueRelationWitt p n F) τ
            (witnessStageWeight γ₀ (lam * (4 * H * (1 + s))))
            (fun j f => liftForm p _ _
              (MvPolynomial.map (Int.castRingHom _) (witnessStageFactor j f)) ^
              witnessStageExponent K (3 * H) j f) 1) *
          weightAtMost p (constantDepth 3 n) (PrimeFieldClosure p) 1 k := by
    intro w a b ha hb hw
    have hE : liftForm p (constantDepth 3 n) (PrimeFieldClosure p) (X 0 * X 1) ^ (2 * H) =
        embedTwoToThree p n
            (liftForm p (constantDepth 2 n) (PrimeFieldClosure p) (a * (X 1 ^ (H - δ) * f))) +
          liftForm p (constantDepth 3 n) (PrimeFieldClosure p) (X (Fin.castSucc w)) ^ (3 * H) *
            embedTwoToThree p n (liftForm p (constantDepth 2 n) (PrimeFieldClosure p) b) := by
      have e1 : liftForm p (constantDepth 3 n) (PrimeFieldClosure p) (X 0 * X 1) ^ (2 * H) =
          embedTwoToThree p n
            (liftForm p (constantDepth 2 n) (PrimeFieldClosure p) ((X 0 * X 1) ^ (2 * H))) := by
        rw [embedTwoToThree_liftForm hn]
        simp
      have e2 : embedTwoToThree p n
            (liftForm p (constantDepth 2 n) (PrimeFieldClosure p) (X w ^ (3 * H))) =
          liftForm p (constantDepth 3 n) (PrimeFieldClosure p) (X (Fin.castSucc w)) ^ (3 * H) := by
        rw [embedTwoToThree_liftForm hn]
        simp
      rw [e1, hw, map_add, map_add,
        map_mul (liftForm p (constantDepth 2 n) (PrimeFieldClosure p)) b,
        map_mul (embedTwoToThree p n), e2]
      ring
    rw [hE]
    refine Submodule.add_mem _ (submodule_mul_mono_two (sup_le_sup_right le_sup_right _) le_rfl (core a ha)) ?_
    refine Submodule.mul_mem_mul
      (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (rename_mem_weightAtMost (φ := Fin.castSucc) (fun _ => rfl)
        (relax_weight_bound (fun _ => le_rfl) ?_ (liftForm_mem_weightAtMost_of_totalDegree_le hn hb)))
    have : 4 * H ≤ k := by omega
    exact_mod_cast this
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩)
  · refine relax_weight_bound (fun _ => le_rfl) ?_
      (exactWeight_implies_upper_bound (hProdWeight 1))
    simp only [Pi.one_apply]
    push_cast
    nlinarith
  · refine relax_weight_bound (fun _ => le_rfl) ?_
      (exactWeight_implies_upper_bound (hProdWeight τ))
    show ((2 * H : ℕ) : ℝ) * (τ 0 + τ 1) ≤ lam * (4 * H * (1 + s))
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hτ0 hτ1)
      (by positivity : (0 : ℝ) ≤ 2 * H)]
  · refine (Submodule.mem_iInf _).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · have h := place 0 a' b' ha' hb' hab'
      have hU : liftForm p (constantDepth 3 n) (PrimeFieldClosure p)
            (MvPolynomial.map (Int.castRingHom _) (witnessStageFactor 1 0)) ^
            witnessStageExponent K (3 * H) 1 0 =
          liftForm p (constantDepth 3 n) (PrimeFieldClosure p) (X (Fin.castSucc 0)) ^ (3 * H) := by
        show liftForm p (constantDepth 3 n) (PrimeFieldClosure p)
            (MvPolynomial.map (Int.castRingHom _) (X 0)) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h
    · have h := place 1 a b ha hb hab
      have hU : liftForm p (constantDepth 3 n) (PrimeFieldClosure p)
            (MvPolynomial.map (Int.castRingHom _) (witnessStageFactor 1 1)) ^
            witnessStageExponent K (3 * H) 1 1 =
          liftForm p (constantDepth 3 n) (PrimeFieldClosure p) (X (Fin.castSucc 1)) ^ (3 * H) := by
        show liftForm p (constantDepth 3 n) (PrimeFieldClosure p)
            (MvPolynomial.map (Int.castRingHom _) (X 1)) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h

end

end EffectiveRothReading
