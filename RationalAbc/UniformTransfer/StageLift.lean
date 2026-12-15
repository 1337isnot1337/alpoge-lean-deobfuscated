import RationalAbc.UniformTransfer.RelationProducts
import RationalAbc.UniformTransfer.FrobeniusLifts
import RationalAbc.UniformTransfer.CertificateParameters
import RationalAbc.UniformTransfer.SubmoduleBounds
import RationalAbc.ProductCutoff

/-!
# Lifting a stage to the extended filtration

Assume 0 < J, the selection input at height J, the cardinalities at most
k, 0 < n ≤ k and s ≤ k, as in `stage_lift`. Let P lie in the
stage-(i + 1) increment (Preliminary.newStage … i) of the original null
filtration, with i < s. The substitution of P has weight at most the stage
degree bound for the coordinate weights. Its homogenization to that bound
lies in stage i + 1 of the extended null filtration.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support RationalAbcReading.WeightedPoint
open RationalAbcReading.Membership
open RationalAbcReading.Preliminary (pow_mem_weightAtMost)

noncomputable section

namespace RationalAbcReading.UniformTransfer

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ}

-- Project 11 · P.M39741 · lines 14–25
private theorem mem_weightAtMost_combination {ω ω₁ ω₂ : L → ℝ} {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ l, ω l ≤ x * ω₁ l + y * ω₂ l) {P : WittCoordinatePolynomial K dep} (h₁ : P ∈ weightAtMost p dep K ω₁ a)
    (h₂ : P ∈ weightAtMost p dep K ω₂ b) : P ∈ weightAtMost p dep K ω (x * a + y * b) := mem_weightAtMost_iff.2 fun m hm => by
  have e : ∀ m : WittMultiIndex dep,
      indexWeight p (fun l => x * ω₁ l + y * ω₂ l) m = x * indexWeight p ω₁ m + y * indexWeight p ω₂ m := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp [indexWeight]
    | add a b ha hb => rw [indexWeight_add, indexWeight_add, indexWeight_add, ha, hb]; ring
    | single v c => simp only [indexWeight, Finsupp.weight_single, nsmul_eq_mul]; ring
  refine (indexWeight_mono h m).trans ((e m).le.trans (add_le_add ?_ ?_))
  · exact mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 h₁ m hm) hx
  · exact mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 h₂ m hm) hy

-- Project 11 · P.M39741 · lines 27–30
private theorem one_weightAtMost {ω : L → ℝ} {x : ℝ} (hx : 0 ≤ x) :
    (1 : WittCoordinatePolynomial K dep) ∈ weightAtMost p dep K ω x := by
  refine weightAtMost_mono hx ?_
  simpa using pow_mem_weightAtMost (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0

end Degrees

-- Project 11 · P.M39741 · lines 34–37
private theorem nullFiltration_monotone {ι κ φ : Type} {p : ℕ} {K : Type} [Field K] {n k : ℕ}
    {r : WittFamily p κ (WittCoordinatePolynomial K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → WittCoordinatePolynomial K fun _ : ι => n} :
    Monotone (nullFiltration p K n k r τ γ U) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

-- Project 11 · P.M39741 · lines 39–56
private theorem stageDegree_le_budget {n k : ℕ} (hk : 1 ≤ k) {γ : ℕ → ℝ} {j : ℕ}
    (h : γ j ≤ (k : ℝ) ^ 2 / 4) :
    stageDegreeBound n k γ j + ((n + 1) * k ^ 2 * k + n * k) ≤ extendedDegreeBound n k := by
  have h1 : ⌈(weightDenominator n k : ℝ) * γ j⌉₊ ≤ (n + 1) * k ^ 4 := Nat.ceil_le.2 <| by
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    rw [weightDenominator]
    push_cast
    ring
  have hPowMono : ∀ a ≤ 5, (n + 1) * k ^ a ≤ (n + 1) * k ^ 5 := fun a ha =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
  have h2 := hPowMono 4 (by norm_num)
  have h3 := hPowMono 3 (by norm_num)
  have h4 := hPowMono 1 (by norm_num)
  have e : extendedDegreeBound n k = 12 * ((n + 1) * k ^ 5) := by rw [extendedDegreeBound, weightDenominator]; ring
  have hPowMulEq : (n + 1) * k ^ 2 * k = (n + 1) * k ^ 3 := by ring
  have e1 : (n + 1) * k ^ 1 = n * k + k := by ring
  rw [stageDegreeBound, e, hPowMulEq]
  omega

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

-- Project 11 · P.M39741 · lines 60–213
theorem stage_lift (hn : 0 < n) (hι : Fintype.card ι ≤ k)
    (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k) (hnk : n ≤ k) (hs : s ≤ k)
    {Q₀ : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (hIndexJ : 0 < J)
    (hC : SelectionInput s k Q₀ J z ρ u g τ γ) (p : ℕ) [Fact p.Prime] {i : ℕ} (hi : i <
        s)
    {P : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι => n}
    (hP : P ∈ Preliminary.newStage p n k (relationFamily p n ρ) τ γ (liftedFactorPowers p n u g) i) :
    extendedSubstitution (s := s) (φ := φ) p (PrimeFieldClosure p) n k τ P ∈
        weightAtMost p _ (PrimeFieldClosure p) (coordinateWeights (s := s) n k τ) (stageDegreeBound n k γ i) ∧
      homogenizeToStage (s := s) p (PrimeFieldClosure p) n k hn τ (stageDegreeBound n k γ i)
          (extendedSubstitution (s := s) p (PrimeFieldClosure p) n k τ P) ∈
        nullFiltration p (PrimeFieldClosure p) n (extendedSize k) (extendedRelationFamily (s := s) p n k τ ρ u)
          (extendedWeights (s := s) n k τ u) (extendedThreshold k γ) (extendedFactorPowers (s := s) p n g) (i + 1) := by
  have hk : 1 ≤ k := hn.trans_le hnk
  have hp : (p : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨hTauMem, gammaSize, evenPairIndex⟩ := parameters_of_certificate hφ hn hnk hIndexJ hC
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨(hTauMem l).1, (hC.1 l).2⟩
  have hρ : ∀ i, (ρ i).totalDegree ≤ k := fun i => (hC.2.1 i).1.1
  have hEvenPairReal : 4 * (extendedDegreeBound n k : ℝ) + 2 * k ≤ extendedSize k := by exact_mod_cast evenPairIndex
  have hKNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hDegNonneg : (0 : ℝ) ≤ extendedDegreeBound n k := Nat.cast_nonneg _
  have mul : ∀ {a b : ℕ} {F G : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ExtendedVariables ι φ s => n},
      F ∈ weightAtMost p _ _ (coordinateWeights n k τ) a → G ∈ weightAtMost p _ _ (coordinateWeights n k τ) b →
      homogenizeToStage p _ n k hn τ (a + b) (F * G) =
        homogenizeToStage p _ n k hn τ a F * homogenizeToStage p _ n k hn τ b G := fun hF hG => by
    rw [homogenizeToStage, mul_add]
    exact homogenizeWitt_mul ((mem_weightAtMost_iff_weightedDegree _ _).1 hF) ((mem_weightAtMost_iff_weightedDegree _ _).1 hG)
  have dg : ∀ (a : ℕ) {d : ℝ} {F : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ExtendedVariables ι φ s => n},
      F ∈ weightAtMost p _ _ 1 d → homogenizeToStage p _ n k hn τ a F ∈ weightAtMost p _ _ 1 (d + a) :=
    fun a d F hF => by
    have := homogenizeWitt_degree_bound (hn := hn) (k := k) (τ := τ) (N := p ^ (n - 1) * a) hF
    rwa [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp] at this
  set Φ := extendedSubstitution (s := s) (φ := φ) p (PrimeFieldClosure p) n k τ
  have cof : ∀ A ∈ weightAtMost p (fun _ : ι => n) (PrimeFieldClosure p) 1 k,
      Φ A ∈ weightAtMost p _ _ (coordinateWeights n k τ) ((n + 1) * k ^ 2 * k + n * k : ℕ) ∧
        Φ A ∈ weightAtMost p _ _ 1 (n * k) := fun A hA => by
    have h2 := substitution_degree_bound (s := s) (φ := φ) k τ hn hA (mem_weightAtMost_combination
      (x := ((n + 1) * k ^ 2 : ℕ)) (Nat.cast_nonneg _) le_rfl
      (fun l => by rw [Pi.one_apply, mul_one, zero_mul, add_zero]; exact Nat.cast_le.2 (hTauMem l).2.2)
      hA hA)
    refine ⟨weightAtMost_mono ?_ h2.1, h2.2⟩
    push_cast
    linarith
  induction i using Nat.strong_induction_on generalizing P with
  | _ i ih =>
  obtain ⟨-, -, d1, d2, d3⟩ := gammaSize i hi
  have hDegLe : (n : ℝ) * k + stageDegreeBound n k γ i ≤ extendedDegreeBound n k := by exact_mod_cast d2
  have wt : Φ P ∈ weightAtMost p _ _ (coordinateWeights n k τ) (stageDegreeBound n k γ i) := by
    refine weightAtMost_mono ?_ (substitution_degree_bound k τ hn hP.1.1 (mem_weightAtMost_combination
      (Nat.cast_nonneg (weightDenominator n k)) zero_le_one
      (fun l => by rw [Pi.one_apply, mul_one]; exact (hTauMem l).2.1) hP.1.2 hP.1.1)).1
    linarith
  have hDegBound := weightAtMost_mono hDegLe (dg (stageDegreeBound n k γ i) (cof P hP.1.1).2)
  refine ⟨wt, ?_⟩
  rw [null_succ_eq_sup_stage]
  refine Submodule.mem_sup_right ⟨⟨weightAtMost_mono (by linarith) hDegBound, ?_⟩,
    (Submodule.mem_iInf _).2 fun f => ?_⟩
  · have h2 : homogenizeToStage p _ n k hn τ (stageDegreeBound n k γ i) (Φ P) ∈
        weightAtMost p _ _ (coordinateWeights n k τ) (stageDegreeBound n k γ i) :=
      (mem_weightAtMost_iff_weightedDegree _ _).2 fun a ha =>
        le_of_eq (homogenizeWitt_mem_homogeneous ((mem_weightAtMost_iff_weightedDegree _ _).1 wt) ha)
    have h3 := homogenizeWitt_aux_weight (hn := hn) (k := k) (τ := τ)
      (N := p ^ (n - 1) * stageDegreeBound n k γ i)
      (substitution_aux_weight_zero (p := p) (s := s) (φ := φ) k τ P)
    have t0 : 0 ≤ unitWeight n k := by
      unfold unitWeight weightSlack heightScale; positivity
    refine weightAtMost_mono (by linarith) (mem_weightAtMost_combination
      (y := ∑ l, |extendedWeights (s := s) n k τ u l|) t0
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun l => ?_) h2 h3)
    have h4 := (le_abs_self _).trans (Finset.single_le_sum
      (f := fun l => |extendedWeights (s := s) n k τ u l|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l))
    rcases l with l | l | l
    · exact le_of_eq (by simp only [extendedWeights, coordinateWeights, factorCoordinateWeight]; ring)
    · exact le_of_eq (by simp only [extendedWeights, coordinateWeights, factorCoordinateWeight]; ring)
    · simpa only [coordinateWeights, factorCoordinateWeight, mul_zero, mul_one, zero_add] using h4
  set S := Submodule.span _ {extendedFactorPowers (s := s) p n g i f} ⊔
    relationSpace p (PrimeFieldClosure p) n (extendedSize k) (extendedRelationFamily (s := s) p n k τ ρ u) ⊔
    nullFiltration p (PrimeFieldClosure p) n (extendedSize k) (extendedRelationFamily (s := s) p n k τ ρ u)
      (extendedWeights (s := s) n k τ u) (extendedThreshold k γ) (extendedFactorPowers (s := s) p n g) i
  have s1 : Submodule.span _ {extendedFactorPowers (s := s) p n g i f} ⊔
      relationSpace p (PrimeFieldClosure p) n (extendedSize k) (extendedRelationFamily (s := s) p n k τ ρ u) ≤
          S :=
    le_sup_left
  have s2 : nullFiltration p (PrimeFieldClosure p) n (extendedSize k) (extendedRelationFamily (s := s) p n k τ ρ u)
      (extendedWeights (s := s) n k τ u) (extendedThreshold k γ) (extendedFactorPowers (s := s) p n g) i ≤ S :=
    le_sup_right
  obtain ⟨Z, hZSpec⟩ : ∃ Z : Submodule (PrimeFieldClosure p) (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι => n), ∀ X,
      X ∈ Z ↔ homogenizeToStage p _ n k hn τ (extendedDegreeBound n k) (Φ X) ∈
        S * weightAtMost p _ _ 1 (2 * (extendedDegreeBound n k : ℝ)) :=
    ⟨(S * weightAtMost p _ _ 1 (2 * (extendedDegreeBound n k : ℝ))).comap
      (({ toFun := homogenizeToStage p _ n k hn τ (extendedDegreeBound n k)
          map_add' := homogenizeWitt_add _
          map_smul' := homogenizeWitt_smul _ } : _ →ₗ[PrimeFieldClosure p] _) ∘ₗ Φ.toLinearMap),
      fun _ => Iff.rfl⟩
  obtain ⟨⟨du, -⟩, hCSecond, -⟩ := (hC.2.2 i hi).1 f
  have hNullProd : ∀ j ≤ i, nullFiltration p _ n k (relationFamily p n ρ) τ γ (liftedFactorPowers p n u g) j *
      weightAtMost p _ _ 1 k ≤ Z := by
    intro j hj
    induction j with
    | zero => exact (Submodule.bot_mul _).le.trans bot_le
    | succ j ihStep =>
      rw [null_succ_eq_sup_stage, Submodule.sup_mul]
      refine sup_le (ihStep (by omega)) (Submodule.mul_le.2 fun Q hQ A hA => ?_)
      obtain ⟨w, hw⟩ := ih j hj (by omega) hQ
      have hNullStep := stageDegree_le_budget (n := n) hk (gammaSize j (by omega)).2.1
      obtain ⟨b, hb⟩ : ∃ b, extendedDegreeBound n k = stageDegreeBound n k γ j + b :=
        Nat.exists_eq_add_of_le (by omega)
      have hb' : (n : ℝ) * k + b ≤ 2 * extendedDegreeBound n k := by
        exact_mod_cast (show n * k + b ≤ 2 * extendedDegreeBound n k by omega)
      have e := mul w (weightAtMost_mono (Nat.cast_le.2 (show _ ≤ b by omega)) (cof A hA).1)
      rw [← hb] at e
      rw [hZSpec, map_mul, e]
      exact Submodule.mul_mem_mul (s2 (nullFiltration_monotone hj hw))
        (weightAtMost_mono hb' (dg b (cof A hA).2))
  have hPMemZ : P ∈ Z := by
    refine (?_ : _ ≤ Z) ((Submodule.mem_iInf _).1 hP.2 f)
    rw [Submodule.sup_mul, Submodule.sup_mul]
    refine sup_le (sup_le ?_ ?_) (hNullProd i le_rfl) <;> refine Submodule.mul_le.2 fun c hc A hA => ?_
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hc
      rw [smul_mul_assoc]
      exact Z.smul_mem t ((hZSpec _).2
        (mul_le_mul' s1 le_rfl (lifted_factor_criterion hn hnk ρ p hτ hi f du hCSecond hA).2))
    · exact (hZSpec _).2
        (mul_le_mul' (le_sup_right.trans s1) le_rfl (transformed_relation_mul_bound hn hnk ρ u p hτ hρ hc hA).2)
  obtain ⟨a, ha⟩ : ∃ a, extendedDegreeBound n k = stageDegreeBound n k γ i + a :=
    Nat.exists_eq_add_of_le (by omega)
  have ha' : (a : ℝ) ≤ extendedDegreeBound n k := Nat.cast_le.2 (by omega)
  have hGLeK : (g i f : ℝ) ≤ k := Nat.cast_le.2 hCSecond
  have e := mul wt (one_weightAtMost (Nat.cast_nonneg a))
  have e1 : homogenizeToStage (ι := ι) (φ := φ) (s := s) p (PrimeFieldClosure p) n k hn τ a 1 =
      homogenizingPower p _ n hn ^ a := by
    rw [homogenizingPower, ← pow_mul]
    exact homogenizeWitt_one _
  rw [← ha, mul_one, e1] at e
  rw [hZSpec, e] at hPMemZ
  obtain ⟨α, β, γ', hα, hβ, hγ, hDecomp⟩ := exists_auxiliary_bezout_identity (k := k) hn τ ρ u p ⟨i, hi⟩ f a (g i f)
  have hFrobPow : extendedFactorPowers (ι := ι) (s := s) p n g i f =
      liftForm p _ _ (X (factorVariable ⟨i, hi⟩ f 0)) ^ g i f := by
    simp only [extendedFactorPowers, factorSlot, hi, ↓reduceDIte, map_X]
  rw [← hFrobPow] at hDecomp
  have hb := extended_relation_coeff_power_bound hn hk τ ρ u p (Sum.inr ((⟨i, hi⟩, f), 1))
  generalize homogenizeToStage p (PrimeFieldClosure p) n k hn τ (stageDegreeBound n k γ i) (Φ P) = T at hPMemZ hDegBound ⊢
  rw [← mul_one T, hDecomp, mul_add, mul_add, ← mul_assoc, mul_left_comm T, mul_left_comm T]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · have := Submodule.mul_mem_mul hPMemZ hα
    rw [mul_assoc S] at this
    exact mul_le_mul' le_rfl (mul_weightAtMost_le.trans (weightAtMost_mono
        (by linarith))) this
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (weightAtMost_mono (by linarith) (mul_mem_weightAtMost hDegBound hβ))
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_right hb))
      (weightAtMost_mono (by linarith) (mul_mem_weightAtMost hDegBound hγ))

end RationalAbcReading.UniformTransfer
