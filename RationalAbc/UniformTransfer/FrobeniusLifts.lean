import RationalAbc.UniformTransfer.Homogenization
import RationalAbc.UniformTransfer.SubstitutionDegrees
import RationalAbc.UniformTransfer.BezoutIdentities
import RationalAbc.ProductCutoff

/-!
# Substituted factor powers

Under the hypotheses of `lifted_factor_criterion`: assume p is prime,
each τ_l lies in [0, 1/4], 0 < n ≤ k, j < s, the factor has degree at
most k and its exponent is at most k. Let A have unit weight at most k.
The substitution of the lifted factor power times A has weight at most
the extended degree bound for the coordinate weights. Its homogenization
to that bound lies in the product of two spaces. The first is spanned by
the extended factor power and the extended relation space. The second
consists of the polynomials of unit weight at most twice the bound.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support RationalAbcReading.WeightedPoint
open RationalAbcReading.Membership
open RationalAbcReading.Preliminary (pow_mem_weightAtMost)

noncomputable section

namespace RationalAbcReading.UniformTransfer

variable {ι κ φ : Type} {n s k : ℕ}

-- Project 11 · P.M67371 · lines 16–21
private theorem weight_map_domain {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain g a) = Finsupp.weight (fun v => w (g v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single u k => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]

-- Project 11 · P.M67371 · lines 23–26
private theorem weight_const_mul {σ : Type} (c : ℕ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * w v) a = c * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

-- Project 11 · P.M67371 · lines 28–36
private theorem weight_raiseIndex {σ τ : Type} (f : σ → τ) (e : σ → ℕ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (raiseIndex f e a) = Finsupp.weight (fun v => e v * w (f v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single u k =>
    rw [raiseIndex_single, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul,
      smul_eq_mul]
    ring

-- Project 11 · P.M67371 · lines 38–41
private theorem weight_mono {σ : Type} {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (a : σ →₀ ℕ) :
    Finsupp.weight w a ≤ Finsupp.weight w' a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)

section liftForm
variable (p : ℕ) (hn : 0 < n)

-- Project 11 · P.M67371 · lines 46–48
private abbrev frobeniusExponentMap : (ExtendedVariables ι φ s →₀ ℕ) →+ WittMultiIndex (fun _ : ExtendedVariables ι φ s => n) :=
  raiseIndex (headIndex (dep := fun _ : ExtendedVariables ι φ s => n) fun _ => hn)
    fun _ => p ^ (n - 1)

-- Project 11 · P.M67371 · lines 50–55
private theorem frobeniusLift_X (K : Type) [Field K] (l : ExtendedVariables ι φ s) :
    liftForm p (fun _ : ExtendedVariables ι φ s => n) K (X l) =
      X (headIndex (dep := fun _ : ExtendedVariables ι φ s => n) (fun _ => hn) l) ^ p ^ (n - 1) := by
  rw [liftForm, aeval_X]
  simp only [wittVariables, WittVector.coeff_mk, hn, ↓reduceDIte]
  rfl

-- Project 11 · P.M67371 · lines 57–63
private theorem frobeniusLift_map_sum_monomial (K : Type) [Field K] {α : Type} (S : Finset α)
    (m : α → ExtendedVariables ι φ s →₀ ℕ) (c : α → ℤ) :
    liftForm p (fun _ : ExtendedVariables ι φ s => n) K
            (map (Int.castRingHom K) (∑ a ∈ S, monomial (m a) (c a))) =
      ∑ a ∈ S, monomial (frobeniusExponentMap p hn (m a)) (Int.castRingHom K (c a)) := by
  simp only [map_sum, MvPolynomial.map_monomial]
  exact Finset.sum_congr rfl fun a _ => Certificates.map_monomial (frobeniusLift_X p hn K) _ _

-- Project 11 · P.M67371 · lines 65–69
private theorem rename_inl_eq_sum (U : MvPolynomial ι ℤ) :
    rename (Sum.inl : ι → ExtendedVariables ι φ s) U =
      ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a) (U.coeff a) := by
  conv_lhs => rw [U.as_sum]
  simp only [map_sum, rename_monomial]

-- Project 11 · P.M67371 · lines 71–77
private theorem totalWeight_mapDomain_inl (τ : ι → ℝ) (a : ι →₀ ℕ) :
    weightedDegree p n k τ (frobeniusExponentMap (s := s) (φ := φ) p hn (Finsupp.mapDomain Sum.inl a)) =
      p ^ (n - 1) * Finsupp.weight (roundedWeight n k τ) a := by
  rw [weightedDegree, weight_raiseIndex, weight_map_domain, ← weight_const_mul]
  refine congrArg (fun w => Finsupp.weight w a) (funext fun v => ?_)
  simp only [headIndex, pow_zero, mul_one]
  rfl

end liftForm

section homogenize
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (hn : 0 < n) (τ : ι → ℝ)

-- Project 11 · P.M67371 · lines 84–91
omit [Fact p.Prime] in
private theorem homogenizeWitt_monomial (N : ℕ) (m : WittMultiIndex (fun _ : ExtendedVariables ι φ s => n)) (c : K) :
    homogenizeToDegree p K n k hn τ N (monomial m c) =
      monomial (m + Finsupp.single (homogenizingCoordinate n hn) (N - weightedDegree p n k τ m)) c := by
  classical
  by_cases hc : c = 0
  · simp [homogenizeToDegree, hc]
  · simp [homogenizeToDegree, support_monomial, hc]

-- Project 11 · P.M67371 · lines 93–96
private theorem homogenizeWitt_sum (N : ℕ) {α : Type} (S : Finset α)
    (F : α → WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n)) :
    homogenizeToDegree p K n k hn τ N (∑ a ∈ S, F a) = ∑ a ∈ S, homogenizeToDegree p K n k hn τ N (F a) :=
  map_sum (AddMonoidHom.mk' _ (homogenizeWitt_add (hn := hn) (τ := τ) N)) F S

-- Project 11 · P.M67371 · lines 98–109
private theorem homogenizeWitt_pow {B : WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n)} {E : ℕ}
    (hB : B ∈ weightAtMost p _ K (coordinateWeights n k τ) E) (m : ℕ) :
    homogenizeToDegree p K n k hn τ (p ^ (n - 1) * (m * E)) (B ^ m) =
      homogenizeToDegree p K n k hn τ (p ^ (n - 1) * E) B ^ m := by
  induction m with
  | zero => rw [zero_mul, mul_zero, pow_zero, pow_zero, homogenizeWitt_one, pow_zero]
  | succ m ih =>
    have hCastMulAux := (mem_weightAtMost_iff_weightedDegree _ _).1
      (by simpa only [← Nat.cast_mul] using pow_mem_weightAtMost hB m)
    rw [pow_succ, pow_succ, ← ih, ← homogenizeWitt_mul hCastMulAux ((mem_weightAtMost_iff_weightedDegree _ _).1 hB)]
    congr 1
    ring

variable (p)

-- Project 11 · P.M67371 · lines 113–123
private theorem homogenizeWitt_lift_rename (U : MvPolynomial ι ℤ) :
    homogenizeToDegree p (PrimeFieldClosure p) n k hn τ (p ^ (n - 1) * maxWeight (roundedWeight n k τ) U)
        (liftForm p _ (PrimeFieldClosure p)
          (map (Int.castRingHom _) (rename (Sum.inl : ι → ExtendedVariables ι φ s) U))) =
      liftForm p _ (PrimeFieldClosure p) (map (Int.castRingHom _) (homogenize (s := s) (φ := φ)
        (roundedWeight n k τ) (maxWeight (roundedWeight n k τ) U) U)) := by
  rw [rename_inl_eq_sum, homogenize, frobeniusLift_map_sum_monomial p hn, frobeniusLift_map_sum_monomial p hn, homogenizeWitt_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [homogenizeWitt_monomial, totalWeight_mapDomain_inl, map_add, raiseIndex_single,
    ← mul_tsub]
  rfl

include hn in
-- Project 11 · P.M67371 · lines 125–133
private theorem lift_rename_mem_weighted (U : MvPolynomial ι ℤ) :
    liftForm p _ (PrimeFieldClosure p) (map (Int.castRingHom _) (rename (Sum.inl : ι → ExtendedVariables ι φ s) U)) ∈
      weightedDegreeAtMost p (PrimeFieldClosure p) n k τ (p ^ (n - 1) * maxWeight (roundedWeight n k τ) U) := by
  rw [rename_inl_eq_sum, frobeniusLift_map_sum_monomial p hn]
  refine Submodule.sum_mem _ fun a ha => (monomial_mem_restrictSupport _).2 (Or.inl ?_)
  change weightedDegree p n k τ _ ≤ _
  rw [totalWeight_mapDomain_inl]
  exact Nat.mul_le_mul_left _ (Finset.le_sup (f := fun a => Finsupp.weight _ a) ha)

include hn in
-- Project 11 · P.M67371 · lines 135–149
private theorem lift_mem_weightAtMost {d : ℕ} (V : MvPolynomial (ExtendedVariables ι φ s) ℤ)
    (hV : V.totalDegree ≤ d) :
    liftForm p _ (PrimeFieldClosure p) (map (Int.castRingHom _) V) ∈
      weightAtMost p (fun _ : ExtendedVariables ι φ s => n) (PrimeFieldClosure p) 1 d := by
  have h := frobeniusLift_map_sum_monomial p hn (PrimeFieldClosure p) V.support id V.coeff
  simp only [id, ← V.as_sum] at h
  rw [h]
  refine Submodule.sum_mem _ fun a ha => (monomial_mem_restrictSupport _).2 (Or.inl ?_)
  change indexWeight p 1 _ ≤ (d : ℝ)
  rw [weight_lift (fun _ => hn)]
  have h1 : Finsupp.weight (fun _ => (1 : ℕ)) a ≤ d := by
    rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
    exact (le_totalDegree ha).trans hV
  exact_mod_cast h1

end homogenize

-- Project 11 · P.M67371 · lines 153–168
private theorem degree_budget_bounds {c G U : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) (hG : G ≤ k)
    (hc : c = (n + 1) * k ^ 2) (hU : U ≤ c * k) :
    G * U + c * k + n * k ≤ extendedDegreeBound n k ∧ G * k + 2 * G + n * k ≤ extendedDegreeBound n k := by
  have hE : extendedDegreeBound n k = 12 * (c * k ^ 3) := by rw [extendedDegreeBound, weightDenominator, hc]; ring
  have hKLeSq : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
  have hKSqLeCube : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  have hKSqLeC : k ^ 2 ≤ c := hc ▸ Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have e1 : G * U ≤ c * k ^ 3 :=
    calc G * U ≤ k * (c * k) := Nat.mul_le_mul hG hU
      _ = c * k ^ 2 := by ring
      _ ≤ c * k ^ 3 := Nat.mul_le_mul_left _ hKSqLeCube
  have e2 : c * k ≤ c * k ^ 3 := Nat.mul_le_mul_left _ (hKLeSq.trans hKSqLeCube)
  have hKSqLeCMulCube : k ^ 2 ≤ c * k ^ 3 := hKSqLeC.trans (Nat.le_mul_of_pos_right _ (pow_pos hk 3))
  have hNMulKLeKSq : n * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hnk
  have hGMulKLeKSq : G * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hG
  constructor <;> omega

-- Project 11 · P.M67371 · lines 170–296
theorem lifted_factor_criterion (hn : 0 < n) (hnk : n ≤ k) {τ : ι → ℝ} (ρ : κ → MvPolynomial ι ℤ)
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} (p : ℕ) [Fact p.Prime]
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) {j : ℕ} (hj : j < s) (f : φ)
    (hu : (u j f).totalDegree ≤ k) (hg : g j f ≤ k) {A : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι => n}
    (hA : A ∈ weightAtMost p _ (PrimeFieldClosure p) 1 k) :
    extendedSubstitution (s := s) (φ := φ) p (PrimeFieldClosure p) n k τ (liftedFactorPowers p n u g j f * A) ∈
        weightAtMost p _ (PrimeFieldClosure p) (coordinateWeights n k τ) (extendedDegreeBound n k) ∧
      homogenizeToStage p (PrimeFieldClosure p) n k hn τ (extendedDegreeBound n k)
          (extendedSubstitution (s := s) p (PrimeFieldClosure p) n k τ (liftedFactorPowers p n u g j f * A)) ∈
        (Submodule.span _ {extendedFactorPowers (s := s) p n g j f} ⊔
            relationSpace p (PrimeFieldClosure p) n (extendedSize k) (extendedRelationFamily (s := s) p n k τ ρ
                u)) *
          weightAtMost p _ (PrimeFieldClosure p) 1 (2 * (extendedDegreeBound n k : ℝ)) := by
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨c, hc⟩ : ∃ c, c = (n + 1) * k ^ 2 := ⟨_, rfl⟩
  have hw : ∀ l, roundedWeight n k τ l ≤ c := fun l => by
    rw [roundedWeight, Nat.ceil_le, hc, weightDenominator]
    push_cast
    nlinarith [(hτ l).2, (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2)]
  set w := roundedWeight n k τ
  set U := maxWeight w (u j f)
  set G := g j f
  have hU : U ≤ c * k := Finset.sup_le fun a ha => by
    have h1 : Finsupp.weight (fun _ : ι => (1 : ℕ)) a ≤ k := by
      rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
      exact (le_totalDegree ha).trans hu
    calc Finsupp.weight w a ≤ Finsupp.weight (fun _ => c * 1) a :=
          weight_mono (fun l => by rw [mul_one]; exact hw l) a
      _ = c * Finsupp.weight (fun _ : ι => (1 : ℕ)) a := weight_const_mul c _ a
      _ ≤ c * k := Nat.mul_le_mul_left _ h1
  obtain ⟨hGBound, hUBound⟩ := degree_budget_bounds hk hnk hg hc hU
  have hGU : G * U ≤ extendedDegreeBound n k := by omega
  have hAMem : A ∈ weightAtMost p _ (PrimeFieldClosure p) (fun l => (w l : ℝ)) ((c : ℝ) * k) := by
    refine relax_weight_bound (ω' := fun _ => (c : ℝ)) (fun l => by exact_mod_cast hw l)
      le_rfl (mem_weightAtMost_iff.2 fun a ha => ?_)
    rw [constant_indexWeight]
    exact mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 hA a ha) (Nat.cast_nonneg _)
  obtain ⟨hφA, hPhiAux⟩ := substitution_degree_bound (s := s) (φ := φ) k τ hn hA hAMem
  set Φ := extendedSubstitution (s := s) (φ := φ) p (PrimeFieldClosure p) n k τ A
  set B := liftForm p _ (PrimeFieldClosure p)
    (map (Int.castRingHom _) (rename (Sum.inl : ι → ExtendedVariables ι φ s) (u j f)))
  have hφ : extendedSubstitution (s := s) (φ := φ) p (PrimeFieldClosure p) n k τ (liftedFactorPowers p n u g j f * A) =
      B ^ G * Φ := by
    simp only [liftedFactorPowers, map_mul, map_pow, substitution_lift_map, B, Φ, G]
  have hAtU := lift_rename_mem_weighted (s := s) (φ := φ) (k := k) p hn τ (u j f)
  have hB := (mem_weightAtMost_iff_weightedDegree _ _).2 hAtU
  have hFirstBound : (G : ℝ) * U + c * k + n * k ≤ extendedDegreeBound n k := by exact_mod_cast hGBound
  have hKNonneg : (0 : ℝ) ≤ k := k.cast_nonneg
  refine ⟨?_, ?_⟩
  · rw [hφ]
    refine relax_weight_bound (fun _ => le_rfl) ?_ (mul_mem_weightAtMost (pow_mem_weightAtMost hB G) hφA)
    linarith
  have hΦ : Φ ∈ weightAtMost p _ (PrimeFieldClosure p) (coordinateWeights n k τ)
      ((extendedDegreeBound n k - G * U : ℕ) : ℝ) := by
    refine relax_weight_bound (fun _ => le_rfl) ?_ hφA
    rw [Nat.cast_sub hGU]
    push_cast
    linarith
  have hBPowMem : B ^ G ∈ weightedDegreeAtMost p (PrimeFieldClosure p) n k τ (p ^ (n - 1) * (G * U)) :=
    (mem_weightAtMost_iff_weightedDegree _ _).1 (by simpa only [← Nat.cast_mul] using pow_mem_weightAtMost hB G)
  have hsplit := homogenizeWitt_mul (hn := hn) hBPowMem ((mem_weightAtMost_iff_weightedDegree _ _).1 hΦ)
  rw [← mul_add, Nat.add_sub_cancel' hGU] at hsplit
  rw [hφ, homogenizeToStage, hsplit, homogenizeWitt_pow hn τ hB, homogenizeWitt_lift_rename p hn τ]
  have hCastMulDivCancel : ∀ m : ℕ, ((p ^ (n - 1) * m : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) = m := fun m => by
    rw [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
  have hH := homogenizeWitt_degree_bound (k := k) (hn := hn) (τ := τ)
    (N := p ^ (n - 1) * (extendedDegreeBound n k - G * U)) hPhiAux
  rw [hCastMulDivCancel] at hH
  have hY := homogenizeWitt_degree_bound (k := k) (hn := hn) (τ := τ) (N := p ^ (n - 1) * U)
    (lift_mem_weightAtMost p hn (rename (Sum.inl : ι → ExtendedVariables ι φ s) (u j f))
      ((totalDegree_rename_le _ _).trans hu))
  rw [hCastMulDivCancel, homogenizeWitt_lift_rename p hn τ] at hY
  have hX : ∀ l : ExtendedVariables ι φ s, liftForm p (fun _ : ExtendedVariables ι φ s => n) (PrimeFieldClosure p) (X l) ∈
      weightAtMost p (fun _ : ExtendedVariables ι φ s => n) (PrimeFieldClosure p) 1 1 := fun l => by
    simpa using lift_mem_weightAtMost p hn (X l) (totalDegree_X l).le
  have hrel := extended_relation_coeff_power_bound (s := s) (k := k) hn hk τ ρ u p
    (Sum.inr ((⟨j, hj⟩, f), 0))
  rw [extended_relation_coeff_zero_power hn τ ρ u p] at hrel
  have hRightZeroEq : extendedRelations n k τ ρ u (Sum.inr ((⟨j, hj⟩, f), (0 : Fin 2))) =
      homogenize (s := s) (φ := φ) w U (u j f) -
        X (factorVariable ⟨j, hj⟩ f 0) * X (factorVariable ⟨j, hj⟩ f 1) := rfl
  rw [hRightZeroEq] at hrel
  simp only [map_sub, map_mul, map_X] at hrel
  have hFrobeniusPowEq : extendedFactorPowers (s := s) p n g j f =
      liftForm p _ (PrimeFieldClosure p) (X (factorVariable (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) ^ G := by
    simp only [extendedFactorPowers, factorSlot, hj, ↓reduceDIte, map_X, G]
  rw [hFrobeniusPowEq]
  generalize liftForm p _ (PrimeFieldClosure p) (map (Int.castRingHom _)
    (homogenize (s := s) (φ := φ) w U (u j f))) = Y at hY hrel ⊢
  generalize homogenizeToDegree p (PrimeFieldClosure p) n k hn τ (p ^ (n - 1) * (extendedDegreeBound n k - G * U))
    Φ = H at hH ⊢
  have hXAtZero := hX (factorVariable ⟨j, hj⟩ f 0)
  have he := hX (factorVariable ⟨j, hj⟩ f 1)
  generalize liftForm p _ (PrimeFieldClosure p) (X (factorVariable (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) = v
    at hXAtZero hrel ⊢
  generalize liftForm p _ (PrimeFieldClosure p) (X (factorVariable (φ := φ) (ι := ι) ⟨j, hj⟩ f 1)) = e
    at he hrel ⊢
  set D : ℝ := k + U + 2
  have hYMem : Y ∈ weightAtMost p _ (PrimeFieldClosure p) 1 D := relax_weight_bound (fun _ => le_rfl)
    (by simp only [D]; linarith) hY
  have hWeightMem : v * e ∈ weightAtMost p _ (PrimeFieldClosure p) 1 D := relax_weight_bound (fun _ => le_rfl)
    (by simp only [D]; linarith [(U.cast_nonneg : (0 : ℝ) ≤ U)])
    (mul_mem_weightAtMost hXAtZero he)
  have hQ : ∑ i ∈ Finset.range G, Y ^ i * (v * e) ^ (G - 1 - i) ∈
      weightAtMost p _ (PrimeFieldClosure p) 1 (G * D) := by
    refine Submodule.sum_mem _ fun i hi => relax_weight_bound (fun _ => le_rfl) ?_
      (mul_mem_weightAtMost (pow_mem_weightAtMost hYMem i) (pow_mem_weightAtMost hWeightMem _))
    have hi' : i + (G - 1 - i) ≤ G := by have := Finset.mem_range.1 hi; omega
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi') (by positivity)
  have heq : Y ^ G * H = v ^ G * (e ^ G * H) +
      (Y - v * e) * ((∑ i ∈ Finset.range G, Y ^ i * (v * e) ^ (G - 1 - i)) * H) := by
    linear_combination (-H) * geom_sum₂_mul Y (v * e) G
  have hcs : ((extendedDegreeBound n k - G * U : ℕ) : ℝ) = extendedDegreeBound n k - (G : ℝ) * U := by
    rw [Nat.cast_sub hGU, Nat.cast_mul]
  have hSecondBound : (G : ℝ) * k + 2 * G + n * k ≤ extendedDegreeBound n k := by exact_mod_cast hUBound
  rw [hcs] at hH
  rw [heq]
  refine add_mem (Submodule.mul_mem_mul
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_)
    (Submodule.mul_mem_mul (Submodule.mem_sup_right hrel) ?_)
  · refine relax_weight_bound (fun _ => le_rfl) ?_ (mul_mem_weightAtMost (pow_mem_weightAtMost he _) hH)
    nlinarith [(G.cast_nonneg : (0 : ℝ) ≤ G), (U.cast_nonneg : (0 : ℝ) ≤ U)]
  · refine relax_weight_bound (fun _ => le_rfl) ?_ (mul_mem_weightAtMost hQ hH)
    simp only [D]
    linarith

end RationalAbcReading.UniformTransfer
