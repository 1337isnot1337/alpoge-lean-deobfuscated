import RationalAbc.Auxiliary.Divisibility
import RationalAbc.Membership.Weights
import RationalAbc.UniformTransfer.Descent
import RationalAbc.ProductCutoff

/-!
# A Bézout identity for the lifted factors

Let p be prime, H be homogenizingPower, V the lift of the value coordinate of a
factor, and R the p^(n-1)-th power of coefficient 0 of the lifted
division relation. For 0 < n, every factor index and all a and G,
`exists_auxiliary_bezout_identity` gives

  1 = H^a α + V^G β + R γ,

where the multipliers α, β and γ have unit weight at most 2 (a + G). For
0 < n, the p^(n-1)-th power of the head of each lifted extended relation
is the lift of that relation (`extended_relation_coeff_zero_power`); for
0 < n and 1 ≤ k, it lies in the extended relation space
(`extended_relation_coeff_power_bound`).
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support RationalAbcReading.WeightedPoint
open RationalAbcReading.Membership
open RationalAbcReading.Preliminary (pow_mem_weightAtMost)

noncomputable section

namespace RationalAbcReading.UniformTransfer

section ForGenericSequence

variable {σ : Type} {p : ℕ} [Fact p.Prime] {dep : σ → ℕ} {K : Type} [CommRing K]

-- Project 11 · P.M86572 · lines 11–13
private theorem mem_weightAtMost_of_le {Q : WittCoordinatePolynomial K dep} {γ γ' : ℝ} (h : Q ∈ weightAtMost p dep K 1 γ) (hγ : γ ≤ γ') :
    Q ∈ weightAtMost p dep K 1 γ' :=
  (mem_weightAtMost_iff (p := p)).2 fun a ha => ((mem_weightAtMost_iff (p := p)).1 h a ha).trans hγ

-- Project 11 · P.M86572 · lines 15–16
private theorem one_mem_weightAtMost_zero : (1 : WittCoordinatePolynomial K dep) ∈ weightAtMost p dep K 1 0 := by
  simpa using pow_mem_weightAtMost (p := p) (ω := 1) (γ := 0) (Q := (0 : WittCoordinatePolynomial K dep)) (zero_mem _) 0

-- Project 11 · P.M86572 · lines 18–47
private theorem exists_weighted_pow_split {S T C V : WittCoordinatePolynomial K dep} (hS : S ∈ weightAtMost p dep K 1 1)
    (hT : T ∈ weightAtMost p dep K 1 1) (hC : C ∈ weightAtMost p dep K 1 1) (hV : V ∈ weightAtMost p dep K 1 1) (a G : ℕ) :
    ∃ α β : WittCoordinatePolynomial K dep, α ∈ weightAtMost p dep K 1 (2 * ((a : ℝ) + G)) ∧
      β ∈ weightAtMost p dep K 1 (2 * ((a : ℝ) + G)) ∧
      (S * T + C * V) ^ (a + G) = T ^ a * α + V ^ G * β := by
  have hST : S * T ∈ weightAtMost p dep K 1 2 := mem_weightAtMost_of_le (mul_mem_weightAtMost hS hT) (by norm_num)
  have hCVMem : C * V ∈ weightAtMost p dep K 1 2 := mem_weightAtMost_of_le (mul_mem_weightAtMost hC hV) (by norm_num)
  have hx := Submodule.add_mem _ hST hCVMem
  induction a generalizing G with
  | zero =>
    exact ⟨_, 0, mem_weightAtMost_of_le (pow_mem_weightAtMost hx G) (by push_cast; linarith), zero_mem _, by simp⟩
  | succ a iha =>
    induction G with
    | zero =>
      exact ⟨0, _, zero_mem _, mem_weightAtMost_of_le (pow_mem_weightAtMost hx (a + 1)) (by push_cast; linarith),
        by simp⟩
    | succ G hInd =>
      obtain ⟨α₁, β₁, hα₁, hβ₁, e₁⟩ := iha (G + 1)
      obtain ⟨α₂, β₂, hα₂, hBetaTwo, e₂⟩ := hInd
      refine ⟨S * α₁ + C * V * α₂, S * T * β₁ + C * β₂,
        Submodule.add_mem _ (mem_weightAtMost_of_le (mul_mem_weightAtMost hS hα₁) ?_)
          (mem_weightAtMost_of_le (mul_mem_weightAtMost hCVMem hα₂) ?_),
        Submodule.add_mem _ (mem_weightAtMost_of_le (mul_mem_weightAtMost hST hβ₁) ?_)
          (mem_weightAtMost_of_le (mul_mem_weightAtMost hC hBetaTwo) ?_),
        ?_⟩
      iterate 4 (push_cast; linarith)
      rw [show a + (G + 1) = a + G + 1 by omega] at e₁
      rw [show a + 1 + G = a + G + 1 by omega] at e₂
      rw [show a + 1 + (G + 1) = a + G + 1 + 1 by omega]
      linear_combination (S * T) * e₁ + (C * V) * e₂

-- Project 11 · P.M86572 · lines 49–59
private theorem exists_weighted_one_add_pow {B : WittCoordinatePolynomial K dep} (hB : B ∈ weightAtMost p dep K 1 2) (N : ℕ) :
    ∃ γ : WittCoordinatePolynomial K dep, γ ∈ weightAtMost p dep K 1 (2 * (N : ℝ)) ∧ (1 + B) ^ N = 1 + B * γ := by
  have h1B : 1 + B ∈ weightAtMost p dep K 1 2 :=
    Submodule.add_mem _ (mem_weightAtMost_of_le one_mem_weightAtMost_zero (by norm_num)) hB
  induction N with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ N ih =>
    obtain ⟨γ, hγ, e⟩ := ih
    refine ⟨γ + (1 + B) ^ N, Submodule.add_mem _ (mem_weightAtMost_of_le hγ (by push_cast; linarith))
      (mem_weightAtMost_of_le (pow_mem_weightAtMost h1B N) (by push_cast; linarith)), ?_⟩
    linear_combination e

-- Project 11 · P.M86572 · lines 61–73
private theorem exists_weighted_bezout_identity {S T C V : WittCoordinatePolynomial K dep} (hS : S ∈ weightAtMost p dep K 1 1)
    (hT : T ∈ weightAtMost p dep K 1 1) (hC : C ∈ weightAtMost p dep K 1 1) (hV : V ∈ weightAtMost p dep K 1 1) (a G : ℕ) :
    ∃ α β γ : WittCoordinatePolynomial K dep, α ∈ weightAtMost p dep K 1 (2 * ((a : ℝ) + G)) ∧
      β ∈ weightAtMost p dep K 1 (2 * ((a : ℝ) + G)) ∧ γ ∈ weightAtMost p dep K 1 (2 * ((a : ℝ) + G)) ∧
      1 = T ^ a * α + V ^ G * β + (S * T + C * V - 1) * γ := by
  have hB : S * T + C * V - 1 ∈ weightAtMost p dep K 1 2 :=
    Submodule.sub_mem _ (Submodule.add_mem _ (mem_weightAtMost_of_le (mul_mem_weightAtMost hS hT) (by norm_num))
      (mem_weightAtMost_of_le (mul_mem_weightAtMost hC hV) (by norm_num))) (mem_weightAtMost_of_le one_mem_weightAtMost_zero (by norm_num))
  obtain ⟨α, β, hα, hβ, e₁⟩ := exists_weighted_pow_split hS hT hC hV a G
  obtain ⟨γ, hγ, e₂⟩ := exists_weighted_one_add_pow hB (a + G)
  refine ⟨α, β, -γ, hα, hβ, Submodule.neg_mem _ (mem_weightAtMost_of_le hγ (by push_cast; linarith)), ?_⟩
  rw [add_sub_cancel] at e₂
  linear_combination e₁ - e₂

-- Project 11 · P.M86572 · lines 75–89
private theorem coeff_zero_pow_eq_frobeniusLift (K : Type) [Field K] [CharP K p] (n : ℕ)
    (P : MvPolynomial σ ℤ) :
    ((aeval (wittVariables p (fun _ : σ => n) K) P).coeff 0) ^ p ^ (n - 1) =
      liftForm p (fun _ : σ => n) K (map (Int.castRingHom K) P) := by
  have : CharP (WittCoordinatePolynomial K fun _ : σ => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (WittCoordinatePolynomial K fun _ : σ => n) p := ExpChar.prime Fact.out
  have h : (liftForm p (fun _ : σ => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (WittCoordinatePolynomial K fun _ : σ => n) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (wittVariables p (fun _ : σ => n) K)).toRingHom) :=
    MvPolynomial.ringHom_ext (fun _ => by simp) fun _ => by
      simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, liftForm]
      rfl
  exact (RingHom.congr_fun h P).symm

-- Project 11 · P.M86572 · lines 91–98
private theorem zeroCoord_pow_indexWeight {n : ℕ} (hn : 0 < n) (v : WittCoordIdx fun _ : σ => n)
    (hWitness : v.1.2 = 0) : indexWeight p 1 (Finsupp.single v (p ^ (n - 1))) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [indexWeight, Finsupp.weight_single, Pi.one_apply, one_mul, coordWeight, hWitness, nsmul_eq_mul]
  push_cast
  field_simp
  ring

-- Project 11 · P.M86572 · lines 100–104
omit [Fact p.Prime] in
private theorem support_X_frobenius_pow [Nontrivial K] {n : ℕ} (v : WittCoordIdx fun _ : σ => n) :
    (X v ^ p ^ (n - 1) : WittCoordinatePolynomial K fun _ : σ => n).support = {Finsupp.single v (p ^ (n - 1))} := by
  classical
  simp [X_pow_eq_monomial, support_monomial]

-- Project 11 · P.M86572 · lines 106–111
private theorem zeroCoord_pow_weight_le_one [Nontrivial K] {n : ℕ} (hn : 0 < n)
    (v : WittCoordIdx fun _ : σ => n) (hWitness : v.1.2 = 0) :
    (X v ^ p ^ (n - 1) : WittCoordinatePolynomial K fun _ : σ => n) ∈ weightAtMost p (fun _ : σ => n) K 1 1 :=
  (mem_weightAtMost_iff (p := p)).2 fun b hb => by
    rw [support_X_frobenius_pow, Finset.mem_singleton] at hb
    rw [hb, zeroCoord_pow_indexWeight hn v hWitness]

end ForGenericSequence

variable {ι κ φ : Type} {n s k : ℕ}

-- Project 11 · P.M86572 · lines 117–122
theorem extended_relation_coeff_zero_power (hn : 0 < n) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : ExtendedRelations κ φ s) :
    ((extendedRelationFamily (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) =
      liftForm p _ (PrimeFieldClosure p) (MvPolynomial.map (Int.castRingHom _)
        (extendedRelations n k τ ρ u i)) :=
  coeff_zero_pow_eq_frobeniusLift _ n _

-- Project 11 · P.M86572 · lines 124–141
theorem extended_relation_coeff_power_bound (hn : 0 < n) (hk : 1 ≤ k) (τ : ι → ℝ)
    (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
    (i : ExtendedRelations κ φ s) :
    ((extendedRelationFamily (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) ∈
      relationSpace p (PrimeFieldClosure p) n (extendedSize k) (extendedRelationFamily (s := s) p n k τ ρ u) :=
          by
  let v : WittCoordIdx fun _ : ExtendedRelations κ φ s => n := ⟨(i, 0), hn⟩
  have hVSpec := zeroCoord_pow_indexWeight (p := p) hn v rfl
  have hsupp := support_X_frobenius_pow (p := p) (K := PrimeFieldClosure p) v
  have hk' : (1 : ℝ) ≤ extendedSize k := by
    unfold extendedSize
    exact_mod_cast Nat.mul_pos (by norm_num) (pow_pos hk 8)
  refine Submodule.mem_map.2 ⟨X v ^ p ^ (n - 1), Submodule.mem_inf.2 ⟨(mem_weightAtLeast_iff (p := p)).2 ?_,
    (mem_weightAtMost_iff (p := p)).2 ?_⟩, ?_⟩
  · simp [hsupp, hVSpec]
  · simpa [hsupp, hVSpec] using hk'
  · simp only [AlgHom.toLinearMap_apply, map_pow, evalWitt_X]
    rfl

-- Project 11 · P.M86572 · lines 143–176
theorem exists_auxiliary_bezout_identity (hn : 0 < n) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (j : Fin s) (f : φ) (a G : ℕ) :
    ∃ α β γ : WittCoordinatePolynomial (PrimeFieldClosure p) (fun _ : ExtendedVariables ι φ s => n),
      α ∈ weightAtMost p _ _ 1 (2 * (a + G)) ∧ β ∈ weightAtMost p _ _ 1 (2 * (a + G)) ∧
      γ ∈ weightAtMost p _ _ 1 (2 * (a + G)) ∧
      1 = homogenizingPower p _ n hn ^ a * α + liftForm p _ _ (X (factorVariable j f 0)) ^ G * β +
        ((extendedRelationFamily (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1)
          * γ := by
  have : CharP (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ExtendedVariables ι φ s => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ (PrimeFieldClosure p)) p
  have : ExpChar (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ExtendedVariables ι φ s => n) p := ExpChar.prime Fact.out
  have hc : ∀ l, (wittVariables p (fun _ : ExtendedVariables ι φ s => n) (PrimeFieldClosure p) l).coeff 0 =
      X (σ := WittCoordIdx fun _ : ExtendedVariables ι φ s => n) ⟨(l, 0), hn⟩ := fun _ => by
    simp [wittVariables, hn]
  let x : ExtendedVariables ι φ s → WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ExtendedVariables ι φ s => n :=
    fun l => (wittVariables p _ (PrimeFieldClosure p) l).coeff 0 ^ p ^ (n - 1)
  have hx : ∀ l, x l ∈ weightAtMost p (fun _ : ExtendedVariables ι φ s => n) (PrimeFieldClosure p) 1 1 := fun l => by
    simp only [x, hc]
    exact zeroCoord_pow_weight_le_one hn _ rfl
  have hB : ((extendedRelationFamily (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) =
      x (factorVariable j f 2) * x homogenizingVariable + x (factorVariable j f 3) * x (factorVariable j f 0) - 1 := by
    change (WittVector.constantCoeff (aeval (wittVariables p _ (PrimeFieldClosure p))
      (X (factorVariable j f 2) * X homogenizingVariable + X (factorVariable j f 3) * X (factorVariable j f 0) - 1 :
        MvPolynomial (ExtendedVariables ι φ s) ℤ))) ^ p ^ (n - 1) = _
    simp only [map_sub, map_add, map_mul, map_one, aeval_X, sub_pow_char_pow, add_pow_char_pow,
      mul_pow, one_pow]
    rfl
  have hT : homogenizingPower p _ n hn = x homogenizingVariable := by
    rw [show x homogenizingVariable = _ from congrArg (· ^ p ^ (n - 1)) (hc homogenizingVariable)]
    rfl
  have hV : liftForm p _ (PrimeFieldClosure p) (X (factorVariable j f 0)) = x (factorVariable j f 0) := by
    simp only [liftForm, aeval_X, x]
  rw [hV, hB, hT]
  exact exists_weighted_bezout_identity (hx _) (hx _) (hx _) (hx _) a G

end RationalAbcReading.UniformTransfer
