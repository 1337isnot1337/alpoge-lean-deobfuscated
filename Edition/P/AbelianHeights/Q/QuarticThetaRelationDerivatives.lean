/- Reading edition
Computes derivatives of products of four theta functions with multiset markers and uses
the symmetric half-Hadamard matrix to transfer the quartic theta relation to first and
second derivatives.
-/

module
public import P.AbelianHeights.R.RiemannThetaQuarticRelation
public import P.AbelianHeights.W.WeightedThetaSeriesDerivatives

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private theorem thetaProduct_insert (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
    (a : Fin 4 → Fin g → ℝ) (z : Fin 4 → Fin g → ℂ) (k : Fin 4) (l : Fin g) :
    quadWeightedThetaProduct (S + Pi.single k {l}) τ a z =
      weightedShiftedThetaSum (l ::ₘ S k) τ (a k) (z k) * ∏ i ∈ Finset.univ.erase k, weightedShiftedThetaSum (S i) τ (a i) (z i) := by
  rw [quadWeightedThetaProduct, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  congr 1
  · rw [Pi.add_apply, Pi.single_eq_same, add_comm, Multiset.singleton_add]
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), add_zero]

theorem hasDerivAt_thetaProduct (S : Fin 4 → Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ) (a : Fin 4 → Fin g → ℝ) (z V : Fin 4 → Fin g → ℂ) :
    HasDerivAt (fun t : ℂ => quadWeightedThetaProduct S τ a (z + t • V))
      (2 * Real.pi * I * ∑ k, ∑ l, V k l * quadWeightedThetaProduct (S + Pi.single k {l}) τ a z) 0 := by
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i t => weightedShiftedThetaSum (S i) τ (a i) (z i + t • V i)) (x := 0)
    fun i _ => hasDerivAt_weightedTheta_z (S i) hτ (a i) (z i) (V i) 0
  simp only [zero_smul, add_zero] at h
  refine HasDerivAt.congr_deriv (f := fun t : ℂ => quadWeightedThetaProduct S τ a (z + t • V)) h ?_
  simp only [thetaProduct_insert, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private theorem hasDerivAt_thetaProduct_single (S : Fin 4 → Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ) (a : Fin 4 → Fin g → ℝ) (z : Fin 4 → Fin g → ℂ) (c : Fin 4 → ℂ) (j : Fin g) :
    HasDerivAt (fun t : ℂ => quadWeightedThetaProduct S τ a (z + t • fun k => c k • Pi.single j 1))
      (2 * Real.pi * I * ∑ k, c k * quadWeightedThetaProduct (S + Pi.single k {j}) τ a z) 0 := by
  refine (hasDerivAt_thetaProduct S hτ a z _).congr_deriv ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_eq_single j fun l hl => by simp [Pi.single_eq_of_ne hl]]
  simp

private theorem hadamardShift_add (z : Fin 4 → Fin g → ℂ) (β : Fin g → Fin 2) (c : Fin 4 → ℂ) (j : Fin g)
    (t : ℂ) :
    riemannTransformedArg (z + t • fun k => c k • Pi.single j 1) β =
      riemannTransformedArg z β + t • fun k => (∑ m, (riemannHadamardMatrix k m : ℂ) * c m) • Pi.single j 1 := by
  funext k l
  show ∑ m, (riemannHadamardMatrix k m : ℂ) * (z m l + t * (c m * (Pi.single j (1 : ℂ) : Fin g → ℂ) l)) +
      ((β l : ℕ) : ℂ) / 2 = (∑ m, (riemannHadamardMatrix k m : ℂ) * z m l + ((β l : ℕ) : ℂ) / 2) +
      t * ((∑ m, (riemannHadamardMatrix k m : ℂ) * c m) * (Pi.single j (1 : ℂ) : Fin g → ℂ) l)
  have hs : ∑ m, (riemannHadamardMatrix k m : ℂ) * (z m l + t * (c m * (Pi.single j (1 : ℂ) : Fin g → ℂ) l)) =
      ∑ m, (riemannHadamardMatrix k m : ℂ) * z m l +
        t * ((∑ m, (riemannHadamardMatrix k m : ℂ) * c m) * (Pi.single j (1 : ℂ) : Fin g → ℂ) l) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [hs]
  ring

private theorem hadamard_symm (i k : Fin 4) : riemannHadamardMatrix k i = riemannHadamardMatrix i k := by
  fin_cases i <;> fin_cases k <;> simp [riemannHadamardMatrix]

private theorem sum_single_mul (i : Fin 4) (f : Fin 4 → ℂ) :
    ∑ k, (Pi.single i 1 : Fin 4 → ℂ) k * f k = f i := by
  rw [Fintype.sum_eq_single i fun k hk => by simp [Pi.single_eq_of_ne hk]]
  simp

private theorem hadamard_mul_single (i k : Fin 4) :
    ∑ m, (riemannHadamardMatrix k m : ℂ) * (Pi.single i 1 : Fin 4 → ℂ) m = riemannHadamardMatrix i k := by
  simp_rw [mul_comm (riemannHadamardMatrix k _ : ℂ)]
  rw [sum_single_mul, hadamard_symm]

theorem quartic_relation_first_deriv {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) (a : Fin 4 → Fin g → ℝ)
    (z : Fin 4 → Fin g → ℂ) (i : Fin 4) (j : Fin g) :
    quadWeightedThetaProduct (Pi.single i {j}) τ a z = ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2,
      riemannPhaseFactor a β * ∑ k, (riemannHadamardMatrix i k : ℂ) *
        quadWeightedThetaProduct (Pi.single k {j}) τ (riemannTransformedChar a α) (riemannTransformedArg z β) := by
  have hL := hasDerivAt_thetaProduct_single 0 hτ a z (Pi.single i 1) j
  have hR : HasDerivAt (fun t : ℂ => ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, riemannPhaseFactor a β *
      quadWeightedThetaProduct 0 τ (riemannTransformedChar a α) (riemannTransformedArg (z + t • fun k => (Pi.single i 1 : Fin 4 → ℂ) k •
        Pi.single j 1) β))
      (∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, riemannPhaseFactor a β * (2 * Real.pi * I *
        ∑ k, (∑ m, (riemannHadamardMatrix k m : ℂ) * (Pi.single i 1 : Fin 4 → ℂ) m) *
          quadWeightedThetaProduct (0 + Pi.single k {j}) τ (riemannTransformedChar a α) (riemannTransformedArg z β))) 0 := by
    refine HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => HasDerivAt.const_mul _ ?_
    simp only [hadamardShift_add]
    exact hasDerivAt_thetaProduct_single 0 hτ _ _ _ j
  have e : (fun t : ℂ => quadWeightedThetaProduct 0 τ a (z + t • fun k => (Pi.single i 1 : Fin 4 → ℂ) k • Pi.single j 1)) =
      fun t : ℂ => ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, riemannPhaseFactor a β *
        quadWeightedThetaProduct 0 τ (riemannTransformedChar a α) (riemannTransformedArg (z + t • fun k => (Pi.single i 1 : Fin 4 → ℂ) k •
          Pi.single j 1) β) :=
    funext fun t => riemann_theta_quartic_identity hτ a _
  rw [e] at hL
  have h := hL.unique hR
  simp only [sum_single_mul, hadamard_mul_single, zero_add] at h
  refine mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_
  rw [h]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem quartic_relation_second_deriv {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    (a : Fin 4 → Fin g → ℝ) (z : Fin 4 → Fin g → ℂ) (i i' : Fin 4) (j j' : Fin g) :
    quadWeightedThetaProduct (Pi.single i {j} + Pi.single i' {j'}) τ a z = ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2,
      riemannPhaseFactor a β * ∑ k, ∑ k', (riemannHadamardMatrix i k : ℂ) * (riemannHadamardMatrix i' k' : ℂ) *
        quadWeightedThetaProduct (Pi.single k {j} + Pi.single k' {j'}) τ (riemannTransformedChar a α) (riemannTransformedArg z β) := by
  have hL := hasDerivAt_thetaProduct_single (Pi.single i {j}) hτ a z (Pi.single i' 1) j'
  have hR : HasDerivAt (fun t : ℂ => ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, riemannPhaseFactor a β *
      ∑ k, (riemannHadamardMatrix i k : ℂ) * quadWeightedThetaProduct (Pi.single k {j}) τ (riemannTransformedChar a α)
        (riemannTransformedArg (z + t • fun k => (Pi.single i' 1 : Fin 4 → ℂ) k • Pi.single j' 1) β))
      (∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, riemannPhaseFactor a β * ∑ k, (riemannHadamardMatrix i k : ℂ) *
        (2 * Real.pi * I * ∑ k', (∑ m, (riemannHadamardMatrix k' m : ℂ) * (Pi.single i' 1 : Fin 4 → ℂ) m) *
          quadWeightedThetaProduct (Pi.single k {j} + Pi.single k' {j'}) τ (riemannTransformedChar a α) (riemannTransformedArg z β))) 0 := by
    refine HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => HasDerivAt.const_mul _ ?_
    refine HasDerivAt.fun_sum fun k _ => HasDerivAt.const_mul _ ?_
    simp only [hadamardShift_add]
    exact hasDerivAt_thetaProduct_single _ hτ _ _ _ j'
  have e : (fun t : ℂ => quadWeightedThetaProduct (Pi.single i {j}) τ a
      (z + t • fun k => (Pi.single i' 1 : Fin 4 → ℂ) k • Pi.single j' 1)) =
      fun t : ℂ => ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, riemannPhaseFactor a β *
        ∑ k, (riemannHadamardMatrix i k : ℂ) * quadWeightedThetaProduct (Pi.single k {j}) τ (riemannTransformedChar a α)
          (riemannTransformedArg (z + t • fun k => (Pi.single i' 1 : Fin 4 → ℂ) k • Pi.single j' 1) β) :=
    funext fun t => quartic_relation_first_deriv hτ a _ i j
  rw [e] at hL
  have h := hL.unique hR
  simp only [sum_single_mul, hadamard_mul_single] at h
  refine mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_
  rw [h]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

end ArithmeticCore.AbelianHeights2
