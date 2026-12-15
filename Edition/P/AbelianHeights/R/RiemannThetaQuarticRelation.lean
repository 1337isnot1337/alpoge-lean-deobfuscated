/- Reading edition
Proves the Riemann quartic identity expressing a product of four theta functions as a
phase-weighted sum over half-characteristics, using the orthogonal Hadamard matrix change
of summation variables.
-/

module
public import P.AbelianHeights.R.RiemannHadamardLatticeSumSplitting
public import P.AbelianHeights.T.ThetaSeriesSummability

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private theorem has_sum_prod_and_summable_norm {β : Type*} (n : ℕ) (f : Fin n → β → ℂ)
    (hf : ∀ i, Summable fun b => ‖f i b‖) :
    HasSum (fun x : Fin n → β => ∏ i, f i (x i)) (∏ i, ∑' b, f i b) ∧
      Summable fun x : Fin n → β => ‖∏ i, f i (x i)‖ := by
  induction n with
  | zero =>
    simp only [Fin.prod_univ_zero, norm_one]
    exact ⟨hasSum_unique (fun _ : Fin 0 → β => (1 : ℂ)),
      (hasSum_unique (fun _ : Fin 0 → β => (1 : ℝ))).summable⟩
  | succ n hn =>
    obtain ⟨ih, hTail⟩ := hn (fun i => f i.succ) fun i => hf i.succ
    have h0 : Summable fun b => ‖f 0 b‖ := hf 0
    have hh : HasSum (fun p : β × (Fin n → β) => f 0 p.1 * ∏ i, f i.succ (p.2 i))
        (∏ i, ∑' b, f i b) := by
      rw [Fin.prod_univ_succ, ← ih.tsum_eq, tsum_mul_tsum_of_summable_norm h0 hTail]
      exact (summable_mul_of_summable_norm h0 hTail).hasSum
    have hs := Summable.mul_norm h0 hTail
    let e : β × (Fin n → β) ≃ (Fin (n + 1) → β) := Fin.consEquiv fun _ => β
    have hProdSplit : ∀ p : β × (Fin n → β), ∏ i, f i (e p i) = f 0 p.1 * ∏ i, f i.succ (p.2 i) :=
      fun p => Fin.prod_univ_succ _
    have hCompEq : (fun x : Fin (n + 1) → β => ∏ i, f i (x i)) ∘ e =
        fun p => f 0 p.1 * ∏ i, f i.succ (p.2 i) := funext hProdSplit
    have hnorm : (fun x : Fin (n + 1) → β => ‖∏ i, f i (x i)‖) ∘ e =
        fun p => ‖f 0 p.1 * ∏ i, f i.succ (p.2 i)‖ := funext fun p => congrArg norm (hProdSplit p)
    exact ⟨e.hasSum_iff.mp (hCompEq ▸ hh), e.summable_iff.mp (hnorm ▸ hs)⟩

theorem hasSum_quadThetaProduct {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) (a : Fin 4 → Fin g → ℝ)
    (z : Fin 4 → Fin g → ℂ) :
    HasSum (fun n : Fin 4 → Fin g → ℤ => ∏ i, thetaExpTerm τ (z i) fun j => n i j + a i j)
      (quadWeightedThetaProduct 0 τ a z) := by
  have h := (has_sum_prod_and_summable_norm 4 (fun i (n : Fin g → ℤ) => thetaExpTerm τ (z i) fun j => n j + a i j)
    fun i => (summable_norm_weighted_term 0 hτ (a i) (z i)).congr fun n => by simp [multisetMonomial]).1
  convert h using 1
  simp only [quadWeightedThetaProduct, weightedShiftedThetaSum, multisetMonomial, Pi.zero_apply, Multiset.map_zero, Multiset.prod_zero,
    one_mul]

private theorem hadamard_preserves_quadratic_sum (τ : Matrix (Fin g) (Fin g) ℂ) (v : Fin 4 → Fin g → ℝ) :
    ∑ i, (fun j => ((∑ k, riemannHadamardMatrix i k * v k j : ℝ) : ℂ)) ⬝ᵥ
        τ *ᵥ (fun j => ((∑ k, riemannHadamardMatrix i k * v k j : ℝ) : ℂ)) =
      ∑ i, (fun j => (v i j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (v i j : ℂ) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast
  simp [Fin.sum_univ_four, riemannHadamardMatrix]
  ring

private theorem hadamard_preserves_pairing_sum (v : Fin 4 → Fin g → ℝ) (w : Fin 4 → Fin g → ℂ) :
    ∑ i, (fun j => ((∑ k, riemannHadamardMatrix i k * v k j : ℝ) : ℂ)) ⬝ᵥ
        (fun j => ∑ k, (riemannHadamardMatrix i k : ℂ) * w k j) =
      ∑ i, (fun j => (v i j : ℂ)) ⬝ᵥ w i := by
  simp only [dotProduct]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  simp [Fin.sum_univ_four, riemannHadamardMatrix]
  ring

private theorem hadamard_thetaTerm_prod (τ : Matrix (Fin g) (Fin g) ℂ) (v : Fin 4 → Fin g → ℝ)
    (w : Fin 4 → Fin g → ℂ) :
    ∏ i, thetaExpTerm τ (fun j => ∑ k, (riemannHadamardMatrix i k : ℂ) * w k j)
        (fun j => ∑ k, riemannHadamardMatrix i k * v k j) =
      ∏ i, thetaExpTerm τ (w i) (v i) := by
  simp only [thetaExpTerm, ← Complex.exp_sum]
  congr 1
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hadamard_preserves_quadratic_sum,
    hadamard_preserves_pairing_sum]

private theorem thetaTerm_add_shift (τ : Matrix (Fin g) (Fin g) ℂ) (z c : Fin g → ℂ) (u : Fin g → ℝ) :
    thetaExpTerm τ (z + c) u =
      thetaExpTerm τ z u * exp (2 * Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ c)) := by
  rw [thetaExpTerm, thetaExpTerm, ← Complex.exp_add, dotProduct_add]
  congr 1
  ring

private theorem phase_thetaTerm_prod_expand (τ : Matrix (Fin g) (Fin g) ℂ) (a : Fin 4 → Fin g → ℝ)
    (z : Fin 4 → Fin g → ℂ) (α β : Fin g → Fin 2) (m : Fin 4 → Fin g → ℤ) :
    riemannPhaseFactor a β *
        ∏ i, thetaExpTerm τ (riemannTransformedArg z β i) (fun j => (m i j : ℝ) + riemannTransformedChar a α i j) =
      ((2 : ℂ) ^ g)⁻¹ * ((-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j) *
        ∏ i, thetaExpTerm τ (fun j => ∑ k, (riemannHadamardMatrix i k : ℂ) * z k j)
          (fun j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2 + ∑ k, riemannHadamardMatrix i k * a k j)) := by
  have hShiftEq : ∀ i, riemannTransformedArg z β i =
      (fun j => ∑ k, (riemannHadamardMatrix i k : ℂ) * z k j) + fun j => ((β j : ℕ) : ℂ) / 2 := fun i => rfl
  have hshift : ∀ i, (fun j => (m i j : ℝ) + riemannTransformedChar a α i j) =
      fun j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2 + ∑ k, riemannHadamardMatrix i k * a k j :=
    fun i => funext fun j => by rw [riemannTransformedChar]; ring
  simp only [hShiftEq, hshift, thetaTerm_add_shift, Finset.prod_mul_distrib, ← Complex.exp_sum,
    riemannPhaseFactor]
  rw [show ∀ X P Y : ℂ, ((2 : ℂ) ^ g)⁻¹ * exp X * (P * exp Y) = ((2 : ℂ) ^ g)⁻¹ * (exp (X + Y) * P) from
    fun X P Y => by rw [Complex.exp_add]; ring]
  have hSignEq : (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j) =
      exp (((∑ j, ((β j : ℕ) : ℤ) * ((α j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I) +
        ((∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j : ℤ) : ℂ) * (Real.pi * I)) := by
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_int_mul, Complex.exp_pi_mul_I,
      one_mul]
  rw [hSignEq]
  congr 3
  simp only [dotProduct, Fin.sum_univ_four]
  push_cast
  simp [riemannHadamardMatrix]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem riemann_theta_quartic_identity {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) (a : Fin 4 → Fin g → ℝ)
    (z : Fin 4 → Fin g → ℂ) :
    quadWeightedThetaProduct 0 τ a z = ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2,
      riemannPhaseFactor a β * quadWeightedThetaProduct 0 τ (riemannTransformedChar a α) (riemannTransformedArg z β) := by
  have hF : ∀ α : Fin g → Fin 2, Summable fun m : Fin 4 → Fin g → ℤ =>
      ∏ i, thetaExpTerm τ (fun j => ∑ k, (riemannHadamardMatrix i k : ℂ) * z k j)
        (fun j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2 + ∑ k, riemannHadamardMatrix i k * a k j) := fun α =>
    (hasSum_quadThetaProduct hτ (fun i j => ((α j : ℕ) : ℝ) / 2 + ∑ k, riemannHadamardMatrix i k * a k j)
      fun i j => ∑ k, (riemannHadamardMatrix i k : ℂ) * z k j).summable.congr fun m =>
        Finset.prod_congr rfl fun i _ => by
          congr 1
          funext j
          ring
  have key := tsum_riemann_lattice_decomposition (fun x => ∏ i, thetaExpTerm τ (fun j => ∑ k, (riemannHadamardMatrix i k : ℂ) * z k j)
    fun j => x i j + ∑ k, riemannHadamardMatrix i k * a k j) hF
  beta_reduce at key
  rw [← (hasSum_quadThetaProduct hτ a z).tsum_eq]
  calc ∑' n : Fin 4 → Fin g → ℤ, ∏ i, thetaExpTerm τ (z i) (fun j => (n i j : ℝ) + a i j)
      = ∑' n : Fin 4 → Fin g → ℤ, ∏ i, thetaExpTerm τ (fun j => ∑ k, (riemannHadamardMatrix i k : ℂ) * z k j)
          (fun j => ∑ k, riemannHadamardMatrix i k * (n k j : ℝ) + ∑ k, riemannHadamardMatrix i k * a k j) :=
        tsum_congr fun n =>
          (hadamard_thetaTerm_prod τ (fun i j => (n i j : ℝ) + a i j) z).symm.trans
            (Finset.prod_congr rfl fun i _ => by
              congr 1
              funext j
              simp only [mul_add, Finset.sum_add_distrib])
    _ = _ := key
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← (hasSum_quadThetaProduct hτ _ _).tsum_eq, ← tsum_mul_left, ← tsum_mul_left]
      exact tsum_congr fun m => (phase_thetaTerm_prod_expand τ a z α β m).symm

end ArithmeticCore.AbelianHeights2
