/- Reading edition
Rewrites a lattice sum over the Hadamard-transformed integer lattice ℤ^{4×g} as an average
over half-integer characteristic shifts with sign twists, using column parities and an
explicit integer inverse.
-/

module
public import P.AbelianHeights.R.RiemannThetaAdditionSetup

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private def hadamardIntMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 1, 1, 1; 1, 1, -1, -1; 1, -1, 1, -1; 1, -1, -1, 1]

private lemma riemann_matrix_eq_half_int (i k : Fin 4) :
    riemannHadamardMatrix i k = (hadamardIntMatrix i k : ℝ) / 2 := by
  fin_cases i <;> fin_cases k <;> norm_num [riemannHadamardMatrix, hadamardIntMatrix]

private lemma riemann_mul_sum_eq_int_div_two (v : Fin 4 → ℤ) (i : Fin 4) :
    ∑ k, riemannHadamardMatrix i k * (v k : ℝ) = ((∑ k, hadamardIntMatrix i k * v k : ℤ) : ℝ) / 2 := by
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [riemann_matrix_eq_half_int]
  ring

private def columnParity (n : Fin 4 → Fin g → ℤ) (j : Fin g) : Fin 2 :=
  ⟨((∑ k, n k j) % 2).toNat, by omega⟩

private lemma columnParity_coe (n : Fin 4 → Fin g → ℤ) (j : Fin g) :
    ((columnParity n j : ℕ) : ℤ) = (∑ k, n k j) % 2 := by
  show (((∑ k, n k j) % 2).toNat : ℤ) = _
  omega

private def evenColumnSet : Set (Fin 4 → Fin g → ℤ) :=
  {m | ∀ j, Even (∑ i, m i j)}

private def halfHadamardInt (n : Fin 4 → Fin g → ℤ) : Fin 4 → Fin g → ℤ :=
  fun i j => (∑ k, hadamardIntMatrix i k * n k j - (∑ k, n k j) % 2) / 2

private def hadamardLift (α : Fin g → Fin 2) (m : Fin 4 → Fin g → ℤ) : Fin 4 → Fin g → ℤ :=
  fun k j => (∑ l, hadamardIntMatrix k l * m l j) / 2 + if k = 0 then ((α j : ℕ) : ℤ) else 0

private lemma hadamard_mul_lift (α : Fin g → Fin 2) (m : Fin 4 → Fin g → ℤ)
    (hm : ∀ j, Even (∑ i, m i j)) (i : Fin 4) (j : Fin g) :
    ∑ k, hadamardIntMatrix i k * hadamardLift α m k j = 2 * m i j + ((α j : ℕ) : ℤ) := by
  have h := Int.even_iff.mp (hm j)
  rw [Fin.sum_univ_four] at h
  fin_cases i <;> simp [hadamardLift, hadamardIntMatrix, Fin.sum_univ_four] <;> omega

private lemma columnParity_lift (α : Fin g → Fin 2) (m : Fin 4 → Fin g → ℤ)
    (hm : ∀ j, Even (∑ i, m i j)) : columnParity (hadamardLift α m) = α := by
  funext j
  have h := Int.even_iff.mp (hm j)
  rw [Fin.sum_univ_four] at h
  have ha := (α j).isLt
  have hs : (∑ k, hadamardLift α m k j) % 2 = ((α j : ℕ) : ℤ) := by
    simp [hadamardLift, hadamardIntMatrix, Fin.sum_univ_four]
    omega
  apply Fin.ext
  show ((∑ k, hadamardLift α m k j) % 2).toNat = (α j : ℕ)
  omega

private lemma two_mul_half_hadamard (n : Fin 4 → Fin g → ℤ) (i : Fin 4) (j : Fin g) :
    2 * halfHadamardInt n i j + (∑ k, n k j) % 2 = ∑ k, hadamardIntMatrix i k * n k j := by
  fin_cases i <;> simp [halfHadamardInt, hadamardIntMatrix, Fin.sum_univ_four] <;> omega

private lemma half_hadamard_even (n : Fin 4 → Fin g → ℤ) (j : Fin g) :
    Even (∑ i, halfHadamardInt n i j) := by
  rw [Int.even_iff]
  simp [halfHadamardInt, hadamardIntMatrix, Fin.sum_univ_four]
  omega

private lemma hadamard_injective (n n' : Fin 4 → Fin g → ℤ)
    (h : ∀ i j, ∑ k, hadamardIntMatrix i k * n k j = ∑ k, hadamardIntMatrix i k * n' k j) : n = n' := by
  funext k j
  have h0 := h 0 j
  have h1 := h 1 j
  have h2 := h 2 j
  have h3 := h 3 j
  simp [hadamardIntMatrix, Fin.sum_univ_four] at h0 h1 h2 h3
  fin_cases k <;> simp <;> omega

private lemma riemann_mul_lift (α : Fin g → Fin 2) (m : Fin 4 → Fin g → ℤ)
    (hm : ∀ j, Even (∑ i, m i j)) (i : Fin 4) (j : Fin g) :
    ∑ k, riemannHadamardMatrix i k * (hadamardLift α m k j : ℝ) = (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2 := by
  have h := riemann_mul_sum_eq_int_div_two (fun k => hadamardLift α m k j) i
  rw [h, hadamard_mul_lift α m hm]
  push_cast
  ring

private lemma riemann_mul_eq_half_add_parity (n : Fin 4 → Fin g → ℤ) (i : Fin 4) (j : Fin g) :
    ∑ k, riemannHadamardMatrix i k * (n k j : ℝ) =
      (halfHadamardInt n i j : ℝ) + ((columnParity n j : ℕ) : ℝ) / 2 := by
  have h := riemann_mul_sum_eq_int_div_two (fun k => n k j) i
  rw [h, ← two_mul_half_hadamard n i j,
    show ((columnParity n j : ℕ) : ℝ) = (((∑ k, n k j) % 2 : ℤ) : ℝ) by
      rw [← columnParity_coe]; norm_cast]
  push_cast
  ring

private lemma riemann_mul_injective (n n' : Fin 4 → Fin g → ℤ)
    (h : ∀ i j, ∑ k, riemannHadamardMatrix i k * (n k j : ℝ) = ∑ k, riemannHadamardMatrix i k * (n' k j : ℝ)) :
    n = n' := by
  refine hadamard_injective n n' fun i j => ?_
  have e := h i j
  have hn := riemann_mul_sum_eq_int_div_two (fun k => n k j) i
  have hn' := riemann_mul_sum_eq_int_div_two (fun k => n' k j) i
  rw [hn, hn'] at e
  exact_mod_cast (div_left_inj' two_ne_zero).mp e

private lemma sign_sum_eq_indicator_even (s : Fin g → ℤ) :
    ∑ β : Fin g → Fin 2, (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * s j) =
      if ∀ j, Even (s j) then (2 : ℂ) ^ g else 0 := by
  have hsplit : ∀ β : Fin g → Fin 2, (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * s j) =
      ∏ j, (-1 : ℂ) ^ (((β j : ℕ) : ℤ) * s j) := by
    intro β
    induction (Finset.univ : Finset (Fin g)) using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ (by norm_num), ih]
  have hProdSum := Finset.prod_univ_sum (fun _ : Fin g => (Finset.univ : Finset (Fin 2)))
    (fun j b => (-1 : ℂ) ^ (((b : ℕ) : ℤ) * s j))
  rw [Fintype.piFinset_univ] at hProdSum
  simp_rw [hsplit]
  rw [← hProdSum]
  have hSumSign : ∀ j, ∑ b : Fin 2, (-1 : ℂ) ^ (((b : ℕ) : ℤ) * s j) =
      if Even (s j) then 2 else 0 := by
    intro j
    rw [Fin.sum_univ_two]
    rcases Int.even_or_odd (s j) with hj | hj
    · simp [hj, hj.neg_one_zpow, one_add_one_eq_two]
    · simp [hj.neg_one_zpow, Int.not_even_iff_odd.mpr hj]
  simp_rw [hSumSign]
  split_ifs with h
  · simp [h]
  · simp only [not_forall] at h
    obtain ⟨j, hj⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private lemma sign_average_eq_even_tsum (F : (Fin 4 → Fin g → ℝ) → ℂ) (α : Fin g → Fin 2)
    (hF : Summable fun m : Fin 4 → Fin g → ℤ => F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) :
    ((2 : ℂ) ^ g)⁻¹ * ∑ β : Fin g → Fin 2, ∑' m : Fin 4 → Fin g → ℤ,
        (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j) *
          F (fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) =
      ∑' m : Fin 4 → Fin g → ℤ, evenColumnSet.indicator
        (fun m : Fin 4 → Fin g → ℤ => F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) m := by
  classical
  have hs : ∀ β : Fin g → Fin 2, Summable fun m : Fin 4 → Fin g → ℤ =>
      (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j) *
        F (fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) := by
    intro β
    refine Summable.of_norm ?_
    simpa [norm_mul] using summable_norm_iff.mpr hF
  rw [← Summable.tsum_finsetSum fun β _ => hs β, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [← Finset.sum_mul, sign_sum_eq_indicator_even (fun j => ∑ i, m i j), Set.indicator_apply]
  simp only [evenColumnSet, Set.mem_ofPred_eq]
  by_cases hm : ∀ j, Even (∑ i, m i j)
  · simp only [hm, implies_true, ↓reduceIte]
    rw [inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)]
  · simp [hm]

private lemma hasSum_parity_fiber (F : (Fin 4 → Fin g → ℝ) → ℂ) (α : Fin g → Fin 2)
    (hF : Summable fun m : Fin 4 → Fin g → ℤ => F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) :
    HasSum (fun n : Fin 4 → Fin g → ℤ => if columnParity n = α then
        F (fun i j => ∑ k, riemannHadamardMatrix i k * (n k j : ℝ)) else 0)
      (∑' m : Fin 4 → Fin g → ℤ, evenColumnSet.indicator
        (fun m : Fin 4 → Fin g → ℤ => F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) m) := by
  have h1 := (hF.indicator evenColumnSet).hasSum
  rw [← hasSum_subtype_iff_indicator] at h1
  have hinj : Function.Injective fun m : evenColumnSet => hadamardLift α m.1 := by
    intro m m' h
    apply Subtype.ext
    funext i j
    have e := riemann_mul_lift α m.1 m.2 i j
    rw [show hadamardLift α m.1 = hadamardLift α m'.1 from h,
      riemann_mul_lift α m'.1 m'.2 i j] at e
    exact_mod_cast (add_right_cancel e).symm
  refine (hinj.hasSum_iff ?_).mp ?_
  · intro n hn
    rw [ite_eq_right_iff]
    rintro rfl
    refine absurd ?_ hn
    refine ⟨⟨halfHadamardInt n, half_hadamard_even n⟩, ?_⟩
    refine riemann_mul_injective _ _ fun i j => ?_
    rw [riemann_mul_lift _ _ (half_hadamard_even n), riemann_mul_eq_half_add_parity]
  · convert h1 using 1
    funext m
    simp only [Function.comp_apply]
    simp only [columnParity_lift α m.1 m.2, ↓reduceIte]
    congr 1
    funext i j
    exact riemann_mul_lift α m.1 m.2 i j

theorem tsum_riemann_lattice_decomposition (F : (Fin 4 → Fin g → ℝ) → ℂ)
    (hF : ∀ α : Fin g → Fin 2,
      Summable fun m : Fin 4 → Fin g → ℤ => F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) :
    ∑' n : Fin 4 → Fin g → ℤ, F (fun i j => ∑ k, riemannHadamardMatrix i k * n k j) =
      ((2 : ℂ) ^ g)⁻¹ * ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, ∑' m : Fin 4 → Fin g → ℤ,
        (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j) * F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2 := by
  classical
  have hL := hasSum_sum fun α (_ : α ∈ Finset.univ) => hasSum_parity_fiber F α (hF α)
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hL
  rw [hL.tsum_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => (sign_average_eq_even_tsum F α (hF α)).symm

end ArithmeticCore.AbelianHeights2
