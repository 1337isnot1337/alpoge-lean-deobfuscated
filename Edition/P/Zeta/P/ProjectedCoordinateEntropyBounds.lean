/- Reading edition
Defines a scaled block energy and bounds the entropy of place-transformed truncated
coordinates by average energy plus logarithms of Gaussian widths. The final theorem
sums these bounds over all three places and all truncation levels, with place weights,
a factor of the number of levels on the energy term, and level-dependent coefficients
on the logarithms. A standalone logarithm bound is also proved. The name
`entropy_truncated_le_energy` omits the positive logarithm term from the bound, and
the `Variance` namespace contains no variance identity.
-/

module
public import P.Zeta.Q.QuadraticEnergyAndWeightedSums
public import P.Zeta.T.TriangularGaussianLatticeSums
public import P.Zeta.T.TriangularTransformInverseBlocks
public import P.Zeta.G.GibbsEntropyUpperBound

@[expose] public section

open scoped BigOperators Matrix

noncomputable section

namespace ZetaTheory.Filter.Variance

def blockEnergy (r : ℕ) (v : Fin 3) {i : ℕ} (h : i + 1 ≤ r + 1) (κ : ℕ) (s : ℝ)
    (a : Fin κ → Fin (i + 1) → ℤ) : ℝ :=
  ∑ k, (∑ m, (leadingInverseBlock r v h *ᵥ fun l => (a k l : ℝ)) m ^ 2) / (2 * s ^ 2)

theorem sd_pos (r : ℕ) (v : Fin 3) (l : Fin (r + 1)) : 0 < sd r v l :=
  lt_of_lt_of_le (by positivity) (third_pow_le_sd r v l)

theorem sum_mul_sum_comm2 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (a : α → ℝ)
    (f : α → β → γ → ℝ) :
    ∑ x, a x * ∑ y, ∑ z, f x y z = ∑ z, ∑ x, a x * ∑ y, f x y z := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm]
  exact Finset.sum_comm

theorem log_mul_add_one_le {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 < x) :
    Real.log (N * x + 1) ≤ Real.log N + Real.log x + 1 / x := by
  have hOneLeN : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx0 := hx.ne'
  have hNxNonneg : 0 ≤ (N : ℝ) * x := mul_nonneg (by linarith) hx.le
  have h1 : Real.log (N * x + 1) ≤ Real.log (N * (x + 1)) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have h2 : Real.log (N * (x + 1)) = Real.log N + Real.log (x + 1) :=
    Real.log_mul (by positivity) (by linarith)
  have h3 : Real.log ((x + 1) / x) ≤ (x + 1) / x - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) hx)
  rw [Real.log_div (by linarith) hx0] at h3
  have h4 : (x + 1) / x - 1 = 1 / x := by field_simp; ring
  linarith

theorem entropy_truncated_le_energy {Ω : Type*} [Fintype Ω] [Nonempty Ω] {r κ : ℕ}
    (T : Ω → Fin κ → Fin (r + 1) → ℤ) {s : ℝ} (hs : 0 < s) (v : Fin 3) {i : ℕ}
    (h : i + 1 ≤ r + 1) :
    AuxiliaryTheory.FiniteEntropy.H (fun ω => fun (k : Fin κ) (m : Fin (i + 1)) => transformVec v (T ω k) (Fin.castLE h m)) ≤
      (∑ ω, ∑ k, (∑ m : Fin (i + 1),
        ((weightedPowerCoeffMatrix r v)⁻¹ *ᵥ fun l => (T ω k l : ℝ)) (Fin.castLE h m) ^ 2) / (2 * s ^ 2)) /
        Fintype.card Ω +
      κ * ∑ m : Fin (i + 1),
        Real.log (s * sd r v (Fin.castLE h m) * Real.sqrt (2 * Real.pi) + 1) := by
  classical
  set Y : Ω → Fin κ → Fin (i + 1) → ℤ :=
    fun ω => fun (k : Fin κ) (m : Fin (i + 1)) => transformVec v (T ω k) (Fin.castLE h m) with hY
  have hΦ : ∀ ω, blockEnergy r v h κ s (Y ω) = ∑ k, (∑ m : Fin (i + 1),
      ((weightedPowerCoeffMatrix r v)⁻¹ *ᵥ fun l => (T ω k l : ℝ)) (Fin.castLE h m) ^ 2) / (2 * s ^ 2) := by
    intro ω
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    have e : (fun l => ((Y ω k l : ℤ) : ℝ)) =
        fun l => transformVec v (fun j => (T ω k j : ℝ)) (Fin.castLE h l) := by
      funext l
      exact applyPlaceTransform_intCast v (T ω k) (Fin.castLE h l)
    rw [e, leading_inverse_block_mul_transform_vec]
  have hdiag : ∀ m, leadingInverseBlock r v h m m ≠ 0 := fun m => by
    rw [inverseBlock_diag]
    exact one_div_ne_zero (sd_pos r v _).ne'
  have hfac : ∀ m : Fin (i + 1), s / |leadingInverseBlock r v h m m| * Real.sqrt (2 * Real.pi) + 1 =
      s * sd r v (Fin.castLE h m) * Real.sqrt (2 * Real.pi) + 1 := by
    intro m
    rw [inverseBlock_diag, abs_of_pos (one_div_pos.2 (sd_pos r v _)), div_div_eq_mul_div, div_one]
  have hDiagFactorPos : ∀ m : Fin (i + 1), 0 < s / |leadingInverseBlock r v h m m| * Real.sqrt (2 * Real.pi) + 1 := by
    intro m
    have : 0 ≤ s / |leadingInverseBlock r v h m m| * Real.sqrt (2 * Real.pi) :=
      mul_nonneg (div_nonneg hs.le (abs_nonneg _)) (Real.sqrt_nonneg _)
    linarith
  set S := Finset.univ.image Y with hS4
  have hS : ∀ ω, Y ω ∈ S := fun ω => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hG := entropy_le_gibbs_bound Y S hS (blockEnergy r v h κ s)
  have hExpNegEqProd : ∀ a, Real.exp (-blockEnergy r v h κ s a) = ∏ k, latticeGaussianWeight (leadingInverseBlock r v h) s (a k) := by
    intro a
    unfold blockEnergy latticeGaussianWeight
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [neg_div]
  set B := ∏ m, (s / |leadingInverseBlock r v h m m| * Real.sqrt (2 * Real.pi) + 1) with hB
  have hsum : ∑ a ∈ S, Real.exp (-blockEnergy r v h κ s a) ≤ B ^ κ := by
    calc ∑ a ∈ S, Real.exp (-blockEnergy r v h κ s a) = ∑ a ∈ S, ∏ k, latticeGaussianWeight (leadingInverseBlock r v h) s (a k) :=
          Finset.sum_congr rfl fun a _ => hExpNegEqProd a
      _ ≤ ∑ a ∈ Fintype.piFinset (fun k => S.image (fun a => a k)),
            ∏ k, latticeGaussianWeight (leadingInverseBlock r v h) s (a k) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro a ha
            rw [Fintype.mem_piFinset]
            exact fun k => Finset.mem_image_of_mem _ ha
          · intro a _ _
            exact Finset.prod_nonneg fun k _ => (Real.exp_pos _).le
      _ = ∏ k, ∑ b ∈ S.image (fun a => a k), latticeGaussianWeight (leadingInverseBlock r v h) s b :=
          (Finset.prod_univ_sum _ _).symm
      _ ≤ ∏ _k : Fin κ, B :=
          Finset.prod_le_prod₀ (fun k _ => Finset.sum_nonneg fun b _ => (Real.exp_pos _).le)
            fun k _ => sum_levelProduct_le_prod (leadingInverseBlock r v h) (fun k l hIndexOrder => inverseBlock_eq_zero_of_lt r v h hIndexOrder) hdiag hs _
      _ = B ^ κ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpos : 0 < ∑ a ∈ S, Real.exp (-blockEnergy r v h κ s a) := by
    obtain ⟨ω⟩ := ‹Nonempty Ω›
    exact Finset.sum_pos (fun a _ => Real.exp_pos _) ⟨Y ω, hS ω⟩
  have hLogSumExpLe : Real.log (∑ a ∈ S, Real.exp (-blockEnergy r v h κ s a)) ≤
      κ * ∑ m : Fin (i + 1),
        Real.log (s * sd r v (Fin.castLE h m) * Real.sqrt (2 * Real.pi) + 1) := by
    calc Real.log (∑ a ∈ S, Real.exp (-blockEnergy r v h κ s a)) ≤ Real.log (B ^ κ) :=
          Real.log_le_log hpos hsum
      _ = κ * Real.log B := Real.log_pow _ _
      _ = _ := by
          rw [hB, Real.log_prod fun m _ => (hDiagFactorPos m).ne']
          congr 1
          exact Finset.sum_congr rfl fun m _ => by rw [hfac m]
  rw [Finset.sum_congr rfl fun ω _ => hΦ ω] at hG
  linarith

theorem weighted_entropy_sum_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] {r κ : ℕ}
    (T : Ω → Fin κ → Fin (r + 1) → ℤ) {s : ℝ} (hs : 0 < s) :
    ∑ v, complementWeight v * ∑ i : Fin r, AuxiliaryTheory.FiniteEntropy.H (fun ω => fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
        transformVec v (T ω k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
      r * ((∑ ω, sumRowQuadraticForms r κ (fun k l => (T ω k l : ℝ)) / (2 * s ^ 2)) / Fintype.card Ω) +
      κ * ∑ v, complementWeight v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) *
        Real.log (s * sd r v l * Real.sqrt (2 * Real.pi) + 1) := by
  set c : ℝ := (Fintype.card Ω : ℝ) with hc
  let X : Fin 3 → Fin r → Ω → ℝ := fun v i ω => ∑ k, (∑ m : Fin ((i : ℕ) + 1),
      ((weightedPowerCoeffMatrix r v)⁻¹ *ᵥ fun l => (T ω k l : ℝ)) (Fin.castLE (Nat.succ_le_succ i.2.le) m) ^ 2) /
        (2 * s ^ 2)
  have hWeightedEntropySum : ∀ v, complementWeight v * ∑ i : Fin r, AuxiliaryTheory.FiniteEntropy.H (fun ω => fun (k : Fin κ)
      (l : Fin ((i : ℕ) + 1)) => transformVec v (T ω k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
      complementWeight v * ∑ i : Fin r, ((∑ ω, X v i ω) / c + κ * ∑ m : Fin ((i : ℕ) + 1),
        Real.log (s * sd r v (Fin.castLE (Nat.succ_le_succ i.2.le) m) *
          Real.sqrt (2 * Real.pi) + 1)) := by
    intro v
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => entropy_truncated_le_energy T hs v (Nat.succ_le_succ i.2.le)) (complement_weight_pos v).le
  refine (Finset.sum_le_sum fun v _ => hWeightedEntropySum v).trans (le_of_eq ?_)
  have hWeightedSumEq : ∀ ω, ∑ v, complementWeight v * ∑ i : Fin r, X v i ω =
      r * (sumRowQuadraticForms r κ (fun k l => (T ω k l : ℝ)) / (2 * s ^ 2)) := by
    intro ω
    simp only [X]
    rw [sum_mul_sum_comm2]
    unfold sumRowQuadraticForms
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : ∀ v, complementWeight v * ∑ i : Fin r, (∑ m : Fin ((i : ℕ) + 1),
        ((weightedPowerCoeffMatrix r v)⁻¹ *ᵥ fun l => (T ω k l : ℝ)) (Fin.castLE (Nat.succ_le_succ i.2.le) m) ^ 2) /
          (2 * s ^ 2) = complementWeight v * (∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) *
            ((weightedPowerCoeffMatrix r v)⁻¹ *ᵥ fun l => (T ω k l : ℝ)) l ^ 2) / (2 * s ^ 2) := by
      intro v
      rw [← Finset.sum_div,
        sum_prefix_sums_eq_weighted_sum2 r (fun l => ((weightedPowerCoeffMatrix r v)⁻¹ *ᵥ fun l => (T ω k l : ℝ)) l ^ 2), mul_div_assoc]
    rw [Finset.sum_congr rfl fun v _ => e v, ← Finset.sum_div, weighted_sum_inv_mulVec_sq_eq]
    ring
  have hWeightedMeanEq : ∑ v, complementWeight v * ∑ i : Fin r, (∑ ω, X v i ω) / c =
      r * ((∑ ω, sumRowQuadraticForms r κ (fun k l => (T ω k l : ℝ)) / (2 * s ^ 2)) / c) := by
    have e : ∀ v, complementWeight v * ∑ i : Fin r, (∑ ω, X v i ω) / c =
        (complementWeight v * ∑ i : Fin r, ∑ ω, X v i ω) / c := by
      intro v
      rw [← Finset.sum_div, mul_div_assoc]
    rw [Finset.sum_congr rfl fun v _ => e v, ← Finset.sum_div, sum_mul_sum_comm2 complementWeight X,
      Finset.sum_congr rfl fun ω _ => hWeightedSumEq ω, ← Finset.mul_sum, mul_div_assoc]
  have e2 : ∀ v, complementWeight v * ∑ i : Fin r, ((∑ ω, X v i ω) / c + κ * ∑ m : Fin ((i : ℕ) + 1),
      Real.log (s * sd r v (Fin.castLE (Nat.succ_le_succ i.2.le) m) *
        Real.sqrt (2 * Real.pi) + 1)) =
      complementWeight v * ∑ i : Fin r, (∑ ω, X v i ω) / c + κ * (complementWeight v * ∑ l : Fin (r + 1),
        ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log (s * sd r v l * Real.sqrt (2 * Real.pi) + 1)) := by
    intro v
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_prefix_sums_eq_weighted_sum2 r (fun l => Real.log (s * sd r v l * Real.sqrt (2 * Real.pi) + 1))]
    ring
  rw [Finset.sum_congr rfl fun v _ => e2 v, Finset.sum_add_distrib, hWeightedMeanEq, ← Finset.mul_sum]

end ZetaTheory.Filter.Variance
