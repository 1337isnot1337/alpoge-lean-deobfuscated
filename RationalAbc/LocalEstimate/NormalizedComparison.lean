import RationalAbc.LocalEstimate.CongruenceErrors
import RationalAbc.ExchangeWeights

/-!
# The numerical cost of normalized interpolation

Project 11, P.M02979:30–168. Measure the sizes in powers of u = J^(1/20).
The radius kρ is at most u², the interpolation cost `nodeBudget` at most u³⁰,
the degree at most u⁴⁰, and the added exceptions at most u¹⁰⁰ = J⁵.
The exchange loss uses the interlacing of just two rows of the weights.

Both results take the comparison of P.M56624:17–32. The final theorem
also uses the degree bound of P.M94647:41–48 for the full output.
-/

noncomputable section
open scoped NNReal Real
namespace RationalAbcReading.LocalGeometry
open LinearSystems PrimeGeometry.Estimates Preliminary Preliminary.Selection
open LocalEstimate UniformTransfer WeightedCount.Support
open Preliminary.Selection.IntegerFrame Preliminary.Exchange
namespace PrimeCosts
namespace Congruence

-- P.M94647:15–39. Entry j occurs once in every tail starting at l ≤ j.
private theorem moment_as_tails (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) :
    weightedMoment n κ a = κ * ∑ l ∈ Finset.range n, (tailWeight a l : ℝ) := by
  simp only [weightedMoment, tailWeight, NNReal.coe_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have : (Finset.range n).filter (· ≤ (j : ℕ)) = Finset.range ((j : ℕ) + 1) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega
  simp only [apply_ite NNReal.toReal, NNReal.coe_zero, mul_ite, mul_zero, ← Finset.sum_filter,
    this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

theorem moment_gap (n : ℕ) (κ : ℝ) (a a' : Fin n → ℝ≥0) (hκ : 0 ≤ κ) (hi : interlaced a a') :
    0 ≤ weightedMoment n κ a - weightedMoment n κ a' ∧
      weightedMoment n κ a - weightedMoment n κ a' ≤ n * κ := by
  simp only [moment_as_tails]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine ⟨mul_nonneg hκ (Finset.sum_nonneg fun l _ ↦ sub_nonneg.2 (mod_cast (hi l).1)), ?_⟩
  calc κ * ∑ l ∈ Finset.range n, ((tailWeight a l : ℝ) - tailWeight a' l)
      ≤ κ * ∑ _l ∈ Finset.range n, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦
          sub_le_iff_le_add'.2 (mod_cast (hi l).2.1)) hκ
    _ = n * κ := by simp [mul_comm]

-- P.M02979:30–88. First bound the four scalar terms separately.
private lemma root_power {J : ℝ} (nonneg : 0 ≤ J) (j : ℕ) :
    J ^ ((j : ℝ) / 20) = (J ^ (1 / 20 : ℝ)) ^ j := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul nonneg]
  ring_nf

private lemma budget_le {k D c P L u : ℝ} (hu : 20 ≤ u) (kpos : 0 ≤ k) (hk : k ≤ u)
    (hD : D ≤ u ^ 25) (hc : c ≤ u) (hP0 : 0 ≤ P) (hP : P ≤ u ^ 2) (log_nonneg : 0 ≤ L)
    (hL : L ≤ 2 * u * u ^ 2) : k * D + c * P ^ 2 * L ≤ u ^ 30 := by
  have h1 : k * D ≤ u ^ 26 := calc
    k * D ≤ k * u ^ 25 := by gcongr
    _ ≤ u * u ^ 25 := by gcongr
    _ = u ^ 26 := by ring
  have h2 : c * P ^ 2 * L ≤ 2 * u ^ 8 := calc
    c * P ^ 2 * L ≤ u * (u ^ 2) ^ 2 * (2 * u * u ^ 2) := by gcongr
    _ = 2 * u ^ 8 := by ring
  have h3 : 3 * u ^ 29 ≤ u ^ 30 := by rw [pow_succ' u 29]; gcongr; linarith
  have h4 : u ^ 26 ≤ u ^ 29 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : u ^ 8 ≤ u ^ 29 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

private lemma degree_le {T P h u : ℝ} (hu : 20 ≤ u) (hT : T ≤ u ^ 30) (hP0 : 0 ≤ P)
    (hP : P ≤ u ^ 2) (hh : h ≤ u ^ 30) : T + P ^ 2 * h + 64 * P ^ 2 ≤ u ^ 40 := by
  have h1 : P ^ 2 * h ≤ u ^ 34 := calc
    P ^ 2 * h ≤ P ^ 2 * u ^ 30 := by gcongr
    _ ≤ (u ^ 2) ^ 2 * u ^ 30 := by gcongr
    _ = u ^ 34 := by ring
  have h2 : 66 * u ^ 38 ≤ u ^ 40 := by rw [show u ^ 40 = u ^ 2 * u ^ 38 by ring]; gcongr; nlinarith
  have h3 : u ^ 30 ≤ u ^ 38 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h4 : u ^ 34 ≤ u ^ 38 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : P ^ 2 ≤ u ^ 38 := by
    refine (pow_le_pow_left₀ hP0 hP 2).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by decide)
  linarith

private lemma exceptional_le {k P T η u : ℝ} (hu : 20 ≤ u) (hk : k ≤ u) (hP0 : 0 ≤ P)
    (hP : P ≤ u ^ 2) (hT : T ≤ u ^ 30) (hη : η = (u ^ 40)⁻¹) :
    4 * P * T / η + 2 * (k + 1) * (2 * u ^ 30) ≤ u ^ 100 := by
  have hu0 : 0 ≤ u := by linarith
  have h1 : 4 * P * T / η ≤ 4 * u ^ 72 := by
    rw [hη, div_inv_eq_mul]
    calc 4 * P * T * u ^ 40 ≤ 4 * P * u ^ 30 * u ^ 40 := by gcongr
      _ ≤ 4 * u ^ 2 * u ^ 30 * u ^ 40 := by gcongr
      _ = 4 * u ^ 72 := by ring
  have h2 : 2 * (k + 1) * (2 * u ^ 30) ≤ 8 * u ^ 31 := calc
    2 * (k + 1) * (2 * u ^ 30) ≤ (4 * u) * (2 * u ^ 30) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 8 * u ^ 31 := by ring
  have h3 : 12 * u ^ 99 ≤ u ^ 100 := by rw [pow_succ' u 99]; gcongr; linarith
  have h4 : u ^ 72 ≤ u ^ 99 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : u ^ 31 ≤ u ^ 99 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

private lemma distance_le {k e r μ lam n : ℝ} (hk : 1 ≤ k) (hr : r ≤ 1) (lam_nonneg : 0 ≤ lam)
    (hμ : 2 * μ ≤ lam ^ 2 * n) : (k * e + √r) / k + √(2 * μ / k) ≤ e + 1 + lam * √(n / k) := by
  have kpos : 0 < k := by linarith
  have h1 : (k * e + √r) / k ≤ e + 1 := by
    rw [div_le_iff₀ kpos]
    nlinarith [Real.sqrt_le_one.mpr hr]
  have h2 : √(2 * μ / k) ≤ lam * √(n / k) := calc
    √(2 * μ / k) ≤ √(lam ^ 2 * (n / k)) := by rw [← mul_div_assoc]; gcongr
    _ = lam * √(n / k) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq lam_nonneg]
  linarith

variable {A : ArithmeticData} {n k ρ H b C : ℕ} {J t : ℝ} {S : SizeWitness A n}

-- P.M93939:38–40. H bounds node magnitudes. At kρH = 0 use Lean's Real.log 0 = 0.
def nodeBudget (S : SizeWitness A n) (k ρ H : ℕ) (d : ℝ) : ℝ :=
  k * d + S.c₀ * ((k : ℝ) * ρ) ^ 2 * Real.log (2 * H * ((k : ℝ) * ρ))

private theorem weaken {σ : Type} [Fintype σ] [DecidableEq σ]
    {Z : σ → A.Ω → ℤ} {a : σ × Fin n → ℝ≥0} {y : A.Global} {e e' p m m' : ℝ}
    (close : CloseOn S Z a y e p m) (he : e ≤ e') (hm : m ≤ m') :
    CloseOn S Z a y e' p m' := by
  obtain ⟨bad, count, good⟩ := close
  exact ⟨bad, count.trans hm, fun P hP outside E hE => (good P hP outside E hE).trans he⟩

/-- P.M02979:90–168. Bound the numerical expression independently of
the global degree law. The extra 64(kρ)² allows a direct estimate for
one evaluation row when only an individual step is needed. -/
theorem normalized_budget (hN : WitnessBounds S b J t) (hB : ScaleBounds n b C S.c₀ J t)
    (L : Levels.Geometry A) {σ : Type} [Fintype σ] [DecidableEq σ]
    {Z : σ → A.Ω → ℤ} {a : σ × Fin n → ℝ≥0} {α γ : σ} {y : A.Global} {d h e p m : ℝ}
    (ha : ∑ x, (a x : ℝ) ≤ t ^ 3)
    (hI : interlaced (fun j => a (α, j)) (fun j => a (γ, j)))
    (hk : 0 < k ∧ (k : ℝ) ≤ t ^ 9) (hH : (H : ℝ) ≤ t ^ 10)
    (hρ : (ρ : ℝ) ≤ t ^ (b + 16)) (hD : d ≤ J ^ (5 / 4 : ℝ))
    (height_bound : h ≤ J ^ (3 / 2 : ℝ))
    (raw : ∀ T : ℝ, 2 * k + 8 ≤ S.minPrime ∧ 2 * H < S.minPrime →
      h + Real.log (H + 1) ≤ T →
      CloseOn S Z a (L.scale (k : ℝ≥0)⁻¹ y)
        ((k * e + √(4 * ((k : ℝ) * ρ) * S.η)) / k +
          √(2 * (weightedMoment n S.κ (fun j => a (α, j)) -
            weightedMoment n S.κ (fun j => a (γ, j)) + S.exchangeError k (∑ q, (a q : ℝ))) / k))
        p (m + 4 * ((k : ℝ) * ρ) * nodeBudget S k ρ H d / S.η + 2 * ((k : ℝ) + 1) * T)) :
    nodeBudget S k ρ H d ≤ J ^ (3 / 2 : ℝ) ∧
      nodeBudget S k ρ H d + ((k : ℝ) * ρ) ^ 2 * h + 64 * ((k : ℝ) * ρ) ^ 2 ≤ J ^ 2 ∧
      ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      CloseOn S Z a (L.scale (k : ℝ≥0)⁻¹ y)
        (e + 1 + S.lam * √((n : ℝ) / k)) p (m + J ^ 5) := by
  obtain ⟨kpos, k_le⟩ := hk
  have Jnonneg : (0 : ℝ) ≤ J := by linarith [hB.J_large]
  have tlarge : (20 : ℝ) ≤ t := by linarith [hB.parameters.2.1, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have tone : (1 : ℝ) ≤ t := by linarith
  set u : ℝ := J ^ (1 / 20 : ℝ)
  have hu0 : 0 ≤ u := Real.rpow_nonneg Jnonneg _
  have root (j : ℕ) : J ^ ((j : ℝ) / 20) = u ^ j := root_power Jnonneg j
  have J_eq : J = u ^ 20 := by rw [← root]; norm_num
  have pow10 : (t ^ (b + 30)) ^ 10 ≤ (u ^ 2) ^ 10 := by
    rw [← pow_mul, ← pow_mul, mul_comm, ← J_eq]; exact hB.short_power_le
  have radius_bound : t ^ (b + 30) ≤ u ^ 2 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp pow10
  have htu : t ^ 25 ≤ u := by
    refine (pow_le_pow_iff_left₀ (by positivity) hu0 (by norm_num : (20 : ℕ) ≠ 0)).mp ?_
    calc (t ^ 25) ^ 20 ≤ (t ^ (b + 30)) ^ 10 := by
          rw [← pow_mul, ←
              pow_mul]; exact pow_le_pow_right₀ tone (by linarith [hB.b_large])
      _ ≤ (u ^ 2) ^ 10 := pow10
      _ = u ^ 20 := by ring
  have pow_le_root (j : ℕ) (hj : j ≤ 25) : t ^ j ≤ u := (pow_le_pow_right₀ tone hj).trans htu
  have ularge : (20 : ℝ) ≤ u := by linarith [pow_le_root 1 (by decide), pow_one t]
  have u_le_J : u ≤ J := by rw [J_eq]; exact le_self_pow₀ (by linarith) (by norm_num)
  have hku : (k : ℝ) ≤ u := k_le.trans (pow_le_root 9 (by norm_num))
  have H_le : (H : ℝ) ≤ u := hH.trans (pow_le_root 10 (by norm_num))
  have radius_le : (k : ℝ) * ρ ≤ u ^ 2 := calc
    (k : ℝ) * ρ ≤ t ^ 9 * t ^ (b + 16) := by gcongr
    _ ≤ t ^ (b + 30) := by rw [← pow_add]; exact pow_le_pow_right₀ tone (by omega)
    _ ≤ u ^ 2 := radius_bound
  have h32 : J ^ (3 / 2 : ℝ) = u ^ 30 := by rw [← root]; norm_num
  have hts' : h ≤ u ^ 30 := h32 ▸ height_bound
  have budget_bound : nodeBudget S k ρ H d ≤ u ^ 30 := by
    refine budget_le ularge (by positivity) hku ?_ (hN.c₀.trans (pow_le_root 2 (by norm_num)))
      (by positivity) radius_le (by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * ρ))) ?_
    · exact hD.trans (by rw [← root]; norm_num)
    · exact (Real.log_le_self (by positivity)).trans (by gcongr)
  refine ⟨h32 ▸ budget_bound, ?_, ?_, ?_⟩
  ·
    rw [show J ^ 2 = u ^ 40 by rw [J_eq]; ring]
    exact degree_le ularge budget_bound (by positivity) radius_le hts'
  · rw [show J ^ (1 / 10 : ℝ) = u ^ 2 by rw [← root]; norm_num]
    exact_mod_cast radius_le
  have min_prime : u ^ 200 ≤ S.minPrime :=
      by rw [show u ^ 200 = J ^ 10 by rw [J_eq]; ring]; exact hN.minPrime
  have reserve : 20 * u ≤ u ^ 200 := calc
    20 * u ≤ u * u := by gcongr
    _ = u ^ 2 := (sq u).symm
    _ ≤ u ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hp : 2 * k + 8 ≤ S.minPrime ∧ 2 * H < S.minPrime := by
    constructor
    · exact_mod_cast (show ((2 * k + 8 : ℕ) : ℝ) ≤ S.minPrime by push_cast; linarith)
    · exact_mod_cast (show ((2 * H : ℕ) : ℝ) < S.minPrime by push_cast; linarith)
  have hT : h + Real.log (H + 1) ≤ 2 * u ^ 30 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < H + 1 by positivity)
    have : u ≤ u ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, J_eq, inv_pow, ← pow_mul]
  refine weaken (raw _ hp hT) ?_ ?_
  ·
    refine distance_le (Nat.one_le_cast.mpr kpos) ?_ S.lam.coe_nonneg ?_
    · rw [hη, ← div_eq_mul_inv, div_le_one (by positivity)]
      have : 4 * u ^ 2 ≤ u ^ 3 := by rw [pow_succ' u 2]; gcongr; linarith
      have : u ^ 3 ≤ u ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    · have hcb := (hN.exchangeError k _ (hku.trans u_le_J) (by positivity)
        (ha.trans ((pow_le_root 3 (by norm_num)).trans u_le_J))).2
      have moment_le := (moment_gap n S.κ _ _ S.mass_nonneg hI).2
      obtain ⟨-, hκκ', -, hκ'⟩ := hN.mass
      have n_nonneg : (0 : ℝ) ≤ n := n.cast_nonneg
      have : (n : ℝ) * (S.lam : ℝ) ^ 2 / (2 * t ^ 2) ≤ n * (S.lam : ℝ) ^ 2 / 800 := by
        gcongr; nlinarith
      have : (n : ℝ) * S.κ ≤ n * (2 / 5 * (S.lam : ℝ) ^ 2) := by gcongr; linarith
      linarith [mul_nonneg n_nonneg (sq_nonneg (S.lam : ℝ))]
  ·
    rw [show J ^ 5 = u ^ 100 by rw [J_eq]; ring]
    linarith [exceptional_le ularge hku (by positivity) radius_le budget_bound hη]

/-- P.M02979:90–168. The tuple Z already includes the prescribed label update,
and p already accounts for its loss of coupling probability. The source
degree is d. The point has height h and the global output is y. -/
theorem normalized_comparison (hN : WitnessBounds S b J t) (hB : ScaleBounds n b C S.c₀ J t)
    (L : Levels.Geometry A) {σ : Type} [Fintype σ] [DecidableEq σ]
    {Z : σ → A.Ω → ℤ} {a : σ × Fin n → ℝ≥0} {α γ : σ} {y : A.Global} {d h e p m : ℝ}
    (ha : ∑ x, (a x : ℝ) ≤ t ^ 3)
    (hI : interlaced (fun j => a (α, j)) (fun j => a (γ, j)))
    (hk : 0 < k ∧ (k : ℝ) ≤ t ^ 9) (hH : (H : ℝ) ≤ t ^ 10)
    (hρ : (ρ : ℝ) ≤ t ^ (b + 16)) (hD : d ≤ J ^ (5 / 4 : ℝ))
    (height_bound : h ≤ J ^ (3 / 2 : ℝ))
    (degree : A.degree y ≤ nodeBudget S k ρ H d + ((k : ℝ) * ρ) ^ 2 * h)
    (raw : ∀ T : ℝ, 2 * k + 8 ≤ S.minPrime ∧ 2 * H < S.minPrime →
      h + Real.log (H + 1) ≤ T →
      CloseOn S Z a (L.scale (k : ℝ≥0)⁻¹ y)
        ((k * e + √(4 * ((k : ℝ) * ρ) * S.η)) / k +
          √(2 * (weightedMoment n S.κ (fun j => a (α, j)) -
            weightedMoment n S.κ (fun j => a (γ, j)) + S.exchangeError k (∑ q, (a q : ℝ))) / k))
        p (m + 4 * ((k : ℝ) * ρ) * nodeBudget S k ρ H d / S.η + 2 * ((k : ℝ) + 1) * T)) :
    nodeBudget S k ρ H d ≤ J ^ (3 / 2 : ℝ) ∧ A.degree y ≤ J ^ 2 ∧
      ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      CloseOn S Z a (L.scale (k : ℝ≥0)⁻¹ y)
        (e + 1 + S.lam * √((n : ℝ) / k)) p (m + J ^ 5) := by
  obtain ⟨budget, cap, radius, near⟩ :=
    normalized_budget hN hB L ha hI hk hH hρ hD height_bound raw
  exact ⟨budget, degree.trans ((le_add_of_nonneg_right (by positivity)).trans cap), radius, near⟩

end Congruence
end PrimeCosts
end RationalAbcReading.LocalGeometry
