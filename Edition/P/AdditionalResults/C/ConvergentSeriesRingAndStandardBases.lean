/- Reading edition
Builds the subring of convergent power series, orders exponents through a prime-power
encoding to get leading exponents and standard bases of ideals, and handles slicing of
series in split variables.
-/

import Mathlib
import P.AdditionalResults.W.WeightedConvergentPowerSeriesToolkit

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.B.ConvergentPowerSeriesRing

open scoped NNReal ENNReal Topology
open Filter ModularFiniteness.B

noncomputable section

section Norms

variable {σ : Type} [Fintype σ]

theorem coeff_ofFunction (F : (σ →₀ ℕ) → ℂ) (n : σ →₀ ℕ) :
    MvPowerSeries.coeff n (F : MvPowerSeries σ ℂ) = F n := rfl

theorem wt_zero2 (ρ : σ → ℝ≥0) : wt ρ 0 = 1 := by simp [wt]

theorem wt_add2 (ρ : σ → ℝ≥0) (a b : σ →₀ ℕ) : wt ρ (a + b) = wt ρ a * wt ρ b := by
  simp [wt, pow_add, Finset.prod_mul_distrib]

theorem wt_ne_zero2 {ρ : σ → ℝ≥0} (hρ : radiiPos ρ) (a : σ →₀ ℕ) : wt ρ a ≠ 0 := by
  unfold wt
  refine Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ?_
  exact_mod_cast (hρ i).ne'

theorem wt_ne_top2 (ρ : σ → ℝ≥0) (a : σ →₀ ℕ) : wt ρ a ≠ ⊤ := by
  unfold wt
  exact ENNReal.prod_ne_top fun i _ => ENNReal.pow_ne_top ENNReal.coe_ne_top

theorem wt_eq_coe_prod2 (ρ : σ → ℝ≥0) (a : σ →₀ ℕ) :
    wt ρ a = ((∏ i, ρ i ^ a i : ℝ≥0) : ℝ≥0∞) := by
  simp [wt]

theorem coeff_mul_wt_le_norm2 (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) (α : σ →₀ ℕ) :
    (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α ≤ weightedNorm2 ρ f :=
  ENNReal.le_tsum (f := fun α => (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α) α

theorem lt_top_of_mul_le_lt_top {x w y : ℝ≥0∞} (hw : w ≠ 0) (h : x * w ≤ y) (hy : y < ⊤) : x < ⊤ := by
  by_contra hx
  rw [not_lt, top_le_iff] at hx
  rw [hx, ENNReal.top_mul hw] at h
  exact hy.ne (top_le_iff.1 h)

theorem norm_neg5 (ha : normSeminormProps) (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) :
    weightedNorm2 ρ (-f) = weightedNorm2 ρ f := by
  have := (ha σ ρ f 0 (-1)).2.1
  rw [neg_one_smul] at this
  simpa using this

theorem norm_sub_le4 (ha : normSeminormProps) (ρ : σ → ℝ≥0) (f g : MvPowerSeries σ ℂ) :
    weightedNorm2 ρ (f - g) ≤ weightedNorm2 ρ f + weightedNorm2 ρ g := by
  rw [sub_eq_add_neg, ← norm_neg5 ha ρ g]
  exact (ha σ ρ f (-g) 0).1

theorem norm_finset_sum_le (ha : normSeminormProps) {ι : Type} (ρ : σ → ℝ≥0) (s : Finset ι)
    (F : ι → MvPowerSeries σ ℂ) : weightedNorm2 ρ (∑ i ∈ s, F i) ≤ ∑ i ∈ s, weightedNorm2 ρ (F i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [ModularFiniteness.B.weightedNorm_zero2]
  · intro i s hi ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    calc weightedNorm2 ρ (F i + ∑ j ∈ s, F j) ≤ weightedNorm2 ρ (F i) + weightedNorm2 ρ (∑ j ∈ s, F j) :=
          (ha σ ρ _ _ 0).1
      _ ≤ _ := by gcongr

theorem norm_monomial2 (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) (c : ℂ) :
    weightedNorm2 ρ (MvPowerSeries.monomial α c) = (‖c‖₊ : ℝ≥0∞) * wt ρ α := by
  classical
  unfold weightedNorm2
  rw [tsum_eq_single α]
  · simp [MvPowerSeries.coeff_monomial]
  · intro β hβ
    simp [MvPowerSeries.coeff_monomial, hβ]

theorem mem_convergent_of_norm_lt_top {ρ : σ → ℝ≥0} (hρ : radiiPos ρ) {f : MvPowerSeries σ ℂ} (hf : weightedNorm2 ρ f < ⊤) :
    f ∈ convergentSeries σ := ⟨ρ, hρ, hf⟩

theorem positive_const_one : radiiPos (fun _ : σ => (1 : ℝ≥0)) := fun _ => one_pos

theorem monomial_mem_convergent (α : σ →₀ ℕ) (c : ℂ) : MvPowerSeries.monomial α c ∈ convergentSeries σ :=
  mem_convergent_of_norm_lt_top positive_const_one (by
    rw [norm_monomial2]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_top_iff_ne_top.2 (wt_ne_top2 _ _)))

theorem zero_mem_convergent : (0 : MvPowerSeries σ ℂ) ∈ convergentSeries σ :=
  mem_convergent_of_norm_lt_top positive_const_one (by simp [ModularFiniteness.B.weightedNorm_zero2])

theorem one_mem_convergent : (1 : MvPowerSeries σ ℂ) ∈ convergentSeries σ := by
  rw [← MvPowerSeries.monomial_zero_one]
  exact monomial_mem_convergent 0 1

theorem positive_min {ρ ρ' : σ → ℝ≥0} (h : radiiPos ρ) (h' : radiiPos ρ') :
    radiiPos (fun i => min (ρ i) (ρ' i)) := fun i => lt_min (h i) (h' i)

theorem add_mem_convergent (ha : normSeminormProps) (hc : normMonotone) {f g : MvPowerSeries σ ℂ} (hf : f ∈ convergentSeries σ)
    (hg : g ∈ convergentSeries σ) : f + g ∈ convergentSeries σ := by
  obtain ⟨ρ, hρ, hFixRho⟩ := hf
  obtain ⟨ρ', hRhoMem11, hRhoBound19⟩ := hg
  refine mem_convergent_of_norm_lt_top (positive_min hρ hRhoMem11)
    (lt_of_le_of_lt (ha σ _ f g 0).1 (ENNReal.add_lt_top.2 ⟨?_, ?_⟩))
  · exact lt_of_le_of_lt (hc σ (fun i => min (ρ i) (ρ' i)) ρ (fun i => min_le_left _ _) f) hFixRho
  · exact lt_of_le_of_lt (hc σ (fun i => min (ρ i) (ρ' i)) ρ' (fun i => min_le_right _ _) g) hRhoBound19

theorem mul_mem_convergent (hb : normSubmultiplicative) (hc : normMonotone) {f g : MvPowerSeries σ ℂ} (hf : f ∈ convergentSeries σ)
    (hg : g ∈ convergentSeries σ) : f * g ∈ convergentSeries σ := by
  obtain ⟨ρ, hρ, hFixRho⟩ := hf
  obtain ⟨ρ', hRhoMem11, hRhoBound19⟩ := hg
  refine mem_convergent_of_norm_lt_top (positive_min hρ hRhoMem11)
    (lt_of_le_of_lt (hb σ _ f g) (ENNReal.mul_lt_top ?_ ?_))
  · exact lt_of_le_of_lt (hc σ (fun i => min (ρ i) (ρ' i)) ρ (fun i => min_le_left _ _) f) hFixRho
  · exact lt_of_le_of_lt (hc σ (fun i => min (ρ i) (ρ' i)) ρ' (fun i => min_le_right _ _) g) hRhoBound19

theorem neg_mem_convergent (ha : normSeminormProps) {f : MvPowerSeries σ ℂ} (hf : f ∈ convergentSeries σ) : -f ∈ convergentSeries σ := by
  obtain ⟨ρ, hρ, hFixRho⟩ := hf
  exact mem_convergent_of_norm_lt_top hρ (by rwa [norm_neg5 ha])

theorem sub_mem_convergent (ha : normSeminormProps) (hc : normMonotone) {f g : MvPowerSeries σ ℂ} (hf : f ∈ convergentSeries σ)
    (hg : g ∈ convergentSeries σ) : f - g ∈ convergentSeries σ := by
  rw [sub_eq_add_neg]
  exact add_mem_convergent ha hc hf (neg_mem_convergent ha hg)

def convergentSubring (ha : normSeminormProps) (hb : normSubmultiplicative) (hc : normMonotone) (σ : Type) [Fintype σ] :
    Subring (MvPowerSeries σ ℂ) where
  carrier := convergentSeries σ
  mul_mem' := mul_mem_convergent hb hc
  one_mem' := one_mem_convergent
  add_mem' := add_mem_convergent ha hc
  zero_mem' := zero_mem_convergent
  neg_mem' := neg_mem_convergent ha

theorem mem_convergentSubring_iff (ha : normSeminormProps) (hb : normSubmultiplicative) (hc : normMonotone) {x : MvPowerSeries σ ℂ} :
    x ∈ convergentSubring ha hb hc σ ↔ x ∈ convergentSeries σ := Iff.rfl

end Norms

section Order

variable {σ : Type} [Fintype σ]

def indexPrime (σ : Type) [Fintype σ] (i : σ) : ℕ := Nat.nth Nat.Prime (Fintype.equivFin σ i)

theorem primeLabel_prime (i : σ) : (indexPrime σ i).Prime := Nat.prime_nth_prime _

theorem primeLabel_injective : Function.Injective (indexPrime σ) := by
  intro i j h
  have := Nat.nth_injective (by exact Nat.infinite_setOfPred_prime) h
  exact (Fintype.equivFin σ).injective (Fin.ext this)

def primeEncoding (α : σ →₀ ℕ) : ℕ := ∏ i, indexPrime σ i ^ α i

theorem primeEncoding_pos (α : σ →₀ ℕ) : 0 < primeEncoding α :=
  Finset.prod_pos fun i _ => pow_pos (primeLabel_prime i).pos _

theorem factorization_primeEncoding (α : σ →₀ ℕ) (i : σ) : (primeEncoding α).factorization (indexPrime σ i) = α i := by
  classical
  unfold primeEncoding
  rw [Nat.factorization_prod fun j _ => pow_ne_zero _ (primeLabel_prime j).ne_zero,
    Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · rw [Nat.factorization_pow, (primeLabel_prime i).factorization]
    simp
  · intro j _ hj
    rw [Nat.factorization_pow, (primeLabel_prime j).factorization]
    simp [Finsupp.single_apply, primeLabel_injective.ne hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem primeEncoding_injective : Function.Injective (primeEncoding (σ := σ)) := fun a b h =>
  Finsupp.ext fun i => by rw [← factorization_primeEncoding a i, ← factorization_primeEncoding b i, h]

open Classical in
def leadingExponent (f : MvPowerSeries σ ℂ) : σ →₀ ℕ :=
  if h : ∃ α, MvPowerSeries.coeff α f ≠ 0 then
    Function.argminOn primeEncoding {α | MvPowerSeries.coeff α f ≠ 0} h else 0

theorem exists_coeff_ne_zero2 {f : MvPowerSeries σ ℂ} (hf : f ≠ 0) :
    ∃ α, MvPowerSeries.coeff α f ≠ 0 := by
  by_contra h
  push Not at h
  exact hf (MvPowerSeries.ext fun n => by simp [h n])

theorem coeff_leadingExponent_ne_zero {f : MvPowerSeries σ ℂ} (hf : f ≠ 0) : MvPowerSeries.coeff (leadingExponent f) f ≠ 0 := by
  have h := exists_coeff_ne_zero2 hf
  unfold leadingExponent
  rw [dif_pos h]
  exact Function.argminOn_mem primeEncoding {α | MvPowerSeries.coeff α f ≠ 0} h

theorem primeEncoding_leadingExponent_lt {f : MvPowerSeries σ ℂ} (hf : f ≠ 0) {α : σ →₀ ℕ}
    (hα : MvPowerSeries.coeff α f ≠ 0) (hNonzero : α ≠ leadingExponent f) : primeEncoding (leadingExponent f) < primeEncoding α := by
  have h := exists_coeff_ne_zero2 hf
  have hle : primeEncoding (leadingExponent f) ≤ primeEncoding α := by
    unfold leadingExponent
    rw [dif_pos h]
    exact not_lt.1 (Function.not_lt_argminOn primeEncoding {α | MvPowerSeries.coeff α f ≠ 0} hα)
  exact lt_of_le_of_ne hle fun e => hNonzero (primeEncoding_injective e).symm

end Order

section Weights

variable {σ : Type} [Fintype σ]

def inversePrimePowWeight (σ : Type) [Fintype σ] (s : ℕ) : σ → ℝ≥0 := fun i => ((indexPrime σ i : ℝ≥0) ^ s)⁻¹

theorem primePowerRadius_pos (s : ℕ) : radiiPos (inversePrimePowWeight σ s) := fun i => by
  unfold inversePrimePowWeight
  have : (0 : ℝ≥0) < (indexPrime σ i : ℝ≥0) := by exact_mod_cast (primeLabel_prime i).pos
  positivity

theorem wt_primePowerRadius (s : ℕ) (α : σ →₀ ℕ) :
    wt (inversePrimePowWeight σ s) α = ((((primeEncoding α : ℕ) : ℝ≥0) ^ s)⁻¹ : ℝ≥0) := by
  rw [wt_eq_coe_prod2]
  congr 1
  unfold inversePrimePowWeight primeEncoding
  rw [Nat.cast_prod, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.cast_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]

theorem primePowerRadius_le_half_pow (s : ℕ) (i : σ) : inversePrimePowWeight σ s i ≤ (2⁻¹ : ℝ≥0) ^ s := by
  unfold inversePrimePowWeight
  rw [inv_pow]
  have h2 : (2 : ℝ≥0) ≤ (indexPrime σ i : ℝ≥0) := by exact_mod_cast (primeLabel_prime i).two_le
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h2 s)

theorem eventually_primePowerRadius_lt (ε : ℝ≥0) (hε : 0 < ε) : ∀ᶠ s in atTop, ∀ i, inversePrimePowWeight σ s i < ε := by
  have ht : Tendsto (fun s : ℕ => (2⁻¹ : ℝ≥0) ^ s) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with s hs i
  exact lt_of_le_of_lt (primePowerRadius_le_half_pow s i) hs

theorem eventually_norm_primePowerRadius_lt_top (hc : normMonotone) (t : MvPowerSeries σ ℂ) (ht : t ∈ convergentSeries σ) :
    ∀ᶠ s in atTop, weightedNorm2 (inversePrimePowWeight σ s) t < ⊤ := by
  obtain ⟨ρ, hρ, hfin⟩ := ht
  have : ∀ᶠ s in atTop, ∀ i, inversePrimePowWeight σ s i ≤ ρ i :=
    Filter.eventually_all.2 fun i => (eventually_primePowerRadius_lt (ρ i) (hρ i)).mono fun s hs => (hs i).le
  filter_upwards [this] with s hs
  exact lt_of_le_of_lt (hc σ _ _ hs t) hfin

end Weights

section Ideals2

variable {σ : Type} [Fintype σ]

theorem eventually_norm_sub_leading_le_half (ha : normSeminormProps) (hc : normMonotone) (g : MvPowerSeries σ ℂ) (hg : g ∈ convergentSeries σ)
    (a : σ →₀ ℕ) (h1 : MvPowerSeries.coeff a g = 1)
    (hlt : ∀ α, α ≠ a → MvPowerSeries.coeff α g ≠ 0 → primeEncoding a < primeEncoding α) :
    ∀ᶠ s in atTop, weightedNorm2 (inversePrimePowWeight σ s) (g - MvPowerSeries.monomial a 1) ≤ wt (inversePrimePowWeight σ s) a / 2 := by
  classical
  set u := g - MvPowerSeries.monomial a (1 : ℂ) with huDef
  have hu : ∀ α, MvPowerSeries.coeff α u ≠ 0 → primeEncoding a + 1 ≤ primeEncoding α := by
    intro α hα
    by_cases hαa : α = a
    · subst hαa
      simp [u, h1, MvPowerSeries.coeff_monomial] at hα
    · have : MvPowerSeries.coeff α g ≠ 0 := by
        simpa [u, MvPowerSeries.coeff_monomial, hαa] using hα
      exact hlt α hαa this
  obtain ⟨s₀, hs₀⟩ := (eventually_norm_primePowerRadius_lt_top hc u (sub_mem_convergent ha hc hg (monomial_mem_convergent a 1))).exists
  set M : ℝ≥0 := (weightedNorm2 (inversePrimePowWeight σ s₀) u).toNNReal with hM
  have hNormEqM : weightedNorm2 (inversePrimePowWeight σ s₀) u = (M : ℝ≥0∞) := (ENNReal.coe_toNNReal hs₀.ne).symm
  set c : ℝ≥0 := ((primeEncoding a : ℕ) : ℝ≥0) with hcDef
  have hc0 : 0 < c := by
    simp only [c]
    exact_mod_cast primeEncoding_pos a
  set d : ℝ≥0 := c + 1 with hdDef
  have hbound : ∀ t : ℕ, weightedNorm2 (inversePrimePowWeight σ (s₀ + t)) u ≤
      (M : ℝ≥0∞) * (((d ^ t)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    intro t
    rw [← hNormEqM]
    unfold weightedNorm2
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun α => ?_
    by_cases hα : MvPowerSeries.coeff α u = 0
    · simp [hα]
    · rw [mul_assoc]
      gcongr
      rw [wt_primePowerRadius, wt_primePowerRadius, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
      have hN : d ≤ ((primeEncoding α : ℕ) : ℝ≥0) := by
        have := hu α hα
        simp only [d, c]
        exact_mod_cast this
      rw [pow_add, mul_inv]
      gcongr
  have hr : 1 < d / c := by
    rw [one_lt_div hc0]
    exact lt_add_one c
  have hT : ∀ᶠ t in atTop, 2 * M * c ^ s₀ ≤ (d / c) ^ t :=
    (tendsto_pow_atTop_atTop_of_one_lt hr).eventually_ge_atTop _
  have hT' : ∀ᶠ s in atTop, 2 * M * c ^ s₀ ≤ (d / c) ^ (s - s₀) :=
    (tendsto_sub_atTop_nat s₀).eventually hT
  filter_upwards [hT', eventually_ge_atTop s₀] with s hs1 hSqrtLe4
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hSqrtLe4
  rw [Nat.add_sub_cancel_left] at hs1
  refine (hbound t).trans ?_
  rw [wt_primePowerRadius, ← ENNReal.coe_mul, show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl,
    ← ENNReal.coe_div two_ne_zero, ENNReal.coe_le_coe]
  rw [div_pow, le_div_iff₀ (pow_pos hc0 t)] at hs1
  have hdt : 0 < d ^ t := by positivity
  have hc' : c ≠ 0 := hc0.ne'
  rw [← div_eq_mul_inv, div_le_iff₀ hdt]
  calc M = 2 * M * c ^ (s₀ + t) * ((c ^ (s₀ + t))⁻¹ / 2) := by field_simp
    _ ≤ d ^ t * ((c ^ (s₀ + t))⁻¹ / 2) := by
        gcongr
        rw [pow_add, ← mul_assoc]
        exact hs1
    _ = (c ^ (s₀ + t))⁻¹ / 2 * d ^ t := mul_comm _ _

end Ideals2

section Basis

variable {σ : Type} [Fintype σ]

theorem coeff_constant_mul (c : ℂ) (f : MvPowerSeries σ ℂ) (α : σ →₀ ℕ) :
    MvPowerSeries.coeff α (MvPowerSeries.monomial 0 c * f) = c * MvPowerSeries.coeff α f := by
  rw [MvPowerSeries.coeff_monomial_mul]
  simp

theorem exists_standard_basis (ha : normSeminormProps) (hb : normSubmultiplicative) (hc : normMonotone) (I : Ideal (convergentSubring ha hb hc σ)) :
    ∃ (A : Finset (σ →₀ ℕ)) (g : (σ →₀ ℕ) → MvPowerSeries σ ℂ),
      (∀ a ∈ A, ∃ hg : g a ∈ convergentSeries σ, (⟨g a, hg⟩ : convergentSubring ha hb hc σ) ∈ I) ∧
      (∀ a ∈ A, MvPowerSeries.coeff a (g a) = 1 ∧
        ∀ α, α ≠ a → MvPowerSeries.coeff α (g a) ≠ 0 → primeEncoding a < primeEncoding α) ∧
      ∀ f ∈ I, (f : MvPowerSeries σ ℂ) ≠ 0 → ∃ a ∈ A, a ≤ leadingExponent (f : MvPowerSeries σ ℂ) := by
  classical
  let E : Set (σ →₀ ℕ) :=
    {e | ∃ f ∈ I, (f : MvPowerSeries σ ℂ) ≠ 0 ∧ leadingExponent (f : MvPowerSeries σ ℂ) = e}
  let Mi : Set (σ →₀ ℕ) := {e | Minimal (· ∈ E) e}
  have hEPwo : E.IsPWO := Set.isPWO_of_wellQuasiOrderedLE E
  have hMiFinite : Mi.Finite := by
    have hanti : IsAntichain (· ≤ ·) Mi := by
      intro x hx y hy hNonzero hle
      exact hNonzero (le_antisymm hle (hy.2 hx.1 hle))
    exact WellQuasiOrderedLE.finite_of_isAntichain hanti
  let pick : (σ →₀ ℕ) → convergentSubring ha hb hc σ := fun e => if he : e ∈ E then Classical.choose he else 0
  have hPickSpec : ∀ e ∈ E, pick e ∈ I ∧ (pick e : MvPowerSeries σ ℂ) ≠ 0 ∧
      leadingExponent (pick e : MvPowerSeries σ ℂ) = e := by
    intro e he
    simp only [pick, dif_pos he]
    exact Classical.choose_spec he
  let g : (σ →₀ ℕ) → MvPowerSeries σ ℂ := fun e =>
    MvPowerSeries.monomial 0 ((MvPowerSeries.coeff e (pick e : MvPowerSeries σ ℂ))⁻¹) *
      (pick e : MvPowerSeries σ ℂ)
  refine ⟨hMiFinite.toFinset, g, ?_, ?_, ?_⟩
  · intro a haMem13
    have hAMem2 : a ∈ E := ((Set.Finite.mem_toFinset hMiFinite).1 haMem13).1
    refine ⟨mul_mem_convergent hb hc (monomial_mem_convergent _ _) (pick a).2, ?_⟩
    have : (⟨g a, mul_mem_convergent hb hc (monomial_mem_convergent _ _) (pick a).2⟩ : convergentSubring ha hb hc σ) =
        ⟨MvPowerSeries.monomial 0 ((MvPowerSeries.coeff a (pick a : MvPowerSeries σ ℂ))⁻¹),
          monomial_mem_convergent _ _⟩ * pick a := rfl
    rw [this]
    exact I.mul_mem_left _ (hPickSpec a hAMem2).1
  · intro a haMem13
    have hAMem2 : a ∈ E := ((Set.Finite.mem_toFinset hMiFinite).1 haMem13).1
    obtain ⟨-, hNonzero, hPickIndex⟩ := hPickSpec a hAMem2
    have hmem := coeff_leadingExponent_ne_zero hNonzero
    rw [hPickIndex] at hmem
    refine ⟨?_, ?_⟩
    · simp only [g]
      rw [coeff_constant_mul, inv_mul_cancel₀ hmem]
    · intro α hαa hα
      simp only [g] at hα
      rw [coeff_constant_mul] at hα
      have hα' : MvPowerSeries.coeff α (pick a : MvPowerSeries σ ℂ) ≠ 0 := right_ne_zero_of_mul hα
      have := primeEncoding_leadingExponent_lt hNonzero hα' (by rw [hPickIndex]; exact hαa)
      rwa [hPickIndex] at this
  · intro f hf hFNeZero
    have hE : leadingExponent (f : MvPowerSeries σ ℂ) ∈ E := ⟨f, hf, hFNeZero, rfl⟩
    obtain ⟨m, hm, hMinimal9⟩ := hEPwo.exists_le_minimal hE
    exact ⟨m, (Set.Finite.mem_toFinset hMiFinite).2 hMinimal9, hm⟩

theorem two_mul_lt_top {x : ℝ≥0∞} (hx : x < ⊤) : 2 * x < ⊤ :=
  ENNReal.mul_lt_top (by simp) hx

theorem eventually_bounded_standard_division (ha : normSeminormProps) (hb : normSubmultiplicative) (hc : normMonotone) (h4 : SubstitutionDerivativeSystem) (I : Ideal (convergentSubring ha hb hc σ))
    (A : Finset (σ →₀ ℕ)) (g : (σ →₀ ℕ) → MvPowerSeries σ ℂ)
    (hMemI2 : ∀ a ∈ A, ∃ hg : g a ∈ convergentSeries σ, (⟨g a, hg⟩ : convergentSubring ha hb hc σ) ∈ I)
    (hlead : ∀ a ∈ A, MvPowerSeries.coeff a (g a) = 1 ∧
      ∀ α, α ≠ a → MvPowerSeries.coeff α (g a) ≠ 0 → primeEncoding a < primeEncoding α)
    (hMinimal9 : ∀ f ∈ I, (f : MvPowerSeries σ ℂ) ≠ 0 → ∃ a ∈ A, a ≤ leadingExponent (f : MvPowerSeries σ ℂ)) :
    ∀ᶠ s in atTop, ∀ f ∈ I, weightedNorm2 (inversePrimePowWeight σ s) (f : MvPowerSeries σ ℂ) < ⊤ →
      ∃ q : A → MvPowerSeries σ ℂ, (∀ a, q a ∈ convergentSeries σ) ∧
        (f : MvPowerSeries σ ℂ) = ∑ a, q a * g a ∧
        ∑ a, weightedNorm2 (inversePrimePowWeight σ s) (q a) * wt (inversePrimePowWeight σ s) (a : σ →₀ ℕ) ≤
          2 * weightedNorm2 (inversePrimePowWeight σ s) (f : MvPowerSeries σ ℂ) := by
  classical
  have hEventuallyErrorBound : ∀ᶠ s in atTop, ∀ a : A,
      weightedNorm2 (inversePrimePowWeight σ s) (g a - MvPowerSeries.monomial (a : σ →₀ ℕ) 1) ≤
        wt (inversePrimePowWeight σ s) (a : σ →₀ ℕ) / 2 :=
    Filter.eventually_all.2 fun a =>
      eventually_norm_sub_leading_le_half ha hc (g a) (hMemI2 a a.2).1 a (hlead a a.2).1 (hlead a a.2).2
  filter_upwards [hEventuallyErrorBound] with s hs
  intro f hfI hfin
  obtain ⟨h, r, hfr, hbound, hRemainderSupport⟩ := h4 σ A (inversePrimePowWeight σ s) (primePowerRadius_pos s) (fun a => (a : σ →₀ ℕ))
    (fun a => g a - MvPowerSeries.monomial (a : σ →₀ ℕ) 1) hs (f : MvPowerSeries σ ℂ) hfin
  have hSeriesDecomp : (f : MvPowerSeries σ ℂ) = ∑ a, h a * g a + r := by
    simpa only [add_sub_cancel] using hfr
  have hMem52 : ∀ a, h a ∈ convergentSeries σ := by
    intro a
    refine mem_convergent_of_norm_lt_top (primePowerRadius_pos s) (lt_top_of_mul_le_lt_top (wt_ne_zero2 (primePowerRadius_pos s) (a : σ →₀ ℕ)) ?_
      (two_mul_lt_top hfin))
    exact le_trans (Finset.single_le_sum (f := fun a => weightedNorm2 (inversePrimePowWeight σ s) (h a) *
      wt (inversePrimePowWeight σ s) (a : σ →₀ ℕ)) (fun _ _ => zero_le) (Finset.mem_univ a)) hbound
  let rr : convergentSubring ha hb hc σ := f - ∑ a, (⟨h a, (mem_convergentSubring_iff ha hb hc).2 (hMem52 a)⟩ : convergentSubring ha hb hc σ) *
    ⟨g a, (mem_convergentSubring_iff ha hb hc).2 (hMemI2 a a.2).1⟩
  have hRemainderMem : rr ∈ I :=
    I.sub_mem hfI (I.sum_mem fun a _ => I.mul_mem_left _ (hMemI2 a a.2).2)
  have hCoeRemainder : (rr : MvPowerSeries σ ℂ) = r := by
    simp only [rr]
    push_cast
    rw [hSeriesDecomp]
    ring
  have hr0 : r = 0 := by
    by_contra hr
    obtain ⟨a, haMem13, hle⟩ := hMinimal9 rr hRemainderMem (by rw [hCoeRemainder]; exact hr)
    rw [hCoeRemainder] at hle
    exact hRemainderSupport (leadingExponent r) (coeff_leadingExponent_ne_zero hr) ⟨a, haMem13⟩ hle
  exact ⟨h, hMem52, by rw [hSeriesDecomp, hr0, add_zero], hbound⟩

end Basis

section Leading

theorem bounded_ideal_division_of_axioms (ha : normSeminormProps) (hb : normSubmultiplicative) (hc : normMonotone) (h4 : SubstitutionDerivativeSystem) : idealMembershipBounds := by
  intro σ K _ _ J _ a hMem53 ε hε
  classical
  let a' : ∀ k, J k → convergentSubring ha hb hc σ := fun k j => ⟨a k j, (mem_convergentSubring_iff ha hb hc).2 (hMem53 k j)⟩
  let I : K → Ideal (convergentSubring ha hb hc σ) := fun k => Ideal.span (Set.range (a' k))
  choose A g hMemI2 hlead hMinimal9 using fun k => exists_standard_basis ha hb hc (I k)
  have hcx : ∀ k (e : A k), ∃ c : J k → convergentSubring ha hb hc σ,
      ∑ j, c j * a' k j = ⟨g k e, (mem_convergentSubring_iff ha hb hc).2 (hMemI2 k e e.2).1⟩ :=
    fun k e => (Ideal.mem_span_range_iff_exists_fun).1 (hMemI2 k e e.2).2
  choose c hc4 using hcx
  have E2 := Filter.eventually_all.2 fun k =>
    eventually_bounded_standard_division ha hb hc h4 (I k) (A k) (g k) (hMemI2 k) (hlead k) (hMinimal9 k)
  have hEventuallyCoeffFinite : ∀ᶠ s in atTop, ∀ k (e : A k) (j : J k),
      weightedNorm2 (inversePrimePowWeight σ s) (c k e j : MvPowerSeries σ ℂ) < ⊤ :=
    Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun e =>
      Filter.eventually_all.2 fun j => eventually_norm_primePowerRadius_lt_top hc _ (c k e j).2
  obtain ⟨s, hs1, hSqrtLe4, hCoeffFinite⟩ := ((eventually_primePowerRadius_lt (σ := σ) ε hε).and (E2.and hEventuallyCoeffFinite)).exists
  set ρ := inversePrimePowWeight σ s with hρ
  let d : ∀ k, A k → J k → ℝ≥0 := fun k e j =>
    (2 * weightedNorm2 ρ (c k e j : MvPowerSeries σ ℂ) / wt ρ (e : σ →₀ ℕ)).toNNReal
  have hd : ∀ k e j, ((d k e j : ℝ≥0) : ℝ≥0∞) =
      2 * weightedNorm2 ρ (c k e j : MvPowerSeries σ ℂ) / wt ρ (e : σ →₀ ℕ) := by
    intro k e j
    exact ENNReal.coe_toNNReal
      (ENNReal.div_lt_top (two_mul_lt_top (hCoeffFinite k e j)).ne (wt_ne_zero2 (primePowerRadius_pos s) _)).ne
  refine ⟨ρ, primePowerRadius_pos s, hs1, ∑ k, ∑ e : A k, ∑ j, d k e j, ?_⟩
  intro k f hf hFCondition
  have hfMem9 : f ∈ convergentSeries σ := mem_convergent_of_norm_lt_top (primePowerRadius_pos s) hf
  have hfI : (⟨f, (mem_convergentSubring_iff ha hb hc).2 hfMem9⟩ : convergentSubring ha hb hc σ) ∈ I k := by
    obtain ⟨h, hMem52, hfh⟩ := hFCondition
    rw [Ideal.mem_span_range_iff_exists_fun]
    refine ⟨fun j => ⟨h j, (mem_convergentSubring_iff ha hb hc).2 (hMem52 j)⟩, Subtype.ext ?_⟩
    simp only [a']
    push_cast
    exact hfh.symm
  obtain ⟨q, hqMem12, hfq, hqb⟩ := hSqrtLe4 k _ hfI hf
  have hg : ∀ e : A k, g k e = ∑ j, (c k e j : MvPowerSeries σ ℂ) * a k j := by
    intro e
    have := congrArg Subtype.val (hc4 k e)
    simp only [a'] at this
    push_cast at this
    exact this.symm
  refine ⟨fun j => ∑ e : A k, q e * (c k e j : MvPowerSeries σ ℂ), ?_, ?_⟩
  · change f = _ at hfq
    rw [hfq]
    simp_rw [hg, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  · intro j
    have hq : ∀ e : A k, weightedNorm2 ρ (q e) ≤ 2 * weightedNorm2 ρ f / wt ρ (e : σ →₀ ℕ) := by
      intro e
      rw [ENNReal.le_div_iff_mul_le (Or.inl (wt_ne_zero2 (primePowerRadius_pos s) _))
        (Or.inl (wt_ne_top2 _ _))]
      exact le_trans (Finset.single_le_sum (f := fun e : A k => weightedNorm2 ρ (q e) *
        wt ρ (e : σ →₀ ℕ)) (fun _ _ => zero_le) (Finset.mem_univ e)) hqb
    have hsum : ∑ e : A k, d k e j ≤ ∑ k', ∑ e : A k', ∑ j', d k' e j' :=
      calc ∑ e : A k, d k e j ≤ ∑ e : A k, ∑ j', d k e j' :=
            Finset.sum_le_sum fun e _ =>
              Finset.single_le_sum (f := fun j' => d k e j') (fun _ _ => zero_le)
                (Finset.mem_univ j)
        _ ≤ ∑ k', ∑ e : A k', ∑ j', d k' e j' :=
            Finset.single_le_sum (f := fun k' => ∑ e : A k', ∑ j', d k' e j')
              (fun _ _ => zero_le) (Finset.mem_univ k)
    calc weightedNorm2 ρ (∑ e : A k, q e * (c k e j : MvPowerSeries σ ℂ))
        ≤ ∑ e : A k, weightedNorm2 ρ (q e * (c k e j : MvPowerSeries σ ℂ)) := norm_finset_sum_le ha ρ _ _
      _ ≤ ∑ e : A k, weightedNorm2 ρ (q e) * weightedNorm2 ρ (c k e j : MvPowerSeries σ ℂ) :=
          Finset.sum_le_sum fun e _ => hb σ ρ _ _
      _ ≤ ∑ e : A k, (2 * weightedNorm2 ρ f / wt ρ (e : σ →₀ ℕ)) *
            weightedNorm2 ρ (c k e j : MvPowerSeries σ ℂ) :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hq e) zero_le
      _ = ∑ e : A k, ((d k e j : ℝ≥0) : ℝ≥0∞) * weightedNorm2 ρ f := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [hd]
          simp only [div_eq_mul_inv]
          ring
      _ = ((∑ e : A k, d k e j : ℝ≥0) : ℝ≥0∞) * weightedNorm2 ρ f := by
          push_cast
          rw [Finset.sum_mul]
      _ ≤ ((∑ k, ∑ e : A k, ∑ j, d k e j : ℝ≥0) : ℝ≥0∞) * weightedNorm2 ρ f :=
          mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.2 hsum) zero_le

theorem finite_generation_of_axioms (ha : normSeminormProps) (hb : normSubmultiplicative) (hc : normMonotone) (h4 : SubstitutionDerivativeSystem) : convergentIdealFinitelyGenerated := by
  intro σ _ S hS
  classical
  let S' : Set (convergentSubring ha hb hc σ) := {x | (x : MvPowerSeries σ ℂ) ∈ S}
  let I : Ideal (convergentSubring ha hb hc σ) := Ideal.span S'
  obtain ⟨A, g, hMemI2, hlead, hMinimal9⟩ := exists_standard_basis ha hb hc I
  have hT : ∀ e : A, ∃ T : Finset (convergentSubring ha hb hc σ), (↑T : Set (convergentSubring ha hb hc σ)) ⊆ S' ∧
      (⟨g e, (mem_convergentSubring_iff ha hb hc).2 (hMemI2 e e.2).1⟩ : convergentSubring ha hb hc σ) ∈
        Submodule.span (convergentSubring ha hb hc σ) (↑T : Set (convergentSubring ha hb hc σ)) :=
    fun e => Submodule.mem_span_finite_of_mem_span (hMemI2 e e.2).2
  choose T hTS hMemT using hT
  let generatorUnion : Finset (convergentSubring ha hb hc σ) := Finset.univ.biUnion T
  refine ⟨generatorUnion.image Subtype.val, ?_, ?_⟩
  · intro x hx
    rw [Finset.coe_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨e, -, he⟩ := Finset.mem_biUnion.1 hy
    exact hTS e he
  · intro f hf
    have hfMem9 : f ∈ convergentSeries σ := hS hf
    have hfI : (⟨f, (mem_convergentSubring_iff ha hb hc).2 hfMem9⟩ : convergentSubring ha hb hc σ) ∈ I := Ideal.subset_span hf
    obtain ⟨s, hs1, hSqrtLe4⟩ :=
      ((eventually_bounded_standard_division ha hb hc h4 I A g hMemI2 hlead hMinimal9).and (eventually_norm_primePowerRadius_lt_top hc f hfMem9)).exists
    obtain ⟨q, hqMem12, hfq, -⟩ := hs1 _ hfI hSqrtLe4
    have hSubtypeMem : (⟨f, (mem_convergentSubring_iff ha hb hc).2 hfMem9⟩ : convergentSubring ha hb hc σ) ∈
        Submodule.span (convergentSubring ha hb hc σ) (↑generatorUnion : Set (convergentSubring ha hb hc σ)) := by
      have : (⟨f, (mem_convergentSubring_iff ha hb hc).2 hfMem9⟩ : convergentSubring ha hb hc σ) =
          ∑ e : A, (⟨q e, (mem_convergentSubring_iff ha hb hc).2 (hqMem12 e)⟩ : convergentSubring ha hb hc σ) *
            ⟨g e, (mem_convergentSubring_iff ha hb hc).2 (hMemI2 e e.2).1⟩ := by
        apply Subtype.ext
        push_cast
        exact hfq
      rw [this]
      refine Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ ?_
      exact Submodule.span_mono
        (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem T (Finset.mem_univ e))) (hMemT e)
    obtain ⟨cf, -, hcf⟩ := Submodule.mem_span_finset.1 hSubtypeMem
    refine ⟨fun x => if hx : (x : MvPowerSeries σ ℂ) ∈ convergentSeries σ then
      ((cf ⟨x, (mem_convergentSubring_iff ha hb hc).2 hx⟩ : convergentSubring ha hb hc σ) : MvPowerSeries σ ℂ) else 0, ?_, ?_⟩
    · intro x
      dsimp only
      split_ifs with hx
      · exact (cf _).2
      · exact zero_mem_convergent
    · have h1 := congrArg Subtype.val hcf
      simp only [smul_eq_mul] at h1
      push_cast at h1
      rw [Finset.sum_coe_sort (generatorUnion.image Subtype.val) (fun x => (if hx : x ∈ convergentSeries σ then
        ((cf ⟨x, (mem_convergentSubring_iff ha hb hc).2 hx⟩ : convergentSubring ha hb hc σ) : MvPowerSeries σ ℂ) else 0) * x),
        Finset.sum_image (fun x _ y _ h => Subtype.ext h), ← h1]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hy : (y : MvPowerSeries σ ℂ) ∈ convergentSeries σ := y.2
      rw [dif_pos hy]

end Leading

section Noetherian2

variable {Λ X : Type}

abbrev indexEquivFin (e : Λ ⊕ X →₀ ℕ) : (Λ →₀ ℕ) × (X →₀ ℕ) := Finsupp.sumFinsuppEquivProdFinsupp e

theorem joinExponent_split (e : Λ ⊕ X →₀ ℕ) : sumMultiIndex (indexEquivFin e).1 (indexEquivFin e).2 = e := by
  simp [sumMultiIndex, indexEquivFin]

theorem split_joinExponent (γ : Λ →₀ ℕ) (β : X →₀ ℕ) : indexEquivFin (sumMultiIndex γ β) = (γ, β) := by
  simp [sumMultiIndex, indexEquivFin]

theorem combine_apply_inl (γ : Λ →₀ ℕ) (β : X →₀ ℕ) (i : Λ) : sumMultiIndex γ β (Sum.inl i) = γ i :=
  Finsupp.sumFinsuppEquivProdFinsupp_symm_inl _ _

theorem combine_apply_inr (γ : Λ →₀ ℕ) (β : X →₀ ℕ) (i : X) : sumMultiIndex γ β (Sum.inr i) = β i :=
  Finsupp.sumFinsuppEquivProdFinsupp_symm_inr _ _

theorem joinExponent_add (γ γ' : Λ →₀ ℕ) (β β' : X →₀ ℕ) :
    sumMultiIndex γ β + sumMultiIndex γ' β' = sumMultiIndex (γ + γ') (β + β') := by
  ext x
  cases x <;> simp [combine_apply_inl, combine_apply_inr]

theorem joinExponent_le_iff {γ γ' : Λ →₀ ℕ} {β β' : X →₀ ℕ} :
    sumMultiIndex γ β ≤ sumMultiIndex γ' β' ↔ γ ≤ γ' ∧ β ≤ β' := by
  simp only [Finsupp.le_def, Sum.forall, combine_apply_inl, combine_apply_inr]

theorem joinExponent_sub (γ γ' : Λ →₀ ℕ) (β β' : X →₀ ℕ) :
    sumMultiIndex γ β - sumMultiIndex γ' β' = sumMultiIndex (γ - γ') (β - β') := by
  ext x
  cases x <;> simp [combine_apply_inl, combine_apply_inr]

theorem joinExponent_inj {γ γ' : Λ →₀ ℕ} {β β' : X →₀ ℕ} :
    sumMultiIndex γ β = sumMultiIndex γ' β' ↔ γ = γ' ∧ β = β' := by
  constructor
  · intro h
    have := congrArg indexEquivFin h
    rw [split_joinExponent, split_joinExponent] at this
    exact Prod.mk.inj this
  · rintro ⟨rfl, rfl⟩
    rfl

theorem splitExponent_add (P Q : Λ ⊕ X →₀ ℕ) : indexEquivFin (P + Q) = indexEquivFin P + indexEquivFin Q := by
  rw [← joinExponent_split P, ← joinExponent_split Q, joinExponent_add, split_joinExponent, split_joinExponent, split_joinExponent]
  rfl

theorem coeff_slice (F : MvPowerSeries (Λ ⊕ X) ℂ) (β : X →₀ ℕ) (γ : Λ →₀ ℕ) :
    MvPowerSeries.coeff γ (slice F β) = MvPowerSeries.coeff (sumMultiIndex γ β) F := rfl

theorem ext_slice {F G : MvPowerSeries (Λ ⊕ X) ℂ} (h : ∀ β, slice F β = slice G β) : F = G := by
  ext e
  have := congrArg (MvPowerSeries.coeff (indexEquivFin e).1) (h (indexEquivFin e).2)
  rwa [coeff_slice, coeff_slice, joinExponent_split] at this

theorem slice_sum {ι : Type} (s : Finset ι) (F : ι → MvPowerSeries (Λ ⊕ X) ℂ) (β : X →₀ ℕ) :
    slice (∑ i ∈ s, F i) β = ∑ i ∈ s, slice (F i) β := by
  ext γ
  rw [coeff_slice, map_sum, map_sum]
  simp only [coeff_slice]

theorem coeff_liftBase_of_snd_eq_zero (a : MvPowerSeries Λ ℂ) (e : Λ ⊕ X →₀ ℕ) (h : (indexEquivFin e).2 = 0) :
    MvPowerSeries.coeff e (embedLeft (X := X) a) = MvPowerSeries.coeff (indexEquivFin e).1 a := by
  change embedLeft (X := X) a e = _
  simp only [embedLeft]
  rw [if_pos h]

theorem coeff_liftBase_of_snd_ne_zero (a : MvPowerSeries Λ ℂ) (e : Λ ⊕ X →₀ ℕ) (h : (indexEquivFin e).2 ≠ 0) :
    MvPowerSeries.coeff e (embedLeft (X := X) a) = 0 := by
  change embedLeft (X := X) a e = _
  simp only [embedLeft]
  rw [if_neg h]

theorem slice_liftBase_mul (a : MvPowerSeries Λ ℂ) (V : MvPowerSeries (Λ ⊕ X) ℂ) (η : X →₀ ℕ) :
    slice (embedLeft a * V) η = a * slice V η := by
  classical
  ext δ
  rw [coeff_slice, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  simp only [coeff_slice]
  have hCoeffProduct : ∀ p : (Λ →₀ ℕ) × (Λ →₀ ℕ),
      MvPowerSeries.coeff p.1 a * MvPowerSeries.coeff (sumMultiIndex p.2 η) V =
        MvPowerSeries.coeff (sumMultiIndex p.1 0) (embedLeft (X := X) a) *
          MvPowerSeries.coeff (sumMultiIndex p.2 η) V := by
    intro p
    rw [coeff_liftBase_of_snd_eq_zero a _ (by rw [split_joinExponent]), split_joinExponent]
  symm
  refine Finset.sum_bij_ne_zero (fun p _ _ => (sumMultiIndex p.1 0, sumMultiIndex p.2 η)) ?_ ?_ ?_ ?_
  · intro p hp _
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
    rw [joinExponent_add, hp, zero_add]
  · intro p _ _ q _ _ h
    simp only [Prod.mk.injEq, joinExponent_inj] at h
    exact Prod.ext h.1.1 h.2.1
  · intro P hP hNonzero
    have h1 : (indexEquivFin P.1).2 = 0 := by
      by_contra h
      apply hNonzero
      rw [coeff_liftBase_of_snd_ne_zero a P.1 h, zero_mul]
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hP
    have hsx := congrArg indexEquivFin hP
    rw [splitExponent_add, split_joinExponent] at hsx
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, h1, zero_add] at hsx
    have hReconstructPair : (sumMultiIndex (indexEquivFin P.1).1 0, sumMultiIndex (indexEquivFin P.2).1 η) = P := by
      refine Prod.ext ?_ ?_
      · show sumMultiIndex (indexEquivFin P.1).1 0 = P.1
        rw [← h1, joinExponent_split]
      · show sumMultiIndex (indexEquivFin P.2).1 η = P.2
        rw [← hsx.2, joinExponent_split]
    refine ⟨((indexEquivFin P.1).1, (indexEquivFin P.2).1), Finset.HasAntidiagonal.mem_antidiagonal.2 hsx.1, ?_, hReconstructPair⟩
    rw [hCoeffProduct]
    have e1 : sumMultiIndex ((indexEquivFin P.1).1, (indexEquivFin P.2).1).1 0 = P.1 := congrArg Prod.fst hReconstructPair
    have e2 : sumMultiIndex ((indexEquivFin P.1).1, (indexEquivFin P.2).1).2 η = P.2 := congrArg Prod.snd hReconstructPair
    rw [e1, e2]
    exact hNonzero
  · intro p _ _
    exact hCoeffProduct p

theorem slice_monomialX_mul (γ : X →₀ ℕ) (W : MvPowerSeries (Λ ⊕ X) ℂ) (β : X →₀ ℕ) :
    slice (monomialSeries γ * W) β = if γ ≤ β then slice W (β - γ) else 0 := by
  ext δ
  rw [coeff_slice, monomialSeries, MvPowerSeries.coeff_monomial_mul]
  by_cases h : γ ≤ β
  · rw [if_pos (joinExponent_le_iff.2 ⟨zero_le, h⟩), if_pos h, one_mul, joinExponent_sub, tsub_zero,
      coeff_slice]
  · rw [if_neg (fun h' => h (joinExponent_le_iff.1 h').2), if_neg h, map_zero]

theorem slice_liftBase_mul_monomialX_mul (c : MvPowerSeries Λ ℂ) (γ : X →₀ ℕ) (V : MvPowerSeries (Λ ⊕ X) ℂ)
    (β : X →₀ ℕ) :
    slice (embedLeft c * monomialSeries γ * V) β = if γ ≤ β then c * slice V (β - γ) else 0 := by
  rw [show embedLeft c * monomialSeries γ * V = monomialSeries γ * (embedLeft c * V) by ring, slice_monomialX_mul]
  split_ifs
  · rw [slice_liftBase_mul]
  · rfl

end Noetherian2

section AuxiliaryHypothesis

theorem main_of_norm_division_finiteness (ha : normSeminormProps) (hb : normSubmultiplicative) (hc : normMonotone) (hFinite33 : normSliceDecomposition) (hChoice7 : idealMembershipBounds) (hChain12 : convergentIdealFinitelyGenerated) : AuxiliaryHypothesis := by
  intro Λ X _ _ Φ hΦ
  classical
  obtain ⟨ρ₀, hRhoZeroPos, hRhoSpec8⟩ := hΦ
  let rhoLeft : Λ → ℝ≥0 := fun i => ρ₀ (Sum.inl i)
  let rhoRight : X → ℝ≥0 := fun i => ρ₀ (Sum.inr i)
  have hRhoLeftPos : radiiPos rhoLeft := fun i => hRhoZeroPos _
  have hRhoRightPos : radiiPos rhoRight := fun i => hRhoZeroPos _
  have hRhoSplit : ρ₀ = Sum.elim rhoLeft rhoRight := by
    funext x
    cases x <;> rfl
  set a : (X →₀ ℕ) → MvPowerSeries Λ ℂ := slice Φ with haDef
  have hMem53 : ∀ β, a β ∈ convergentSeries Λ := by
    intro β
    refine mem_convergent_of_norm_lt_top hRhoLeftPos (lt_top_of_mul_le_lt_top (wt_ne_zero2 hRhoRightPos β) ?_ hRhoSpec8)
    rw [hRhoSplit, hFinite33 Λ X rhoLeft rhoRight Φ]
    exact ENNReal.le_tsum (f := fun β => weightedNorm2 rhoLeft (a β) * wt rhoRight β) β
  let a' : (X →₀ ℕ) → convergentSubring ha hb hc Λ := fun β => ⟨a β, (mem_convergentSubring_iff ha hb hc).2 (hMem53 β)⟩
  let priorIdeal : (X →₀ ℕ) → Ideal (convergentSubring ha hb hc Λ) := fun β => Ideal.span (a' '' {γ | γ < β})
  let badSet3 : Set (X →₀ ℕ) := {β | a' β ∉ priorIdeal β}
  have hIndexSetFinite : badSet3.Finite := by
    by_contra hinf
    let e := Set.Infinite.natEmbedding badSet3 hinf
    obtain ⟨gg, hgg⟩ := Set.PartiallyWellOrderedOn.exists_monotone_subseq
      (Set.isPWO_of_wellQuasiOrderedLE badSet3) (f := fun n => (e n : X →₀ ℕ)) (fun n => (e n).2)
    let β : ℕ → X →₀ ℕ := fun n => (e (gg n) : X →₀ ℕ)
    have hBetaInjective : Function.Injective β := fun m n h =>
      gg.injective (e.injective (Subtype.ext h))
    have hBetaStrictMono : ∀ m n, m < n → β m < β n := fun m n hmn =>
      lt_of_le_of_ne (hgg m n hmn.le) (fun h => hmn.ne (hBetaInjective h))
    obtain ⟨F, hFSubsetRange, hFGenerates⟩ := hChain12 Λ (Set.range fun n => a (β n))
      (by rintro _ ⟨n, rfl⟩; exact hMem53 _)
    have hFn : ∀ x ∈ F, ∃ n, a (β n) = x := fun x hx => hFSubsetRange hx
    choose! idx23 hNormBound2 using hFn
    set N := F.sup idx23 with hN
    have hNextMemPriorIdeal : a' (β (N + 1)) ∈ priorIdeal (β (N + 1)) := by
      obtain ⟨h, hMem52, hsum⟩ := hFGenerates (a (β (N + 1))) ⟨N + 1, rfl⟩
      have hrw : a' (β (N + 1)) = ∑ x : F, (⟨h x, (mem_convergentSubring_iff ha hb hc).2 (hMem52 x)⟩ :
          convergentSubring ha hb hc Λ) * a' (β (idx23 x)) := by
        apply Subtype.ext
        show a (β (N + 1)) = ((∑ x : F, (⟨h x, (mem_convergentSubring_iff ha hb hc).2 (hMem52 x)⟩ :
          convergentSubring ha hb hc Λ) * a' (β (idx23 x)) : convergentSubring ha hb hc Λ) : MvPowerSeries Λ ℂ)
        push_cast
        refine hsum.trans (Finset.sum_congr rfl fun x _ => ?_)
        show h x * (x : MvPowerSeries Λ ℂ) = h x * a (β (idx23 x))
        rw [hNormBound2 x x.2]
      rw [hrw]
      refine Ideal.sum_mem _ fun x _ => Ideal.mul_mem_left _ _ (Ideal.subset_span
        ⟨β (idx23 x), hBetaStrictMono _ _ (Nat.lt_succ_of_le (Finset.le_sup x.2)), rfl⟩)
    exact (e (gg (N + 1))).2 hNextMemPriorIdeal
  set A : Finset (X →₀ ℕ) := hIndexSetFinite.toFinset with hADef2
  have hMemAIff : ∀ β, β ∈ A ↔ a' β ∉ priorIdeal β := fun β => hIndexSetFinite.mem_toFinset
  have hCoeffNeZero : ∀ β ∈ A, a β ≠ 0 := by
    intro β hβ h0
    apply (hMemAIff β).1 hβ
    have : a' β = 0 := Subtype.ext h0
    rw [this]
    exact (priorIdeal β).zero_mem
  have hgen : ∀ β, a' β ∈ Ideal.span (a' '' {γ | γ ∈ A ∧ γ ≤ β}) := by
    intro β
    refine WellFoundedLT.induction
      (motive := fun β => a' β ∈ Ideal.span (a' '' {γ | γ ∈ A ∧ γ ≤ β})) β ?_
    intro β ih
    by_cases hβ : β ∈ A
    · exact Ideal.subset_span ⟨β, ⟨hβ, le_rfl⟩, rfl⟩
    · have h1 : a' β ∈ priorIdeal β := not_not.1 ((hMemAIff β).not.1 hβ)
      refine (Ideal.span_le.2 ?_) h1
      rintro _ ⟨γ, hγ, rfl⟩
      exact Ideal.span_mono (Set.image_mono (f := a') fun δ (hδ : δ ∈ A ∧ δ ≤ γ) =>
        (⟨hδ.1, hδ.2.trans hγ.le⟩ : δ ∈ A ∧ δ ≤ β)) (ih γ hγ)
  obtain ⟨ε, hε, hEpsLeRhoLeft⟩ : ∃ ε : ℝ≥0, 0 < ε ∧ ∀ i, ε ≤ rhoLeft i := by
    by_cases hΛ : Nonempty Λ
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty rhoLeft,
        (Finset.lt_inf'_iff _).2 fun i _ => hRhoLeftPos i, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
    · exact ⟨1, one_pos, fun i => (hΛ ⟨i⟩).elim⟩
  obtain ⟨commonRadius, hRhoValid, hRhoAux13, C, hC⟩ := hChoice7 Λ (↥A.powerset) (fun T => ↥(T.1))
    (fun T j => a j.1) (fun T j => hMem53 _) ε hε
  have hle : ∀ x, Sum.elim commonRadius rhoRight x ≤ ρ₀ x := by
    intro x
    cases x with
    | inl i => exact (hRhoAux13 i).le.trans (hEpsLeRhoLeft i)
    | inr i => exact le_rfl
  have hWeightedSumFinite : ∑' β, weightedNorm2 commonRadius (a β) * wt rhoRight β < ⊤ := by
    rw [← hFinite33 Λ X commonRadius rhoRight Φ]
    exact lt_of_le_of_lt (hc _ _ _ hle Φ) hRhoSpec8
  have hCoeffNormFinite : ∀ β, weightedNorm2 commonRadius (a β) < ⊤ := fun β =>
    lt_top_of_mul_le_lt_top (wt_ne_zero2 hRhoRightPos β)
      (ENNReal.le_tsum (f := fun β => weightedNorm2 commonRadius (a β) * wt rhoRight β) β) hWeightedSumFinite
  have hrep : ∀ β, ∃ h : ↥(A.filter (· ≤ β)) → MvPowerSeries Λ ℂ,
      a β = ∑ j, h j * a j.1 ∧ ∀ j, weightedNorm2 commonRadius (h j) ≤ (C : ℝ≥0∞) * weightedNorm2 commonRadius (a β) := by
    intro β
    have hT : A.filter (· ≤ β) ∈ A.powerset := Finset.mem_powerset.2 (Finset.filter_subset _ _)
    refine hC ⟨A.filter (· ≤ β), hT⟩ (a β) (hCoeffNormFinite β) ?_
    have hFilteredImageEqRange : a' '' {γ | γ ∈ A ∧ γ ≤ β} =
        Set.range (fun j : ↥(A.filter (· ≤ β)) => a' j.1) := by
      ext x
      constructor
      · rintro ⟨γ, hγ, rfl⟩
        exact ⟨⟨γ, Finset.mem_filter.2 hγ⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j.1, Finset.mem_filter.1 j.2, rfl⟩
    have hg := hgen β
    rw [hFilteredImageEqRange, Ideal.mem_span_range_iff_exists_fun] at hg
    obtain ⟨cc, hcc⟩ := hg
    refine ⟨fun j => (cc j : MvPowerSeries Λ ℂ), fun j => (cc j).2, ?_⟩
    have := congrArg Subtype.val hcc
    push_cast at this
    exact this.symm
  choose hr sum_eq_filtered aux_le using hrep
  let H : (X →₀ ℕ) → (X →₀ ℕ) → MvPowerSeries Λ ℂ := fun β γ =>
    if β ∈ A then (if γ = β then 1 else 0) else
      (if hγ : γ ∈ A ∧ γ ≤ β then hr β ⟨γ, Finset.mem_filter.2 hγ⟩ else 0)
  have H1 : ∀ β, a β = ∑ γ ∈ A, H β γ * a γ := by
    intro β
    by_cases hβ : β ∈ A
    · simp only [H, if_pos hβ]
      rw [Finset.sum_eq_single β]
      · simp
      · intro γ _ hγ
        simp [hγ]
      · intro h
        exact absurd hβ h
    · simp only [H, if_neg hβ]
      rw [sum_eq_filtered β, ← Finset.sum_filter_of_ne (p := fun γ => γ ≤ β)]
      · rw [← Finset.sum_coe_sort (A.filter (fun γ => γ ≤ β))]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [dif_pos (Finset.mem_filter.1 j.2)]
      · intro γ _ hNonzero
        by_contra hle
        apply hNonzero
        rw [dif_neg (fun h => hle h.2), zero_mul]
  have H2 : ∀ β γ, H β γ ≠ 0 → γ ≤ β := by
    intro β γ h
    simp only [H] at h
    split_ifs at h with h1 h2 h3
    · exact le_of_eq h2
    · exact absurd rfl h
    · exact h3.2
    · exact absurd rfl h
  have hw1 : weightedNorm2 commonRadius (1 : MvPowerSeries Λ ℂ) = 1 := (ha Λ commonRadius 0 0 0).2.2
  have hShiftedNormBound : ∀ γ η, weightedNorm2 commonRadius (H (η + γ) γ) ≤
      (if η = 0 then 1 else 0) + (C : ℝ≥0∞) * weightedNorm2 commonRadius (a (η + γ)) := by
    intro γ η
    by_cases hβ : η + γ ∈ A
    · simp only [H, if_pos hβ]
      by_cases hγ : γ = η + γ
      · have hη : η = 0 := add_right_cancel (hγ.symm.trans (zero_add γ).symm)
        rw [if_pos hγ, if_pos hη, hw1]
        exact le_self_add
      · rw [if_neg hγ, ModularFiniteness.B.weightedNorm_zero2]
        exact zero_le
    · simp only [H, if_neg hβ]
      by_cases h : γ ∈ A ∧ γ ≤ η + γ
      · rw [dif_pos h]
        exact le_add_left (aux_le _ _)
      · rw [dif_neg h, ModularFiniteness.B.weightedNorm_zero2]
        exact zero_le
  let U : (X →₀ ℕ) → MvPowerSeries (Λ ⊕ X) ℂ := fun γ e =>
    MvPowerSeries.coeff (indexEquivFin e).1 (H ((indexEquivFin e).2 + γ) γ)
  have hUs : ∀ γ η, slice (U γ) η = H (η + γ) γ := by
    intro γ η
    ext δ
    rw [coeff_slice]
    show MvPowerSeries.coeff (indexEquivFin (sumMultiIndex δ η)).1 (H ((indexEquivFin (sumMultiIndex δ η)).2 + γ) γ) = _
    rw [split_joinExponent]
  have hpos : radiiPos (Sum.elim commonRadius rhoRight) := by
    intro x
    cases x with
    | inl i => exact hRhoValid i
    | inr i => exact hRhoRightPos i
  have hUMem : ∀ γ, U γ ∈ convergentSeries (Λ ⊕ X) := by
    intro γ
    refine mem_convergent_of_norm_lt_top hpos ?_
    rw [hFinite33 Λ X commonRadius rhoRight (U γ)]
    simp_rw [hUs]
    have hwt : ∀ η, wt rhoRight η = wt rhoRight (η + γ) * (wt rhoRight γ)⁻¹ := by
      intro η
      rw [wt_add2, mul_assoc, ENNReal.mul_inv_cancel (wt_ne_zero2 hRhoRightPos γ) (wt_ne_top2 _ _),
        mul_one]
    calc ∑' η, weightedNorm2 commonRadius (H (η + γ) γ) * wt rhoRight η
        ≤ ∑' η, ((if η = 0 then 1 else 0) + (C : ℝ≥0∞) * weightedNorm2 commonRadius (a (η + γ))) * wt rhoRight η :=
          ENNReal.tsum_le_tsum fun η => mul_le_mul_of_nonneg_right (hShiftedNormBound γ η) zero_le
      _ = ∑' η, (if η = 0 then 1 else 0) * wt rhoRight η + (C : ℝ≥0∞) *
            ((∑' η, weightedNorm2 commonRadius (a (η + γ)) * wt rhoRight (η + γ)) * (wt rhoRight γ)⁻¹) := by
          rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
          refine tsum_congr fun η => ?_
          rw [hwt η]
          ring
      _ < ⊤ := by
          refine ENNReal.add_lt_top.2 ⟨?_, ENNReal.mul_lt_top ENNReal.coe_lt_top
            (ENNReal.mul_lt_top ?_ ?_)⟩
          · rw [tsum_eq_single 0 (fun η hη => by simp [hη])]
            simp [wt_zero2]
          · exact lt_of_le_of_lt (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective γ)
              (fun β => weightedNorm2 commonRadius (a β) * wt rhoRight β)) hWeightedSumFinite
          · exact ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 (wt_ne_zero2 hRhoRightPos γ))
  refine ⟨A, U, fun β hβ => hCoeffNeZero β hβ, fun β hβ => ⟨hUMem β, ?_⟩, ?_⟩
  · rw [hUs, zero_add]
    simp [H, hβ]
  · apply ext_slice
    intro β
    rw [slice_sum]
    simp_rw [slice_liftBase_mul_monomialX_mul, hUs]
    change a β = _
    rw [H1 β]
    refine Finset.sum_congr rfl fun γ _ => ?_
    split_ifs with h
    · rw [tsub_add_cancel_of_le h, mul_comm]
    · have : H β γ = 0 := by
        by_contra hNonzero
        exact h (H2 β γ hNonzero)
      rw [this, zero_mul]

end AuxiliaryHypothesis

theorem main_of_norm_axioms (ha : normSeminormProps) (hb : normSubmultiplicative) (hc : normMonotone) (hFinite33 : normSliceDecomposition) (h4 : SubstitutionDerivativeSystem) : AuxiliaryHypothesis :=
  main_of_norm_division_finiteness ha hb hc hFinite33 (bounded_ideal_division_of_axioms ha hb hc h4) (finite_generation_of_axioms ha hb hc h4)

end

end ModularFiniteness.B.ConvergentPowerSeriesRing
