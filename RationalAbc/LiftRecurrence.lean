import RationalAbc.IndividualSystems
import RationalAbc.LiftIteration

/-!
# Extend the size range by induction on the order

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M92557.
At order j + 1 the first branch has the same order and smaller size,
while the second has order j. Induct first on the order and then
on the number of geometric expansions of the base interval.
-/

noncomputable section
namespace RationalAbcReading.Preliminary.Levels
open ResidueSampling

variable {A : ArithmeticData} {G : Geometry A} {K : Cutoffs G} {n : ℕ}
  {J t l : ℝ} {T : Target A n J}

/-- The zero filtration and the order-zero local target agree after reduction.
These are the properties of zero used in P.M88380:18–24. -/
structure Origin (K : Cutoffs G) (T : Target A n J) : Prop where
  top : K.top G.origin 0
  bottom : ∀ a > 0, K.bottom G.origin a
  local_zero : ∀ (P : Nat.Primes) h₁ h₂ (E : A.Ω → ZMod ((P : ℕ) ^ n)), A.uniform E →
    T P h₁ h₂ 0 E = A.reduce P G.origin

-- P.M88380:18–24, allowing any nonnegative error.
theorem Origin.fits (o : Origin K T) (ht : 0 ≤ t) (z : ℝ) {ε : ℝ} (he : 0 ≤ ε) :
    Fits K T t 0 z ε 1 := by
  intro L _
  refine ⟨G.origin, ∅, ⟨G.regular_origin, G.mean_origin, ⟨K.left (by linarith) o.top,
    fun a ha => o.bottom a (by linarith)⟩, by rw [G.degree_origin]; norm_num⟩,
    by simp only [Finset.card_empty, Nat.cast_zero]; positivity, ?_⟩
  intro P h₁ h₂ _ E hE _
  rw [o.local_zero P h₁ h₂ E hE, G.local_self]
  exact he

-- Explicitly allow the remaining two geometric laws to use the residue
-- choices at the requested size. This condition will be discharged below.
def SamplesAt (A : ArithmeticData) (n : ℕ) (J z : ℝ) : Prop :=
  ∀ L : A.Ω → ℤ, (fromArithmetic A).BoxTest J z L → (fromArithmetic A).ResidueChoices n J L

-- P.M54950:138–141.
def ShortSizes (K : Cutoffs G) (T : Target A n J) (t l : ℝ) : Prop :=
  ∀ k ≤ n, ∀ z : ℝ, threshold n J ≤ z → z ≤ 30 * threshold n J → SamplesAt A n J z →
    Fits K T t k z (2 * t⁻¹ ^ 6) (l ^ 256)

-- P.M54950:129–136. The distance and degree caps apply to both inputs.
def SplitLaw (K : Cutoffs G) (T : Target A n J) (t l : ℝ) : Prop :=
  ∀ {j : ℕ} (z ε₁ ε₂ D₁ D₂ : ℝ), j < n → 30 * threshold n J ≤ z → z ≤ 2 * J →
    ε₁ ≤ t⁻¹ ^ 5 → ε₂ ≤ t⁻¹ ^ 5 → D₁ ≤ J ^ 2 / 2 → D₂ ≤ J ^ 2 / 2 →
    Fits K T t (j + 1) (z / 2 + threshold n J) ε₁ D₁ →
    Fits K T t j (z - Real.log (splitPoint z)) ε₂ D₂ → SamplesAt A n J z →
    Fits K T t (j + 1) z (ε₁ + ε₂ + 4 * errorUnit t)
      (D₁ + D₂ + slope t l * Real.log (splitPoint z) + l ^ 219)

-- P.M92557:90–212.
theorem all_sizes (X : fromArithmetic A = Coordinates.experiment) (adm : Admissible n J t l)
    (origin : Origin K T) (least : ShortSizes K T t l) (split : SplitLaw K T t l)
    (hR : 5 * (2 * Real.log J + 4) ^ n ≤ √t) : AllSizes K T t l := by
  obtain ⟨ht, htl, hΔ, σ₀, σ, hσ, hnl, power⟩ := adm.iteration_bounds
  have samples : ∀ z, threshold n J ≤ z → SamplesAt A n J z :=
    fun _ hz _ test => Experiment.choices_of_box X adm hz test
  have hl : 2 ≤ l := by linarith
  have hJ : 1 ≤ J := le_trans (one_le_pow₀ (by linarith)) power
  set L := l ^ 256 with hL
  have hL₀ : 0 ≤ L := by positivity
  set R := 2 * Real.log J + 4
  have hR1 : 1 ≤ R := by linarith [Real.log_nonneg hJ]
  set N := ⌊2 * Real.log J + 3⌋₊
  have depth : (N : ℝ) ≤ R - 1 := by
    have := Nat.floor_le (show 0 ≤ 2 * Real.log J + 3 by linarith [Real.log_nonneg hJ])
    linarith
  set u := errorUnit t with hu
  set v := √t with hv
  have v4 : 4 ≤ v := Real.le_sqrt_of_sq_le (by linarith)
  have vsq : v * v = t := Real.mul_self_sqrt (by linarith)
  have vpos : 0 < v := by linarith
  have u0 : 0 ≤ u := by
    rw [hu, errorUnit, ← hv]
    exact div_nonneg (pow_nonneg (inv_nonneg.2 (by linarith)) _) vpos.le
  have error_eq : t⁻¹ ^ 5 = v * u := by
    rw [hu, errorUnit, ← hv]
    field_simp
  have base_error : 2 * t⁻¹ ^ 6 ≤ u := by
    have sixth : t⁻¹ ^ 6 = t⁻¹ ^ 5 * (v⁻¹ * v⁻¹) := by
      rw [← vsq]
      ring
    have h5 : u = t⁻¹ ^ 5 * v⁻¹ := by rw [error_eq]; field_simp
    have hb : v⁻¹ ≤ 1 / 4 := by rw [← one_div]; gcongr
    have hb₀ : 0 ≤ v⁻¹ := by positivity
    have he₀ : 0 ≤ t⁻¹ ^ 5 := by positivity
    rw [sixth, h5]
    nlinarith [mul_nonneg (mul_nonneg he₀ hb₀) (show 0 ≤ 1 - 2 * v⁻¹ by linarith)]
  have sixth_nn : 0 ≤ t⁻¹ ^ 6 := by positivity
  have error_le : ∀ i ≤ n, 5 * R ^ i * u ≤ t⁻¹ ^ 5 := fun i hi => by
    rw [error_eq]
    have h₁ : R ^ i ≤ R ^ n := pow_le_pow_right₀ hR1 hi
    have h₂ : 5 * R ^ n ≤ v := hR
    nlinarith [mul_le_mul_of_nonneg_right h₁ u0]
  have degree_le : ∀ i ≤ n, 2 * R ^ i * L ≤ l ^ 257 := fun i hi => by
    have h₁ : R ^ i ≤ R ^ n := pow_le_pow_right₀ hR1 hi
    have h₂ : 5 * R ^ n ≤ v := hR
    have h₃ : v ≤ t := by nlinarith
    have : 2 * R ^ i ≤ l := by linarith
    calc 2 * R ^ i * L ≤ l * L := by gcongr
      _ = l ^ 257 := by rw [hL]; ring
  have cap : ∀ (i w h : ℝ), 0 ≤ i → i ≤ n → 0 ≤ w → w ≤ 2 * J → h ≤ l ^ 257 →
      slope t l * i * w + h ≤ J ^ 2 / 2 := fun i w h hi₀ hi hw₀ hw hh =>
    degree_cap hl power σ hnl hi₀ hi hw₀ hw hh
  have main : ∀ j ≤ n, ∀ z : ℝ, 10 * threshold n J ≤ z → z ≤ 2 * J →
      Fits K T t j z ((5 * R ^ j - 4) * u) (slope t l * j * z + (2 * R ^ j - 1) * L) := by
    intro j
    induction j with
    | zero =>
      intro _ z hz₁ hz₂
      have h0 := origin.fits (by linarith : 0 ≤ t) z (by positivity : 0 ≤ t⁻¹ ^ 6)
      refine Fits.mono h0 (by rw [pow_zero]; linarith) ?_
      simp only [pow_zero, Nat.cast_zero, mul_zero, zero_mul, zero_add]
      linarith [one_le_pow₀ (M₀ := ℝ) (n := 256) (by linarith : (1 : ℝ) ≤ l)]
    | succ j ih =>
      intro hj z hz₁ hz₂
      have hx : 1 ≤ R ^ j := one_le_pow₀ hR1
      have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      let P : ℕ → ℝ → ℝ → Prop := fun r _ w => Fits K T t (j + 1) w
        (2 * t⁻¹ ^ 6 + r * ((5 * R ^ j - 4) * u + 4 * u))
        (slope t l * ((j : ℝ) + 1) * w + L + r * ((2 * R ^ j - 1) * L + L))
      have hE : ∀ r : ℕ, r ≤ N → 2 * t⁻¹ ^ 6 + r * ((5 * R ^ j - 4) * u + 4 * u) ≤ (5 * R ^ (j + 1) - 4) * u :=
        fun r hr => by
          rw [pow_succ' R j]
          exact error_step hx u0 (by linarith) ((Nat.cast_le.2 hr).trans depth)
      have hH : ∀ r : ℕ, r ≤ N → L + r * ((2 * R ^ j - 1) * L + L) ≤ (2 * R ^ (j + 1) - 1) * L :=
        fun r hr => by
          rw [pow_succ' R j]
          exact degree_step hx hL₀ ((Nat.cast_le.2 hr).trans depth)
      have base : ∀ (r : ℕ) (w : ℝ), 10 * threshold n J ≤ w → w ≤ 30 * threshold n J → P r 1 w := fun r w h₁ h₂ => by
        refine Fits.mono (least (j + 1) hj w (by linarith) h₂ (samples w (by linarith))) ?_ ?_
        · have : 0 ≤ (r : ℝ) * ((5 * R ^ j - 4) * u + 4 * u) :=
            mul_nonneg r.cast_nonneg (by nlinarith)
          linarith
        · have : 0 ≤ (r : ℝ) * ((2 * R ^ j - 1) * L + L) := mul_nonneg r.cast_nonneg (by nlinarith)
          have : 0 ≤ slope t l * ((j : ℝ) + 1) * w := mul_nonneg (by positivity) (by linarith)
          linarith
      have step : ∀ r < N, ∀ (α w : ℝ), 30 * threshold n J ≤ w → w ≤ 2 * J → 1 - r * 0 ≤ α → α ≤ 1 →
          P r α (w / 2 + threshold n J) → P (r + 1) (α - 0) w := fun r hr α w h₁ h₂ _ _ H => by
        obtain ⟨-, q₁, q₂⟩ := splitPoint_bounds (show 0 ≤ w by linarith)
        have hr' : (r : ℝ) ≤ R - 1 := (Nat.cast_le.2 hr.le).trans depth
        have H₂ := ih (by omega) (w - Real.log (splitPoint w)) (by linarith) (by linarith)
        have e₁ := hE r hr.le
        have d₁ := hH r hr.le
        have p₁ := error_le (j + 1) hj
        have p₀ := error_le j (by omega)
        have g₁ := degree_le (j + 1) hj
        have g₀ := degree_le j (by omega)
        have i₀ : (5 * R ^ j - 4) * u = 5 * R ^ j * u - 4 * u := by ring
        have i₁ : (5 * R ^ (j + 1) - 4) * u = 5 * R ^ (j + 1) * u - 4 * u := by ring
        have i₂ : (2 * R ^ j - 1) * L = 2 * R ^ j * L - L := by ring
        have i₃ : (2 * R ^ (j + 1) - 1) * L = 2 * R ^ (j + 1) * L - L := by ring
        have hε₂ : (5 * R ^ j - 4) * u ≤ t⁻¹ ^ 5 := by linarith
        have cap_left : slope t l * ((j : ℝ) + 1) * (w / 2 + threshold n J) + L + r * ((2 * R ^ j - 1) * L + L) ≤
            J ^ 2 / 2 := by
          have := cap ((j : ℝ) + 1) (w / 2 + threshold n J) (L + r * ((2 * R ^ j - 1) * L + L)) (by positivity) hj'
            (by linarith) (by linarith) (by linarith)
          linarith
        have cap_right := cap j (w - Real.log (splitPoint w)) ((2 * R ^ j - 1) * L) j.cast_nonneg (by linarith) (by linarith)
          (by linarith) (by linarith)
        have D := split (j := j) w (2 * t⁻¹ ^ 6 + r * ((5 * R ^ j - 4) * u + 4 * u)) ((5 * R ^ j - 4) * u)
          (slope t l * ((j : ℝ) + 1) * (w / 2 + threshold n J) + L + r * ((2 * R ^ j - 1) * L + L))
          (slope t l * j * (w - Real.log (splitPoint w)) + (2 * R ^ j - 1) * L) (by omega) h₁ h₂
          (by linarith) hε₂ cap_left cap_right H H₂ (samples w (by linarith))
        refine Fits.mono D (le_of_eq (by push_cast; ring)) ?_
        have cost := mul_le_mul_of_nonneg_left (split_cost (Δ := threshold n J) j.cast_nonneg hj'
          (by linarith) q₁ q₂) σ₀
        push_cast
        linear_combination cost + hσ
      obtain ⟨α, -, -, HP⟩ := grow_interval (P := P) (Z := 2 * J) (h := 0) (N := N) (by linarith) le_rfl
        base step N le_rfl z hz₁ hz₂ (hz₂.trans (depth_covers hJ (by linarith)))
      refine Fits.mono HP (hE N le_rfl) ?_
      push_cast
      linarith [hH N le_rfl]
  exact main

variable {D : LocalModel G} {U : PrimeSystems D}

-- A single family of local systems is used for every order and size.
def RecurrenceInputs (K : Cutoffs G) (U : PrimeSystems D) : Prop :=
  ∀ {n J t l}, A.heightBound 2000 → Admissible n J t l → ∀ M : U.Models n J t l,
    Origin K (U.target M) ∧ ShortSizes K (U.target M) t l ∧ SplitLaw K (U.target M) t l

theorem quantitative_lifts (X : fromArithmetic A = Coordinates.experiment)
    (inputs : RecurrenceInputs K U) : QuantitativeLifts K U := by
  intro n J t l height adm growth M
  obtain ⟨zero, least, split⟩ := inputs height adm M
  exact all_sizes X adm zero least split growth

theorem size_construction_of_recurrence {X : fromArithmetic A = Coordinates.experiment}
    (read : ReadsLevels D K X) (inputs : RecurrenceInputs K U) (hc : A.heightBound 2000)
    (degree_nn : ∀ {y}, A.regular y → 0 ≤ A.degree y) (exchange : ExchangeLaw A) :
    SizeConstruction (CertifiedSizes A) :=
  size_construction_of_quantitative_lifts read U (quantitative_lifts X inputs) hc degree_nn exchange

end RationalAbcReading.Preliminary.Levels
