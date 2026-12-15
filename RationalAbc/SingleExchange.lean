import RationalAbc.ExchangeSum
import RationalAbc.Lifts.Projection
import RationalAbc.SelectionFrame
import Mathlib.Data.ZMod.Units
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# One elementary exchange

Under the hypotheses listed below, `single_exchange` proves
`SingleExchange I U`, the estimate that `combine_exchanges` sums. The argument is that of w280393, project 11,
P.M78494 lines 92–256, with shears from P.M54853 lines 18–138.

The source theorem assumes w576916 on the level system (P.M89833
lines 71–79). Here it is `FibreInterpolationIdentity I U`, restricted to
sets of residues and residue points (the point at infinity is excluded),
with `I.interpolate` as the interpolation. The other hypotheses of
`single_exchange` are:

* `LocalComposition A`: a local map stays local after any self-map of its
  finite value set. It replaces the composition with an equivalence in
  P.M54853 lines 26–28.
* `ConeOperations G`, with `A.Fibre P` a metric cone and a Hadamard
  space: the distance, scaling, norm and pairing of `G` are those of the
  cone.
* `QuadrupleInequality` is discharged in `single_exchange_of_hadamard` below.
* `InterpolationTest I`, stated in P.M78494 lines 63–70.
* `PairMarginalUniform A`, stated in P.M54853 line 30.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal BigOperators

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Exchange

open Function RationalAbcReading.Lifts
open Selection (LocalComposition)

section Uniformity

variable {A : ArithmeticData} {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}

-- Project 11 · P.M54853 · lines 18–28 · adapted
-- The source composes with the equivalence `e`. Here `LocalComposition`
-- gives locality, and `e` preserves the probability of each value.
theorem uniform_update (hlocal : LocalComposition A) {R : Type} [CommRing R] [Fintype R]
    {E : σ → A.Ω → R} (hE : A.uniform fun ω δ => E δ ω) (hne : α ≠ γ) {β : R} (hβ : IsUnit β) (χ : R) :
    A.uniform fun ω δ => update E α (fun ω => β * E α ω + χ * E γ ω) δ ω := by
  obtain ⟨β, rfl⟩ := hβ
  let e : (σ → R) ≃ (σ → R) :=
    { toFun := fun x => update x α (β * x α + χ * x γ)
      invFun := fun y => update y α (↑β⁻¹ * (y α - χ * y γ))
      left_inv := fun x => by simp [update_of_ne hne.symm]
      right_inv := fun y => by simp [update_of_ne hne.symm] }
  have h : (fun ω δ => update E α (fun ω => ↑β * E α ω + χ * E γ ω) δ ω) = e ∘ fun ω δ => E δ ω := by
    funext ω δ
    exact apply_update (fun _ (Z : A.Ω → R) => Z ω) E α _ δ
  rw [h]
  refine ⟨hlocal _ e hE.1, fun c => ?_⟩
  simpa only [Function.comp_apply, ← e.eq_symm_apply] using hE.2 (e.symm c)

-- Project 11 · P.M54853 · line 30 · adapted
-- The source proves this at lines 31–32. Here it is a hypothesis.
def PairMarginalUniform (A : ArithmeticData) : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {R : Type} [CommRing R] [Fintype R] {E : σ → A.Ω → R},
    A.uniform (fun ω δ => E δ ω) → α ≠ γ → A.uniform fun ω => (E α ω, E γ ω)

end Uniformity

-- Project 11 · P.M54853 · lines 54–61
theorem isUnit_val_sub {p : ℕ} [Fact p.Prime] {n : ℕ} {s t : ZMod p} (h : s ≠ t) :
    IsUnit ((t.val : ZMod (p ^ n)) - s.val) := by
  have prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
  have not_dvd : ¬ (p : ℤ) ∣ t.val - s.val := fun d => h (by
    simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 d)
  have := (ZMod.coe_int_isUnit_iff_isCoprime ((t.val : ℤ) - s.val) (p ^ n)).2 (by
    rw [Nat.cast_pow]
    exact (prime.irreducible.coprime_iff_not_dvd.2 not_dvd).pow_left)
  simpa using this

section DoubleShear

variable {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {Ω : Type} {p n : ℕ} {E : σ → Ω → ZMod (p ^ n)}

-- Project 11 · P.M54853 · lines 69–70
-- For α ≠ γ, replace row α by E α + s.val·E γ and row γ by E α + t.val·E γ.
def doubleShear (p n : ℕ) (E : σ → Ω → ZMod (p ^ n)) (α γ : σ) (s t : ZMod p) : σ → Ω → ZMod (p ^ n) :=
  update (shear p n E α γ s) γ (shifted_value p n E α γ t)

omit [Fintype σ] in
-- Project 11 · P.M54853 · lines 79–85
theorem doubleShear_eq (hne : α ≠ γ) (s t : ZMod p) : doubleShear p n E α γ s t = update (shear p n E α γ s) γ
    fun ω => ((t.val : ZMod (p ^ n)) - s.val) * shear p n E α γ s γ ω + 1 * shear p n E α γ s α ω := by
  rw [doubleShear]
  congr 1
  funext ω
  simp only [shear, shifted_value, update_self, update_of_ne hne.symm]
  ring

omit [Fintype σ] in
-- Project 11 · P.M54853 · lines 87–93
theorem doubleShear_swap (hne : α ≠ γ) (s t : ZMod p) :
    doubleShear p n E α γ t s ∘ Equiv.swap α γ = doubleShear p n E α γ s t := by
  funext δ
  rcases eq_or_ne δ α with rfl | hα
  · simp [doubleShear, shear, update_of_ne hne]
  rcases eq_or_ne δ γ with rfl | hγ
  · simp [doubleShear, shear, update_of_ne hne]
  · simp [doubleShear, shear, Equiv.swap_apply_of_ne_of_ne hα hγ, update_of_ne hα, update_of_ne hγ]

end DoubleShear

variable {A : ArithmeticData} {P : Nat.Primes} {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {G : Geometry A P}
  {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}

-- Project 11 · P.M89833 · lines 64–70
-- The rows are E₁ + s.val·E₂ and E₂ for finite s, and E₂ and E₁ at infinity.
-- The weight is 1 at level l in row 0, index j, and in row 1, index i with
-- i + 1 = j. It is 0 elsewhere.
open Classical in
def shiftedPairCombination (U : LevelSystem G n η Λ) (l : Λ) (j : Fin n) (E₁ E₂ : A.Ω → ZMod ((P : ℕ) ^ n))
    (s : OnePoint (ZMod (P : ℕ))) : A.Fibre P :=
  U.comb (match s with
      | OnePoint.infty => ![E₂, E₁]
      | (s : ZMod (P : ℕ)) => ![fun ω => E₁ ω + s.val * E₂ ω, E₂])
    fun q => if q.2.1 = l ∧ (q.2.2 : ℕ) + q.1 = j then 1 else 0

-- Project 11 · P.M89833 · lines 71–79 · adapted
/-- Both conclusions of w576916, the squared norm of the interpolation and its
squared distance to the scaled pair combination, in one statement.

The source quantifies over `N : Finset (OnePoint (ZMod p))` and
`s : OnePoint (ZMod p)` and interpolates over the projective line. Here `N`
is a set of residues in `ZMod P` and `s` is a residue, so the point at
infinity is excluded, and `I.interpolate` is the interpolation. The source
derives and uses this instance at P.M78494 lines 115–123. -/
def FibreInterpolationIdentity (I : Interpolation G) (U : LevelSystem G n η Λ) : Prop :=
  ∀ (l : Λ) (j : Fin n) (E₁ E₂ : A.Ω → ZMod ((P : ℕ) ^ n)) (N : Finset (ZMod (P : ℕ))) (s : ZMod (P : ℕ)),
    A.uniform (fun ω => (E₁ ω, E₂ ω)) → 3 ≤ N.card →
    let h := I.interpolate N (fun v => G.scale (levelLo η l).toNNReal (shiftedPairCombination U l j E₁ E₂ v)) s
    G.norm h ^ 2 = N.card ^ 2 * levelLo η l ^ 2 * (2 * j + 1) * logRatio η -
      2 * N.card * levelLo η l * (levelHi η l - levelLo η l) + (levelHi η l ^ 2 - levelLo η l ^ 2) ∧
    A.distance P h (G.scale ((N.card : ℝ≥0) * (levelLo η l).toNNReal) (shiftedPairCombination U l j E₁ E₂ s)) ^ 2 =
      levelHi η l ^ 2 - levelLo η l ^ 2

-- Project 11 · P.M78494 · lines 63–70 · adapted
-- The source derives this at lines 71–74 from w229568, P.M49599 lines 20–26.
-- Here it is a hypothesis on `I`.
def InterpolationTest (I : Interpolation G) : Prop :=
  ∀ {T T' : Finset (ZMod (P : ℕ))}, Disjoint T T' → 3 ≤ T'.card → ∀ (a r q : ZMod (P : ℕ) → A.Fibre P),
    (∀ v, G.mean (a v) = 0 ∧ G.mean (r v) = 0 ∧ G.mean (q v) = 0) → ∀ (ξ : ℝ≥0), (T'.card : ℝ) - 2 ≤ ξ →
    ∀ (s : ZMod (P : ℕ)),
    ∑ v ∈ T, (G.norm (I.interpolate T' q s) ^ 2 / ξ -
        A.distance P (a v) (G.scale ξ⁻¹ (I.interpolate T' q v)) * G.norm (I.interpolate T' q s) +
        ∑ t ∈ T', G.inner (q t) (r v)) -
      G.norm (I.interpolate T' q s) * (∑ t ∈ T', G.norm (q t) - G.norm (I.interpolate T' q s)) ≤
    G.inner (I.interpolate T (fun v => G.add (a v) (r v)) s) (I.interpolate T' q s)

-- Project 11 · P.M03765 · lines 21–22 · adapted
-- The estimate works with this hypothesis on any metric space.
-- For Hadamard spaces, reshetnyak_inequality proves it below.
def QuadrupleInequality (X : Type*) [MetricSpace X] : Prop :=
  ∀ x x' y y' : X, dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2 ≤ 2 * dist x x' * dist y y'

-- Project 11 · P.M19347 · lines 41–44 · adapted
-- Project 11 · P.M10674 · lines 65–67 · adapted
-- The source uses its Hadamard instance through w098123. Here `QuadrupleInequality` is a hypothesis.
theorem coneInner_sub_le {X : Type*} [MetricSpace X] [MetricCone X] (quad : QuadrupleInequality X) (x y y' : X) :
    MetricCone.coneInner x y - MetricCone.coneInner x y' ≤ MetricCone.coneNorm x * dist y y' := by
  have h := quad x 0 y y'
  rw [MetricCone.dist_sq_eq x y', MetricCone.dist_sq_eq x y, dist_comm 0 y, dist_comm 0 y'] at h
  unfold MetricCone.coneNorm at h ⊢
  linarith

-- Project 11 · P.M70436 · lines 20–21 · adapted
-- In the source, the fibre is a metric cone and a Hadamard space, and the
-- norm and pairing are defined from the distance as in `MetricCone`.
structure ConeOperations (G : Geometry A P) [MetricSpace (A.Fibre P)] [MetricCone (A.Fibre P)] : Prop where
  distance_eq : ∀ x y, A.distance P x y = dist x y
  scale_eq : ∀ (a : ℝ≥0) x, G.scale a x = a • x
  norm_eq : ∀ x, G.norm x = MetricCone.coneNorm x
  inner_eq : ∀ x y, G.inner x y = MetricCone.coneInner x y

-- The source proves `distance_scale`, `norm_nonneg`, `inner_sub_le` and the
-- two scaling laws in P.M10674 lines 19, 23, 65–67 and 70–73. `distance_nonneg`,
-- `distance_comm` and `scale_mul` are Mathlib facts about `dist` and `•` there.
-- Here all follow from `ConeOperations`. `inner_sub_le` also needs `QuadrupleInequality`,
-- and the two scaling laws also need the `HadamardSpace` instance.
namespace ConeOperations

variable [MetricSpace (A.Fibre P)] [MetricCone (A.Fibre P)] (cone : ConeOperations G)
include cone

-- Project 11 · P.M10674 · line 23 · adapted
theorem norm_nonneg (x : A.Fibre P) : 0 ≤ G.norm x := by
  rw [cone.norm_eq]
  exact MetricCone.coneNorm_nonneg x

theorem distance_nonneg (x y : A.Fibre P) : 0 ≤ A.distance P x y := by
  rw [cone.distance_eq]
  exact dist_nonneg

theorem distance_comm (x y : A.Fibre P) : A.distance P x y = A.distance P y x := by
  rw [cone.distance_eq, cone.distance_eq, dist_comm]

-- Project 11 · P.M10674 · line 19 · adapted
theorem distance_scale (a : ℝ≥0) (x y : A.Fibre P) :
    A.distance P (G.scale a x) (G.scale a y) = a * A.distance P x y := by
  rw [cone.distance_eq, cone.distance_eq, cone.scale_eq, cone.scale_eq, MetricCone.dist_smul]

theorem scale_mul (a b : ℝ≥0) (x : A.Fibre P) : G.scale (a * b) x = G.scale a (G.scale b x) := by
  simp only [cone.scale_eq, mul_smul]

theorem inner_sub_le (quad : QuadrupleInequality (A.Fibre P)) (x y y' : A.Fibre P) :
    G.inner x y - G.inner x y' ≤ G.norm x * A.distance P y y' := by
  rw [cone.inner_eq, cone.inner_eq, cone.norm_eq, cone.distance_eq]
  exact coneInner_sub_le quad x y y'

variable [HadamardSpace (A.Fibre P)]

-- Project 11 · P.M10674 · lines 70–73 · adapted
theorem inner_scale_left (a : ℝ≥0) (x y : A.Fibre P) : G.inner (G.scale a x) y = a * G.inner x y := by
  rw [cone.inner_eq, cone.inner_eq, cone.scale_eq, MetricCone.coneInner_smul_left]

theorem inner_scale_right (a : ℝ≥0) (x y : A.Fibre P) : G.inner x (G.scale a y) = a * G.inner x y := by
  rw [cone.inner_eq, cone.inner_eq, cone.scale_eq, MetricCone.coneInner_smul_right]

end ConeOperations

-- Project 11 · P.M78494 · lines 134–156
theorem scaled_test_le {k k' c q ρ a d g e i : ℝ} (hk : 0 ≤ k) (hk' : 0 < k') (hc : 0 ≤ c) (hc' : c ≤ 1)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hg : 0 ≤ g) (he : 0 ≤ e) (bound : g ≤ k' * q)
    (norm_sq : g ^ 2 = k' ^ 2 * q ^ 2 - 2 * k' * a + d ^ 2)
    (test : k * (g ^ 2 / (k' / c) - c / k' * d * g + k' * ρ) - g * (k' * q - g) ≤ k' * i + e * d) :
    k * (c * (c * q ^ 2 + ρ)) - c * a - (k * (2 * a + d * q) + e * d) / k' ≤ c * i := by
  obtain ⟨g, rfl⟩ : ∃ x, g = k' * x := ⟨g / k', by field_simp⟩
  have hg' : 0 ≤ g := (mul_nonneg_iff_of_pos_left hk').1 hg
  have hgq : g ≤ q := le_of_mul_le_mul_left bound hk'
  have low : k' * q ^ 2 - 2 * a ≤ k' * g ^ 2 := le_of_mul_le_mul_left (by nlinarith [sq_nonneg d]) hk'
  have deg : k' * g * (k' * q - k' * g) ≤ k' * a := by nlinarith [sq_nonneg d, sq_nonneg (k' * q - k' * g)]
  have node : c * (k' * q ^ 2) - (2 * a + d * q) ≤ (k' * g) ^ 2 / (k' / c) - c / k' * d * (k' * g) := by
    have e : (k' * g) ^ 2 / (k' / c) - c / k' * d * (k' * g) = c * (k' * g ^ 2) - c * (d * g) := by field_simp
    have h₁ := mul_le_mul_of_nonneg_left low hc
    have h₂ : c * (d * g) ≤ d * q := (mul_le_of_le_one_left (by positivity) hc').trans (by gcongr)
    have h₃ : c * a ≤ a := mul_le_of_le_one_left ha hc'
    linarith
  have err : 0 ≤ k * (2 * a + d * q) + e * d := by have := hg'.trans hgq; positivity
  have main : k' * (k * (c * q ^ 2 + ρ) - a - i) ≤ k * (2 * a + d * q) + e * d := by
    nlinarith [mul_le_mul_of_nonneg_left node hk]
  have := (mul_le_mul_of_nonneg_left main hc).trans (mul_le_of_le_one_left err hc')
  rw [sub_le_comm, le_div_iff₀ hk']
  linarith

variable (hlocal : LocalComposition A) (I : Interpolation G) (U : LevelSystem G n η Λ)
  {E : σ → A.Ω → ZMod ((P : ℕ) ^ n)} (hE : A.uniform fun ω δ => E δ ω) (hne : α ≠ γ)

section Shears

include hE hne

-- Project 11 · P.M54853 · lines 103–104 · adapted
-- Uses `LocalComposition` through `uniform_update`.
include hlocal I in
theorem uniform_doubleShear {s t : ZMod (P : ℕ)} (h : s ≠ t) :
    A.uniform fun ω δ => doubleShear P n E α γ s t δ ω := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  rw [doubleShear_eq hne]
  exact uniform_update hlocal (I.uniform_shear hE hne s) hne.symm (isUnit_val_sub h) _

variable {w : σ × Λ × Fin n → ℝ≥0}

-- Project 11 · P.M54853 · lines 128–131
include I in
theorem comb_shear_doubleShear {s t : ZMod (P : ℕ)} (hst : s ≠ t)
    (h : ∀ l m, tailWeight (fun j => w (γ, l, j)) m ≤ tailWeight (fun j => w (α, l, j)) m) :
    U.comb (shear P n E α γ s) w = U.comb (doubleShear P n E α γ s t) w := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  rw [doubleShear_eq hne, shear_comb U (I.uniform_shear hE hne s) hne.symm (isUnit_val_sub hst) _ h]

-- Project 11 · P.M54853 · lines 133–138 · adapted
-- Uses `LocalComposition` through `uniform_doubleShear`.
include hlocal I in
theorem comb_shear_doubleShear_swap {s t : ZMod (P : ℕ)} (hst : s ≠ t)
    (h : ∀ l m, tailWeight (fun j => w (γ, l, j)) m ≤ tailWeight (fun j => w (α, l, j)) m) :
    U.comb (shear P n E α γ t) w = U.comb (doubleShear P n E α γ s t) fun q => w (Equiv.swap α γ q.1, q.2) := by
  rw [comb_shear_doubleShear I U hE hne hst.symm h, ← doubleShear_swap hne s t]
  exact U.sub _ (Equiv.swap α γ).toEmbedding w (uniform_doubleShear hlocal I hE hne hst.symm) fun q hq =>
    absurd ((Equiv.swap α γ).surjective q.1) hq

end Shears

section Pair

include hE hne

-- Project 11 · P.M78494 · lines 92–107
include I in
theorem shiftedPairCombination_eq (l : Λ) (j : Fin n) (s : ZMod (P : ℕ)) :
    shiftedPairCombination U l j (E α) (E γ) s = U.comb (shear P n E α γ s) (pairWeight α γ l j) := by
  have inj : Injective ![α, γ] := by
    intro i i' h
    fin_cases i <;> fin_cases i' <;> simp_all [eq_comm]
  rw [U.sub (shear P n E α γ s) ⟨_, inj⟩ (pairWeight α γ l j) (I.uniform_shear hE hne s) fun q hq =>
    pairWeight_other (fun h => hq ⟨0, h.symm⟩) (fun h => hq ⟨1, h.symm⟩) _ _ _ _]
  refine congrArg₂ U.comb (?_ : ![shifted_value P n E α γ s, E γ] = _) ?_
  · funext i
    fin_cases i
    · simp [shear]
    · simp [shear, update_of_ne hne.symm]
  · funext ⟨i, l', j'⟩
    fin_cases i
    · simp [pairWeight_left hne, spike, ite_and]
    · simp [pairWeight_right hne, spike, ite_and]

-- Project 11 · P.M78494 · lines 127–132 · adapted
-- Uses `LocalComposition` through `uniform_doubleShear`.
include hlocal I in
theorem inner_pair_remainder (l : Λ) (j : Fin n) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ tailGap α γ R l m)
    (hzero : tailGap α γ R l j = 0) {t v : ZMod (P : ℕ)} (h : v ≠ t) :
    G.inner (U.comb (shear P n E α γ t) (pairWeight α γ l j)) (U.comb (shear P n E α γ v) R) =
      levelGram η (pairWeight α γ l j) R := by
  rw [comb_shear_doubleShear I U hE hne h fun l m => tailGap_nonneg.1 (hR l m),
    comb_shear_doubleShear_swap hlocal I U hE hne h fun l' m => tailGap_nonneg.1 (by
      rw [tailGap_pairWeight hne]
      split_ifs <;> norm_num),
    U.gram _ _ _ (uniform_doubleShear hlocal I hE hne h)]
  change levelGram η (fun q => pairWeight α γ l j (Equiv.swap α γ q.1, q.2)) R = _
  rw [pairWeight_swap, levelGram_swap, hzero, zero_mul, sub_zero]

variable [MetricSpace (A.Fibre P)] [MetricCone (A.Fibre P)] (cone : ConeOperations G)

-- Project 11 · P.M78494 · lines 109–125 · adapted
-- The source transports its interpolation to the projective line at lines
-- 116–123. `FibreInterpolationIdentity` is already stated with `I`.
include I cone in
theorem pair_interpolation (fibre : FibreInterpolationIdentity I U) (pair : PairMarginalUniform A)
    (l : Λ) (j : Fin n) {T : Finset (ZMod (P : ℕ))} (h3 : 3 ≤ T.card) (s : ZMod (P : ℕ)) :
    let q := fun t => G.scale (levelLo η l).toNNReal (U.comb (shear P n E α γ t) (pairWeight α γ l j))
    G.norm (I.interpolate T q s) ^ 2 = T.card ^ 2 * levelLo η l ^ 2 * (2 * j + 1) * logRatio η -
      2 * T.card * levelLo η l * (levelHi η l - levelLo η l) + (levelHi η l ^ 2 - levelLo η l ^ 2) ∧
    A.distance P (I.interpolate T q s) (G.scale (T.card : ℝ≥0) (q s)) ^ 2 = levelHi η l ^ 2 - levelLo η l ^ 2 := by
  intro q
  have := fibre l j (E α) (E γ) T s (pair hE hne) h3
  simp only [shiftedPairCombination_eq I U hE hne, cone.scale_mul] at this
  exact this

end Pair


section Estimate

variable [MetricSpace (A.Fibre P)] [MetricCone (A.Fibre P)] [HadamardSpace (A.Fibre P)] (cone : ConeOperations G)
  (quad : QuadrupleInequality (A.Fibre P)) (test : InterpolationTest I) (pair : PairMarginalUniform A)
  (fibre : FibreInterpolationIdentity I U)

include hlocal cone quad test pair fibre hE hne

-- Project 11 · P.M78494 · lines 158–215 · adapted
-- The source assumes w576916 and uses the laws of its fibre.
-- Here the hypotheses of the `Estimate` section replace both.
theorem exchange_disjoint_le (l : Λ) (j : Fin n) (h0 : 0 < levelLo η l) (h1 : levelLo η l ≤ levelHi η l) {c : ℝ≥0}
    (hc0 : c ≠ 0) (hc : c ≤ 1) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ tailGap α γ R l m)
    (hzero : tailGap α γ R l j = 0) {T T' : Finset (ZMod (P : ℕ))} (hd : Disjoint T T') (h3 : 3 ≤ T'.card)
    (s : ZMod (P : ℕ)) :
    let piece := (levelLo η l).toNNReal • pairWeight α γ l j
    let h := I.interpolate T (fun v => U.comb (shear P n E α γ v) (c • piece + R)) s
    T.card * levelGram η (c • piece) (c • piece + R) - c * (levelLo η l * (levelHi η l - levelLo η l)) -
      (T.card * (2 * (levelLo η l * (levelHi η l - levelLo η l)) +
          √(levelHi η l ^ 2 - levelLo η l ^ 2) * √(levelGram η piece piece)) +
        G.norm h * √(levelHi η l ^ 2 - levelLo η l ^ 2)) / T'.card ≤
      G.inner h (U.comb (shear P n E α γ s) (c • piece)) := by
  intro piece h
  have hL := fun t => I.uniform_shear hE hne t
  have hk' : (0 : ℝ) < T'.card := Nat.cast_pos.2 (by omega)
  have hlo : ((levelLo η l).toNNReal : ℝ) = levelLo η l := Real.coe_toNNReal _ h0.le
  set q := fun t => U.comb (shear P n E α γ t) piece with hq
  have identity := fun t => pair_interpolation I U hE hne cone fibre pair l j h3 t
  simp only [← U.smul _ _ _ (hL _)] at identity
  simp only [U.smul _ (T'.card : ℝ≥0) _ (hL _)] at identity
  have dist_eq : ∀ t, A.distance P (I.interpolate T' q t) (G.scale (T'.card : ℝ≥0) (q t)) =
      √(levelHi η l ^ 2 - levelLo η l ^ 2) := fun t => by
    rw [← (identity t).2, Real.sqrt_sq (cone.distance_nonneg _ _)]
  have size : ∀ t, G.norm (q t) = √(levelGram η piece piece) := fun t => by
    rw [← norm_sq I U (hL t), Real.sqrt_sq (cone.norm_nonneg _)]
  have size_sq : √(levelGram η piece piece) ^ 2 = levelGram η piece piece := by rw [← size s, norm_sq I U (hL s)]
  have val : levelGram η piece piece = levelLo η l ^ 2 * (2 * j + 1) * logRatio η := by
    rw [levelGram_smul, levelGram_comm, levelGram_smul, levelGram_pairWeight hne, hlo]
    ring
  have inst := test hd h3 (fun v => G.scale c (q v)) (fun v => U.comb (shear P n E α γ v) R) q
    (fun v => ⟨U.smul _ c piece (hL v) ▸ U.mean _ _ (hL v), U.mean _ _ (hL v), U.mean _ _ (hL v)⟩)
    (T'.card / c) (by
      have : (T'.card : ℝ) ≤ T'.card / c := le_div_self hk'.le (NNReal.coe_pos.2 hc0.bot_lt) hc
      push_cast
      linarith) s
  have combine : (fun v => G.add (G.scale c (q v)) (U.comb (shear P n E α γ v) R)) =
      fun v => U.comb (shear P n E α γ v) (c • piece + R) :=
    funext fun v => by rw [U.add _ _ _ (hL v), U.smul _ _ _ (hL v)]
  have scaled : ∀ v, A.distance P (G.scale c (q v)) (G.scale ((T'.card : ℝ≥0) / c)⁻¹ (I.interpolate T' q v)) =
      c / T'.card * √(levelHi η l ^ 2 - levelLo η l ^ 2) := fun v => by
    have : G.scale c (q v) = G.scale (c / T'.card : ℝ≥0) (G.scale (T'.card : ℝ≥0) (q v)) := by
      rw [← cone.scale_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (by omega))]
    rw [this, inv_div, cone.distance_scale, cone.distance_comm, dist_eq]
    rfl
  have remainder : ∀ v ∈ T, ∑ t ∈ T', G.inner (q t) (U.comb (shear P n E α γ v) R) = T'.card * levelGram η piece R := by
    intro v hv
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hq, levelGram_smul, ← inner_pair_remainder hlocal I U hE hne l j hR hzero (hd.forall_ne_finset hv ht),
      ← cone.inner_scale_left, ← U.smul _ _ _ (hL t)]
  have back : G.inner h (I.interpolate T' q s) ≤
      T'.card * G.inner h (q s) + G.norm h * √(levelHi η l ^ 2 - levelLo η l ^ 2) := by
    have := cone.inner_sub_le quad h (I.interpolate T' q s) (G.scale (T'.card : ℝ≥0) (q s))
    rw [dist_eq, cone.inner_scale_right, NNReal.coe_natCast] at this
    linarith
  rw [combine, Finset.sum_congr rfl fun v hv => by rw [scaled v, remainder v hv]] at inst
  simp only [size, Finset.sum_const, nsmul_eq_mul] at inst
  have bound : G.norm (I.interpolate T' q s) ≤ T'.card * √(levelGram η piece piece) := by
    simpa [size] using I.norm_le T' q s
  have := scaled_test_le (a := levelLo η l * (levelHi η l - levelLo η l)) T.card.cast_nonneg hk' c.2 hc
    (mul_nonneg h0.le (sub_nonneg.2 h1)) (Real.sqrt_nonneg _) (cone.norm_nonneg _) (cone.norm_nonneg h) bound
    (by rw [(identity s).1, size_sq, val, Real.sq_sqrt (by nlinarith)]; ring) (inst.trans back)
  rw [U.smul _ _ _ (hL s), cone.inner_scale_right, levelGram_smul, levelGram_comm, levelGram_add, levelGram_smul,
    levelGram_comm R]
  rwa [size_sq] at this

-- Project 11 · P.M78494 · lines 217–256 · adapted
-- Replaces w576916 by the hypotheses of the `Estimate` section.
theorem single_exchange_le (hη : 0 < η) (hη_small : η < 1 / 4) (l : Λ) (j : Fin n) {L : ℝ}
    (hl : 0 < l.1 ∧ levelHi η l ≤ L) {c : ℝ≥0} (hc : c ≤ 1) {R : σ × Λ × Fin n → ℝ≥0}
    (hR : ∀ l m, 0 ≤ tailGap α γ R l m) (hzero : tailGap α γ R l j = 0) {T : Finset (ZMod (P : ℕ))}
    (hT : 2 * T.card + 8 ≤ (P : ℕ)) (s : ZMod (P : ℕ)) :
    let piece := (levelLo η l).toNNReal • pairWeight α γ l j
    let h := I.interpolate T (fun v => U.comb (shear P n E α γ v) (c • piece + R)) s
    T.card * levelGram η (c • piece) (c • piece + R) - c * ((1 + η) * (levelLo η l ^ 2 * logRatio η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 + G.norm h * L) / (P : ℕ) ≤ G.inner h (U.comb (shear P n E α γ s) (c • piece)) := by
  intro piece h
  have h0 := levelLo_pos hη_small hl.1
  have h1 := levelLo_le_levelHi hη hl.1
  have hL : 0 ≤ L := h0.le.trans (h1.trans hl.2)
  have hh := cone.norm_nonneg h
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [U.smul _ _ _ (I.uniform_shear hE hne s), cone.inner_scale_right, levelGram_smul]
    simp only [NNReal.coe_zero, zero_mul, mul_zero, sub_self, zero_sub, neg_nonpos]
    positivity
  have : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  have card : Tᶜ.card = (P : ℕ) - T.card := by rw [Finset.card_compl, ZMod.card]
  have twice : ((P : ℕ) : ℝ) ≤ 2 * Tᶜ.card := by exact_mod_cast (by omega : (P : ℕ) ≤ 2 * Tᶜ.card)
  have hp : (0 : ℝ) < (P : ℕ) := Nat.cast_pos.2 (by omega)
  refine le_trans ?_ (exchange_disjoint_le hlocal I U hE hne cone quad test pair fibre l j h0 h1 hc0 hc hR hzero
    disjoint_compl_right (by omega) s)
  have deg : levelLo η l * (levelHi η l - levelLo η l) ≤ (1 + η) * (levelLo η l ^ 2 * logRatio η) :=
    (mul_le_mul_of_nonneg_left (width_le hη hη_small hl.1) h0.le).trans_eq (by ring)
  have ha : levelLo η l * (levelHi η l - levelLo η l) ≤ L ^ 2 := by nlinarith [hl.2]
  have hd : √(levelHi η l ^ 2 - levelLo η l ^ 2) ≤ L := Real.sqrt_le_iff.2 ⟨hL, by nlinarith [hl.2]⟩
  have hq : √(levelGram η piece piece) ≤ n * (L * 2) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity,
      (levelGram_self_le (logRatio_nonneg hη hη_small) (logRatio_le_one hη hη_small) piece).trans ?_⟩
    gcongr
    simp only [piece, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, ← Finset.mul_sum, Real.coe_toNNReal _ h0.le]
    exact mul_le_mul (h1.trans hl.2) (pairWeight_mass_le l j) (by positivity) hL
  have err : T.card * (2 * (levelLo η l * (levelHi η l - levelLo η l)) +
        √(levelHi η l ^ 2 - levelLo η l ^ 2) * √(levelGram η piece piece)) +
      G.norm h * √(levelHi η l ^ 2 - levelLo η l ^ 2) ≤ T.card * (2 + 2 * n) * L ^ 2 + G.norm h * L :=
    calc _ ≤ T.card * (2 * L ^ 2 + L * (n * (L * 2))) + G.norm h * L := by gcongr
      _ = _ := by ring
  have quot : (T.card * (2 + 2 * n) * L ^ 2 + G.norm h * L) / Tᶜ.card ≤
      2 * (T.card * (2 + 2 * n) * L ^ 2 + G.norm h * L) / (P : ℕ) := by
    have num : 0 ≤ T.card * (2 + 2 * n) * L ^ 2 + G.norm h * L := by positivity
    rw [div_le_div_iff₀ (by linarith) hp]
    nlinarith [mul_le_mul_of_nonneg_left twice num]
  exact sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_left deg c.2) _)
    ((div_le_div_of_nonneg_right err (Nat.cast_nonneg _)).trans quot)

end Estimate

-- Project 11 · P.M78494 · lines 217–223 · adapted
-- `SingleExchange` is the statement of w280393 without w576916.
include hlocal in
theorem single_exchange [MetricSpace (A.Fibre P)] [MetricCone (A.Fibre P)] [HadamardSpace (A.Fibre P)]
    (cone : ConeOperations G) (quad : QuadrupleInequality (A.Fibre P)) (test : InterpolationTest I)
    (pair : PairMarginalUniform A) (fibre : FibreInterpolationIdentity I U) : SingleExchange I U :=
  fun hE hne hη hη_small l j _ hl _ hc _ hR hzero _ hT s =>
    single_exchange_le hlocal I U hE hne cone quad test pair fibre hη hη_small l j hl hc hR hzero hT s

-- Project 11 · P.M03765 · lines 21–22
include hlocal in
/-- The four-point estimate is automatic on a Hadamard fibre. This leaves
the interpolation, uniformity, cone and local composition inputs explicit. -/
theorem single_exchange_of_hadamard
    [MetricSpace (A.Fibre P)] [MetricCone (A.Fibre P)] [HadamardSpace (A.Fibre P)]
    (cone : ConeOperations G) (test : InterpolationTest I)
    (pair : PairMarginalUniform A) (fibre : FibreInterpolationIdentity I U) : SingleExchange I U :=
  single_exchange hlocal I U cone HadamardSpace.reshetnyak_inequality test pair fibre

end Exchange

end RationalAbcReading.Preliminary
