import RationalAbc.Lifts.MetricCone
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.NNReal.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Residue congruence and the transfer of lift estimates

Reading edition of Alpöge–Anonymous–Claude, MIT Project 11,
`P.M43721`, lines 11–212.

The probability, symmetry, and continuity results imported by the original
file are represented by explicit hypotheses in `ResidueModel`. This permits
the concrete residue calculations and the metric estimates to be stated
independently of the original probability-space implementation.

The numerical hypotheses record the consequences of the original size
conditions used in this file.
-/

open scoped NNReal

noncomputable section

namespace RationalAbcReading.Lifts.ResidueCongruence

section RealEstimates

variable {Q : ℕ} [NeZero Q] {J m : ℝ}

-- Project 11 · P.M43721 · lines 11–15
/-- The size condition controls the normalized error. -/
theorem quotient_le_inv_pow_five (hJ : 0 < J)
    (hQ : m * J ^ 5 ≤ (Q : ℝ)) :
    m / (Q : ℝ) ≤ J⁻¹ ^ 5 := by
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  rw [div_le_iff₀ hQpos, inv_pow, ← div_eq_inv_mul,
    le_div_iff₀ (by positivity)]
  exact hQ

-- Project 11 · P.M43721 · lines 16–22
/-- Two fifth-order errors fit within half the fourth-order bound. -/
theorem double_inv_pow_five_le_half_inv_pow_four (hJ : 16 ≤ J) :
    J⁻¹ ^ 5 + J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
  have h0 : 0 ≤ J⁻¹ := inv_nonneg.mpr (by linarith)
  have h1 : J⁻¹ ≤ 1 / 16 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hJ
  have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg h0 4)
  have hpow : J⁻¹ ^ 5 = J⁻¹ ^ 4 * J⁻¹ := by ring
  nlinarith [pow_nonneg h0 4]

-- Project 11 · P.M43721 · lines 48–51, 138–141
/-- A single fifth-order error satisfies the approximation threshold. -/
theorem inv_pow_five_le_half_inv_pow_four (hJ : 16 ≤ J) :
    J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
  have h0 : 0 ≤ J⁻¹ ^ 5 :=
    pow_nonneg (inv_nonneg.mpr (by linarith)) 5
  nlinarith [double_inv_pow_five_le_half_inv_pow_four hJ]

-- Project 11 · P.M43721 · lines 151–154
/-- The entropy parameter lies below one half. -/
theorem entropy_parameter_le_half (hJ : 16 ≤ J) :
    (2 : ℝ) * J⁻¹ ^ 3 ≤ 1 / 2 := by
  have h0 : 0 ≤ J⁻¹ := inv_nonneg.mpr (by linarith)
  have h1 : J⁻¹ ≤ 1 / 16 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hJ
  nlinarith [pow_le_pow_left₀ h0 h1 3]

-- Project 11 · P.M43721 · lines 173–177
/-- The fifth-order error is bounded by the entropy parameter. -/
theorem inv_pow_five_le_entropy_parameter (hJ : 16 ≤ J) :
    J⁻¹ ^ 5 ≤ 2 * J⁻¹ ^ 3 := by
  have h0 : 0 ≤ J⁻¹ := inv_nonneg.mpr (by linarith)
  have h1 : J⁻¹ ≤ 1 / 16 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hJ
  have h2 : J⁻¹ ^ 2 ≤ 2 := by
    nlinarith [pow_le_pow_left₀ h0 h1 2]
  have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg h0 3)
  have hpow : J⁻¹ ^ 5 = J⁻¹ ^ 3 * J⁻¹ ^ 2 := by ring
  nlinarith

end RealEstimates

section ResidueAlgebra

variable {p Q : ℕ} [NeZero p] [NeZero Q] {j n : ℕ}

/-- Reduction from residues modulo `p ^ n` to residues modulo `p ^ j`. -/
def reduceResidue (p : ℕ) [NeZero p] {j n : ℕ} (hjn : j ≤ n) :
    ZMod (p ^ n) →+* ZMod (p ^ j) :=
  ZMod.castHom (pow_dvd_pow p hjn) (ZMod (p ^ j))

-- Project 11 · P.M43721 · lines 66–72
/-- If addition does not wrap modulo `Q`, reduction followed by subtraction
recovers the original residue. -/
theorem residue_sub_of_no_wrap (x : ZMod Q) (s : ℤ)
    (h : (((x + (s : ZMod Q)).val : ℕ) : ℤ) =
      (x.val : ℤ) + s) :
    ((x + (s : ZMod Q)).val : ZMod (p ^ n)) -
      (s : ZMod (p ^ n)) = (x.val : ZMod (p ^ n)) := by
  have hc := congrArg (fun z : ℤ => (z : ZMod (p ^ n))) h
  simp only [Int.cast_natCast, Int.cast_add] at hc
  rw [hc]
  ring

-- Project 11 · P.M43721 · lines 74–77
/-- Reduction commutes with an integer shift and its cancellation. -/
theorem reduce_sub_add (hjn : j ≤ n) (x : ZMod (p ^ n)) (s : ℤ) :
    reduceResidue p hjn (x - (s : ZMod (p ^ n))) +
      (s : ZMod (p ^ j)) = reduceResidue p hjn x := by
  rw [map_sub, map_intCast, sub_add_cancel]

-- Project 11 · P.M43721 · lines 88–91
/-- A shift divisible by the modulus leaves a residue unchanged. -/
theorem add_divisible_shift (x : ZMod (p ^ j)) (s : ℤ)
    (hs : ((p ^ j : ℕ) : ℤ) ∣ s) :
    x + (s : ZMod (p ^ j)) = x := by
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hs, add_zero]

-- Project 11 · P.M43721 · lines 167–172
/-- Reduction preserves agreement with the original representative. -/
theorem reduce_representative (hjn : j ≤ n) (x : ZMod Q)
    (z : ZMod (p ^ n)) (hz : z = (x.val : ZMod (p ^ n))) :
    reduceResidue p hjn z = (x.val : ZMod (p ^ j)) := by
  rw [hz, map_natCast]

-- Project 11 · P.M43721 · lines 155–160
/-- The logarithm of the smaller residue alphabet satisfies the size bound. -/
theorem log_residue_card_le {J : ℝ} (hjn : j ≤ n)
    (hsize : (n : ℝ) * Real.log p ≤ J) :
    Real.log (Fintype.card (ZMod (p ^ j))) ≤ J := by
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have hp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have hjn' : (j : ℝ) ≤ n := by exact_mod_cast hjn
  exact (mul_le_mul_of_nonneg_right hjn' hp).trans hsize

end ResidueAlgebra

/-! ## Interfaces for the imported probability and metric results -/

/-- The probability and symmetry operations used by the residue argument.

The fields state the imported results about uniform variables, independent
shifts, changes of variables, wrap events, and metric continuity. -/
structure ResidueModel (Ω G F : Type) [MetricSpace F] [SMul ℝ≥0 F] [Zero F] where
  prob : (Ω → Prop) → ℝ
  uniform : {A : Type} → (Ω → A) → Prop
  independent : {A B : Type} → (Ω → A) → (Ω → B) → Prop
  pull : G → Ω → Ω
  act : G → F → F
  box : F → F → F
  reference : {k : ℕ} → (Ω → ZMod k) → F

  prob_mono :
    ∀ {A B : Ω → Prop}, (∀ ω, A ω → B ω) → prob A ≤ prob B
  prob_union :
    ∀ {A B C : Ω → Prop} {a b : ℝ},
      prob A ≤ a → prob B ≤ b →
      (∀ ω, ¬ A ω → ¬ B ω → ¬ C ω) →
      prob C ≤ a + b
  prob_pull :
    ∀ (g : G) {A B : Type} (U : Ω → A) (V : Ω → B)
      (P : A → B → Prop),
      uniform U → uniform V →
      prob (fun ω => P (U (pull g ω)) (V (pull g ω))) =
        prob (fun ω => P (U ω) (V ω))

  independent_symm :
    ∀ {A B : Type} {U : Ω → A} {V : Ω → B},
      independent U V → independent V U
  independent_map :
    ∀ {A B C D : Type} {U : Ω → A} {V : Ω → B},
      independent U V → ∀ (f : A → C) (g : B → D),
        independent (f ∘ U) (g ∘ V)
  independent_pull :
    ∀ {A B : Type} {U : Ω → A} {V : Ω → B},
      independent U V → ∀ g : G,
        independent (U ∘ pull g) (V ∘ pull g)
  uniform_pull :
    ∀ {A : Type} {U : Ω → A},
      uniform U → ∀ g : G, uniform (U ∘ pull g)
  uniform_pair :
    ∀ {A B : Type} {U : Ω → A} {V : Ω → B},
      uniform U → uniform V → independent U V →
      uniform (fun ω => (U ω, V ω))
  uniform_reduce :
    ∀ {p : ℕ} [NeZero p] {j n : ℕ} (hjn : j ≤ n)
      {U : Ω → ZMod (p ^ n)},
      uniform U → uniform (reduceResidue p hjn ∘ U)
  uniform_shift :
    ∀ {k : ℕ} [NeZero k] {A : Type}
      {U : Ω → ZMod k} {V : Ω → A},
      uniform U → independent U V → ∀ f : A → ZMod k,
      uniform (fun ω => U ω + f (V ω)) ∧
        independent (fun ω => U ω + f (V ω)) V

  couple_residue :
    ∀ {k Q : ℕ} [NeZero k] [NeZero Q] {A : Type}
      {X : Ω → ZMod Q} {Z : Ω → A},
      k ≤ Q → uniform X → independent X Z →
      ∃ E : Ω → ZMod k, uniform E ∧ independent E Z ∧
        prob (fun ω => E ω ≠ ((X ω).val : ZMod k)) ≤
          (k : ℝ) / (Q : ℝ)
  realize_shift :
    ∀ {Q : ℕ} [NeZero Q] {A : Type}
      {X : Ω → ZMod Q} {T : Ω → A},
      uniform X → independent X T → ∀ S : A → ℤ,
      ∃ g : G,
        (∀ ω, X (pull g ω) = X ω + (S (T ω) : ZMod Q)) ∧
        T ∘ pull g = T
  wrap_bound :
    ∀ {Q : ℕ} [NeZero Q] {X : Ω → ZMod Q}
      {V : Ω → ℤ} {m : ℝ},
      uniform X → independent X V →
      (∀ ω, |(V ω : ℝ)| ≤ m) →
      prob (fun ω =>
        (((X ω + (V ω : ZMod Q)).val : ℕ) : ℤ) ≠
          ((X ω).val : ℤ) + V ω) ≤ m / (Q : ℝ)

  act_isometry :
    ∀ (g : G) (x y : F), dist (act g x) (act g y) = dist x y
  act_scale :
    ∀ (g : G) (ρ : ℝ≥0) (x : F), act g (ρ • x) = ρ • act g x
  dist_scale :
    ∀ (ρ : ℝ≥0) (x y : F),
      dist (ρ • x) (ρ • y) = (ρ : ℝ) * dist x y
  box_scale :
    ∀ (ρ : ℝ≥0) (x y : F),
      box (ρ • x) (ρ • y) = ρ • box x y
  box_dist_first :
    ∀ (x y z : F), dist (box x z) (box y z) ≤ dist x y
  box_dist_second :
    ∀ (x y z : F), dist (box z x) (box z y) ≤ dist x y

  entropy_continuity :
    ∀ {k : ℕ} [NeZero k] {l : ℝ≥0} {τ : ℝ}
      {r : (Ω → ZMod k) → F},
      0 ≤ τ → τ ≤ 1 / 2 →
      (∀ (g : G) (U : Ω → ZMod k),
        uniform U → act g (r U) = r (U ∘ pull g)) →
      (∀ U : Ω → ZMod k, uniform U →
        dist (r U) 0 ≤ dist (l • reference U) 0) →
      ∀ U V : Ω → ZMod k,
        uniform U → uniform V →
        prob (fun ω => U ω ≠ V ω) ≤ τ →
        dist (r U) (r V) ≤
          (l : ℝ) * (4 * Real.sqrt
            (Real.binEntropy τ +
              τ * Real.log (Fintype.card (ZMod k))))

namespace ResidueModel

variable {Ω G F : Type} [MetricSpace F] [SMul ℝ≥0 F] [Zero F]
variable (M : ResidueModel Ω G F)

variable {p Q : ℕ} [NeZero p] [NeZero Q] {n j : ℕ}
variable {J m e : ℝ} {X : Ω → ZMod Q} {a : F}

/-- Equivariance on uniform residue variables. -/
def Equivariant {k : ℕ} (y : (Ω → ZMod k) → F) : Prop :=
  ∀ (g : G) (U : Ω → ZMod k),
    M.uniform U → M.act g (y U) = y (U ∘ M.pull g)

/-- The radial bound used by the entropy continuity estimate. -/
def Dominated {k : ℕ} (l : ℝ≥0) (r : (Ω → ZMod k) → F) : Prop :=
  ∀ U : Ω → ZMod k, M.uniform U →
    dist (r U) 0 ≤ dist (l • M.reference U) 0

/-- A uniform approximation at level `n`, followed by reduction to level `j`. -/
def Approximates (X : Ω → ZMod Q) (a : F)
    (hjn : j ≤ n) (y : (Ω → ZMod (p ^ j)) → F) (J e : ℝ) : Prop :=
  ∀ E : Ω → ZMod (p ^ n), M.uniform E →
    M.prob (fun ω => E ω ≠ ((X ω).val : ZMod (p ^ n))) ≤
      J⁻¹ ^ 4 / 2 →
    dist a (y (reduceResidue p hjn ∘ E)) ≤ e

/-- The symmetry fixes the auxiliary variable and realizes the required shift. -/
def RealizesShift {A : Type} (X : Ω → ZMod Q)
    (T : Ω → A) (S : A → ℤ) (g : G) : Prop :=
  T ∘ M.pull g = T ∧
    ∀ ω, X (M.pull g ω) = X ω + (S (T ω) : ZMod Q)

/-- The box displacement bound for a pair of independent uniform variables. -/
def BoxComparison {k : ℕ} (b : ℝ)
    (y q : (Ω → ZMod k) → F) : Prop :=
  ∀ U V : Ω → ZMod k, M.uniform (fun ω => (U ω, V ω)) →
    dist (M.box (y (fun ω => U ω + V ω)) (q V))
      (M.box (y U) (q V)) ≤ b

/-- The independent extension property used to fix the original sample. -/
def IndependentExtension : Prop :=
  ∀ {A B C : Type} {T : Ω → A} {Z : Ω → B} {E : Ω → C},
    M.independent T Z → M.uniform E →
    ∃ g : G, T ∘ M.pull g = T ∧
      M.independent (fun ω => (E (M.pull g ω), T ω)) Z

/-- The numerical consequences of the lift size conditions. -/
structure SizeBounds (p n : ℕ) (l : ℝ≥0) (J : ℝ) : Prop where
  lower : 16 ≤ J
  log_bound : (n : ℝ) * Real.log p ≤ J
  entropy_bound :
    4 * (l : ℝ) * Real.sqrt
      (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) ≤ 1

/-- The displacement estimate for shifts divisible by `p ^ j`. -/
def DivisibleShiftBound (X : Ω → ZMod Q) (a : F)
    (p j : ℕ) (m d : ℝ) : Prop :=
  ∀ (A : Type) (T : Ω → A) (S : A → ℤ),
    M.independent T X →
    (∀ ω, |(S (T ω) : ℝ)| ≤ m ∧ ((p ^ j : ℕ) : ℤ) ∣ S (T ω)) →
    ∃ g : G, M.RealizesShift X T S g ∧ dist (M.act g a) a ≤ d

/-- The box displacement estimate for arbitrary bounded shifts. -/
def ShiftBoxBound (X : Ω → ZMod Q) (a : F)
    {k : ℕ} (q : (Ω → ZMod k) → F) (m d : ℝ) : Prop :=
  ∀ (A : Type) (T : Ω → A) (S : A → ℤ),
    M.independent T X →
    (∀ ω, |(S (T ω) : ℝ)| ≤ m) →
    M.uniform (fun ω => (S (T ω) : ZMod k)) →
    ∃ g : G, M.RealizesShift X T S g ∧
      dist (M.box (M.act g a) (q (fun ω => (S (T ω) : ZMod k))))
        (M.box a (q (fun ω => (S (T ω) : ZMod k)))) ≤ d

/-- The comparison estimate after adding the original residue variable. -/
def CongruenceBound (X : Ω → ZMod Q) (a : F)
    {k : ℕ} (r : (Ω → ZMod k) → F) (d : ℝ) : Prop :=
  ∀ E : Ω → ZMod k, M.uniform E → M.independent E X →
    dist (M.box (r (fun ω => E ω + ((X ω).val : ZMod k))) a)
      (M.box (r E) a) ≤ d

-- Project 11 · P.M43721 · lines 23–35
/-- Couple a uniform residue with the original sample while retaining
independence from an auxiliary variable. Primality is unnecessary here. -/
theorem exists_independent_residue {A : Type} {Z : Ω → A}
    (hX : M.uniform X) (hi : M.independent X Z)
    (hJ : 1 ≤ J) (hm : (p : ℝ) ^ n ≤ m)
    (hQ : m * J ^ 5 ≤ (Q : ℝ)) :
    ∃ E : Ω → ZMod (p ^ n), M.uniform E ∧ M.independent E Z ∧
      M.prob (fun ω => E ω ≠ ((X ω).val : ZMod (p ^ n))) ≤
        J⁻¹ ^ 5 := by
  have hJpos : 0 < J := by linarith
  have hpn : (p : ℝ) ^ n * J ^ 5 ≤ (Q : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hm
      (show 0 ≤ J ^ 5 by positivity)
    nlinarith
  have hpQ : p ^ n ≤ Q := by
    have hpow : 1 ≤ J ^ 5 := one_le_pow₀ hJ
    have hle : (p : ℝ) ^ n ≤ (Q : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hpow
        (show 0 ≤ (p : ℝ) ^ n by positivity)
      nlinarith
    exact_mod_cast hle
  obtain ⟨E, hE, hEZ, herr⟩ :=
    M.couple_residue (k := p ^ n) hpQ hX hi
  refine ⟨E, hE, hEZ, herr.trans ?_⟩
  rw [Nat.cast_pow]
  exact quotient_le_inv_pow_five hJpos hpn

variable [Fact p.Prime]
variable {y : (Ω → ZMod (p ^ j)) → F}

-- Project 11 · P.M43721 · lines 37–78
/-- Choose a symmetry and an independent residue that approximate both
the original point and its translate. -/
theorem exists_shifted_residue {A : Type} {T : Ω → A} {S : A → ℤ}
    (hX : M.uniform X) (hT : M.independent T X)
    (hS : ∀ ω, |(S (T ω) : ℝ)| ≤ m)
    (hjn : j ≤ n) (hJ : 16 ≤ J)
    (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ (Q : ℝ))
    (hy : M.Equivariant y)
    (happrox : M.Approximates X a hjn y J e) :
    ∃ g : G, M.RealizesShift X T S g ∧
      ∃ E : Ω → ZMod (p ^ n), M.uniform E ∧ M.independent E T ∧
        dist a (y (reduceResidue p hjn ∘ E)) ≤ e ∧
        dist (M.act g a)
          (y (fun ω => reduceResidue p hjn (E ω) +
            (S (T ω) : ZMod (p ^ j)))) ≤ e := by
  have hXT := M.independent_symm hT
  obtain ⟨g, hgX, hgT⟩ := M.realize_shift hX hXT S
  obtain ⟨E₀, hE₀, hE₀T, herr⟩ :=
    M.exists_independent_residue hX hXT (by linarith) hm hQ
  have hpull : M.independent (E₀ ∘ M.pull g) T := by
    have h := M.independent_pull hE₀T g
    rw [hgT] at h
    exact h
  let E : Ω → ZMod (p ^ n) :=
    fun ω => E₀ (M.pull g ω) - (S (T ω) : ZMod (p ^ n))
  have hshift : M.uniform E ∧ M.independent E T := by
    have h := M.uniform_shift (M.uniform_pull hE₀ g) hpull
      (fun t => -(S t : ZMod (p ^ n)))
    simpa only [E, Function.comp_apply, sub_eq_add_neg] using h
  obtain ⟨hE, hET⟩ := hshift
  refine ⟨g, ⟨hgT, hgX⟩, E, hE, hET, happrox E hE ?_, ?_⟩
  · have hpullerr :
        M.prob (fun ω => E₀ (M.pull g ω) ≠
          ((X (M.pull g ω)).val : ZMod (p ^ n))) ≤ J⁻¹ ^ 5 := by
      have h := M.prob_pull g E₀ X
        (fun u x => u ≠ (x.val : ZMod (p ^ n))) hE₀ hX
      exact h.le.trans herr
    have hXS : M.independent X (S ∘ T) := by
      simpa only [Function.id_comp] using M.independent_map hXT id S
    have hwrap := M.wrap_bound hX hXS hS
    have hwrap' := hwrap.trans
      (quotient_le_inv_pow_five (by linarith) hQ)
    refine (M.prob_union hpullerr hwrap' ?_).trans
      (double_inv_pow_five_le_half_inv_pow_four hJ)
    intro ω h₁ h₂
    simp only [not_not, Function.comp_apply] at h₁ h₂ ⊢
    change E₀ (M.pull g ω) - (S (T ω) : ZMod (p ^ n)) =
      ((X ω).val : ZMod (p ^ n))
    rw [h₁, hgX ω]
    exact residue_sub_of_no_wrap (X ω) (S (T ω)) h₂
  · have h₀ := happrox E₀ hE₀
      (herr.trans (inv_pow_five_le_half_inv_pow_four hJ))
    have heq :
        (fun ω => reduceResidue p hjn (E ω) +
          (S (T ω) : ZMod (p ^ j))) =
        (reduceResidue p hjn ∘ E₀) ∘ M.pull g := by
      funext ω
      exact reduce_sub_add hjn (E₀ (M.pull g ω)) (S (T ω))
    rw [heq, ← hy g _ (M.uniform_reduce hjn hE₀), M.act_isometry]
    exact h₀

-- Project 11 · P.M43721 · lines 80–95
/-- Divisible shifts move the scaled point by at most `2 * ρ * e`. -/
theorem divisible_shift_bound (ρ : ℝ≥0)
    (hX : M.uniform X) (hjn : j ≤ n) (hJ : 16 ≤ J)
    (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ (Q : ℝ))
    (hy : M.Equivariant y)
    (happrox : M.Approximates X a hjn y J e) :
    M.DivisibleShiftBound X (ρ • a) p j m (2 * (ρ : ℝ) * e) := by
  intro A T S hT hS
  obtain ⟨g, hg, E, _, _, h₁, h₂⟩ :=
    M.exists_shifted_residue (S := S) hX hT
      (fun ω => (hS ω).1) hjn hJ hm hQ hy happrox
  refine ⟨g, hg, ?_⟩
  have heq :
      (fun ω => reduceResidue p hjn (E ω) +
        (S (T ω) : ZMod (p ^ j))) =
      reduceResidue p hjn ∘ E := by
    funext ω
    exact add_divisible_shift (reduceResidue p hjn (E ω))
      (S (T ω)) (hS ω).2
  rw [heq] at h₂
  rw [M.act_scale, M.dist_scale]
  have hrev : dist (y (reduceResidue p hjn ∘ E)) a ≤ e := by
    rw [dist_comm]
    exact h₁
  have hdist : dist (M.act g a) a ≤ e + e :=
    (dist_triangle (M.act g a) (y (reduceResidue p hjn ∘ E)) a).trans
      (add_le_add h₂ hrev)
  calc
    (ρ : ℝ) * dist (M.act g a) a ≤ (ρ : ℝ) * (e + e) :=
      mul_le_mul_of_nonneg_left hdist ρ.2
    _ = 2 * (ρ : ℝ) * e := by ring

-- Project 11 · P.M43721 · lines 97–119
/-- Transfer the box comparison estimate through a bounded integer shift. -/
theorem shifted_box_bound (ρ : ℝ≥0)
    (hX : M.uniform X) (hjn : j ≤ n) (hJ : 16 ≤ J)
    (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ (Q : ℝ))
    (hy : M.Equivariant y)
    (happrox : M.Approximates X a hjn y J e)
    {q : (Ω → ZMod (p ^ j)) → F} {b : ℝ}
    (hq : M.BoxComparison b y q) :
    M.ShiftBoxBound X (ρ • a) (fun E => ρ • q E)
      m ((ρ : ℝ) * (b + 2 * e)) := by
  intro A T S hT hS hB
  obtain ⟨g, hg, E, hE, hET, h₁, h₂⟩ :=
    M.exists_shifted_residue (S := S) hX hT hS hjn hJ hm hQ hy happrox
  refine ⟨g, hg, ?_⟩
  let D := reduceResidue p hjn ∘ E
  let B : Ω → ZMod (p ^ j) := fun ω => (S (T ω) : ZMod (p ^ j))
  have hD : M.uniform D := M.uniform_reduce hjn hE
  have hind : M.independent D B := by
    exact M.independent_map hET (reduceResidue p hjn)
      (fun t => (S t : ZMod (p ^ j)))
  have hle := hq D B (M.uniform_pair hD hB hind)
  change dist (M.box (M.act g (ρ • a)) (ρ • q B))
    (M.box (ρ • a) (ρ • q B)) ≤ (ρ : ℝ) * (b + 2 * e)
  rw [M.act_scale, M.box_scale, M.box_scale, M.dist_scale]
  apply mul_le_mul_of_nonneg_left _ ρ.2
  have hrev : dist (y D) a ≤ e := by
    rw [dist_comm]
    exact h₁
  calc
    dist (M.box (M.act g a) (q B)) (M.box a (q B)) ≤
        dist (M.box (M.act g a) (q B))
          (M.box (y (fun ω => D ω + B ω)) (q B)) +
        dist (M.box (y (fun ω => D ω + B ω)) (q B))
          (M.box (y D) (q B)) +
        dist (M.box (y D) (q B)) (M.box a (q B)) :=
      dist_triangle4 _ _ _ _
    _ ≤ e + b + e :=
      add_le_add
        (add_le_add ((M.box_dist_first _ _ _).trans h₂) hle)
        ((M.box_dist_first _ _ _).trans hrev)
    _ = b + 2 * e := by ring

-- Project 11 · P.M43721 · lines 121–141
/-- Fix the original variable while making the coupled residue and the
original variable jointly independent of the test variable. -/
theorem exists_jointly_independent_residue
    (hext : M.IndependentExtension)
    (hX : M.uniform X) (hJ : 16 ≤ J)
    (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ (Q : ℝ))
    {A : Type} {Z : Ω → A} (hZX : M.independent Z X) :
    ∃ E₀ : Ω → ZMod (p ^ n), M.uniform E₀ ∧
      M.independent Z (fun ω => (E₀ ω, X ω)) ∧
      M.prob (fun ω => E₀ ω ≠ ((X ω).val : ZMod (p ^ n))) ≤
        J⁻¹ ^ 5 := by
  have hXZ := M.independent_symm hZX
  obtain ⟨E₁, hE₁, _, herr⟩ :=
    M.exists_independent_residue hX hXZ (by linarith) hm hQ
  obtain ⟨g, hgX, hind⟩ := hext hXZ hE₁
  let E₀ := E₁ ∘ M.pull g
  refine ⟨E₀, M.uniform_pull hE₁ g, M.independent_symm hind, ?_⟩
  have hpull := M.prob_pull g E₁ X
    (fun u x => u ≠ (x.val : ZMod (p ^ n))) hE₁ hX
  have heq :
      (fun ω => E₀ ω ≠ ((X ω).val : ZMod (p ^ n))) =
      (fun ω => E₁ (M.pull g ω) ≠
        ((X (M.pull g ω)).val : ZMod (p ^ n))) := by
    funext ω
    have hx : X (M.pull g ω) = X ω := congrFun hgX ω
    simp only [E₀, Function.comp_apply, hx]
  rw [heq]
  exact hpull.le.trans herr

-- Project 11 · P.M43721 · lines 142–177
/-- Reduction and addition preserve the required uniformity. The probability
of a disagreement is bounded by the entropy parameter. -/
theorem shifted_residue_comparison
    (hjn : j ≤ n) (hJ : 16 ≤ J)
    {E : Ω → ZMod (p ^ j)} {E₀ : Ω → ZMod (p ^ n)}
    (hE : M.uniform E) (hE₀ : M.uniform E₀)
    (hind : M.independent E (fun ω => (E₀ ω, X ω)))
    (herr : M.prob (fun ω =>
      E₀ ω ≠ ((X ω).val : ZMod (p ^ n))) ≤ J⁻¹ ^ 5) :
    M.uniform (fun ω => E ω + ((X ω).val : ZMod (p ^ j))) ∧
    M.uniform (fun ω => E ω + reduceResidue p hjn (E₀ ω)) ∧
    M.uniform (fun ω => (E ω, reduceResidue p hjn (E₀ ω))) ∧
    M.prob (fun ω =>
      E ω + ((X ω).val : ZMod (p ^ j)) ≠
        E ω + reduceResidue p hjn (E₀ ω)) ≤ 2 * J⁻¹ ^ 3 := by
  let D := reduceResidue p hjn ∘ E₀
  have hD : M.uniform D := M.uniform_reduce hjn hE₀
  have hED : M.independent E D := by
    have h := M.independent_map hind
      (fun u : ZMod (p ^ j) => u)
      (fun z : ZMod (p ^ n) × ZMod Q => reduceResidue p hjn z.1)
    change M.independent E D at h
    exact h
  have hfirst := M.uniform_shift hE hind
    (fun z => (z.2.val : ZMod (p ^ j)))
  have hsecond := M.uniform_shift hE hind
    (fun z => reduceResidue p hjn z.1)
  refine ⟨hfirst.1, hsecond.1, M.uniform_pair hE hD hED, ?_⟩
  refine (M.prob_mono ?_).trans
    (herr.trans (inv_pow_five_le_entropy_parameter hJ))
  intro ω hne heq
  apply hne
  rw [reduce_representative hjn (X ω) (E₀ ω) heq]

-- Project 11 · P.M43721 · lines 151–182
/-- The entropy estimate absorbs the residue mismatch into an error of one. -/
theorem entropy_distance_le_one {l : ℝ≥0}
    (hN : SizeBounds p n l J) (hjn : j ≤ n)
    {r : (Ω → ZMod (p ^ j)) → F}
    (hr : M.Equivariant r) (hdom : M.Dominated l r)
    {U V : Ω → ZMod (p ^ j)}
    (hU : M.uniform U) (hV : M.uniform V)
    (herr : M.prob (fun ω => U ω ≠ V ω) ≤ 2 * J⁻¹ ^ 3) :
    dist (r U) (r V) ≤ 1 := by
  have hJ := hN.lower
  have hJpos : 0 < J := by linarith
  have hτ : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have hhalf := entropy_parameter_le_half hJ
  have hcard := log_residue_card_le (p := p) hjn hN.log_bound
  have hF := M.entropy_continuity (l := l) (r := r)
    hτ hhalf hr hdom U V hU hV herr
  have hlog := mul_le_mul_of_nonneg_left hcard hτ
  have hsqrt :
      Real.sqrt (Real.binEntropy (2 * J⁻¹ ^ 3) +
        2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j)))) ≤
      Real.sqrt (Real.binEntropy (2 * J⁻¹ ^ 3) +
        2 * J⁻¹ ^ 3 * J) := by
    apply Real.sqrt_le_sqrt
    exact add_le_add le_rfl hlog
  have hmul := mul_le_mul_of_nonneg_left hsqrt
    (show 0 ≤ 4 * (l : ℝ) by positivity)
  have hl := hN.entropy_bound
  nlinarith

-- Project 11 · P.M43721 · lines 121–203
/-- Transfer a residue congruence through the scaled approximation.

The two endpoint errors contribute `2 * ρ * e`. The entropy comparison
contributes one. The independent box comparison contributes `c`. -/
theorem congruence_transfer
    (hext : M.IndependentExtension)
    {l ρ : ℝ≥0} (hN : SizeBounds p n l J)
    (hX : M.uniform X) (hjn : j ≤ n)
    (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ (Q : ℝ))
    (happrox : M.Approximates X a hjn y J e)
    {r : (Ω → ZMod (p ^ j)) → F} {c : ℝ}
    (hr : M.Equivariant r) (hdom : M.Dominated l r)
    (hc : M.BoxComparison c r (fun E => ρ • y E)) :
    M.CongruenceBound X (ρ • a) r
      (c + 2 * (ρ : ℝ) * e + 1) := by
  intro E hE hEX
  have hJ := hN.lower
  obtain ⟨E₀, hE₀, hind, herr⟩ :=
    M.exists_jointly_independent_residue hext hX hJ hm hQ hEX
  let D := reduceResidue p hjn ∘ E₀
  let U : Ω → ZMod (p ^ j) :=
    fun ω => E ω + ((X ω).val : ZMod (p ^ j))
  let V : Ω → ZMod (p ^ j) :=
    fun ω => E ω + D ω
  obtain ⟨hU, hV, hpair, hdiff⟩ :=
    M.shifted_residue_comparison hjn hJ hE hE₀ hind herr
  have hF : dist (r U) (r V) ≤ 1 :=
    M.entropy_distance_le_one hN hjn hr hdom hU hV hdiff
  have ha : dist (ρ • a) (ρ • y D) ≤ (ρ : ℝ) * e := by
    rw [M.dist_scale]
    exact mul_le_mul_of_nonneg_left
      (happrox E₀ hE₀
        (herr.trans (inv_pow_five_le_half_inv_pow_four hJ))) ρ.2
  have harev : dist (ρ • y D) (ρ • a) ≤ (ρ : ℝ) * e := by
    rw [dist_comm]
    exact ha
  have hcomp :
      dist (M.box (r V) (ρ • y D))
        (M.box (r E) (ρ • y D)) ≤ c :=
    hc E D hpair
  change dist (M.box (r U) (ρ • a)) (M.box (r E) (ρ • a)) ≤
    c + 2 * (ρ : ℝ) * e + 1
  calc
    dist (M.box (r U) (ρ • a)) (M.box (r E) (ρ • a)) ≤
        dist (M.box (r U) (ρ • a))
          (M.box (r U) (ρ • y D)) +
        dist (M.box (r U) (ρ • y D))
          (M.box (r V) (ρ • y D)) +
        dist (M.box (r V) (ρ • y D))
          (M.box (r E) (ρ • y D)) +
        dist (M.box (r E) (ρ • y D))
          (M.box (r E) (ρ • a)) := by
      have h₁ := dist_triangle4
        (M.box (r U) (ρ • a))
        (M.box (r U) (ρ • y D))
        (M.box (r V) (ρ • y D))
        (M.box (r E) (ρ • y D))
      have h₂ := dist_triangle
        (M.box (r U) (ρ • a))
        (M.box (r E) (ρ • y D))
        (M.box (r E) (ρ • a))
      linarith
    _ ≤ (ρ : ℝ) * e + 1 + c + (ρ : ℝ) * e :=
      add_le_add
        (add_le_add
          (add_le_add
            ((M.box_dist_second _ _ _).trans ha)
            ((M.box_dist_first _ _ _).trans hF))
          hcomp)
        ((M.box_dist_second _ _ _).trans harev)
    _ = c + 2 * (ρ : ℝ) * e + 1 := by ring

-- Project 11 · P.M43721 · lines 205–212
/-- The residue congruence step combines the divisible shift estimate,
the congruence transfer, and the bounded shift comparison. -/
theorem residue_congruence_step
    (hext : M.IndependentExtension)
    {l ρ : ℝ≥0} (hN : SizeBounds p n l J)
    (hjn : j ≤ n) (hX : M.uniform X)
    (hQ : m * J ^ 5 ≤ (Q : ℝ))
    (hy : M.Equivariant y)
    (hm : (p : ℝ) ^ n ≤ m)
    (happrox : M.Approximates X a hjn y J e) :
    M.DivisibleShiftBound X (ρ • a) p j m (2 * (ρ : ℝ) * e) ∧
    (∀ (r : (Ω → ZMod (p ^ j)) → F) (c : ℝ),
      M.Equivariant r → M.Dominated l r →
      M.BoxComparison c r (fun E => ρ • y E) →
      M.CongruenceBound X (ρ • a) r
        (c + 2 * (ρ : ℝ) * e + 1)) ∧
    (∀ (q : (Ω → ZMod (p ^ j)) → F) (b : ℝ),
      M.BoxComparison b y q →
      M.ShiftBoxBound X (ρ • a) (fun E => ρ • q E)
        m ((ρ : ℝ) * (b + 2 * e))) := by
  have hJ := hN.lower
  refine ⟨M.divisible_shift_bound ρ hX hjn hJ hm hQ hy happrox,
    ?_, ?_⟩
  · intro r c hr hdom hc
    exact M.congruence_transfer hext hN hX hjn hm hQ happrox hr hdom hc
  · intro q b hq
    exact M.shifted_box_bound ρ hX hjn hJ hm hQ hy happrox hq

end ResidueModel

end RationalAbcReading.Lifts.ResidueCongruence
