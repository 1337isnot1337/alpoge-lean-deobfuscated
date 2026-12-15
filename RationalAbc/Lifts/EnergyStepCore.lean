import RationalAbc.Lifts.MetricCone
import RationalAbc.Lifts.ConeAlgebra
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Box separation and energy descent for approximate fixed points

Reading edition of MIT Project 11.

* `P.M09101`, lines 14–34. Separate adjacent box names, choose boxes,
  refresh the last name, and prove dependence on a finite coordinate set.
* `P.M09101`, lines 41–60. Enlarge the state bounds and preserve the state
  when the initial indices agree.
* `P.M09101`, lines 63–113. Establish the numerical bounds and the
  bounded iteration principle.
* `P.M09101`, lines 115–254. Find an approximate fixed point by energy descent.
* `P.M46881`, lines 237–248 and 252–339. Control the energy loss from
  the radius estimate and the averaging estimate.

The arithmetic realization of a box, the local comparison estimates, and
the exceptional-set calculus enter through explicit parameters. The
separation, numerical estimates, energy descent, and termination arguments
are independent of those realizations.
-/

noncomputable section

namespace RationalAbcReading.Lifts

namespace EnergyStepCore

/-! ## Box names and finite coordinate dependence -/

/-- A name records a size offset and an independent coordinate index. -/
abbrev BoxName := ℕ × ℕ

-- Project 11 · P.M09101 · lines 14–17
/-- Encode a size at least two by its offset from two. -/
def boxName (q l : ℕ) : BoxName := (q - 2, l)

-- Project 11 · P.M09101 · lines 14–17
theorem boxName_ne_of_size_ne {q q' l l' : ℕ}
    (hq : 2 ≤ q) (hq' : 2 ≤ q') (hne : q ≠ q') :
    boxName q l ≠ boxName q' l' := by
  intro h
  have he := congrArg Prod.fst h
  simp only [boxName] at he
  omega

/-- A family of boxes with prescribed endpoint names. -/
structure BoxFamily where
  Carrier : Type*
  connects : Carrier → BoxName → BoxName → Prop
  exists_box : ∀ {q q' l l' : ℕ}, 2 ≤ q → 2 ≤ q' →
    boxName q l ≠ boxName q' l' →
    ∃ b : Carrier, connects b (boxName q l) (boxName q' l')

/-- A chain of boxes with an index at each coordinate. -/
structure BoxChain (D : BoxFamily) (n : ℕ) (q : ℕ → ℕ) where
  idx : ℕ → ℕ
  box : Fin n → D.Carrier
  connects : ∀ i : Fin n, D.connects (box i)
    (boxName (q i) (idx i))
    (boxName (q (i.val + 1)) (idx (i.val + 1)))

variable {D : BoxFamily} {n : ℕ} {q : ℕ → ℕ}

/-- The coordinate name at a given position of a chain. -/
def BoxChain.name (c : BoxChain D n q) (i : ℕ) : BoxName :=
  boxName (q i) (c.idx i)

-- Project 11 · P.M09101 · lines 19–22
/-- Choose a connecting box for each adjacent pair of indices. -/
def makeBoxChain (D : BoxFamily) (hq : ∀ i, 2 ≤ q i)
    (hsep : ∀ i < n, q i ≠ q (i + 1)) (idx : ℕ → ℕ) :
    BoxChain D n q where
  idx := idx
  box i := Classical.choose
    (D.exists_box (hq i) (hq (i.val + 1))
      (boxName_ne_of_size_ne (l := idx i) (l' := idx (i.val + 1))
        (hq i) (hq (i.val + 1)) (hsep i i.isLt)))
  connects i := Classical.choose_spec
    (D.exists_box (hq i) (hq (i.val + 1))
      (boxName_ne_of_size_ne (l := idx i) (l' := idx (i.val + 1))
        (hq i) (hq (i.val + 1)) (hsep i i.isLt)))

-- Project 11 · P.M09101 · lines 24–28
/-- A finite set of names leaves an unused index at every size. -/
theorem exists_fresh_boxName (q : ℕ) (I : Finset BoxName) :
    ∃ l : ℕ, boxName q l ∉ I := by
  classical
  have hbound : ∃ b : ℕ, ∀ a ∈ I, a.2 < b := by
    induction I using Finset.induction_on with
    | empty =>
        exact ⟨0, by simp⟩
    | @insert a I _ ih =>
        obtain ⟨b, hb⟩ := ih
        refine ⟨max (a.2 + 1) b, ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
        · exact lt_of_lt_of_le (hb x hx) (le_max_right _ _)
  obtain ⟨b, hb⟩ := hbound
  refine ⟨b, ?_⟩
  intro h
  exact (Nat.lt_irrefl b) (hb (boxName q b) h)

-- Project 11 · P.M09101 · lines 24–28
/-- Refresh the last index without changing the initial indices. -/
theorem refresh_boxChain (hq : ∀ i, 2 ≤ q i)
    (hsep : ∀ i < n, q i ≠ q (i + 1))
    (c : BoxChain D n q) (I : Finset BoxName) :
    ∃ c' : BoxChain D n q,
      (∀ i < n, c'.idx i = c.idx i) ∧ c'.name n ∉ I := by
  obtain ⟨l, hl⟩ := exists_fresh_boxName (q n) I
  refine ⟨makeBoxChain D hq hsep
    (fun i => if i < n then c.idx i else l), ?_, ?_⟩
  · intro i hi
    simp [makeBoxChain, hi]
  · simpa [BoxChain.name, makeBoxChain] using hl

/-- The initial coordinate names belong to the prescribed finite set. -/
def Supported (c : BoxChain D n q) (I : Finset BoxName) : Prop :=
  ∀ i < n, c.name i ∈ I

/-- Restrict an assignment to a finite set of coordinate names. -/
def restrictCoordinates {α : Type*} (I : Finset BoxName)
    (ω : BoxName → α) : (a : {a // a ∈ I}) → α :=
  fun a => ω a.1

/-- Read the initial coordinates of a box chain. -/
def BoxChain.coordinates {α : Type*} (c : BoxChain D n q)
    (ω : BoxName → α) : Fin n → α :=
  fun i => ω (c.name i)

-- Project 11 · P.M09101 · lines 30–34
theorem coordinates_eq_of_restriction_eq {α : Type*}
    {c : BoxChain D n q} {I : Finset BoxName}
    (h : Supported c I) {ω ω' : BoxName → α}
    (he : restrictCoordinates I ω = restrictCoordinates I ω') :
    c.coordinates ω = c.coordinates ω' := by
  funext i
  exact congrFun he ⟨c.name i, h i i.isLt⟩

-- Project 11 · P.M09101 · lines 45–55
theorem name_eq_of_idx_eq {c c' : BoxChain D n q}
    (hc : ∀ i < n, c'.idx i = c.idx i) {i : ℕ} (hi : i < n) :
    c'.name i = c.name i := by
  simp only [BoxChain.name, hc i hi]

-- Project 11 · P.M09101 · lines 45–55
theorem coordinates_eq_of_idx_eq {α : Type*}
    {c c' : BoxChain D n q}
    (hc : ∀ i < n, c'.idx i = c.idx i) (ω : BoxName → α) :
    c'.coordinates ω = c.coordinates ω := by
  funext i
  simp only [BoxChain.coordinates, name_eq_of_idx_eq hc i.isLt]

-- Project 11 · P.M09101 · lines 154–161
/-- Construct a supported chain with a fresh final coordinate. -/
theorem exists_initial_chain (D : BoxFamily) (hq : ∀ i, 2 ≤ q i)
    (hsep : ∀ i < n, q i ≠ q (i + 1)) :
    ∃ (c : BoxChain D n q) (I : Finset BoxName),
      Supported c I ∧ c.name n ∉ I := by
  classical
  let c₀ := makeBoxChain D hq hsep (fun _ => 0)
  let I := Finset.univ.image (fun i : Fin n => c₀.name i)
  obtain ⟨c, hc, hfresh⟩ := refresh_boxChain hq hsep c₀ I
  refine ⟨c, I, ?_, hfresh⟩
  intro i hi
  rw [name_eq_of_idx_eq hc hi]
  exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩

-- Project 11 · P.M09101 · lines 131–147
/-- The size gap implies separation of adjacent names. -/
theorem adjacent_sizes_ne {J : ℝ} (hJ : 1 ≤ J)
    (hq : ∀ i, 2 ≤ q i)
    (hgap : ∀ i < n,
      2 * (q (i + 1) : ℝ) * J ^ 45 ≤ (q i : ℝ)) :
    ∀ i < n, q i ≠ q (i + 1) := by
  intro i hi he
  have h := hgap i hi
  rw [he] at h
  have hq' : (2 : ℝ) ≤ q (i + 1) := by
    exact_mod_cast hq (i + 1)
  have hp : 1 ≤ J ^ 45 := one_le_pow₀ hJ
  nlinarith

/-! ## State bounds and exceptional sets -/

/-- Rules for enlarging an exceptional-set bound and taking a finite union. -/
structure ExceptionalControl (P : Type*) where
  Good : ℝ → (P → Prop) → Prop
  mono : ∀ {σ σ' : ℝ} {f g : P → Prop},
    Good σ f → σ ≤ σ' → (∀ p, f p → g p) → Good σ' g
  combine : ∀ {m : ℕ} {σ : ℝ} {f : Fin m → P → Prop},
    (∀ i, Good σ (f i)) →
    Good ((m : ℝ) * σ) (fun p => ∀ i, f i p)

/-- The information about a lift used by the descent argument.

The comparison predicate depends on the initial names only. This makes
the change of the terminal name independent of the local estimates.
-/
structure LiftModel (n : ℕ) (X U P E : Type*) where
  control : ExceptionalControl P
  rational : X → ℝ → ℝ → Prop
  rational_mono : ∀ {u R B R' B'},
    rational u R B → R ≤ R' → B ≤ B' → rational u R' B'
  fixed : U → Finset BoxName → Prop
  localError : X → U → P → ℝ
  admissible : Finset BoxName → E → Prop
  discrepancy : (Fin n → BoxName) → X → U → P → E → ℝ
  residual : X → U → P → Fin n → ℝ

variable {X U P E : Type*}

/-- The names used by the local comparison predicate. -/
def BoxChain.initialNames (c : BoxChain D n q) : Fin n → BoxName :=
  fun i => c.name i

-- Project 11 · P.M09101 · lines 41–55
/-- A lift state with rationality, support, invariance, and local bounds. -/
structure LiftState (M : LiftModel n X U P E)
    (c : BoxChain D n q) (I : Finset BoxName) (u : X) (uo : U)
    (R B σ e δ : ℝ) : Prop where
  rat : M.rational u R B
  mem : Supported c I
  fix : M.fixed uo I
  good : M.control.Good σ (fun p =>
    M.localError u uo p ≤ e ∧
    ∀ F, M.admissible I F →
      M.discrepancy c.initialNames u uo p F ≤ δ)

variable {M : LiftModel n X U P E}
variable {c c' : BoxChain D n q} {I : Finset BoxName}
variable {u : X} {uo : U} {R B σ e δ : ℝ}

-- Project 11 · P.M09101 · lines 41–43
theorem LiftState.mono (h : LiftState M c I u uo R B σ e δ)
    {R' B' σ' e' δ' : ℝ}
    (hR : R ≤ R') (hB : B ≤ B') (hσ : σ ≤ σ')
    (he : e ≤ e') (hδ : δ ≤ δ') :
    LiftState M c I u uo R' B' σ' e' δ' := by
  refine ⟨M.rational_mono h.rat hR hB, h.mem, h.fix, ?_⟩
  refine M.control.mono h.good hσ ?_
  intro p hp
  exact ⟨hp.1.trans he, fun F hF => (hp.2 F hF).trans hδ⟩

-- Project 11 · P.M09101 · lines 45–55
theorem LiftState.changeIndices (h : LiftState M c I u uo R B σ e δ)
    (hc : ∀ i < n, c'.idx i = c.idx i) :
    LiftState M c' I u uo R B σ e δ := by
  have hnames : c'.initialNames = c.initialNames := by
    funext i
    exact name_eq_of_idx_eq hc i.isLt
  refine ⟨h.rat, ?_, h.fix, ?_⟩
  · intro i hi
    rw [name_eq_of_idx_eq hc hi]
    exact h.mem i hi
  · rw [hnames]
    exact h.good

/-! ## Hadamard energy estimates -/

section Hadamard

variable [MetricSpace X] [HadamardSpace X]

-- Project 11 · P.M46881 · lines 237–248
/-- The CN inequality bounds the energy of a midpoint at any base point. -/
theorem midpoint_energy (x y o : X) :
    ∃ m : X,
      dist m o ^ 2 + dist x y ^ 2 / 4 ≤
        (dist x o ^ 2 + dist y o ^ 2) / 2 := by
  obtain ⟨m, hm⟩ := HadamardSpace.exists_midpoint x y
  refine ⟨m, ?_⟩
  have h := hm o
  rw [dist_comm o m, dist_comm o x, dist_comm o y] at h
  nlinarith

-- Project 11 · P.M46881 · lines 237–248
/-- Equal radial bounds give a quantitative decrease at a midpoint. -/
theorem midpoint_energy_of_radius {x y o : X} {r : ℝ}
    (hx : dist x o ≤ r) (hy : dist y o ≤ r) :
    ∃ m : X, dist m o ^ 2 ≤ r ^ 2 - dist x y ^ 2 / 4 := by
  obtain ⟨m, hm⟩ := midpoint_energy x y o
  refine ⟨m, ?_⟩
  have hx' := pow_le_pow_left₀ dist_nonneg hx 2
  have hy' := pow_le_pow_left₀ dist_nonneg hy 2
  nlinarith

end Hadamard

-- Project 11 · P.M46881 · lines 237–248
/-- Convert an averaging estimate into the energy bound for one lift step. -/
theorem energy_step {ν r Y energy Ψ l t k : ℝ}
    (hν : 0 ≤ ν) (hr₀ : 0 ≤ r) (hr : r ≤ ν + 2)
    (hu : ν ≤ 3 / 2 * l * t) (hk : l ≤ k)
    (hl : 10 ^ 6 ≤ l) (ht : 4 ≤ t)
    (hΨ : Ψ ≤ r ^ 2 - Y + 4 * r ^ 2 / k)
    (hY : energy ≤ Y) :
    energy ≤ ν ^ 2 - Ψ + 23 * l * t ^ 2 := by
  have hl₀ : 0 < l := by linarith
  have hr' : r ≤ 2 * l * t := by nlinarith
  have h₁ : 4 * r ^ 2 / k ≤ 4 * r ^ 2 / l :=
    div_le_div_of_nonneg_left (by positivity) hl₀ hk
  have h₂ : 4 * r ^ 2 / l ≤ 16 * l * t ^ 2 := by
    rw [div_le_iff₀ hl₀]
    nlinarith [pow_le_pow_left₀ hr₀ hr' 2]
  have h₃ : r ^ 2 ≤ ν ^ 2 + 4 * ν + 4 := by
    nlinarith [pow_le_pow_left₀ hr₀ hr 2]
  have h₄ : 4 * ν + 4 ≤ 7 * l * t ^ 2 := by
    have hlt : 4 * l ≤ l * t := by nlinarith
    have hlt' : 4 * (l * t) ≤ l * t ^ 2 := by
      nlinarith [mul_nonneg hl₀.le (show 0 ≤ (t - 4) * t by
        exact mul_nonneg (by linarith) (by linarith))]
    nlinarith
  nlinarith

-- Project 11 · P.M46881 · lines 237–248
-- Project 11 · P.M09101 · lines 235–246
/-- A defect above the threshold pays for half a threshold of energy. -/
theorem energy_drop {energy energy' Ψ η l t : ℝ}
    (hstep : energy' ≤ energy - Ψ + 23 * l * t ^ 2)
    (hthreshold : 46 * l * t ^ 2 ≤ η ^ 2)
    (hlarge : η ^ 2 < Ψ) :
    energy' + η ^ 2 / 2 ≤ energy := by
  nlinarith

/-! ## Numerical bounds for the iteration -/

-- Project 11 · P.M09101 · lines 63–104
theorem iteration_bounds {t l ε n k : ℝ}
    (ht : 100 ≤ t) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hscale : t ^ 6 ≤ ε ^ 3 * l)
    (hn₁ : 1 ≤ n) (hn : n ≤ t)
    (hk₀ : 0 ≤ k) (hk : 50 * ε ^ 2 * k ≤ t ^ 4) :
    4 * k ≤ l * t ^ 2 ∧
    l ^ 2 + k * l ^ 4 ≤ l ^ 5 ∧
    46 * l * t ^ 2 ≤ (ε * l / t) ^ 2 ∧
    10 * k + 7 ≤ ε * l / t ∧
    n * (2 * k * l⁻¹ ^ 3 + 2 * l⁻¹ ^ 3) ≤ ε ∧
    2 * k * l⁻¹ ^ 3 ≤ ε ∧
    l⁻¹ ≤ t / 20 := by
  have ht₀ : 0 < t := by linarith
  have ht₆ : (100 : ℝ) ^ 6 ≤ t ^ 6 :=
    pow_le_pow_left₀ (by norm_num) ht 6
  have hl : 0 < l := by
    by_contra h
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos
      (pow_pos hε 3).le (not_lt.mp h)
    nlinarith [pow_pos ht₀ 6]
  have hε₂ : ε ^ 3 * l ≤ ε ^ 2 * l := by
    have h := mul_le_mul_of_nonneg_right hε₁
      (show 0 ≤ ε ^ 2 * l by positivity)
    nlinarith
  have hεl : ε ^ 2 * l ≤ ε * l := by
    have h := mul_le_mul_of_nonneg_right hε₁
      (show 0 ≤ ε * l by positivity)
    nlinarith
  have hεl' : ε * l ≤ l := by nlinarith
  have hpower : t ^ 6 ≤ ε ^ 2 * l := hscale.trans hε₂
  have ht₂ : (100 : ℝ) ^ 2 ≤ t ^ 2 :=
    pow_le_pow_left₀ (by norm_num) ht 2
  have hkl : 50 * t ^ 2 * k ≤ l := by
    have hmul := mul_le_mul_of_nonneg_right hk (sq_nonneg t)
    have h : ε ^ 2 * (50 * t ^ 2 * k) ≤ ε ^ 2 * l := by
      nlinarith
    exact le_of_mul_le_mul_left h (by positivity)
  have hk' : 2 * k + 2 ≤ l := by
    nlinarith [mul_le_mul_of_nonneg_right ht₂ hk₀]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left ht₂ hl.le]
  · have hl₄ : 0 < l ^ 4 := by positivity
    have h₂₄ : l ^ 2 ≤ l ^ 4 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right hk' hl₄.le
    nlinarith
  · rw [div_pow, le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hpower hl.le
    have h₄₆ : 46 * t ^ 4 ≤ t ^ 6 := by
      nlinarith [mul_le_mul_of_nonneg_right ht₂ (pow_pos ht₀ 4).le]
    nlinarith [mul_le_mul_of_nonneg_right h₄₆ hl.le]
  · rw [le_div_iff₀ ht₀]
    have h₁ : ε ^ 2 * (10 * k * t) ≤ ε ^ 2 * (ε * l / 5) := by
      have hmul := mul_le_mul_of_nonneg_right hk ht₀.le
      have ht₅₆ : t ^ 5 ≤ t ^ 6 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    have h₂ := le_of_mul_le_mul_left h₁ (by positivity)
    have ht₅ : (100 : ℝ) ^ 5 ≤ t ^ 5 :=
      pow_le_pow_left₀ (by norm_num) ht 5
    have h₃ := mul_le_mul_of_nonneg_right ht₅ ht₀.le
    nlinarith
  · have heq :
        n * (2 * k * l⁻¹ ^ 3 + 2 * l⁻¹ ^ 3) =
          n * (2 * k + 2) / l ^ 3 := by
      rw [← add_mul, inv_pow, ← mul_assoc n, div_eq_mul_inv]
    rw [heq, div_le_iff₀ (by positivity)]
    have hnl : n * (2 * k + 2) ≤ t * l :=
      mul_le_mul hn hk' (by linarith) ht₀.le
    have ht₁₆ : t ≤ t ^ 6 :=
      le_self_pow₀ (by linarith) (by norm_num)
    have hl₁ : 1 ≤ l := by nlinarith
    have htel : t ≤ ε * l := by linarith
    have hll : l ≤ l ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hll
      (show 0 ≤ ε * l by positivity)
    nlinarith [mul_le_mul_of_nonneg_right htel hl.le]
  · have heq : 2 * k * l⁻¹ ^ 3 = 2 * k / l ^ 3 := by
      rw [inv_pow, div_eq_mul_inv]
    rw [heq, div_le_iff₀ (by positivity)]
    have hl₁ : 1 ≤ l := by nlinarith
    have hel : 1 ≤ ε * l := by nlinarith
    have hll : l ≤ l ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hel (sq_nonneg l)
    nlinarith
  · rw [inv_le_iff_one_le_mul₀ hl]
    nlinarith

-- Project 11 · P.M09101 · lines 106–113
/-- A bounded sequence of admissible stages must reach its goal. -/
theorem bounded_iteration {Stage : ℕ → Prop} {Goal : Prop}
    (N : ℕ) (h₀ : Stage 0) (hbound : ∀ k, Stage k → k ≤ N)
    (hstep : ∀ k, Stage k → Goal ∨ Stage (k + 1)) :
    Goal := by
  have key : ∀ m k, Stage k → N < k + m → Goal := by
    intro m
    induction m with
    | zero =>
        intro k hk hlt
        exact absurd (hbound k hk) (by omega)
    | succ m ih =>
        intro k hk hlt
        exact (hstep k hk).elim id
          (fun h => ih (k + 1) h (by omega))
  exact key (N + 1) 0 h₀ (by omega)

-- Project 11 · P.M09101 · lines 212–223
/-- The accumulated energy loss bounds the number of stages. -/
theorem iteration_count_bound {t l ε ν : ℝ} {k : ℕ}
    (ht : 0 < t) (hl : 0 < l)
    (henergy : ν ^ 2 + (k : ℝ) * ((ε * l / t) ^ 2 / 2) ≤
      (l * t / 10) ^ 2) :
    50 * ε ^ 2 * (k : ℝ) ≤ t ^ 4 := by
  have h₁ :
      (k : ℝ) * ((ε * l / t) ^ 2 / 2) * (100 * t ^ 2) ≤
        (l * t / 10) ^ 2 * (100 * t ^ 2) :=
    mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg ν]) (by positivity)
  have h₂ :
      (k : ℝ) * ((ε * l / t) ^ 2 / 2) * (100 * t ^ 2) =
        50 * ε ^ 2 * (k : ℝ) * l ^ 2 := by
    rw [div_pow]
    calc
      _ = 50 * (k : ℝ) * ((ε * l) ^ 2 / t ^ 2 * t ^ 2) := by ring
      _ = 50 * (k : ℝ) * (ε * l) ^ 2 := by
        rw [div_mul_cancel₀ _ (pow_ne_zero 2 ht.ne')]
      _ = 50 * ε ^ 2 * (k : ℝ) * l ^ 2 := by ring
  have h₃ : (l * t / 10) ^ 2 * (100 * t ^ 2) =
      t ^ 4 * l ^ 2 := by ring
  rw [h₂, h₃] at h₁
  exact le_of_mul_le_mul_right h₁ (pow_pos hl 2)

-- Project 11 · P.M09101 · lines 201–211
/-- An initial approximation and a radial scale give the initial energy. -/
theorem initial_energy_bound {t l a ν ν₀ : ℝ}
    (ht : 0 ≤ t) (hl : 0 ≤ l)
    (ha₀ : 0 ≤ a) (ha : a ≤ l)
    (hν₀ : 0 ≤ ν) (hν : ν ≤ ν₀ + l⁻¹)
    (hbase : ν₀ ≤ t / 20) (hinv : l⁻¹ ≤ t / 20) :
    (a * ν) ^ 2 ≤ (l * t / 10) ^ 2 := by
  have hsmall : ν ≤ t / 10 := by nlinarith
  have hmul : a * ν ≤ l * (t / 10) :=
    mul_le_mul ha hsmall hν₀ hl
  have hrad : a * ν ≤ l * t / 10 := by nlinarith
  exact pow_le_pow_left₀ (mul_nonneg ha₀ hν₀) hrad 2

/-! ## Approximate fixed points -/

section Iteration

variable [MetricSpace X] [Zero X]

-- Project 11 · P.M09101 · lines 57–60
/-- The state and energy invariant at stage `k`. -/
def IterationStage (D : BoxFamily) (q : ℕ → ℕ)
    (M : LiftModel n X U P E) (t l ε : ℝ) (k : ℕ) : Prop :=
  ∃ (c : BoxChain D n q) (I : Finset BoxName) (u : X) (uo : U),
    LiftState M c I u uo
      (l * t ^ 2 + 4 * (k : ℝ))
      (l ^ 2 + (k : ℝ) * l ^ 4)
      (2 * (k : ℝ) * l⁻¹ ^ 3)
      (1 + 5 * (k : ℝ))
      (2 * (k : ℝ)) ∧
    c.name n ∉ I ∧
    dist u 0 ^ 2 + (k : ℝ) * ((ε * l / t) ^ 2 / 2) ≤
      (l * t / 10) ^ 2

-- Project 11 · P.M09101 · lines 185–211
/-- The input from the initial box comparison. -/
def InitialLift (D : BoxFamily) (q : ℕ → ℕ)
    (M : LiftModel n X U P E) (t l : ℝ) : Prop :=
  ∀ (c : BoxChain D n q) (I : Finset BoxName),
    Supported c I → c.name n ∉ I →
    ∃ (u : X) (uo : U),
      LiftState M c I u uo (l * t ^ 2) (l ^ 2) 0 1 0 ∧
      dist u 0 ^ 2 ≤ (l * t / 10) ^ 2

-- Project 11 · P.M46881 · lines 237–248 and 252–339
-- Project 11 · P.M09101 · lines 224–246
/-- The local averaging and comparison data for one coordinate.

The three scalar parameters `r`, `Y`, and `m` retain the radius,
comparison energy, and averaging size from the energy estimate.
-/
def CoordinateStep (D : BoxFamily) (q : ℕ → ℕ)
    (M : LiftModel n X U P E) (t l : ℝ) : Prop :=
  ∀ (c : BoxChain D n q) (I : Finset BoxName) (u : X) (uo : U)
    (R B σ e δ : ℝ),
    LiftState M c I u uo R B σ e δ →
    R ≤ 2 * l * t ^ 2 →
    B ≤ l ^ 5 →
    dist u 0 ≤ 3 / 2 * l * t →
    c.name n ∉ I →
    ∀ i : Fin n, ∃ (Ψ : ℝ) (u' : X) (uo' : U) (r Y m : ℝ),
      LiftState M c (insert (c.name n) I) u' uo'
        (R + 4) (B + l ^ 4) (σ + 2 * l⁻¹ ^ 3) (e + 5) (δ + 2) ∧
      0 ≤ r ∧
      r ≤ dist u 0 + 2 ∧
      l ≤ m ∧
      Ψ ≤ r ^ 2 - Y + 4 * r ^ 2 / m ∧
      dist u' 0 ^ 2 ≤ Y ∧
      M.control.Good (σ + 2 * l⁻¹ ^ 3)
        (fun p => M.residual u uo p i ≤ Real.sqrt Ψ + 2 * e + 5)

-- Project 11 · P.M09101 · lines 247–253
/-- A supported lift with a fresh terminal name and small residuals. -/
def ApproximateFixedPoint (D : BoxFamily) (q : ℕ → ℕ)
    (M : LiftModel n X U P E) (t l ε : ℝ) : Prop :=
  ∃ (c : BoxChain D n q) (I : Finset BoxName) (u : X) (uo : U),
    LiftState M c I u uo (2 * l * t ^ 2) (l ^ 5) ε
      (ε * l / t) (ε * l / t) ∧
    c.name n ∉ I ∧
    M.control.Good ε
      (fun p => ∀ i : Fin n, M.residual u uo p i ≤ 2 * (ε * l / t))

-- Project 11 · P.M09101 · lines 154–161 and 185–211
theorem initial_iteration_stage {t l ε : ℝ}
    (hq : ∀ i, 2 ≤ q i)
    (hsep : ∀ i < n, q i ≠ q (i + 1))
    (hinit : InitialLift D q M t l) :
    IterationStage D q M t l ε 0 := by
  obtain ⟨c, I, hmem, hfresh⟩ := exists_initial_chain D hq hsep
  obtain ⟨u, uo, hs, henergy⟩ := hinit c I hmem hfresh
  refine ⟨c, I, u, uo, ?_, hfresh, ?_⟩
  · simpa using hs
  · simpa using henergy

-- Project 11 · P.M09101 · lines 212–223
theorem stage_count_bound {t l ε : ℝ} {k : ℕ}
    (ht : 0 < t) (hl : 0 < l)
    (h : IterationStage D q M t l ε k) :
    50 * ε ^ 2 * (k : ℝ) ≤ t ^ 4 := by
  obtain ⟨c, I, u, uo, _, _, henergy⟩ := h
  exact iteration_count_bound ht hl henergy

/-- The stage energy bound gives the radius required by the local step. -/
private theorem iteration_radius_bound {t l ε ν : ℝ} {k : ℕ}
    (ht : 0 < t) (hl : 0 < l) (hν : 0 ≤ ν)
    (henergy : ν ^ 2 + (k : ℝ) * ((ε * l / t) ^ 2 / 2) ≤
      (l * t / 10) ^ 2) :
    ν ≤ 3 / 2 * l * t := by
  have hnonneg : 0 ≤ (k : ℝ) * ((ε * l / t) ^ 2 / 2) := by
    positivity
  have hsq : ν ^ 2 ≤ (l * t / 10) ^ 2 :=
    (le_add_of_nonneg_right hnonneg).trans henergy
  have hlt : 0 < l * t := mul_pos hl ht
  have hrad : 0 ≤ l * t / 10 := by positivity
  have hdist : ν ≤ l * t / 10 := by
    nlinarith only [hsq, hν, hrad]
  linarith only [hdist, hlt]

/-- Add one energy decrease to the accumulated loss. -/
private theorem iteration_energy_succ {a b d C : ℝ} {k : ℕ}
    (hdrop : b + d ≤ a)
    (henergy : a + (k : ℝ) * d ≤ C) :
    b + ((k + 1 : ℕ) : ℝ) * d ≤ C := by
  rw [Nat.cast_add, Nat.cast_one]
  calc
    b + ((k : ℝ) + 1) * d =
        (b + d) + (k : ℝ) * d := by ring
    _ ≤ a + (k : ℝ) * d := add_le_add_left hdrop _
    _ ≤ C := henergy

/-- Rewrite the five updated state bounds at the next natural index. -/
private theorem iteration_state_succ {t l : ℝ} {k : ℕ}
    (hs : LiftState M c I u uo
      (l * t ^ 2 + 4 * (k : ℝ) + 4)
      (l ^ 2 + (k : ℝ) * l ^ 4 + l ^ 4)
      (2 * (k : ℝ) * l⁻¹ ^ 3 + 2 * l⁻¹ ^ 3)
      (1 + 5 * (k : ℝ) + 5)
      (2 * (k : ℝ) + 2)) :
    LiftState M c I u uo
      (l * t ^ 2 + 4 * ((k + 1 : ℕ) : ℝ))
      (l ^ 2 + ((k + 1 : ℕ) : ℝ) * l ^ 4)
      (2 * ((k + 1 : ℕ) : ℝ) * l⁻¹ ^ 3)
      (1 + 5 * ((k + 1 : ℕ) : ℝ))
      (2 * ((k + 1 : ℕ) : ℝ)) := by
  rw [Nat.cast_add, Nat.cast_one]
  refine hs.mono ?_ ?_ ?_ ?_ ?_
  all_goals
    apply le_of_eq
    ring

/-- A coordinate with a large defect establishes the next stage. -/
private theorem iteration_stage_of_large_defect
    {t l ε Ψ r Y m : ℝ} {k : ℕ} {u' : X} {uo' : U}
    (ht : 4 ≤ t) (hl : 10 ^ 6 ≤ l)
    (hq : ∀ i, 2 ≤ q i)
    (hsep : ∀ i < n, q i ≠ q (i + 1))
    (hrad : dist u 0 ≤ 3 / 2 * l * t)
    (hthreshold : 46 * l * t ^ 2 ≤ (ε * l / t) ^ 2)
    (henergy : dist u 0 ^ 2 + (k : ℝ) * ((ε * l / t) ^ 2 / 2) ≤
      (l * t / 10) ^ 2)
    (hs : LiftState M c (insert (c.name n) I) u' uo'
      (l * t ^ 2 + 4 * (k : ℝ) + 4)
      (l ^ 2 + (k : ℝ) * l ^ 4 + l ^ 4)
      (2 * (k : ℝ) * l⁻¹ ^ 3 + 2 * l⁻¹ ^ 3)
      (1 + 5 * (k : ℝ) + 5)
      (2 * (k : ℝ) + 2))
    (hr₀ : 0 ≤ r)
    (hr : r ≤ dist u 0 + 2)
    (hm : l ≤ m)
    (havg : Ψ ≤ r ^ 2 - Y + 4 * r ^ 2 / m)
    (hY : dist u' 0 ^ 2 ≤ Y)
    (hlarge : (ε * l / t) ^ 2 < Ψ) :
    IterationStage D q M t l ε (k + 1) := by
  have hdecrease : dist u' 0 ^ 2 ≤
      dist u 0 ^ 2 - Ψ + 23 * l * t ^ 2 :=
    energy_step (dist_nonneg (x := u) (y := (0 : X)))
      hr₀ hr hrad hm hl ht havg hY
  have hdrop : dist u' 0 ^ 2 + (ε * l / t) ^ 2 / 2 ≤
      dist u 0 ^ 2 :=
    energy_drop hdecrease hthreshold hlarge
  obtain ⟨c', hc', hfresh'⟩ :=
    refresh_boxChain hq hsep c (insert (c.name n) I)
  have hs' := iteration_state_succ (k := k) (t := t) (l := l) hs
  refine ⟨c', insert (c.name n) I, u', uo', ?_, hfresh', ?_⟩
  · exact LiftState.changeIndices (c' := c') hs' hc'
  · exact iteration_energy_succ (k := k) hdrop henergy

/-- A small defect gives the required scalar residual bound. -/
private theorem iteration_residual_bound {Ψ η a K : ℝ}
    (hη : 0 ≤ η)
    (hτ : 10 * K + 7 ≤ η)
    (hΨ : Ψ ≤ η ^ 2)
    (ha : a ≤ Real.sqrt Ψ + 2 * (1 + 5 * K) + 5) :
    a ≤ 2 * η := by
  have hsqrt : Real.sqrt Ψ ≤ η :=
    (Real.sqrt_le_sqrt hΨ).trans_eq (Real.sqrt_sq hη)
  linarith only [ha, hsqrt, hτ]

-- Project 11 · P.M09101 · lines 224–253
set_option maxHeartbeats 800000 in
/-- Either the current lift has small residuals or a coordinate lowers
the energy enough to establish the next stage. -/
theorem iteration_step {t l ε : ℝ} {k : ℕ}
    (ht : 100 ≤ t) (hl : 10 ^ 6 ≤ l)
    (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hscale : t ^ 6 ≤ ε ^ 3 * l)
    (hn₁ : (1 : ℝ) ≤ n) (hn : (n : ℝ) ≤ t)
    (hq : ∀ i, 2 ≤ q i)
    (hsep : ∀ i < n, q i ≠ q (i + 1))
    (hstep : CoordinateStep D q M t l)
    (hk : IterationStage D q M t l ε k) :
    ApproximateFixedPoint D q M t l ε ∨
      IterationStage D q M t l ε (k + 1) := by
  classical
  have ht₀ : 0 < t := by linarith only [ht]
  have hl₀ : 0 < l := by linarith only [hl]
  have ht₄ : 4 ≤ t := by linarith only [ht]
  have hk₀ : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hcount := stage_count_bound ht₀ hl₀ hk
  obtain ⟨hR, hB, hΨ, hτ, hσ, hσ', _⟩ :=
    iteration_bounds ht hε hε₁ hscale hn₁ hn hk₀ hcount
  obtain ⟨c, I, u, uo, hs, hfresh, henergy⟩ := hk
  have hrad : dist u 0 ≤ 3 / 2 * l * t :=
    iteration_radius_bound ht₀ hl₀
      (dist_nonneg (x := u) (y := (0 : X))) henergy
  have hR' : l * t ^ 2 + 4 * (k : ℝ) ≤ 2 * l * t ^ 2 := by
    linarith only [hR]
  have hη : 0 ≤ ε * l / t := by positivity
  have he : 1 + 5 * (k : ℝ) ≤ ε * l / t := by
    linarith only [hτ, hk₀]
  have hδ : 2 * (k : ℝ) ≤ ε * l / t := by
    linarith only [hτ, hk₀]
  have hlocal := hstep c I u uo
    (l * t ^ 2 + 4 * (k : ℝ))
    (l ^ 2 + (k : ℝ) * l ^ 4)
    (2 * (k : ℝ) * l⁻¹ ^ 3)
    (1 + 5 * (k : ℝ))
    (2 * (k : ℝ))
    hs hR' hB hrad hfresh
  by_cases hnext : IterationStage D q M t l ε (k + 1)
  · exact Or.inr hnext
  · left
    have hsmall :
        ∀ i : Fin n,
          M.control.Good (2 * (k : ℝ) * l⁻¹ ^ 3 + 2 * l⁻¹ ^ 3)
            (fun p => M.residual u uo p i ≤ 2 * (ε * l / t)) := by
      intro i
      obtain ⟨Ψ, u', uo', r, Y, m, hs', hr₀, hr, hm, havg, hY, hper⟩ :=
        hlocal i
      have hΨ' : Ψ ≤ (ε * l / t) ^ 2 := by
        apply le_of_not_gt
        intro hlarge
        apply hnext
        exact iteration_stage_of_large_defect
          (M := M) (c := c) (I := I) (u := u)
          (u' := u') (uo' := uo') (k := k)
          (t := t) (l := l) (ε := ε)
          (Ψ := Ψ) (r := r) (Y := Y) (m := m)
          ht₄ hl hq hsep hrad hΨ henergy hs'
          hr₀ hr hm havg hY hlarge
      refine M.control.mono hper le_rfl ?_
      intro p hp
      exact iteration_residual_bound hη hτ hΨ' hp
    refine ⟨c, I, u, uo, ?_, hfresh, ?_⟩
    · exact hs.mono hR' hB hσ' he hδ
    · have hcombined :
          M.control.Good
            ((n : ℝ) * (2 * (k : ℝ) * l⁻¹ ^ 3 + 2 * l⁻¹ ^ 3))
            (fun p => ∀ i : Fin n,
              M.residual u uo p i ≤ 2 * (ε * l / t)) :=
        M.control.combine
          (m := n)
          (σ := 2 * (k : ℝ) * l⁻¹ ^ 3 + 2 * l⁻¹ ^ 3)
          (f := fun (i : Fin n) (p : P) =>
            M.residual u uo p i ≤ 2 * (ε * l / t))
          hsmall
      exact M.control.mono hcombined hσ (fun _ hp => hp)

-- Project 11 · P.M09101 · lines 115–254
/-- Find an approximate fixed point by bounded energy descent.

The size gap supplies the adjacent separation. Each unsuccessful stage
reduces the available energy by at least `(ε * l / t) ^ 2 / 2`.
-/
theorem find_approximate_fixed_point {t l ε J : ℝ}
    (ht : 100 ≤ t) (hl : 10 ^ 6 ≤ l)
    (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hscale : t ^ 6 ≤ ε ^ 3 * l)
    (hn₁ : 1 ≤ n) (hn : (n : ℝ) ≤ t)
    (hJ : 1 ≤ J)
    (hq : ∀ i, 2 ≤ q i)
    (hgap : ∀ i < n,
      2 * (q (i + 1) : ℝ) * J ^ 45 ≤ (q i : ℝ))
    (hinit : InitialLift D q M t l)
    (hstep : CoordinateStep D q M t l) :
    ApproximateFixedPoint D q M t l ε := by
  have ht₀ : 0 < t := by linarith
  have hl₀ : 0 < l := by linarith
  have hn₁' : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hsep := adjacent_sizes_ne hJ hq hgap
  have hstart : IterationStage D q M t l ε 0 :=
    initial_iteration_stage hq hsep hinit
  refine bounded_iteration
    (Stage := IterationStage D q M t l ε)
    ⌊t ^ 4 / (50 * ε ^ 2)⌋₊ hstart ?_ ?_
  · intro k hk
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [stage_count_bound ht₀ hl₀ hk]
  · intro k hk
    exact iteration_step ht hl hε hε₁ hscale hn₁' hn
      hq hsep hstep hk

end Iteration

end EnergyStepCore

end RationalAbcReading.Lifts
