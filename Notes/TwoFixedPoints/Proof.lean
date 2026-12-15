import P.Consequences.O.OrbitDefectCounting

open MulAction

namespace TwoFixedPoints

/-- The five possible lists of short orbit sizes in a group of order `n > 1`. -/
def Table (n : ℕ) (sizes : Multiset ℕ) : Prop :=
  sizes = {1, 1} ∨ (∃ k, 2 ≤ k ∧ n = 2 * k ∧ sizes = {k, k, 2}) ∨
    (n = 12 ∧ sizes = {6, 4, 4}) ∨ (n = 24 ∧ sizes = {12, 8, 6}) ∨
    (n = 60 ∧ sizes = {30, 20, 12})

-- Project 04 · P.M24624 · lines 20–39 · adapted
-- Three orbits of sizes `a ≥ b ≥ c` with stabilizers of orders `k`, `l` and `m`.
theorem three_orbits {n a b c k l m : ℕ} (hk : a * k = n) (hl : b * l = n) (hm : c * m = n)
    (k2 : 2 ≤ k) (l2 : 2 ≤ l) (m2 : 2 ≤ m) (ab : b ≤ a) (bc : c ≤ b)
    (sum : a + b + c = n + 2) : Table n {a, b, c} := by
  obtain rfl : k = 2 := by
    by_contra
    have : a * 3 ≤ n := hk ▸ Nat.mul_le_mul_left a (by omega)
    omega
  have l3 : l ≤ 3 := by
    by_contra
    have : b * 4 ≤ n := hl ▸ Nat.mul_le_mul_left b (by omega)
    omega
  interval_cases l
  · obtain ⟨rfl, rfl⟩ : b = a ∧ c = 2 := by omega
    exact Or.inr (Or.inl ⟨b, bc, by omega, rfl⟩)
  · have m5 : m ≤ 5 := by
      by_contra
      have : c * 6 ≤ n := hm ▸ Nat.mul_le_mul_left c (by omega)
      omega
    interval_cases m
    · omega
    · obtain ⟨rfl, rfl, rfl, rfl⟩ : n = 12 ∧ a = 6 ∧ b = 4 ∧ c = 4 := by omega
      simp [Table]
    · obtain ⟨rfl, rfl, rfl, rfl⟩ : n = 24 ∧ a = 12 ∧ b = 8 ∧ c = 6 := by omega
      simp [Table]
    · obtain ⟨rfl, rfl, rfl, rfl⟩ : n = 60 ∧ a = 30 ∧ b = 20 ∧ c = 12 := by omega
      simp [Table]

-- Project 04 · P.M24624 · lines 41–87 · adapted
-- Sorting the sizes leaves one case for each number of short orbits.
theorem orbit_sizes {n : ℕ} (hn : 1 < n) {sizes : Multiset ℕ}
    (proper : ∀ d ∈ sizes, d ∣ n ∧ d < n)
    (sum : (sizes.map (n - ·)).sum = 2 * (n - 1)) : Table n sizes := by
  have cofactor : ∀ d ∈ sizes, ∃ k, d * k = n ∧ 2 ≤ k ∧ 1 ≤ d ∧ 2 * d ≤ n := by
    intro d hd
    obtain ⟨⟨k, rfl⟩, less⟩ := proper d hd
    have k2 : 2 ≤ k := by
      by_contra
      interval_cases k <;> omega
    exact ⟨k, rfl, k2, Nat.pos_of_ne_zero (by rintro rfl; simp at less), by nlinarith⟩
  have sorted := sizes.pairwise_sort (· ≥ ·)
  have eq := sizes.sort_eq (· ≥ ·)
  generalize sizes.sort (· ≥ ·) = list at sorted eq
  subst eq
  rcases list with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  · simp at sum
    omega
  · obtain ⟨-, -, -, ha, -⟩ := cofactor a (by simp)
    simp at sum
    omega
  · obtain ⟨-, -, -, ha, ha'⟩ := cofactor a (by simp)
    obtain ⟨-, -, -, hb, hb'⟩ := cofactor b (by simp)
    simp at sum
    obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 1 := by omega
    exact Or.inl rfl
  · obtain ⟨k, hk, k2, -, ha⟩ := cofactor a (by simp)
    obtain ⟨l, hl, l2, -, hb⟩ := cofactor b (by simp)
    obtain ⟨m, hm, m2, -, hc⟩ := cofactor c (by simp)
    simp at sum sorted
    exact three_orbits hk hl hm k2 l2 m2 sorted.1.1 sorted.2 (by omega)
  · obtain ⟨-, -, -, -, ha⟩ := cofactor a (by simp)
    obtain ⟨-, -, -, -, hb⟩ := cofactor b (by simp)
    obtain ⟨-, -, -, -, hc⟩ := cofactor c (by simp)
    obtain ⟨-, -, -, -, hd⟩ := cofactor d (by simp)
    simp at sum
    omega

variable (H X : Type*) [Group H] [Finite H] [MulAction H X] [Finite X]

/-- The sizes of the orbits with fewer than `|H|` elements, counted with multiplicity. -/
noncomputable def shortOrbits : Multiset ℕ :=
  open Classical in
  letI := Fintype.ofFinite (orbitRel.Quotient H X)
  (Finset.univ.filter fun ω : orbitRel.Quotient H X => Nat.card ω.orbit < Nat.card H).val.map
    fun ω => Nat.card ω.orbit

variable {H X}

omit [Finite H] [Finite X] in
theorem card_orbit_mul_card_stabilizer (x : X) :
    Nat.card (orbit H x) * Nat.card (stabilizer H x) = Nat.card H := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (orbitProdStabilizerEquivGroup H x)

omit [Finite H] in
theorem mem_shortOrbits {d : ℕ} :
    d ∈ shortOrbits H X ↔ ∃ x : X, Nat.card (orbit H x) = d ∧ d < Nat.card H := by
  simp only [shortOrbits, Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨ω, less, rfl⟩
    obtain ⟨x, rfl⟩ := Quotient.mk''_surjective ω
    exact ⟨x, rfl, less⟩
  · rintro ⟨x, rfl, less⟩
    exact ⟨Quotient.mk'' x, less, rfl⟩

-- Project 04 · P.M98092 · lines 50–71 · adapted
theorem table [Nontrivial H] (two : ∀ h : H, h ≠ 1 → {x : X | h • x = x}.ncard = 2) :
    Table (Nat.card H) (shortOrbits H X) := by
  classical
  refine orbit_sizes Finite.one_lt_card (fun d hd => ?_) ?_
  · obtain ⟨x, rfl, less⟩ := mem_shortOrbits.mp hd
    exact ⟨Dvd.intro _ (card_orbit_mul_card_stabilizer x), less⟩
  · let _ := Fintype.ofFinite (orbitRel.Quotient H X)
    rw [← ArithmeticResults.orbit_defect_sum_of_two_fixed_points two,
      finsum_eq_sum_of_fintype, shortOrbits, Multiset.map_map]
    refine Finset.sum_filter_of_ne fun ω _ h => ?_
    change Nat.card H - Nat.card ω.orbit ≠ 0 at h
    omega

-- Project 04 · P.M98092 · lines 109–129 · adapted
omit [Finite X] in
theorem stabilizer_nontrivial {h : H} (hh : h ≠ 1) {x : X} (fixed : h • x = x) :
    2 ≤ Nat.card (stabilizer H x) :=
  have : Nontrivial (stabilizer H x) := ⟨⟨h, fixed⟩, 1, fun e => hh (congrArg Subtype.val e)⟩
  Finite.one_lt_card

theorem short_of_fixed {h : H} (hh : h ≠ 1) {x : X} (fixed : h • x = x) :
    Nat.card (orbit H x) ∈ shortOrbits H X := by
  refine mem_shortOrbits.mpr ⟨x, rfl, ?_⟩
  have pos : 0 < Nat.card (orbit H x) := Nat.card_pos_iff.mpr ⟨⟨⟨x, mem_orbit_self x⟩⟩, inferInstance⟩
  have := stabilizer_nontrivial hh fixed
  have := card_orbit_mul_card_stabilizer (H := H) x
  nlinarith

-- The order of the stabilizer of a fixed point is an exponent of `h`.
theorem exists_pow_eq_one (two : ∀ h : H, h ≠ 1 → {x : X | h • x = x}.ncard = 2) {h : H}
    (hh : h ≠ 1) : ∃ d ∈ shortOrbits H X, ∃ e, d * e = Nat.card H ∧ h ^ e = 1 := by
  obtain ⟨x, fixed⟩ := Set.nonempty_of_ncard_ne_zero (by rw [two h hh]; decide)
  refine ⟨_, short_of_fixed hh fixed, _, card_orbit_mul_card_stabilizer x, ?_⟩
  exact congrArg Subtype.val (pow_card_eq_one' (G := stabilizer H x) (x := ⟨h, fixed⟩))

-- In the last row of the table the three stabilizers have orders 2, 3 and 5.
theorem exponents_of_sixty (two : ∀ h : H, h ≠ 1 → {x : X | h • x = x}.ncard = 2)
    (order : Nat.card H = 60) (sizes : shortOrbits H X = {30, 20, 12}) (h : H) :
    h ^ 2 = 1 ∨ h ^ 3 = 1 ∨ h ^ 5 = 1 := by
  by_cases hh : h = 1
  · simp [hh]
  obtain ⟨d, hd, e, product, power⟩ := exists_pow_eq_one two hh
  simp only [sizes, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hd
  rw [order] at product
  obtain rfl | rfl | rfl : e = 2 ∨ e = 3 ∨ e = 5 := by
    rcases hd with rfl | rfl | rfl <;> omega
  all_goals simp [power]

-- Project 04 · P.M98092 · lines 74–91 · adapted
-- Two short orbits of size 1: the fixed points of any `h ≠ 1` are fixed by the whole group.
theorem fixed_pair [Nontrivial H] (two : ∀ h : H, h ≠ 1 → {x : X | h • x = x}.ncard = 2)
    (sizes : shortOrbits H X = {1, 1}) : ∃ x y : X, x ≠ y ∧ ∀ h : H, h • x = x ∧ h • y = y := by
  obtain ⟨g, hg⟩ := exists_ne (1 : H)
  have all : ∀ x : X, g • x = x → ∀ h : H, h • x = x := by
    intro x fixed h
    have one : Nat.card (orbit H x) = 1 := by simpa [sizes] using short_of_fixed hg fixed
    have := (Nat.card_eq_one_iff_unique.mp one).1
    exact congrArg Subtype.val (Subsingleton.elim (⟨h • x, mem_orbit x h⟩ : orbit H x)
      ⟨x, mem_orbit_self x⟩)
  obtain ⟨x, y, xy, pair⟩ := Set.ncard_eq_two.mp (two g hg)
  have mem : ∀ z ∈ ({x, y} : Set X), g • z = z := fun z hz => by rw [← pair] at hz; exact hz
  exact ⟨x, y, xy, fun h => ⟨all x (mem x (by simp)) h, all y (mem y (by simp)) h⟩⟩

-- Project 04 · P.M98092 · lines 30–42 · adapted
-- Project 04 · P.M98092 · lines 92–108 · adapted
-- An orbit of size 2: every element fixes or exchanges its points.
theorem exchanged_pair (short : 2 ∈ shortOrbits H X) : ∃ x y : X, x ≠ y ∧
    (∀ h : H, h • x = x ∧ h • y = y ∨ h • x = y ∧ h • y = x) ∧
      ∃ h : H, h ≠ 1 ∧ h • x = x ∧ h • y = y := by
  obtain ⟨z, size, less⟩ := mem_shortOrbits.mp short
  obtain ⟨x, y, xy, pair⟩ := Set.ncard_eq_two.mp ((Nat.card_coe_set_eq _).symm.trans size)
  have orbit_x : orbit H x = {x, y} :=
    (orbit_eq_iff.mpr (by rw [pair]; simp : x ∈ orbit H z)).trans pair
  have moves : ∀ h : H, h • x = x ∧ h • y = y ∨ h • x = y ∧ h • y = x := by
    intro h
    have hx : h • x ∈ ({x, y} : Set X) := orbit_x ▸ mem_orbit x h
    have hy : h • y ∈ ({x, y} : Set X) :=
      orbit_x ▸ mem_orbit_of_mem_orbit h (by rw [orbit_x]; simp)
    have ne : h • x ≠ h • y := (MulAction.injective h).ne xy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    grind
  have count := card_orbit_mul_card_stabilizer (H := H) x
  rw [orbit_x, ← pair, size] at count
  have : Nontrivial (stabilizer H x) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨⟨h, fixed⟩, hh⟩ := exists_ne (1 : stabilizer H x)
  have fixed : h • x = x := fixed
  refine ⟨x, y, xy, moves, h, fun e => hh (Subtype.ext e), fixed, ?_⟩
  exact (moves h).elim And.right fun swap => absurd (fixed.symm.trans swap.1) xy

end TwoFixedPoints
