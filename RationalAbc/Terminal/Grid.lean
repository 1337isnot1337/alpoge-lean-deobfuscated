import RationalAbc.FixedReduction
import RationalAbc.LocalEstimate.Congruence

/-!
# Comparing the tests at grid and stage vertices

Slot depths never exceed n. A congruence modulo p ^ n therefore
suffices for each slot. At a stage vertex, congruence with evaluation
of the grid polynomials uses the divisibility of the given relations.
At a grid vertex the same formulas hold as equalities.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.LocalEstimate RationalAbcReading.WeightedPoint
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary

attribute [local instance] slotDecidableEq

-- Project 11 · P.M97954 · lines 31–127 · adapted
section Coordinates
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ}

omit [Fintype ι] [Fintype κ] [Fintype φ] in
private theorem slotDepth_le (hn : 0 < n) (l : Slot ι κ φ s) : slotDepth ι κ φ n s l ≤ n := by
  rcases l with m | c | factor | copySlot | u <;> simp [slotDepth]
  omega

theorem factor_mem_active (i j : Fin s) (f : φ) :
    (.inr (.inr (.inl (j, f))) : Slot ι κ φ s) ∈ (activeSlots κ i : Finset
        (Slot ι κ φ s)) := by
  simp [activeSlots]

theorem activeSlots_mono {i j : Fin s} (h : j ≤ i) : (activeSlots κ j : Finset (Slot ι
    κ φ s)) ⊆ activeSlots κ i := by
  intro l hl
  rcases l with m | c | factor | ⟨j', m⟩ | u <;> simp [activeSlots] at hl ⊢
  exact hl.trans h

theorem baseSlots_subset (i : Fin s) : (baseSlots κ : Finset (Slot ι κ φ s)) ⊆
    activeSlots κ i := by
  intro l hl
  rcases l with m | c | factor | ⟨j', m⟩ | u
      <;> simp [activeSlots, baseSlots] at hl ⊢

-- Reindex the polynomial variables by Fin d for the grid extension theorem.
def gridPolynomials {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) :
    Slot ι κ φ s → MvPolynomial (Fin d) ℤ
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, f))) => rename e (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0

-- The same substitution before reindexing, evaluated at w.
private def gridCoordinates (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s) (w : ι → ℤ) :
    Slot ι κ φ s → ℤ
  | .inl m => w m
  | .inr (.inl c) => eval w (ρ c)
  | .inr (.inr (.inl (j, f))) => eval w (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then w m else 0
  | .inr (.inr (.inr (.inr _))) => 0

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem eval_gridPolynomials {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (w : ι → ℤ) (l : Slot ι κ φ s) :
    eval (fun a => w (e.symm a)) (gridPolynomials e ρ u i l) = gridCoordinates ρ u i w l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u' <;> simp only [gridPolynomials, gridCoordinates] <;> (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]

omit [Fintype κ] [Fintype φ] in
theorem expanded_grid_eq (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (fullGrid ι n s k + 1)) (l : Slot ι κ φ s) :
    expandedPoint (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l = gridCoordinates ρ u i
        (fun m => (g m : ℤ)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u' <;> rfl

-- The relation slots in a stage vertex are zero. They agree with
-- the evaluated relations modulo p ^ n by hypothesis.
omit [Fintype κ] [Fintype φ] in
theorem gridCoordinates_congr (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s)
    (hρ : ∀ c, (p : ℤ) ^ n ∣ eval z (ρ c)) (l : Slot ι κ φ s) :
    gridCoordinates ρ u i z l ≡ expandedPoint (s := s) (k := k) n z ρ u (.inr (.inl i)) l [ZMOD (p : ℤ) ^
            n] := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  · exact Int.ModEq.refl _
  · exact Int.modEq_zero_iff_dvd.2 (hρ c)
  · exact Int.ModEq.refl _
  · simp only [gridCoordinates, expandedPoint]
    split_ifs <;> exact Int.ModEq.refl _
  · exact Int.ModEq.refl _

-- Active slots from a previous stage retain their values.
theorem expanded_stage_eq (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    {i j : Fin s} (h : j ≤ i) (l : Slot ι κ φ s) (hl : l ∈ (activeSlots κ j :
        Finset (Slot ι κ φ s))) :
    expandedPoint (s := s) (k := k) n z ρ u (.inr (.inl j)) l = expandedPoint (s := s)
        (k := k) n z ρ u (.inr
        (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u'
  all_goals first
    | rfl
    | (simp [activeSlots] at hl; simp [expandedPoint, hl, hl.trans h])

theorem expanded_base_eq (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (l : Slot ι κ φ s) (hl : l ∈ (baseSlots κ : Finset
        (Slot ι κ φ s))) :
    expandedPoint (s := s) (k := k) n z ρ u (.inl ()) l = expandedPoint (s := s) (k := k) n z ρ u (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u' <;> simp [baseSlots] at hl <;> rfl

omit [Fintype κ] [Fintype φ] in
theorem representative_congr (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ}
    {y' : Vertex ι s (fullGrid ι n s k) → Slot ι κ φ s → ℤ} (hy :
        CongruentPoints p n y' (expandedPoint (s := s) (k := k) n z ρ u))
    {v w : Vertex ι s (fullGrid ι n s k)} {l : Slot ι κ φ s}
    (h : expandedPoint (s := s) (k := k) n z ρ u v l = expandedPoint (s := s) (k := k)
        n z ρ u w l) :
    y' v l ≡ y' w l [ZMOD (p : ℤ) ^ slotDepth ι κ φ n s l] :=
  ((hy v l).trans (by rw [h]; exact (hy w l).symm)).of_dvd (pow_dvd_pow _ (slotDepth_le hn l))

end Coordinates

-- Project 11 · P.M67705 · lines 39–57
section PointTests
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}

-- At a nonnegative threshold, test the zero derivative.
theorem eval_eq_zero_of_congr {y y' : ι → ℤ} {T : Finset ι} {x : ℝ} {F : WittCoordinatePolynomial (PrimeFieldClosure p) dep} (hx : 0 ≤ x)
    (hcongr : ∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l])
    (hF : F ∈ translatedWeightAbove dep (PrimeFieldClosure p) (integerWittPoint p (PrimeFieldClosure p) y) (indicatorWeight T) x) :
    evalWitt (PrimeFieldClosure p) dep (integerWittPoint p (PrimeFieldClosure p) y') F = 0 := by
  have h := mem_translatedWeightAbove_iff_vanish.1 (congruent_point_mono p dep y y' T T x hcongr subset_rfl hF) 0
      (by simpa [indexWeight] using hx)
  rwa [derivative_zero, Module.End.one_apply] at h

-- A single point is the empty-list case of the upper length axiom.
theorem length_point_le {N e : ℝ} {k : ℕ} {y : V → ι → ℤ} {len : LatticeExpression (Constraint ι V) → LatticeExpression (Constraint ι V) → ℝ}
    (hlen : LengthBounds p dep N e k y len) (hN : 0 ≤ N) {z w : V} {T T' : Finset ι} {a c : ℝ}
    (hT : T.Nonempty)
    (sub : T ⊆ T') (hc : a + 2 * e ≤ c) (hcongr : ∀ l ∈ T, y w l ≡ y z l [ZMOD (p : ℤ) ^ dep l]) :
    len (.atom (.atPoint z T' a)) (.atom (.atPoint w T c)) ≤ 1 / k :=
  hlen.upper z w [] T T' a c hT sub fun _ _ h =>
    eval_eq_zero_of_congr (mul_nonneg (by linarith) hN) hcongr (h w List.mem_cons_self)
end PointTests

-- Project 11 · P.M67705 · lines 71–162
variable [Parameters] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ}
  [Fact p.Prime]
  {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {N e : ℝ}
  {y' : Vertex ι s (fullGrid ι n s k) → Slot ι κ φ s → ℤ}
  {len : LatticeExpression (Constraint (Slot ι κ φ s) (Vertex ι s (fullGrid ι n s k))) →
      LatticeExpression (Constraint (Slot ι κ φ s) (Vertex ι s (fullGrid ι n s k))) → ℝ}

-- The excess threshold pays for interpolation over the chosen grid.
theorem length_grid_le (span : ChosenGridExtension) (hL : LocalBounds ι κ φ n s k) (hk : 1 ≤ k) (hn : 0 < n)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c))
    (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k)
    (hp : Parameters.sz k < p) (hN : 0 < N) (hy : CongruentPoints p n y'
        (expandedPoint (s := s) (k := k) n z ρ u)) (he : 0 ≤ e)
    (hlen : LengthBounds p (slotDepth ι κ φ n s) N e (Parameters.sz k) y' len) (i : Fin s) {a : ℝ}
    (ha : a + 5 * e ≤ slack k s) :
    len (.atom (.atPoint (.inr (.inl i)) (activeSlots κ i) a)) (gridTest κ n i) ≤
        1 / (Parameters.sz k : ℕ) := by
  have hθ := hL.pos
  have hslack_le := slack_le_one (s := s) hk
  have dep : ∀ l, slotDepth ι κ φ n s l ≤ n := fun l => by unfold slotDepth; split <;> omega
  -- Write the grid test as one simultaneous test, with the zero vertex first.
  obtain ⟨ws, hws, mem⟩ : ∃ ws, (gridTest κ n i :
      LatticeExpression (Constraint (Slot ι κ φ s) (Vertex ι s (fullGrid ι n s k)))) =
      jointTest (.inr (.inr (i, fun _ => 0))) ws (activeSlots κ i) (2 * slack k s) ∧ ∀ g,
          .inr (.inr (i, embedGrid g)) ∈ ws := by
    classical
    refine ⟨(Finset.univ : Finset (ι → Fin (chosenGrid ι n s k + 1))).toList.map fun g =>
        .inr (.inr (i, embedGrid g)), ?_,
      fun g => List.mem_map.2 ⟨g, by simp, rfl⟩⟩
    unfold gridTest jointTest
    rw [List.map_map]
    rfl
  rw [hws]
  refine hlen.upper _ _ ws _ _ a _ ⟨_, extra_mem_active i⟩ subset_rfl fun q hq hind => ?_
  have hx : (1 + 3 * e) * slack k s ≤ 2 * slack k s - a - 2 * e := by nlinarith
  generalize 2 * slack k s - a - 2 * e = x at hx hind
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  -- gridOrder is the ceiling of k / slack, large enough for the degree budget.
  have hM : ((k : ℕ) : ℝ) * ((1 + 3 * e) * N) ≤ ((gridOrder k s : ℕ) : ℝ) * (x * N) := by
    have h0 : (k : ℝ) / slack k s ≤ gridOrder k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    calc (k : ℝ) * ((1 + 3 * e) * N) ≤ gridOrder k s * slack k s * ((1 + 3 * e) * N) :=
          mul_le_mul_of_nonneg_right h0 (by positivity)
      _ = gridOrder k s * ((1 + 3 * e) * slack k s * N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx hN.le) (Nat.cast_nonneg _)
  have hdegree : ∀ l, (gridPolynomials (Fintype.equivFin ι) ρ u i l).totalDegree ≤ k := by
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
    · simp only [gridPolynomials, totalDegree_X]; exact hk
    · exact (totalDegree_rename_le _ _).trans (hρ c).1
    · exact (totalDegree_rename_le _ _).trans (hu j j.2 f)
    · simp only [gridPolynomials]
      split_ifs
      · rw [totalDegree_X]; exact hk
      · simp
    · simp [gridPolynomials]
  -- A point in the chosen grid indexes a genuine vertex in the full grid.
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ, (∀ a, 0 ≤ ω a ∧ ω a ≤
      Parameters.grid (Fintype.card ι) n (gridOrder k s)) →
      q ∈ translatedWeightAbove (slotDepth ι κ φ n s) (PrimeFieldClosure p) (integerWittPoint p (PrimeFieldClosure p) fun l =>
          eval ω (gridPolynomials (Fintype.equivFin ι) ρ u i l))
        (indicatorWeight (activeSlots κ i)) (0 + x * N) := by
    intro ω hω
    let g₀ : ι → Fin (chosenGrid ι n s k + 1) := fun m =>
      ⟨(ω (Fintype.equivFin ι m)).toNat, Nat.lt_succ_of_le (Int.toNat_le.2 (hω _).2)⟩
    let g : ι → Fin (fullGrid ι n s k + 1) := embedGrid g₀
    have hg : ∀ m, (g m : ℤ) = ω (Fintype.equivFin ι m) := fun m => Int.toNat_of_nonneg (hω _).1
    have hω_eq : ω = fun a => (g ((Fintype.equivFin ι).symm a) : ℤ) := by
      funext a
      rw [hg, Equiv.apply_symm_apply]
    have heval : ∀ l, eval ω (gridPolynomials (Fintype.equivFin ι) ρ u i l) =
        expandedPoint (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l := by
      intro l
      rw [expanded_grid_eq, hω_eq]
      exact eval_gridPolynomials (Fintype.equivFin ι) ρ u i (fun m => (g m : ℤ)) l
    rw [zero_add]
    refine congruent_point_mono p (slotDepth ι κ φ n s) (y' (.inr (.inr (i, g)))) _ (activeSlots κ i)
        (activeSlots κ i) (x * N)
        (fun l _ => ?_) subset_rfl
      (hind _ (List.mem_cons_of_mem _ (mem g₀)))
    show y' (.inr (.inr (i, g))) l ≡ eval ω (gridPolynomials (Fintype.equivFin ι) ρ u i l)
        [ZMOD (p : ℤ) ^ slotDepth ι κ φ n s l]
    rw [heval]
    exact (hy _ l).of_dvd (pow_dvd_pow _ (dep l))
  -- Extend to the original point. Only threshold zero is needed there.
  have key := span (Fintype.card ι) n (gridOrder k s) p (lt_trans hL.grid hp) (PrimeFieldClosure p)
      (Slot ι κ φ s)
      (slotDepth ι κ φ n s)
    (gridPolynomials (Fintype.equivFin ι) ρ u i) k (activeSlots κ i) ((1 + 3 * e) * N) (x * N) 0 q dep hdegree
        (mul_pos hx0 hN) hM
    (mem_weightAtMost_iff.2 fun a ha => (mem_weightBelow_iff.1 hq a ha).le) hgr (fun a => z ((Fintype.equivFin ι).symm a))
  refine eval_eq_zero_of_congr le_rfl (fun l _ => ?_) key
  show eval (fun a => z ((Fintype.equivFin ι).symm a)) (gridPolynomials (Fintype.equivFin ι) ρ u i l) ≡
    y' (.inr (.inl i)) l [ZMOD (p : ℤ) ^ slotDepth ι κ φ n s l]
  rw [eval_gridPolynomials]
  exact ((gridCoordinates_congr (k := k) z ρ u i (fun c => (hρ c).2) l).trans (hy _ l).symm).of_dvd
      (pow_dvd_pow _ (dep l))

end RationalAbcReading.Preliminary
