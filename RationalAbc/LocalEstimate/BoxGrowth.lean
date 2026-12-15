import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import RationalAbc.Weights.Coordinates

/-!
# Volume, lattice counts and a slow step for Witt degree boxes

Changing a simplex cutoff costs a boundary strip. On a rectangular
grid, half-open boxes bound the count between two rescaled volumes.
For Witt multi-indices one can also choose a box whose enlargement
by a prescribed vector costs a factor of at most 1 + η. This last
argument needs only a polynomial bound on the number of indices.

Reading edition of project 11, P.M89446.
-/

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.LocalEstimate

-- Project 11 · P.M31764 · lines 61–62
def cutSimplex {B : Type} [Fintype B] (τ : B → ℝ) (c N : ℝ) : Set (B → ℝ) :=
  {x | (∀ β, 0 ≤ x β) ∧ ∑ β, x β < N ∧ ∑ β, τ β * x β ≤ c}

def simplex (B : Type) [Fintype B] (N : ℝ) : Set (B → ℝ) := cutSimplex 0 0 N

-- Project 11 · P.M31764 · lines 83–83
abbrev gridDepth {B : Type} (j : B → ℕ) : B → ℕ := fun β => j β + 1

variable {B : Type} [Fintype B]

-- Project 11 · P.M89446 · lines 15–33
-- Bound the nonnegative coordinates using the sum cutoff. The
-- resulting compact box gives finiteness of the volume.
theorem measurableSet_cutSimplex (τ : B → ℝ) (c N : ℝ) : MeasurableSet (cutSimplex τ c N) := by
  have h₁ : MeasurableSet {x : B → ℝ | ∀ β, 0 ≤ x β} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun β => measurableSet_le measurable_const (measurable_pi_apply β)
  have h₂ : MeasurableSet {x : B → ℝ | ∑ β, x β < N} := measurableSet_lt (by fun_prop) measurable_const
  have h₃ : MeasurableSet {x : B → ℝ | ∑ β, τ β * x β ≤ c} := measurableSet_le (by fun_prop) measurable_const
  exact h₁.inter (h₂.inter h₃)

theorem cutSimplex_coord_bounds (τ : B → ℝ) (c N : ℝ) :
    ∀ x ∈ cutSimplex τ c N, ∀ β, 0 ≤ x β ∧ x β ≤ N := fun _ hx β =>
  ⟨hx.1 β, (Finset.single_le_sum (fun β _ => hx.1 β) (Finset.mem_univ β)).trans hx.2.1.le⟩

theorem volume_cutSimplex_ne_top (τ : B → ℝ) (c N : ℝ) : volume (cutSimplex τ c N) ≠ ⊤ := by
  have h : cutSimplex τ c N ⊆ Set.Icc 0 fun _ => N := fun x hx =>
    ⟨fun β => (cutSimplex_coord_bounds τ c N x hx β).1, fun β => (cutSimplex_coord_bounds τ c N x hx β).2⟩
  exact ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono h)

theorem volume_cutSimplex_mono {τ : B → ℝ} {c c' N N' : ℝ} (hc : c ≤ c') (hN : N ≤ N') :
    volume.real (cutSimplex τ c N) ≤ volume.real (cutSimplex τ c' N') :=
  measureReal_mono (fun _ hx => ⟨hx.1, hx.2.1.trans_le hN, hx.2.2.trans hc⟩) (volume_cutSimplex_ne_top τ c' N')

-- Project 11 · P.M89446 · lines 35–55
-- A cube of side N / card B lies inside the simplex. When B is
-- empty the product is empty and the volume is one.
theorem cube_le_volume_simplex {N : ℝ} (hN : 0 < N) :
    (N / Fintype.card B) ^ Fintype.card B ≤ volume.real (simplex B N) := by
  have hCube : volume.real (Set.univ.pi fun _ : B => Set.Ico (0 : ℝ) (N / Fintype.card B)) =
      (N / Fintype.card B) ^ Fintype.card B := by
    rw [measureReal_def, Real.volume_pi_Ico_toReal (a := fun _ => 0) fun _ => by positivity]
    simp only [sub_zero, Finset.prod_const, Finset.card_univ]
  rw [← hCube]
  refine measureReal_mono (fun x hx => ⟨fun β => (hx β trivial).1, ?_, by simp⟩) (volume_cutSimplex_ne_top _ _ _)
  rcases isEmpty_or_nonempty B with hB | hB
  · simpa using hN
  · have hb : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    calc ∑ β, x β < ∑ _β : B, N / Fintype.card B :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun β _ => (hx β trivial).2
      _ = N := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp

theorem volume_simplex_pos {N : ℝ} (hN : 0 < N) : 0 < volume.real (simplex B N) := by
  refine lt_of_lt_of_le ?_ (cube_le_volume_simplex hN)
  rcases Nat.eq_zero_or_pos (Fintype.card B) with h | h
  · simp [h]
  · positivity

-- Project 11 · P.M89446 · lines 57–92
-- Translate in one coordinate. What the translate misses is
-- contained in a strip of thickness t inside a box of side N′.
private theorem volume_cutSimplex_le_add_strip {τ : B → ℝ} {c c' N N' t : ℝ} (β : B) (ht : 0 ≤ t) (hN₀ : 0 ≤ N')
    (hc : c' ≤ c + τ β * t) (hN : N' ≤ N + t) :
    volume.real (cutSimplex τ c' N') ≤ volume.real (cutSimplex τ c N) + t * N' ^ (Fintype.card B - 1) := by
  classical
  let e : B → ℝ := Pi.single β (-t)
  let shifted : Set (B → ℝ) := (fun x => x + e) ⁻¹' cutSimplex τ c N
  let thin : Set (B → ℝ) := Set.Icc 0 (Function.update (fun _ => N') β t)
  have hTranslate : volume shifted = volume (cutSimplex τ c N) := measure_preimage_add_right _ _ _
  have hThin : volume.real thin = t * N' ^ (Fintype.card B - 1) := by
    have hle : (0 : B → ℝ) ≤ Function.update (fun _ => N') β t := le_update_iff.mpr ⟨ht, fun _ _ => hN₀⟩
    rw [measureReal_def, Real.volume_Icc_pi_toReal hle]
    simp [Finset.prod_update_of_mem (Finset.mem_univ β), Finset.card_sdiff]
  have hsub : cutSimplex τ c' N' ⊆ shifted ∪ thin := by
    intro x hx
    rcases le_total (x β) t with h | h
    · exact Or.inr ⟨hx.1, le_update_iff.mpr ⟨h, fun γ _ => (cutSimplex_coord_bounds τ c' N' x hx γ).2⟩⟩
    · refine Or.inl ⟨fun γ => ?_, ?_, ?_⟩
      · by_cases hγ : γ = β
        · subst hγ
          simpa [e] using h
        · simpa [e, hγ] using hx.1 γ
      · have h₁ : ∑ γ, (x + e) γ = ∑ γ, x γ - t := by
          simp [e, Finset.sum_add_distrib, sub_eq_add_neg]
        have := hx.2.1
        rw [h₁]
        linarith
      · have h₁ : ∑ γ, τ γ * (x + e) γ = ∑ γ, τ γ * x γ - τ β * t := by
          simp [e, mul_add, Finset.sum_add_distrib, sub_eq_add_neg, Pi.single_apply]
        have := hx.2.2
        rw [h₁]
        linarith
  have hfin : volume (shifted ∪ thin) ≠ ⊤ :=
    measure_union_ne_top (hTranslate ▸ volume_cutSimplex_ne_top τ c N) isCompact_Icc.measure_ne_top
  calc volume.real (cutSimplex τ c' N') ≤ volume.real (shifted ∪ thin) := measureReal_mono hsub hfin
    _ ≤ volume.real shifted + volume.real thin := measureReal_union_le _ _
    _ = _ := by rw [hThin, measureReal_def, hTranslate, measureReal_def]

-- Project 11 · P.M89446 · lines 94–110
-- Compare the strip with the inscribed cube. Write card B as
-- b + 1 so the remaining power of N has exponent b.
private theorem strip_le_volume_simplex [Nonempty B] {N s : ℝ} (hN : 0 < N) (hs : 0 ≤ s) (hsN : s ≤ N) :
    2 * s * (N + s) ^ (Fintype.card B - 1) ≤
      (2 * Fintype.card B) ^ Fintype.card B * (s / N) * volume.real (simplex B N) := by
  obtain ⟨b, hb⟩ : ∃ b, Fintype.card B = b + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  have hCube := cube_le_volume_simplex (B := B) hN
  have hb₀ : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc 2 * s * (N + s) ^ (Fintype.card B - 1) ≤ 2 * s * (2 * N) ^ (Fintype.card B - 1) := by
        gcongr
        linarith
    _ = s / N * (2 * N) ^ Fintype.card B := by
        rw [hb, Nat.add_sub_cancel, pow_succ]
        field_simp
    _ = (2 * Fintype.card B) ^ Fintype.card B * (s / N) * (N / Fintype.card B) ^ Fintype.card B := by
        rw [mul_right_comm, ← mul_pow, mul_comm (s / N)]
        congr 2
        field_simp
    _ ≤ _ := by gcongr

-- Project 11 · P.M89446 · lines 112–128
-- For a weighted cut, shifting by 2s suffices in any coordinate
-- with weight at least 1/2. The constant depends only on B.
theorem exists_simplex_growth_constant (B : Type) [Fintype B] : ∃ C : ℝ, 0 ≤ C ∧ ∀ N s : ℝ, 0 < N → 0 ≤ s → s ≤ N →
    volume.real (simplex B (N + s)) ≤ (1 + C * (s / N)) * volume.real (simplex B N) ∧
    ∀ (τ : B → ℝ) (c : ℝ), (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) → (∃ β, 1 / 2 ≤ τ β) →
      volume.real (cutSimplex τ (c + s) (N + s)) ≤
        volume.real (cutSimplex τ c N) + C * (s / N) * volume.real (simplex B N) := by
  refine ⟨(2 * Fintype.card B) ^ Fintype.card B, by positivity, fun N s hN hs hsN => ⟨?_, ?_⟩⟩
  · rw [add_mul, one_mul]
    rcases isEmpty_or_nonempty B with hB | hB
    · have h : simplex B (N + s) ⊆ simplex B N := fun x hx => ⟨hx.1, by simpa using hN, hx.2.2⟩
      exact (measureReal_mono h (volume_cutSimplex_ne_top _ _ _)).trans (le_add_of_nonneg_right (by positivity))
    · have h := volume_cutSimplex_le_add_strip (τ := 0) (c := 0) (c' := 0)
        (N := N) (N' := N + s) (t := 2 * s) hB.some
        (by positivity) (by positivity) (by simp) (by linarith)
      exact h.trans (add_le_add le_rfl (strip_le_volume_simplex hN hs hsN))
  · rintro τ c - ⟨β, hβ⟩
    have : Nonempty B := ⟨β⟩
    have h := volume_cutSimplex_le_add_strip (τ := τ) (c := c) (c' := c + s) (N := N) (N' := N + s) (t := 2 * s) β
      (by positivity) (by positivity) (by nlinarith) (by linarith)
    exact h.trans (add_le_add le_rfl (strip_le_volume_simplex hN hs hsN))

-- Project 11 · P.M89446 · lines 130–140
-- Bound each exponent independently to get a finite rectangular
-- set with at most (n + 1) ^ card σ elements.
private theorem finite_bounded_indices {σ : Type} [Fintype σ] (n : ℕ) : {a : σ →₀ ℕ | ∀ v, a v ≤ n}.Finite := by
  have h : {f : σ → ℕ | ∀ v, f v ≤ n}.Finite := Set.Finite.pi' fun _ => Set.finite_Iic n
  exact h.preimage DFunLike.coe_injective.injOn

private theorem ncard_bounded_indices_le {σ : Type} [Fintype σ] (n : ℕ) :
    {a : σ →₀ ℕ | ∀ v, a v ≤ n}.ncard ≤ (n + 1) ^ Fintype.card σ := by
  classical
  have h := Set.ncard_le_ncard_of_injOn (s := {a : σ →₀ ℕ | ∀ v, a v ≤ n})
    (t := ↑(Fintype.piFinset fun _ : σ => Finset.range (n + 1))) (fun a => ⇑a)
    (fun a ha => by simpa [Nat.lt_succ_iff] using ha) DFunLike.coe_injective.injOn (Finset.finite_toSet _)
  rwa [Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ] at h

-- Project 11 · P.M89446 · lines 142–149
-- Use spacing 1 / w β in coordinate β. Clearing the denominator
-- bounds every index by the ceiling of N · w β.
def latticePoints (w τ : B → ℝ) (c N : ℝ) : Set (B →₀ ℕ) := {a | (fun β => a β / w β) ∈ cutSimplex τ c N}

theorem finite_latticePoints {w : B → ℝ} (hw : ∀ β, 1 ≤ w β) (τ : B → ℝ) (c N : ℝ) :
    (latticePoints w τ c N).Finite := by
  obtain ⟨n, hn⟩ := Finite.exists_le fun β => ⌈N * w β⌉₊
  refine (finite_bounded_indices n).subset fun a ha β => le_trans ?_ (hn β)
  have h : (a β : ℝ) / w β ≤ N := (cutSimplex_coord_bounds τ c N _ ha β).2
  rw [div_le_iff₀ (one_pos.trans_le (hw β))] at h
  exact_mod_cast h.trans (Nat.le_ceil _)

-- Project 11 · P.M89446 · lines 151–172
-- The box at a grid point is closed on the left and open on the
-- right. Its volume is the reciprocal of the product of the weights.
private def latticeBox (w : B → ℝ) (a : B →₀ ℕ) : Set (B → ℝ) :=
  Set.univ.pi fun β => Set.Ico (a β / w β) ((a β + 1) / w β)

omit [Fintype B] in
private theorem mem_latticeBox {w : B → ℝ} (hw : ∀ β, 1 ≤ w β) {a : B →₀ ℕ} {x : B → ℝ} :
    x ∈ latticeBox w a ↔ ∀ β, (a β : ℝ) ≤ x β * w β ∧ x β * w β < a β + 1 := by
  refine Set.mem_univ_pi.trans (forall_congr' fun β => ?_)
  rw [Set.mem_Ico, div_le_iff₀ (one_pos.trans_le (hw β)), lt_div_iff₀ (one_pos.trans_le (hw β))]

private theorem scaled_volume_latticeBox {w : B → ℝ} (hw : ∀ β, 1 ≤ w β) (a : B →₀ ℕ) :
    (∏ β, w β) * volume.real (latticeBox w a) = 1 := by
  have hw₀ : ∀ β, 0 < w β := fun β => one_pos.trans_le (hw β)
  have hle : (fun β => (a β : ℝ) / w β) ≤ fun β => (a β + 1) / w β := fun β =>
    div_le_div_of_nonneg_right (by linarith) (hw₀ β).le
  rw [measureReal_def, latticeBox, Real.volume_pi_Ico_toReal hle, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun β _ => ?_
  have := (hw₀ β).ne'
  field_simp
  ring

private theorem volume_latticeBox_ne_top (w : B → ℝ) (a : B →₀ ℕ) : volume (latticeBox w a) ≠ ⊤ := by
  rw [latticeBox, Real.volume_pi_Ico]
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

-- Project 11 · P.M89446 · lines 174–186
-- Half-open endpoints make the boxes disjoint. Their combined
-- volume, after rescaling, counts the indices.
private theorem scaled_volume_latticeBox_union {w : B → ℝ} (hw : ∀ β, 1 ≤ w β) (S : Finset (B →₀ ℕ)) :
    (∏ β, w β) * volume.real (⋃ a ∈ S, latticeBox w a) = S.card := by
  have hdisj : (S : Set (B →₀ ℕ)).PairwiseDisjoint (latticeBox w) := by
    intro a _ a' _ hne
    refine Set.disjoint_left.mpr fun x hx hx' => hne (Finsupp.ext fun β => ?_)
    obtain ⟨h₁, h₂⟩ := (mem_latticeBox hw).mp hx β
    obtain ⟨h₃, h₄⟩ := (mem_latticeBox hw).mp hx' β
    have h₅ : a β < a' β + 1 := by exact_mod_cast h₁.trans_lt h₄
    have h₆ : a' β < a β + 1 := by exact_mod_cast h₃.trans_lt h₂
    omega
  rw [measureReal_biUnion_finset hdisj (fun a _ => MeasurableSet.univ_pi fun _ => measurableSet_Ico)
    fun a _ => volume_latticeBox_ne_top w a, Finset.mul_sum,
    Finset.sum_congr rfl fun a _ => scaled_volume_latticeBox hw a]
  simp

-- Project 11 · P.M89446 · lines 188–203
-- Round coordinates down to cover the cut simplex by boxes based
-- at its grid points. Nonnegative weights preserve the cut.
theorem scaled_volume_le_latticePoints {w τ : B → ℝ} (hw : ∀ β, 1 ≤ w β) (hτ : ∀ β, 0 ≤ τ β) (c N : ℝ) :
    (∏ β, w β) * volume.real (cutSimplex τ c N) ≤ (latticePoints w τ c N).ncard := by
  have hw₀ : ∀ β, 0 < w β := fun β => one_pos.trans_le (hw β)
  have hfin := finite_latticePoints hw τ c N
  rw [Set.ncard_eq_toFinset_card _ hfin, ← scaled_volume_latticeBox_union hw]
  refine mul_le_mul_of_nonneg_left (measureReal_mono (fun x hx => ?_) ?_) (Finset.prod_nonneg fun β _ => (hw₀ β).le)
  · let a : B →₀ ℕ := Finsupp.equivFunOnFinite.symm fun β => ⌊x β * w β⌋₊
    have ha : ∀ β, (a β : ℝ) ≤ x β * w β ∧ x β * w β < a β + 1 := fun β =>
      ⟨Nat.floor_le (mul_nonneg (hx.1 β) (hw₀ β).le), Nat.lt_floor_add_one _⟩
    have hle : ∀ β, (a β : ℝ) / w β ≤ x β := fun β => (div_le_iff₀ (hw₀ β)).mpr (ha β).1
    have hmem : a ∈ latticePoints w τ c N :=
      ⟨fun β => div_nonneg (Nat.cast_nonneg _) (hw₀ β).le,
        (Finset.sum_le_sum fun β _ => hle β).trans_lt hx.2.1,
        (Finset.sum_le_sum fun β _ => mul_le_mul_of_nonneg_left (hle β) (hτ β)).trans hx.2.2⟩
    exact Set.mem_biUnion (hfin.mem_toFinset.mpr hmem) ((mem_latticeBox hw).mpr ha)
  · exact (measure_biUnion_lt_top (Finset.finite_toSet _) fun a _ => (volume_latticeBox_ne_top w a).lt_top).ne

-- Project 11 · P.M89446 · lines 205–228
-- Conversely the entire union fits inside the simplex obtained by
-- increasing each cutoff by card B. Each coordinate adds at most one.
theorem latticePoints_le_scaled_volume {w τ : B → ℝ} (hw : ∀ β, 1 ≤ w β) (hτ : ∀ β, 0 ≤ τ β ∧ τ β ≤ 1) (c N : ℝ) :
    ((latticePoints w τ c N).ncard : ℝ) ≤
      (∏ β, w β) * volume.real (cutSimplex τ (c + Fintype.card B) (N + Fintype.card B)) := by
  have hw₀ : ∀ β, 0 < w β := fun β => one_pos.trans_le (hw β)
  have hfin := finite_latticePoints hw τ c N
  rw [Set.ncard_eq_toFinset_card _ hfin, ← scaled_volume_latticeBox_union hw]
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_ (volume_cutSimplex_ne_top _ _ _))
    (Finset.prod_nonneg fun β _ => (hw₀ β).le)
  refine Set.iUnion₂_subset fun a ha x hx => ?_
  have hmem : a ∈ latticePoints w τ c N := hfin.mem_toFinset.mp ha
  have hle : ∀ β, x β ≤ a β / w β + 1 := fun β => by
    have h₁ : x β < (a β + 1) / w β := (hx β trivial).2
    have h₂ : 1 / w β ≤ 1 := (div_le_one (hw₀ β)).mpr (hw β)
    rw [add_div] at h₁
    linarith
  refine ⟨fun β => (hmem.1 β).trans (hx β trivial).1, ?_, ?_⟩
  · calc ∑ β, x β ≤ ∑ β, (a β / w β + 1) := Finset.sum_le_sum fun β _ => hle β
      _ = ∑ β, a β / w β + Fintype.card B := by simp [Finset.sum_add_distrib]
      _ < N + Fintype.card B := add_lt_add_of_lt_of_le hmem.2.1 le_rfl
  · calc ∑ β, τ β * x β ≤ ∑ β, (τ β * (a β / w β) + 1) := Finset.sum_le_sum fun β _ => by
          have h₁ := mul_le_mul_of_nonneg_left (hle β) (hτ β).1
          have h₂ := (hτ β).2
          linarith
      _ = ∑ β, τ β * (a β / w β) + Fintype.card B := by simp [Finset.sum_add_distrib]
      _ ≤ c + Fintype.card B := add_le_add hmem.2.2 le_rfl

-- Project 11 · P.M89446 · lines 230–247
-- If every step grew by more than 1 + η, exponential growth would
-- contradict the polynomial bound.
private theorem exists_slow_step {f : ℕ → ℝ} {M k : ℕ} {η : ℝ} (hη : 0 < η) (h₀ : 1 ≤ f 0)
    (hf : ∀ i, f i ≤ (i * M + 1) ^ k) : ∃ i, f (i + 1) ≤ (1 + η) * f i := by
  by_contra! hc
  have hexp : ∀ i, (1 + η) ^ i ≤ f i := fun i => by
    induction i with
    | zero => simpa using h₀
    | succ i ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (hc i).le
  have hlim :=
    (tendsto_pow_const_div_const_pow_of_one_lt k (lt_add_of_pos_right 1 hη)).const_mul (((M : ℝ) + 1) ^ k)
  rw [mul_zero] at hlim
  obtain ⟨i, hi, hi₁⟩ := ((hlim.eventually (gt_mem_nhds one_pos)).and (eventually_ge_atTop 1)).exists
  rw [← mul_div_assoc, div_lt_one (by positivity), ← mul_pow] at hi
  have hi₂ : (1 : ℝ) ≤ i := by exact_mod_cast hi₁
  have : ((i : ℝ) * M + 1) ^ k ≤ ((M + 1) * i) ^ k := by
    gcongr
    linarith
  linarith [hexp i, hf i]

-- Project 11 · P.M89446 · lines 249–263
-- Every exponent is at most the degree of its slot since p > 0.
omit [Fintype B] in
private theorem exponent_le_slotDegree [DecidableEq B] {p : ℕ} (hp : 0 < p) {dep : B → ℕ}
    (I : WittMultiIndex dep) (v : WittCoordIdx dep) :
    I v ≤ slotDegree p I v.1.1 :=
  Finsupp.le_weight _ (by simp [hp.ne']) I

omit [Fintype B] in
private theorem degree_box_subset [DecidableEq B] {p : ℕ} (hp : 0 < p) {dep s : B → ℕ} {n : ℕ} (hn : ∀ β, s β ≤ n) :
    {I : WittMultiIndex dep | ∀ β, slotDegree p I β ≤ s β} ⊆ {I | ∀ v, I v ≤ n} := fun I hI v =>
  (exponent_le_slotDegree hp I v).trans ((hI _).trans (hn _))

theorem finite_degree_box [DecidableEq B] (p : ℕ) (hp : 0 < p) (j s : B → ℕ) :
    {I : WittMultiIndex (gridDepth j) | ∀ β, slotDegree p I β ≤ s β}.Finite := by
  obtain ⟨n, hn⟩ := Finite.exists_le s
  exact (finite_bounded_indices n).subset (degree_box_subset hp hn)

-- Project 11 · P.M89446 · lines 264–280
-- Count indices with slot bounds i · c. Take a slow step in this
-- sequence and use s = i · c for the lower box.
theorem exists_box_with_small_growth [DecidableEq B] (p : ℕ) (hp : 0 < p) (j c : B → ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ s : B → ℕ,
    ({I : WittMultiIndex (gridDepth j) | ∀ β, slotDegree p I β ≤ s β + c β}.ncard : ℝ) ≤
      (1 + η) * {I : WittMultiIndex (gridDepth j) | ∀ β, slotDegree p I β ≤ s β}.ncard := by
  obtain ⟨M, hM⟩ := Finite.exists_le c
  let f : ℕ → ℝ := fun i => {I : WittMultiIndex (gridDepth j) | ∀ β, slotDegree p I β ≤ i * c β}.ncard
  have h₀ : 1 ≤ f 0 := by
    have : 0 < {I : WittMultiIndex (gridDepth j) | ∀ β, slotDegree p I β ≤ 0 * c β}.ncard :=
      (Set.ncard_pos (finite_degree_box p hp j _)).mpr ⟨0, fun β => by simp [slotDegree]⟩
    exact Nat.one_le_cast.mpr this
  have hf : ∀ i, f i ≤ (i * M + 1) ^ Fintype.card (WittCoordIdx (gridDepth j)) := fun i => by
    have h := (Set.ncard_le_ncard (degree_box_subset hp (dep := gridDepth j) fun β => Nat.mul_le_mul_left i (hM β))
      (finite_bounded_indices _)).trans (ncard_bounded_indices_le _)
    simp only [f]
    exact_mod_cast h
  obtain ⟨i, hi⟩ := exists_slow_step hη h₀ hf
  refine ⟨fun β => i * c β, ?_⟩
  simpa only [f, Nat.succ_mul, add_one_mul] using hi

end RationalAbcReading.LocalEstimate
