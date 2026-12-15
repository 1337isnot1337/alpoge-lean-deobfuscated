import RationalAbc.LocalEstimate.FrameChanges
import Mathlib.Order.Interval.Finset.Basic

/-!
# Descending one cover in a framed prefix

Rational abc, P.M76041. Let N be a framed prefix with all levels ≤ m + 1.
If N₁ is immediately below N, then pN lies in N₁. Choose a pivot of least
level among the generators missing from N₁. Leave generators in N₁ fixed.
From each other missing generator subtract a multiple of the pivot to land
in N₁. Minimality gives one invertible change of basis preserving N. In the
new frame, reducing the pivot level by one gives exactly N₁.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open Filter
open scoped BigOperators
namespace LinearSystems.Coordinates.GaussianGrid.FrameCovers
variable {p m d : ℕ}

theorem chain_of_finite_interval {L : Type} [PartialOrder L] {a b : L} (fin : (Set.Icc a b).Finite) (le : a ≤ b) :
    Relation.ReflTransGen (· ⋖ ·) a b := by
  classical
  have := fin.fintype
  have := Fintype.toLocallyFiniteOrder (α := Set.Icc a b)
  have chain := le_iff_reflTransGen_covBy.1 (show (⟨a, le_rfl, le⟩ : Set.Icc a b) ≤ ⟨b, le, le_rfl⟩ from le)
  exact chain.lift Subtype.val fun _ _ h =>
    h.image (OrderEmbedding.subtype _) (Subtype.range_coe.symm ▸ Set.ordConnected_Icc)

def generator (g : BlockFrame p m) (j : Fin d → ℕ) (l : Fin d) : BlockVector p m := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j l) • frameVector g l

theorem generator_mem (g : BlockFrame p m) (j : Fin d → ℕ) (l : Fin d) : generator g j l ∈ framePrefix g j :=
  Submodule.mem_iSup_of_mem l (Submodule.mem_span_singleton_self _)

theorem prefix_le_iff {g : BlockFrame p m} {j : Fin d → ℕ} {N : BlockSubmodule p m} : framePrefix g j ≤ N ↔ ∀ l, generator g j l ∈ N :=
  iSup_le_iff.trans (forall_congr' fun _ => Submodule.span_singleton_le_iff_mem _ _)

theorem pow_succ_eq_zero : (p : ZMod (p ^ (m + 1))) ^ (m + 1) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

theorem subtract_basis_multiples (l₀ : Fin d) (c : Fin d → ZMod (p ^ (m + 1))) (h₀ : c l₀ = 0) :
    ∃ h : BlockFrame p m, finiteBasisChanges.SupportedBelow h d ∧ ∀ l : Fin d, frameVector h l = basisVector l - c l • basisVector l₀ := by
  let ψ : Module.Dual (ZMod (p ^ (m + 1))) (BlockVector p m) := -∑ l : Fin d, c l • Finsupp.lapply (l : ℕ)
  have onBasis : ∀ l : Fin d, ψ (basisVector l) = -c l := fun l => by
    simp [ψ, basisVector, Finsupp.single_apply, Fin.val_inj]
  have offBlock : ∀ l, d ≤ l → ψ (basisVector l) = 0 := fun l hl => by
    have ne : ∀ k : Fin d, l ≠ k := fun k => (k.2.trans_le hl).ne'
    simp [ψ, basisVector, ne]
  have unit : IsUnit (1 + ψ (basisVector l₀)) := by simp [onBasis, h₀]
  refine ⟨FiniteFrames.rankOneChange ψ (basisVector l₀) unit (eventually_atTop.2 ⟨d, offBlock⟩),
    FiniteFrames.supportedBelow_rankOneChange _ _ offBlock (FiniteFrames.single_mem_coordinateSpan (Finset.mem_range.2 l₀.2)), fun l => ?_⟩
  rw [frameVector, FiniteFrames.rankOneChange_apply, onBasis, neg_smul, sub_eq_add_neg]

/-- The factor p^(j l − j l₀) compensates for the different generator levels. -/
theorem subtract_generator_multiples (g : BlockFrame p m) {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) (l₀ : Fin d)
    (χ : Fin d → ZMod (p ^ (m + 1))) (h₀ : χ l₀ = 0) (hχ : ∀ l, χ l = 0 ∨ j l₀ ≤ j l) :
    ∃ h : BlockFrame p m, finiteBasisChanges.SupportedBelow h d ∧ ∀ l, generator (g * h) j l = generator g j l - χ l • generator g j l₀ := by
  obtain ⟨h, supported, hfr⟩ := subtract_basis_multiples l₀ (fun l => χ l * (p : ZMod (p ^ (m + 1))) ^ (j l - j l₀)) (by simp [h₀])
  have column : ∀ l : Fin d, frameVector (g * h) l = frameVector g l - (χ l * (p : ZMod (p ^ (m + 1))) ^ (j l - j l₀)) • frameVector g l₀ :=
    fun l => by rw [show frameVector (g * h) l = g.1 (frameVector h l) from rfl, hfr, map_sub, map_smul]
  refine ⟨h, supported, fun l => ?_⟩
  rw [generator, column, smul_sub, generator, generator, smul_smul, smul_smul]
  rcases hχ l with zero | le
  · simp [zero]
  · have := hj l
    rw [mul_left_comm, ← pow_add, show m + 1 - j l + (j l - j l₀) = m + 1 - j l₀ by omega]

variable [Fact p.Prime]

theorem isUnit_or_prime_dvd (c : ZMod (p ^ (m + 1))) : IsUnit c ∨ (p : ZMod (p ^ (m + 1))) ∣ c := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective c
  by_cases h : p ∣ n
  · exact .inr (Nat.cast_dvd_cast h)
  · exact .inl ((ZMod.isUnit_iff_coprime _ _).2
      (((Fact.out : p.Prime).coprime_iff_not_dvd.2 h).symm.pow_right _))

section Cover
variable {N₁ N : BlockSubmodule p m} {v : BlockVector p m}
omit [Fact p.Prime]

theorem sub_smul_mem_of_cover (cover : N₁ ⋖ N) (hv : v ∈ N) (hv₁ : v ∉ N₁) {x : BlockVector p m} (hx : x ∈ N) :
    ∃ c : ZMod (p ^ (m + 1)), x - c • v ∈ N₁ := by
  have lt : N₁ < N₁ ⊔ .span _ {v} := left_lt_sup.2 fun h => hv₁ (h (Submodule.mem_span_singleton_self v))
  have eq := (cover.eq_or_eq lt.le (sup_le cover.le ((Submodule.span_singleton_le_iff_mem _ _).2 hv))).resolve_left lt.ne'
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (eq.ge hx)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  exact ⟨c, by simpa using hy⟩

theorem prime_smul_mem_of_cover (cover : N₁ ⋖ N) (hv : v ∈ N) : (p : ZMod (p ^ (m + 1))) • v ∈ N₁ := by
  by_contra hp
  obtain ⟨c, hc⟩ := sub_smul_mem_of_cover cover (N.smul_mem _ hv) hp hv
  have nil : IsNilpotent (c * (p : ZMod (p ^ (m + 1)))) :=
    ⟨m + 1, by rw [mul_pow, pow_succ_eq_zero, mul_zero]⟩
  rw [smul_smul, ← one_smul (ZMod (p ^ (m + 1))) v, smul_smul, mul_one, ← sub_smul,
    N₁.smul_mem_iff_of_isUnit nil.isUnit_one_sub] at hc
  exact hp (N₁.smul_mem _ hc)
end Cover

theorem decrement_unique_missing {g : BlockFrame p m} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) {N₁ : BlockSubmodule p m} (cover : N₁ ⋖ framePrefix g j)
    {l₀ : Fin d} (h₀ : generator g j l₀ ∉ N₁) (h : ∀ l, l ≠ l₀ → generator g j l ∈ N₁) :
    0 < j l₀ ∧ N₁ = framePrefix g (Function.update j l₀ (j l₀ - 1)) := by
  have pos : 0 < j l₀ := Nat.pos_of_ne_zero fun e => h₀ (by simp [generator, e, pow_succ_eq_zero])
  set j' := Function.update j l₀ (j l₀ - 1)
  have otherColumns : ∀ l, l ≠ l₀ → generator g j' l = generator g j l := fun l hl => by simp [generator, j', hl]
  have lower : generator g j' l₀ = (p : ZMod (p ^ (m + 1))) • generator g j l₀ := by
    have := hj l₀
    rw [generator, generator, smul_smul, ← pow_succ', show j' l₀ = j l₀ - 1 by simp [j'],
      show m + 1 - (j l₀ - 1) = m + 1 - j l₀ + 1 by omega]
  have le : framePrefix g j' ≤ N₁ := prefix_le_iff.2 fun l => by
    rcases eq_or_ne l l₀ with rfl | hl
    · exact lower ▸ prime_smul_mem_of_cover cover (generator_mem g j l)
    · exact (otherColumns l hl).symm ▸ h l hl
  have span : framePrefix g j ≤ framePrefix g j' ⊔ .span _ {generator g j l₀} := prefix_le_iff.2 fun l => by
    rcases eq_or_ne l l₀ with rfl | hl
    · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    · exact Submodule.mem_sup_left (otherColumns l hl ▸ generator_mem g j' l)
  refine ⟨pos, le_antisymm (fun x hx => ?_) le⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (span (cover.le hx))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rcases isUnit_or_prime_dvd c with unit | ⟨c, rfl⟩
  · exact absurd ((N₁.smul_mem_iff_of_isUnit unit).1 ((N₁.add_mem_iff_right (le hy)).1 hx)) h₀
  · rw [mul_comm, mul_smul, ← lower]
    exact add_mem hy (Submodule.smul_mem _ _ (generator_mem g j' l₀))

theorem diagonalize_cover {g : BlockFrame p m} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) {N₁ : BlockSubmodule p m} (cover : N₁ ⋖ framePrefix g j) :
    ∃ (h : BlockFrame p m) (l₀ : Fin d), finiteBasisChanges.SupportedBelow h d ∧ 0 < j l₀ ∧ framePrefix g j = framePrefix (g * h) j ∧
      N₁ = framePrefix (g * h) (Function.update j l₀ (j l₀ - 1)) := by
  classical
  have some : (Finset.univ.filter fun l => generator g j l ∉ N₁).Nonempty := by
    obtain ⟨l, hl⟩ := not_forall.1 (mt prefix_le_iff.2 cover.lt.not_ge)
    exact ⟨l, by simpa using hl⟩
  obtain ⟨l₀, h₀, least⟩ := Finset.exists_min_image _ j some
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₀ least
  have choice : ∀ l, ∃ c : ZMod (p ^ (m + 1)), (l = l₀ → c = 0) ∧ (c = 0 ∨ j l₀ ≤ j l) ∧
      (l ≠ l₀ → generator g j l - c • generator g j l₀ ∈ N₁) := fun l => by
    by_cases hl : l = l₀ ∨ generator g j l ∈ N₁
    · exact ⟨0, fun _ => rfl, .inl rfl, fun ne => by simpa using hl.resolve_left ne⟩
    · obtain ⟨c, hc⟩ := sub_smul_mem_of_cover cover (generator_mem g j l₀) h₀ (generator_mem g j l)
      exact ⟨c, fun e => (hl (.inl e)).elim, .inr (least l fun e => hl (.inr e)), fun _ => hc⟩
  choose χ χ₀ level_bound reduced using choice
  obtain ⟨h, supported, hgen⟩ := subtract_generator_multiples g hj l₀ χ (χ₀ l₀ rfl) level_bound
  have fixed : generator (g * h) j l₀ = generator g j l₀ := by simp [hgen, χ₀ l₀ rfl]
  have prefixEq : framePrefix g j = framePrefix (g * h) j := le_antisymm
    (prefix_le_iff.2 fun l => by
      rw [← sub_add_cancel (generator g j l) (χ l • generator g j l₀), ← hgen, ← fixed]
      exact add_mem (generator_mem _ j l) (Submodule.smul_mem _ _ (generator_mem _ j l₀)))
    (prefix_le_iff.2 fun l => hgen l ▸ sub_mem (generator_mem g j l) (Submodule.smul_mem _ _ (generator_mem g j l₀)))
  obtain ⟨pos, eq⟩ := decrement_unique_missing hj (prefixEq ▸ cover) (fixed ▸ h₀) fun l hl => hgen l ▸ reduced l hl
  exact ⟨h, l₀, supported, pos, prefixEq, eq⟩

end LinearSystems.Coordinates.GaussianGrid.FrameCovers
end RationalAbcReading.LocalGeometry
end
