/- Reading edition
Constructs pairwise-disjoint renamed copies of a supported polar filtration and
establishes Pythagorean norm, Gram pairing, distance, support, and bounded-strip estimates
for their averaged box sums with a fixed filtration.
-/

module

public import P.Zeta.I.ImportedHeightTransferSites
public import P.ZeroEstimates.F.FixedPolarOrthogonalDecomposition
public import P.ZeroEstimates.F.FiltrationHeightAndDiscretization
public import P.PrimeCoordinates.A.AsymptoticDistanceUnderShifts
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
public import P.Auxiliary.J.JointMeasureTranslationAndIndicators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ImportedHeightTransferSite.DisjointCopyAveraging
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

def centeredSupportedSet (h : Ext L) (K : Finset CoordSlot) : Set h.W.M.F := {x | InFixedPolar x ∧ SupportedOn K x}

def supportedSet (h : Ext L) (K : Finset CoordSlot) : Set h.W.M.F := {x | SupportedOn K x}

theorem tangentRealization_polarSupported (K : Finset CoordSlot) : IsBoxCone (centeredSupportedSet h K) where
  zero := ⟨fun p _ => (MetricCone.gram_zero_left4 p).le, (supported_on_closed_subcone K).1.zero⟩
  smul c x hx := ⟨hx.1.smul c, (supported_on_closed_subcone K).1.smul c x hx.2⟩
  box x hx y hy := ⟨(Ext.polar_weighted_box h).2.1 x y hx.1 hy.1, (supported_on_closed_subcone K).1.box x hx.2 y hy.2⟩

theorem tangentRealization_supported (K : Finset CoordSlot) : IsBoxCone (supportedSet h K) := (supported_on_closed_subcone K).1

theorem mem_polarSupported_mono {K K' : Finset CoordSlot} (hK : K ⊆ K') {x : h.W.M.F} (hx : x ∈ centeredSupportedSet h K) : x ∈ centeredSupportedSet h K' :=
  ⟨hx.1, hx.2.mono hK⟩

theorem gram_eq_zero_of_disjoint_support2 {K K' : Finset CoordSlot} (hd : Disjoint K K') : ∀ x ∈ centeredSupportedSet h K, ∀ y ∈ supportedSet h K', pairing2 x y = 0 := by
  haveI := h.isDense
  intro x hx y hy
  exact gram_eq_zero_of_disjoint_support hd hx.1 hx.2 hy

theorem abelianProd {K K' : Finset CoordSlot} (hd : Disjoint K K') {x x' y y' : h.W.M.F} (hx : x ∈ centeredSupportedSet h K)
    (hx' : x' ∈ centeredSupportedSet h K) (hy : y ∈ supportedSet h K') (hy' : y' ∈ supportedSet h K') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
      pairing2 (x ⊞₂ y) (x' ⊞₂ y') = pairing2 x x' + pairing2 y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  orthogonal_subcones_box_identities (tangentRealization_polarSupported K) (tangentRealization_supported K') (gram_eq_zero_of_disjoint_support2 hd) hx hx' hy hy'

theorem zero_boxAdd (x : h.W.M.F) : (0 : h.W.M.F) ⊞₂ x = x := by
  rw [box_comm, box_zero]

theorem norm_from_zero_smul_renaming3 (g : RenamingGroup) (x : h.W.M.F) : norm2 (g • x) = norm2 x := by
  unfold norm2
  conv_lhs => rw [← action_zero (X := h.W.M.F) g]
  exact _root_.dist_smul g x 0

structure HasEntropyCost (h : Ext L) (I' : Finset CoordSlot) (y : h.W.M.F) where
  σ : ℕ → RenamingGroup
  J : ℕ → Finset CoordSlot
  supported3 : ∀ j, SupportedOn (J j) (σ j • y)
  off : ∀ j, Disjoint (J j) I'
  hDisjoint7 : Pairwise fun j j' => Disjoint (J j) (J j')
  reindex2 : ∀ j, ∃ K : Finset CoordSlot, Renaming (σ j).1 K ∧ Disjoint I' K

theorem exists_disjoint_uniform_copy {I I' : Finset CoordSlot} (hd : Disjoint I I') {y : h.W.M.F} (hy : SupportedOn I y) :
    Nonempty (HasEntropyCost h I' y) := by
  obtain ⟨σ, J, hc, -⟩ := exists_disjoint_support_swaps (I := I') (I₁ := I) hd.symm ∅
  have hJDisjointIPrime : ∀ j, Disjoint (J j) I' := fun j =>
    Finset.disjoint_of_subset_right Finset.subset_union_left (hc.remove_basic_tensor j)
  refine ⟨⟨σ, J, fun j => ?_, hJDisjointIPrime, hc.hDisjoint7, fun j => ⟨I ∪ J j, (isInvolutiveSwap.renaming (hc.swap_action j)).1, ?_⟩⟩⟩
  · have := SupportedOn.swap_action (I := ∅) (by rwa [Finset.empty_union]) (hc.swap_action j) (Finset.disjoint_empty_left _)
    rwa [Finset.empty_union] at this
  · exact Finset.disjoint_union_right.2 ⟨hc.disjoint2, (hJDisjointIPrime j).symm⟩

namespace HasEntropyCost
variable {I' : Finset CoordSlot} {y : h.W.M.F} (F : HasEntropyCost h I' y)

theorem perm_apply_eq_of_fixes_torsion {X : Type} [MulAction RenamingGroup X] {x : X} (hx : SupportedOn I' x) (j : ℕ) : F.σ j • x = x := by
  obtain ⟨K, hK, hd⟩ := F.reindex2 j
  exact hx (F.σ j) K hK hd

def c (j : ℕ) : h.W.M.F := F.σ j • y

def K (n : ℕ) : Finset CoordSlot := (Finset.range n).biUnion F.J

def P (n : ℕ) : h.W.M.F := PrimeCoordinates.boxSum F.c n

def s (z : h.W.M.F) (n : ℕ) : h.W.M.F := F.P n ⊞₂ (n : ℝ≥0) • z

def a (z : h.W.M.F) (n : ℕ) : h.W.M.F := F.c n ⊞₂ z

theorem partial_sum_zero : F.P 0 = 0 := rfl

theorem P_succ (n : ℕ) : F.P (n + 1) = F.P n ⊞₂ F.c n := rfl

theorem K_succ (n : ℕ) : F.K (n + 1) = F.J n ∪ F.K n := by
  unfold K
  rw [Finset.range_add_one, Finset.biUnion_insert]

theorem K_subset_succ (n : ℕ) : F.K n ⊆ F.K (n + 1) := by
  rw [K_succ]; exact Finset.subset_union_right

theorem J_subset_K_succ (n : ℕ) : F.J n ⊆ F.K (n + 1) := by
  rw [K_succ]; exact Finset.subset_union_left

theorem disjoint_K (n : ℕ) : Disjoint (F.K n) I' :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun j _ => F.off j

theorem disjoint_K_J (n : ℕ) : Disjoint (F.K n) (F.J n) :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun j hj => F.hDisjoint7 (Finset.mem_range.1 hj).ne

theorem hNormContinuous (n : ℕ) : norm2 (F.c n) = norm2 y := norm_from_zero_smul_renaming3 _ _

theorem c_mem_supported (n : ℕ) : F.c n ∈ supportedSet h (F.J n) := F.supported3 n

variable (hPolarY2 : InFixedPolar y)
include hPolarY2

theorem c_mem_centered_supported_set (n : ℕ) : F.c n ∈ centeredSupportedSet h (F.J n) := ⟨hPolarY2.g (F.σ n), F.supported3 n⟩

theorem partial_sum_mem_centered_supported_set (n : ℕ) : F.P n ∈ centeredSupportedSet h (F.K n) := by
  induction n with
  | zero => exact (tangentRealization_polarSupported _).zero
  | succ n ih =>
    rw [P_succ]
    exact (tangentRealization_polarSupported _).box _ (mem_polarSupported_mono (F.K_subset_succ n) ih) _ (mem_polarSupported_mono (F.J_subset_K_succ n) (F.c_mem_centered_supported_set hPolarY2 n))

theorem normFromZero_P_sq (n : ℕ) : norm2 (F.P n) ^ 2 = n * norm2 y ^ 2 := by
  induction n with
  | zero => simp [partial_sum_zero, norm2]
  | succ n ih =>
    have := (abelianProd (F.disjoint_K_J n) (F.partial_sum_mem_centered_supported_set hPolarY2 n) (F.partial_sum_mem_centered_supported_set hPolarY2 n) (F.c_mem_supported n) (F.c_mem_supported n)).2.1
    rw [← inner_self, P_succ]
    change pairing2 (F.P n ⊞₂ F.c n) (F.P n ⊞₂ F.c n) = _
    rw [this, inner_self, inner_self, ih, F.hNormContinuous]
    push_cast; ring

variable {z : h.W.M.F} (hz : SupportedOn I' z)
include hz

theorem s_succ (n : ℕ) : F.s z (n + 1) = F.s z n ⊞₂ F.a z n := by
  have hd := F.disjoint_K (n + 1)
  have e := (abelianProd hd (mem_polarSupported_mono (F.K_subset_succ n) (F.partial_sum_mem_centered_supported_set hPolarY2 n)) (mem_polarSupported_mono (F.J_subset_K_succ n) (F.c_mem_centered_supported_set hPolarY2 n))
    ((tangentRealization_supported I').smul (n : ℝ≥0) z hz) hz).2.2
  unfold s a
  rw [e, ← P_succ]
  congr 1
  rw [show ((n + 1 : ℕ) : ℝ≥0) = (n : ℝ≥0) + 1 by push_cast; ring, ← smul_box_smul_same, one_smul]

theorem gram_s_a (n : ℕ) : pairing2 (F.s z n) (F.a z n) = n * norm2 z ^ 2 := by
  have hd := F.disjoint_K (n + 1)
  have e := (abelianProd hd (mem_polarSupported_mono (F.K_subset_succ n) (F.partial_sum_mem_centered_supported_set hPolarY2 n)) (mem_polarSupported_mono (F.J_subset_K_succ n) (F.c_mem_centered_supported_set hPolarY2 n))
    ((tangentRealization_supported I').smul (n : ℝ≥0) z hz) hz).2.1
  unfold s a
  rw [e, gram_eq_zero_of_disjoint_support2 (F.disjoint_K_J n) _ (F.partial_sum_mem_centered_supported_set hPolarY2 n) _ (F.c_mem_supported n), inner_smul_left2, inner_self]
  simp

theorem peel (n : ℕ) (t : ℝ≥0) : F.P (n + 1) ⊞₂ t • z = F.c n ⊞₂ (F.P n ⊞₂ t • z) := by
  have hd := F.disjoint_K (n + 1)
  have e := (abelianProd hd (mem_polarSupported_mono (F.J_subset_K_succ n) (F.c_mem_centered_supported_set hPolarY2 n)) (mem_polarSupported_mono (F.K_subset_succ n) (F.partial_sum_mem_centered_supported_set hPolarY2 n))
    (tangentRealization_supported I').zero ((tangentRealization_supported I').smul t z hz)).2.2
  rw [box_zero, zero_boxAdd] at e
  rw [e, box_comm (F.c n), P_succ]

theorem supportedOn_P_boxAdd_smul (n : ℕ) (t : ℝ≥0) : SupportedOn (F.K n ∪ I') (F.P n ⊞₂ t • z) :=
  (supported_on_closed_subcone _).1.box _ ((F.partial_sum_mem_centered_supported_set hPolarY2 n).2.mono Finset.subset_union_left) _
    (((tangentRealization_supported I').smul t z hz).mono Finset.subset_union_right)

theorem dist_s_smul_sq (N : ℕ) : dist (F.s z N) ((N : ℝ≥0) • z) ^ 2 = N * norm2 y ^ 2 := by
  have e := (abelianProd (F.disjoint_K N) (F.partial_sum_mem_centered_supported_set hPolarY2 N) (tangentRealization_polarSupported _).zero
    ((tangentRealization_supported I').smul (N : ℝ≥0) z hz) ((tangentRealization_supported I').smul (N : ℝ≥0) z hz)).1
  rw [zero_boxAdd, dist_self] at e
  unfold s
  rw [e, ← F.normFromZero_P_sq hPolarY2 N]
  simp [norm2]

omit hPolarY2 in
theorem a_eq_smul_box_add (n : ℕ) : F.a z n = F.σ n • (y ⊞₂ z) := by
  rw [smul_box2, F.perm_apply_eq_of_fixes_torsion hz]; rfl

omit hPolarY2 hz in
theorem s_one_eq_a_zero (z : h.W.M.F) : F.s z 1 = F.a z 0 := by
  unfold s a
  rw [show F.P 1 = F.P 0 ⊞₂ F.c 0 from rfl, partial_sum_zero, zero_boxAdd]
  simp

omit hPolarY2 hz in
theorem boundedStrip_inv_smul_s {z : h.W.M.F} {r o : ℝ} (hStripY : NearBoundedPoint h r o y) (hStripZ : NearBoundedPoint h r o z) {n : ℕ} (hn : 1 ≤ n) :
    NearBoundedPoint h (2 * r) (2 * o) (((n : ℝ≥0)⁻¹) • F.s z n) := by
  obtain ⟨y₀, hy₀, hdy⟩ := hStripY
  obtain ⟨z₀, hz₀, hZZeroSpec⟩ := hStripZ
  set Q : ℕ → h.W.M.F := PrimeCoordinates.boxSum fun j => F.σ j • y₀ with hQ
  have hQR : ∀ k : ℕ, IsBoundedBy (Q k) (k * r) := by
    intro k
    induction k with
    | zero =>
      have := hy₀.smul 0
      rw [MetricCone.zero_smul2] at this
      simpa [hQ, PrimeCoordinates.boxSum] using this
    | succ k ih =>
      have hk : IsBoundedBy (F.σ k • y₀) r := by
        rw [EquivariantModel.smul_eq_actOn]; exact Discretization.boundedBy_modularAction h _ hy₀
      have := ih.box hk
      rw [show ((k + 1 : ℕ) : ℝ) * r = k * r + r by push_cast; ring]
      exact this
  have hDistPQLeKMulO : ∀ k : ℕ, dist (F.P k) (Q k) ≤ k * o := by
    intro k
    induction k with
    | zero => simp [partial_sum_zero, hQ, PrimeCoordinates.boxSum]
    | succ k ih =>
      calc dist (F.P (k + 1)) (Q (k + 1)) ≤ dist (F.P k) (Q k) + dist (F.c k) (F.σ k • y₀) :=
            dist_box_eq_of_compatible _ _ _ _
        _ ≤ k * o + o := by
            have : dist (F.c k) (F.σ k • y₀) = dist y y₀ := _root_.dist_smul _ _ _
            linarith
        _ = ((k + 1 : ℕ) : ℝ) * o := by push_cast; ring
  have hNNonzero : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  refine ⟨((n : ℝ≥0)⁻¹) • (Q n ⊞₂ (n : ℝ≥0) • z₀), ?_, ?_⟩
  · have := ((hQR n).box (hz₀.smul (n : ℝ≥0))).smul ((n : ℝ≥0)⁻¹)
    convert this using 1
    push_cast
    field_simp
    ring
  · rw [MetricCone.dist_smul_smul]
    have h1 : dist (F.s z n) (Q n ⊞₂ (n : ℝ≥0) • z₀) ≤ n * o + n * o := by
      unfold s
      calc _ ≤ dist (F.P n) (Q n) + dist ((n : ℝ≥0) • z) ((n : ℝ≥0) • z₀) := dist_box_eq_of_compatible _ _ _ _
        _ ≤ n * o + n * o := by
            rw [MetricCone.dist_smul_smul]
            have := hDistPQLeKMulO n
            push_cast
            nlinarith [dist_nonneg (x := z) (y := z₀), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    calc (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * dist (F.s z n) (Q n ⊞₂ (n : ℝ≥0) • z₀)
        ≤ (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (n * o + n * o) := by gcongr
      _ = 2 * o := by push_cast; field_simp; ring

end HasEntropyCost

end ZetaTheory.ImportedHeightTransferSite.DisjointCopyAveraging
