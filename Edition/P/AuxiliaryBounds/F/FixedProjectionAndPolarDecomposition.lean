/- Reading edition
Splits each point into a globally fixed projection and a polar part, proving orthogonal
Pythagorean identities, uniqueness of the projection, and that the polar map is
1‑Lipschitz, equivariant and idempotent.
-/

module
public import P.AuxiliaryBounds.F.FixedPointTranslationAlgebra

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem fixed_proj_globally_fixed (x : h.W.M.F) : GloballyFixed (fixedProj x) :=
  (subcone_projection_estimates (globally_fixed_closed_subcone (X := h.W.M.F)).1 (globally_fixed_closed_subcone (X := h.W.M.F)).2 x).1

theorem gram_eq_gram_fixed_proj (x p : h.W.M.F) (hp : GloballyFixed p) : pairing2 x p = pairing2 (fixedProj x) p := by
  obtain ⟨p', hp', -, hsum⟩ := h.exists_globally_fixed_opposite p hp
  have hc := subcone_projection_estimates (globally_fixed_closed_subcone (X := h.W.M.F)).1 (globally_fixed_closed_subcone (X := h.W.M.F)).2 x
  have h1 : pairing2 x p ≤ pairing2 (fixedProj x) p := hc.2.2.1 p hp
  have h2 : pairing2 x p' ≤ pairing2 (fixedProj x) p' := hc.2.2.1 p' hp'
  have h3 := hsum x
  have h4 := hsum (fixedProj x)
  linarith

theorem fixed_polar_iff_fixed_proj_eq_zero (x : h.W.M.F) : InFixedPolar x ↔ ∀ p : h.W.M.F, GloballyFixed p → pairing2 x p = 0 := by
  constructor
  · intro hx p hp
    obtain ⟨p', hp', -, hsum⟩ := h.exists_globally_fixed_opposite p hp
    have h1 := hx p hp
    have h2 := hx p' hp'
    have h3 := hsum x
    linarith
  · intro hx p hp
    exact (hx p hp).le

theorem polar_weighted_box : IsClosed {x : h.W.M.F | InFixedPolar x} ∧ (∀ x y : h.W.M.F, InFixedPolar x → InFixedPolar y → InFixedPolar (x ⊞₂ y)) ∧
    ∀ (c : ℝ≥0) (x : h.W.M.F), InFixedPolar x → InFixedPolar (c • x) := by
  refine ⟨is_closed_fixed_polar, fun x y hx hy => ?_, fun c x hx => hx.smul c⟩
  intro p hp
  rw [(h.fixed_add_properties p hp x y).1]
  have h1 := hx p hp
  have h2 := hy p hp
  linarith

theorem fixed_proj_eq_of_gram_eq (z q : h.W.M.F) (hq : GloballyFixed q) (e : ∀ u : h.W.M.F, GloballyFixed u → pairing2 z u = pairing2 q u) :
    fixedProj z = q := by
  have h1 : fixedProj z = fixedProj q := proj_eq_of_inner_eq_on_subcone (globally_fixed_closed_subcone (X := h.W.M.F)).1 (globally_fixed_closed_subcone (X := h.W.M.F)).2 e
  rw [h1]
  exact CompleteCATZeroSpace.proj_eq_self ((globally_fixed_closed_subcone (X := h.W.M.F)).1.closed_convex_nonempty (globally_fixed_closed_subcone (X := h.W.M.F)).2) hq

theorem fixed_proj_properties (x y : h.W.M.F) (c : ℝ≥0) (g : finiteRenamingGroup CoordSlot) :
    GloballyFixed (fixedProj x) ∧ fixedProj (x ⊞₂ y) = fixedProj x ⊞₂ fixedProj y ∧ fixedProj (c • x) = c • fixedProj x ∧ fixedProj (g • x) = fixedProj x := by
  refine ⟨h.fixed_proj_globally_fixed x, ?_, ?_, (fixed_proj_invariant_and_fixed g x).1⟩
  · apply h.fixed_proj_eq_of_gram_eq
    · exact (globally_fixed_closed_subcone (X := h.W.M.F)).1.box _ (h.fixed_proj_globally_fixed x) _ (h.fixed_proj_globally_fixed y)
    · intro u hu
      rw [(h.fixed_add_properties u hu x y).1, (h.fixed_add_properties u hu (fixedProj x) (fixedProj y)).1, ← h.gram_eq_gram_fixed_proj x u hu,
        ← h.gram_eq_gram_fixed_proj y u hu]
  · apply h.fixed_proj_eq_of_gram_eq
    · exact (globally_fixed_closed_subcone (X := h.W.M.F)).1.smul c _ (h.fixed_proj_globally_fixed x)
    · intro u hu
      rw [inner_smul_left2, inner_smul_left2, ← h.gram_eq_gram_fixed_proj x u hu]

def normalizedFiltration (x : h.W.M.F) : h.W.M.F := x ⊞₂ (h.exists_globally_fixed_opposite (fixedProj x) (h.fixed_proj_properties x x 0 1).1).choose

theorem exists_polar_complement (x : h.W.M.F) : ∃ p' : h.W.M.F, GloballyFixed p' ∧ fixedProj x ⊞₂ p' = 0 ∧
    (∀ y : h.W.M.F, pairing2 y (fixedProj x) + pairing2 y p' = 0) ∧ h.normalizedFiltration x = x ⊞₂ p' := by
  obtain ⟨a, b, c⟩ := (h.exists_globally_fixed_opposite (fixedProj x) (h.fixed_proj_properties x x 0 1).1).choose_spec
  exact ⟨_, a, b, c, rfl⟩

theorem pairing_witness_choose_congr {a b : h.W.M.F} (ha : GloballyFixed a) (hb : GloballyFixed b) (e : a = b) :
    (h.exists_globally_fixed_opposite a ha).choose = (h.exists_globally_fixed_opposite b hb).choose := by
  subst e
  rfl

theorem gram_add_fixed_right (q : h.W.M.F) (hq : GloballyFixed q) (z n : h.W.M.F) :
    pairing2 z (n ⊞₂ q) = pairing2 z n + pairing2 z q := by
  obtain ⟨q', -, hTopNegCompatible, hsum⟩ := h.exists_globally_fixed_opposite q hq
  have hQSumZero : q ⊞₂ q' = 0 := hTopNegCompatible
  exact Orthogonal2.inner_box_left_of_compatible hQSumZero (hsum n) (hsum z)

theorem gram_polar_fixed_split (n n' q q' : h.W.M.F) (hn : InFixedPolar n) (hn' : InFixedPolar n') (hq : GloballyFixed q) (hq' : GloballyFixed q') :
    pairing2 (n ⊞₂ q) (n' ⊞₂ q') = pairing2 n n' + pairing2 q q' := by
  rw [h.gram_add_fixed_right q' hq', (h.fixed_add_properties q' hq' n q).1, (h.fixed_polar_iff_fixed_proj_eq_zero n).1 hn q' hq', inner_comm (n ⊞₂ q) n',
    h.gram_add_fixed_right q hq, (h.fixed_polar_iff_fixed_proj_eq_zero n').1 hn' q hq, inner_comm n' n]
  ring

theorem dist_sq_polar_fixed_split (n n' q q' : h.W.M.F) (hn : InFixedPolar n) (hn' : InFixedPolar n') (hq : GloballyFixed q) (hq' : GloballyFixed q') :
    dist (n ⊞₂ q) (n' ⊞₂ q') ^ 2 = dist n n' ^ 2 + dist q q' ^ 2 := by
  have e1 := dist_sq_eq_norm_sq_sub_inner (n ⊞₂ q) (n' ⊞₂ q')
  have e2 := dist_sq_eq_norm_sq_sub_inner n n'
  have hQPair := dist_sq_eq_norm_sq_sub_inner q q'
  have s1 := h.gram_polar_fixed_split n n' q q' hn hn' hq hq'
  have s2 := h.gram_polar_fixed_split n n q q hn hn hq hq
  have hSelfPair := h.gram_polar_fixed_split n' n' q' q' hn' hn' hq' hq'
  rw [inner_self, inner_self, inner_self] at s2 hSelfPair
  linarith

theorem dist_add_fixed_eq_norm (n q : h.W.M.F) (hn : InFixedPolar n) (hq : GloballyFixed q) : dist n (n ⊞₂ q) = norm2 q := by
  have e := h.dist_sq_polar_fixed_split n n 0 q hn hn (globally_fixed_closed_subcone (X := h.W.M.F)).1.zero hq
  rw [box_zero, dist_self] at e
  have hNormQNonneg : 0 ≤ norm2 q := dist_nonneg
  have e' : dist n (n ⊞₂ q) ^ 2 = norm2 q ^ 2 := by
    rw [e, dist_comm]
    show (0 : ℝ) ^ 2 + dist q 0 ^ 2 = dist q 0 ^ 2
    ring
  nlinarith [dist_nonneg (x := n) (y := n ⊞₂ q)]

theorem polar_part_decomposition (x : h.W.M.F) : InFixedPolar (h.normalizedFiltration x) ∧ x = h.normalizedFiltration x ⊞₂ fixedProj x ∧ dist (h.normalizedFiltration x) x = norm2 (fixedProj x) := by
  obtain ⟨p', hp', hTopNegCompatible, hsum, hrc⟩ := h.exists_polar_complement x
  have hn : InFixedPolar (h.normalizedFiltration x) := by
    intro p hp
    have e : pairing2 (h.normalizedFiltration x) p = 0 := by
      rw [hrc, (h.fixed_add_properties p hp x p').1, h.gram_eq_gram_fixed_proj x p hp, ← (h.fixed_add_properties p hp (fixedProj x) p').1, hTopNegCompatible,
        gram_zero_left4]
    exact e.le
  have hx : x = h.normalizedFiltration x ⊞₂ fixedProj x := by
    have hSumProjZero : p' ⊞₂ fixedProj x = 0 := by rw [box_comm]; exact hTopNegCompatible
    have hOrthogonalProj : Orthogonal2 p' (fixedProj x) x := by
      show pairing2 x p' + pairing2 x (fixedProj x) = 0
      rw [add_comm]
      exact hsum x
    rw [hrc]
    exact (Orthogonal2.field_point_ext_of_base_change hSumProjZero hOrthogonalProj).symm
  refine ⟨hn, hx, ?_⟩
  have e := h.dist_add_fixed_eq_norm (h.normalizedFiltration x) (fixedProj x) hn (h.fixed_proj_globally_fixed x)
  rw [← hx] at e
  exact e

theorem polar_part_preserves_support (x : h.W.M.F) (I : Finset CoordSlot) {Γ : Type} (Z : SampleDomain → Γ) :
    (SupportedOn I x → SupportedOn I (h.normalizedFiltration x)) ∧ (Invariant2 Z x → Invariant2 Z (h.normalizedFiltration x)) := by
  obtain ⟨p', hp', -, -, hrc⟩ := h.exists_polar_complement x
  constructor
  · intro hl g I' hg hd
    rw [hrc, smul_box2, hl g I' hg hd, hp' g]
  · intro hf g hg
    rw [hrc, smul_box2, hf g hg, hp' g]

theorem centered_smul2 (g : finiteRenamingGroup CoordSlot) (x : h.W.M.F) : h.normalizedFiltration (g • x) = g • h.normalizedFiltration x := by
  have hc := h.pairing_witness_choose_congr (h.fixed_proj_properties (g • x) (g • x) 0 1).1 (h.fixed_proj_properties x x 0 1).1 (fixed_proj_invariant_and_fixed g x).1
  have hinv : GloballyFixed (h.exists_globally_fixed_opposite (fixedProj x) (h.fixed_proj_properties x x 0 1).1).choose :=
    (h.exists_globally_fixed_opposite (fixedProj x) (h.fixed_proj_properties x x 0 1).1).choose_spec.1
  show g • x ⊞₂ (h.exists_globally_fixed_opposite (fixedProj (g • x)) (h.fixed_proj_properties (g • x) (g • x) 0 1).1).choose =
    g • (x ⊞₂ (h.exists_globally_fixed_opposite (fixedProj x) (h.fixed_proj_properties x x 0 1).1).choose)
  rw [hc, smul_box2, hinv g]

theorem polar_part_lipschitz (x y : h.W.M.F) : dist (h.normalizedFiltration x) (h.normalizedFiltration y) ≤ dist x y := by
  obtain ⟨hnx, hx, -⟩ := h.polar_part_decomposition x
  obtain ⟨hny, hy, -⟩ := h.polar_part_decomposition y
  have e := h.dist_sq_polar_fixed_split (h.normalizedFiltration x) (h.normalizedFiltration y) (fixedProj x) (fixedProj y) hnx hny (h.fixed_proj_globally_fixed x)
    (h.fixed_proj_globally_fixed y)
  rw [← hx, ← hy] at e
  nlinarith [dist_nonneg (x := h.normalizedFiltration x) (y := h.normalizedFiltration y), dist_nonneg (x := x) (y := y),
    sq_nonneg (dist (fixedProj x) (fixedProj y))]

theorem polar_part_eq_self_of_polar (x : h.W.M.F) (hx : InFixedPolar x) : h.normalizedFiltration x = x := by
  have h0 : fixedProj x = 0 := (AuxiliaryTheory.PrimeCoordinates.fixed_polar_iff_fixed_proj_eq_zero x).1 hx
  have e := (h.polar_part_decomposition x).2.1
  rw [h0, box_zero] at e
  exact e.symm

end Ext

end ZeroEstimates.Field
