/- Reading edition
Embeds EquivariantFiltrationPair into disjoint coordinate copies with diagonal
pairings, builds ProfileRealization from integral Gram pairings on [1, p), and forms
finite sums of compatible pairs preserving extremality when orthogonal and M.mass2 = 1.
-/

module

public import P.PrimeCoordinates.N.NormalizedScalingAndProfileIntegrability
public import P.PrimeCoordinates.D.DiagonalActionsOnDisjointCoordinates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.NormalizedScaling
open MetricCone EquivariantFiltrationPair
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {L : Type}

theorem linearIndependent_e_pair {i j : ℕ} (h : i ≠ j) : LinearIndependent (ZMod p) ![e p i, e p j] :=
  LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa [h] using congrArg (coordForm2 p i) hst, by simpa [h.symm] using congrArg (coordForm2 p j) hst⟩

theorem cancels_at_of_compatible {X Y : EquivariantFiltrationPair a} (h : Compatible3 X Y) (i j : ℕ) : Y.cancelsAt i (X.f j) ∧ Y.cancelsAt i (X.h j) := by
  rcases eq_or_ne i j with rfl | ne
  · exact ⟨h.cancelsOnSteps_F (admissible_coordForm i) (by simp) (e_ne_zero2 i) (.inr ⟨1, (one_smul _ _).symm⟩),
      h.cancelsOnSteps_H (admissible_coordForm i) (by simp) (admissible_coordForm i) (.inr ⟨1, (one_smul _ _).symm⟩)⟩
  · exact ⟨h.cancelsOnSteps_F (admissible_coordForm i) (by simp) (e_ne_zero2 j) (.inl (by simp [ne])),
      h.cancelsOnSteps_H (admissible_coordForm i) (by simp) (admissible_coordForm j) (.inl (by simp [ne.symm]))⟩

section Block
variable [Fintype L] {t : L → ℕ ↪ ℕ} (ht : HasDisjointRanges t) {δ : finitaryGL p →* finitaryGL p} (hδ : IsDiagonalCopyAction t Finset.univ δ)
include ht hδ
theorem filtrationPairAxioms_embed (X : EquivariantFiltrationPair a) (l : L) :
    FiltrationPairAxioms (a.comp δ) (fun d => X.F (embedVector (t l) d)) fun φ => X.H (embedForm (t l) φ) :=
  { reindex_axioms X (t l) with
    F_equivariant g d hd := by rw [GroupAction2.induced_comp, X.F_equivariant _ _ (embedVector_ne_zero hd), (hδ g).1 l (Finset.mem_univ l)]
    G_equivariant g φ hφ := (X.G_equivariant _ _ (hφ.embedForm _)).trans (congrArg X.H (hδ.dualAction ht g l φ)) }
def coordCopy (X : EquivariantFiltrationPair a) (l : L) : EquivariantFiltrationPair (a.comp δ) := (filtrationPairAxioms_embed ht hδ X l).toPair
theorem coordCopy_f (X : EquivariantFiltrationPair a) (l : L) (i : ℕ) : (coordCopy ht hδ X l).f i = X.f (t l i) := reindex_f X (t l) i
theorem coordCopy_h (X : EquivariantFiltrationPair a) (l : L) (i : ℕ) : (coordCopy ht hδ X l).h i = X.h (t l i) := reindex_h X (t l) i
theorem compatible_coordCopy {X Y : EquivariantFiltrationPair a} (h : Compatible3 X Y) (l l' : L) : Compatible3 (coordCopy ht hδ X l) (coordCopy ht hδ Y l') := by
  simp only [Compatible3, cancelsAt, coordCopy_f, coordCopy_h]
  exact ⟨(cancels_at_of_compatible h _ _).1, (cancels_at_of_compatible h _ _).2, (cancels_at_of_compatible h _ _).1, (cancels_at_of_compatible h _ _).2⟩
theorem pairing_coordCopy_eq_ite [DecidableEq L] {X Y : EquivariantFiltrationPair a} (h : Compatible3 X Y) (l l' : L) :
    pairing4 (coordCopy ht hδ X l) (coordCopy ht hδ Y l') = if l = l' then pairing4 X Y else 0 := by
  rw [pairing4, coordCopy_f, coordCopy_f]
  split_ifs with e
  · exact e ▸ h.gram_F_F_same (e_ne_zero2 _)
  · exact h.gram_F_F_of_linearIndependent (linearIndependent_e_pair fun e' => Set.disjoint_left.1 (ht e) ⟨0, rfl⟩ ⟨0, e'.symm⟩)
end Block

section Products
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {m : Measure ℝ} [IsFiniteMeasure m]
  (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {f : BoundedProfile (p := p) → X}
  (hf : ∀ γ γ', pairing2 (f γ) (f γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)
include supp hf
theorem map_add_of_gram_integral {γ γ' sumProfile : BoundedProfile} (h : ∀ μ, sumProfile.1 μ = γ.1 μ + γ'.1 μ) : f sumProfile = f γ ⊞₂ f γ' := by
  have add : ∀ η, pairing2 (f η) (f sumProfile) = pairing2 (f η) (f γ) + pairing2 (f η) (f γ') := fun η => by
    rw [hf, hf, hf, ← integral_add (integrable_mul_of_admissible supp η.2 γ.2) (integrable_mul_of_admissible supp η.2 γ'.2)]
    simp only [h, NNReal.coe_add, mul_add]
  have sq : norm2 (f γ ⊞₂ f γ') ^ 2 = norm2 (f sumProfile) ^ 2 := by
    rw [normOf_box_sq, ← inner_self, ← inner_self, ← inner_self, add, inner_comm (f sumProfile), inner_comm (f sumProfile), add, add,
      inner_comm (f γ') (f γ)]
    ring
  exact eq_add_of_norm_le ((sq_le_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1 sq.ge) (by rw [sq, ← inner_self, add])
omit supp [Fact p.Prime] [IsFiniteMeasure m] in
theorem map_smul_of_gram_integral {c : ℝ≥0} {γ γ' : BoundedProfile} (h : ∀ μ, γ'.1 μ = c * γ.1 μ) : f γ' = c • f γ := by
  have mul : ∀ η, pairing2 (f η) (f γ') = c * pairing2 (f η) (f γ) := fun η => by
    rw [hf, hf, ← integral_const_mul]
    simp only [h, NNReal.coe_mul, mul_left_comm]
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self, inner_smul_smul, inner_smul_right2, mul, inner_comm (f γ'), mul]
  ring
end Products

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
def profileRealizationOfIntegralPairing (P : BoundedProfile (p := p) → EquivariantFiltrationPair a) (m : Measure ℝ) [fin : IsFiniteMeasure m]
    (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (hc : ∀ γ γ', Compatible3 (P γ) (P γ'))
    (hip : ∀ γ γ', pairing4 (P γ) (P γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)
    (hPreservesExtremal : ∀ (I : Set ℝ) (γ : BoundedProfile), (∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) → (P γ).IsExtremal) :
    ProfileRealization (P (.const 1)) :=
  have hipH := fun γ γ' => ((hc γ γ').gram_H_H_same (admissible_coordForm 0)).trans (hip γ γ')
  { m := m, fin := fin, supp := supp, realize := P, inner_eq_integral_mul := hip, one := ⟨rfl, rfl⟩, indicator_profile := hPreservesExtremal
    add γ γ' _ h := ⟨hc γ γ', map_add_of_gram_integral supp hip h, map_add_of_gram_integral supp hipH h⟩
    smul _ _ _ h := ⟨map_smul_of_gram_integral hip h, map_smul_of_gram_integral hipH h⟩ }

variable [IsAlgClosed K]
private theorem exists_compatible_list_box_sum (hM : M.mass2 = 1) (X₀ : EquivariantFiltrationPair a) (Y : L → EquivariantFiltrationPair a) (hc : ∀ i j, Compatible3 (Y i) (Y j))
    {s : List L} (hs : s.Nodup) : ∃ Z : EquivariantFiltrationPair a, (∀ d, Z.F d = (s.map fun i => (Y i).F d).foldr (· ⊞₂ ·) 0) ∧
      (∀ φ, Z.H φ = (s.map fun i => (Y i).H φ).foldr (· ⊞₂ ·) 0) ∧
      (∀ V, (∀ i, Compatible3 (Y i) V) → Compatible3 Z V ∧ pairing4 Z V = (s.map fun i => pairing4 (Y i) V).sum) ∧
      ((∀ i j, i ≠ j → pairing4 (Y i) (Y j) = 0) → (∀ i, (Y i).IsExtremal) → Z.IsExtremal) := by
  induction s with
  | nil =>
    refine ⟨(0 : ℝ≥0) • X₀, by simp, by simp, fun V _ => ⟨?_, by simp [pairing4, EquivariantFiltrationPair.f]⟩, fun _ _ => extremal_zero_smul hM X₀⟩
    have : V.cancelsAt 0 0 := (V.isOpposite_base.compatible_iff_inner_add_eq_zero 0).2 (by simp)
    simp only [Compatible3, smul_F, smul_H, MetricCone.zero_smul2, this, and_self]
  | cons i s ih =>
    obtain ⟨hi, hs⟩ := List.nodup_cons.1 hs
    obtain ⟨Z, hF, hH, hV, hU⟩ := ih hs
    obtain ⟨hZCompat, hYSpec⟩ := hV (Y i) fun j => hc j i
    have sum := is_sum_box hZCompat.symm
    refine ⟨(Y i).box Z hZCompat.symm, fun d => congrArg ((Y i).F d ⊞₂ ·) (hF d), fun φ => congrArg ((Y i).H φ ⊞₂ ·) (hH φ),
      fun V h => ⟨sum.realizations_compatible (h i) (hV V h).1, ?_⟩, fun hOrth hYExtremal => IsExtremal.sum2 hM sum ?_ (hYExtremal i) (hU hOrth hYExtremal)⟩
    · rw [sum.pairing4 (h i) (hV V h).1, (hV V h).2, List.map_cons, List.sum_cons]
    · rw [pairing4, inner_comm]
      refine hYSpec.trans (List.sum_eq_zero fun x hx => ?_)
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact hOrth j i fun e => hi (e ▸ hj)

theorem exists_compatible_box_sum [Fintype L] (hM : M.mass2 = 1) (X₀ : EquivariantFiltrationPair a) (Y : L → EquivariantFiltrationPair a)
    (hc : ∀ i j, Compatible3 (Y i) (Y j)) : ∃ Z : EquivariantFiltrationPair a, (∀ d, Z.F d = coneSum Finset.univ fun i => (Y i).F d) ∧
      (∀ φ, Z.H φ = coneSum Finset.univ fun i => (Y i).H φ) ∧
      (∀ V, (∀ i, Compatible3 (Y i) V) → Compatible3 Z V ∧ pairing4 Z V = ∑ i, pairing4 (Y i) V) ∧
      ((∀ i j, i ≠ j → pairing4 (Y i) (Y j) = 0) → (∀ i, (Y i).IsExtremal) → Z.IsExtremal) := by
  simpa only [Finset.sum_map_toList, coneSum] using exists_compatible_list_box_sum hM X₀ Y hc (Finset.nodup_toList Finset.univ)

end AuxiliaryTheory.PrimeCoordinates.NormalizedScaling
