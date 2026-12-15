/- Reading edition
Enumerates countably many generator requirements, extends finite compatible families by a
new pair, and shows each requirement can be satisfied after a one-step extension along a
dimension map.
-/

module

public import P.PrimeCoordinates.E.ExtremalWitnessConstruction

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Recurrence
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
section Images
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
theorem sum_certificate_of_affine_compat {d : EquivariantDimensionMap a b} {X Y Z : EquivariantFiltrationPair a} {X' Y' Z' : EquivariantFiltrationPair b} (h : IsCompatibleSum X Y Z)
    (hX : d.AffineCompatible X X') (hY : d.AffineCompatible Y Y') (hDataZ : d.AffineCompatible Z Z') : IsCompatibleSum X' Y' Z' := by
  have hc := (hX.realizations_compatible hY h.1).1
  have hs := hX.sum2 hY h (is_sum_box hc)
  exact ⟨hc, hDataZ.1.trans hs.1.symm, hDataZ.2.trans hs.2.symm⟩
theorem cancels_on_steps_of_gram_neg_sq (d : EquivariantDimensionMap a b) (X : EquivariantFiltrationPair a)
    (h : pairing2 (d.toFiltration3 (X.f 0)) (d.toFiltration3 (X.h 0)) = -norm2 (X.f 0) ^ 2) : d.CancelsOnSteps X :=
  box_eq_zero_of_norm_eq_inner_le (by rw [EquivariantDimensionMap.toFiltration3, EquivariantDimensionMap.toFiltration3, norm_toFiltration, norm_toFiltration, (norm_inner_dist_of_box_eq_zero X.of_equiv2).1])
    (by rw [h, EquivariantDimensionMap.toFiltration3, norm_toFiltration])
end Images

inductive CoordinateGenerator : Type
  | comb (i j : ℕ) (s t : ℚ≥0)
  | adj (i : ℕ)
  deriving Countable
instance : Nonempty CoordinateGenerator := ⟨.adj 0⟩
theorem exists_enumeration_infinitely_often : ∃ τ : ℕ → CoordinateGenerator, ∀ t m, ∃ n ≥ m, τ n = t := by
  obtain ⟨f, hf⟩ := exists_surjective_nat CoordinateGenerator
  refine ⟨fun n => f n.unpair.1, fun t m => ?_⟩
  obtain ⟨k, rfl⟩ := hf t
  exact ⟨Nat.pair k m, Nat.right_le_pair k m, by simp⟩

structure HasLocalProductExpansion (K : Type) [Field K] (p : ℕ) [Fact p.Prime] (n : ℕ) : Type 1 where
  O : AdmissibleData K (finitaryGL p)
  G : ℕ → EquivariantFiltrationPair O.a
  compat : ∀ i ≤ n, ∀ j ≤ n, Compatible3 (G i) (G j)
section Snoc
variable {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {G : ℕ → EquivariantFiltrationPair a} {n : ℕ} {W : EquivariantFiltrationPair a}
def extendFamily (G : ℕ → EquivariantFiltrationPair a) (n : ℕ) (W : EquivariantFiltrationPair a) (i : ℕ) : EquivariantFiltrationPair a := if i ≤ n then G i else W
theorem extendFamily_of_le {i : ℕ} (h : i ≤ n) : extendFamily G n W i = G i := ite_eq_left h
theorem extendFamily_succ : extendFamily G n W (n + 1) = W := ite_eq_right (Nat.not_succ_le_self n)
theorem compatible_extendFamily (h : ∀ i ≤ n, ∀ j ≤ n, Compatible3 (G i) (G j)) (hW : ∀ i ≤ n, Compatible3 (G i) W)
    (i j : ℕ) : Compatible3 (extendFamily G n W i) (extendFamily G n W j) := by
  unfold extendFamily; split_ifs with hi hj hj
  exacts [h i hi j hj, hW i hi, (hW j hj).symm, W.compatible_refl]
private theorem compatible_smul_left2 {X Y : EquivariantFiltrationPair a} (h : Compatible3 X Y) (s : ℝ≥0) : Compatible3 (s • X) Y :=
  ⟨Y.of_equiv2.compatible_smul h.1 s, Y.of_equiv2.compatible_smul h.2.1 s, Y.of_equiv2.compatible_smul h.2.2.1 s,
    Y.of_equiv2.compatible_smul h.2.2.2 s⟩
end Snoc

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
def ExtensionRequirement {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} (G : ℕ → EquivariantFiltrationPair a) (n : ℕ) : CoordinateGenerator → Prop
  | .comb i j s t => i ≤ n → j ≤ n → IsCompatibleSum ((s : ℝ≥0) • G i) ((t : ℝ≥0) • G j) (G (n + 1))
  | .adj i => i ≤ n → IsExtremalWitness (G i) (G (n + 1))
private theorem exists_extension_of_valid {n : ℕ} (S : HasLocalProductExpansion K p n) (W : EquivariantFiltrationPair S.O.a) (hW : ∀ i ≤ n, Compatible3 (S.G i) W)
    (t : CoordinateGenerator) (h : ExtensionRequirement (extendFamily S.G n W) n t) : ∃ (T : HasLocalProductExpansion K p (n + 1)) (d : EquivariantDimensionMap S.O.a T.O.a),
      (∀ i ≤ n, d.AffineCompatible (S.G i) (T.G i)) ∧ ExtensionRequirement T.G n t :=
  ⟨⟨S.O, extendFamily S.G n W, fun i _ j _ => compatible_extendFamily S.compat hW i j⟩, (EquivariantEmbedding.refl2 _).pushforward2,
    fun i hi => by dsimp only; rw [extendFamily_of_le hi]; exact ⟨rfl, rfl⟩, h⟩
variable [IsAlgClosed K]
theorem HasLocalProductExpansion.exists_power_series_correction {n : ℕ} (S : HasLocalProductExpansion K p n) (t : CoordinateGenerator) : ∃ (T : HasLocalProductExpansion K p (n + 1)) (d : EquivariantDimensionMap S.O.a T.O.a),
    (∀ i ≤ n, d.AffineCompatible (S.G i) (T.G i)) ∧ ExtensionRequirement T.G n t := by
  cases t with
  | comb i j s t =>
    by_cases hij : i ≤ n ∧ j ≤ n
    · have hc := (S.compat i hij.1 j hij.2).smul (s : ℝ≥0) (t : ℝ≥0)
      refine exists_extension_of_valid S (EquivariantFiltrationPair.box _ _ hc) (fun k hk => ?_) _ fun _ _ => ?_
      · exact ((is_sum_box hc).realizations_compatible (compatible_smul_left2 (S.compat i hij.1 k hk) _)
          (compatible_smul_left2 (S.compat j hij.2 k hk) _)).symm
      · rw [extendFamily_succ, extendFamily_of_le hij.1, extendFamily_of_le hij.2]; exact is_sum_box hc
    · exact exists_extension_of_valid S (S.G 0) (fun k hk => S.compat k hk 0 n.zero_le) _
        fun hi hj => (hij ⟨hi, hj⟩).elim
  | adj i =>
    by_cases hi : i ≤ n
    · obtain ⟨O', d, G', P, hd, hP, hConstruction⟩ := exists_extension_with_compatible_pair S.O (fun k : Fin (n + 1) => S.G k) (fun k l =>
        S.compat k (Nat.le_of_lt_succ k.2) l (Nat.le_of_lt_succ l.2)) ⟨i, Nat.lt_succ_of_le hi⟩
      refine ⟨⟨O', fun k => if hk : k < n + 1 then G' ⟨k, hk⟩ else P, fun k _ l _ => ?_⟩, d,
        fun k hk => ?_, fun _ => ?_⟩
      · split_ifs with hk hl hl
        exacts [((hd ⟨k, hk⟩).realizations_compatible (hd ⟨l, hl⟩)
          (S.compat k (Nat.le_of_lt_succ hk) l (Nat.le_of_lt_succ hl))).1, hP ⟨k, hk⟩,
          (hP ⟨l, hl⟩).symm, P.compatible_refl]
      · dsimp only; rw [dite_eq_left (Nat.lt_succ_of_le hk)]
        exact hd ⟨k, Nat.lt_succ_of_le hk⟩
      · dsimp only; rw [dite_eq_left (Nat.lt_succ_of_le hi), dite_eq_right (lt_irrefl _)]
        exact hConstruction
    · exact exists_extension_of_valid S (S.G 0) (fun k hk => S.compat k hk 0 n.zero_le) _ fun h => (hi h).elim

end AuxiliaryTheory.PrimeCoordinates.Recurrence
