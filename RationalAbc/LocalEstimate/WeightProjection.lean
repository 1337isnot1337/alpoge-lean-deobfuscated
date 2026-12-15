import RationalAbc.LocalEstimate.WeightPairs
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Delete one coordinate and split off its line

Archive P.M83263. For complementary A and A', replace B by the sum of
its projection to A' and its intersection with A. Joining or meeting
with A gives the same answer as before. P.M24690:152–172 applies this
to a coordinate line and its complementary hyperplane.

Every submodule of a cyclic submodule is a level span. Pull it back to
an ideal of ℤ/p^(m+1)ℤ and use the classification of divisors of a prime
power. No assumption that the initial vector is primitive is needed.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
namespace LinearSystems.Coordinates.GaussianGrid.WeightProjection
open BlockSubmodule

section Lattice
variable {α : Type*} [Lattice α] [BoundedOrder α] [IsModularLattice α] {A A' : α} (c : IsCompl A A') (B : α)
include c

theorem join_projection : ((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊔ A = B ⊔ A := by
  rw [sup_assoc, sup_eq_right.2 (inf_le_right : B ⊓ A ≤ A), inf_sup_assoc_of_le _ le_sup_right,
    c.symm.sup_eq_top, inf_top_eq]

theorem meet_projection : ((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊓ A = B ⊓ A := by
  rw [sup_comm, sup_inf_assoc_of_le _ inf_le_right, inf_assoc, c.symm.inf_eq_bot, inf_bot_eq, sup_bot_eq]
end Lattice

variable {p m : ℕ} [Fact p.Prime] {N N' : BlockSubmodule p m} {a : ℕ}

theorem ideal_eq_prime_power {n : ℕ} (I : Ideal (ZMod (p ^ n))) : ∃ i ≤ n, I = .span {(p : ZMod (p ^ n)) ^ i} := by
  have surj : Function.Surjective (Int.castRingHom (ZMod (p ^ n))) := ZMod.ringHom_surjective _
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (I.comap (Int.castRingHom (ZMod (p ^ n))))).principal
  have dvd : d ∣ (p : ℤ) ^ n := by
    rw [← Ideal.mem_span_singleton, ← Ideal.submodule_span_eq, ← hd, Ideal.mem_comap, ← Nat.cast_pow, map_natCast,
      ZMod.natCast_self]
    exact I.zero_mem
  obtain ⟨i, hi, assoc⟩ := (dvd_prime_pow (Nat.prime_iff_prime_int.1 Fact.out) n).1 dvd
  refine ⟨i, hi, ?_⟩
  rw [← I.map_comap_of_surjective _ surj, hd, Ideal.submodule_span_eq, Ideal.span_singleton_eq_span_singleton.2 assoc,
    Ideal.map_span, Set.image_singleton, map_pow, map_natCast]

theorem submodule_of_line {v : BlockVector p m} (h : N ≤ vectorSpan v) : ∃ j ≤ m + 1, N = levelSpan v j := by
  obtain ⟨i, hi, e⟩ := ideal_eq_prime_power (N.comap (LinearMap.toSpanSingleton _ _ v))
  refine ⟨m + 1 - i, Nat.sub_le _ _, ?_⟩
  rw [← Submodule.map_comap_eq_self (h.trans (LinearMap.span_singleton_eq_range _ _ v).le), e, levelSpan,
    Nat.sub_sub_self hi, ← Ideal.submodule_span_eq, Submodule.map_span, Set.image_singleton]
  rfl

theorem levelSpan_le (v : BlockVector p m) (j : ℕ) : levelSpan v j ≤ vectorSpan v :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))

theorem disjoint_of_le_hyperplane {g : BlockFrame p m} {l : ℕ} (h : N ≤ frameHyperplane g l) (j : ℕ) : Disjoint N (levelSpan (frameVector g l) j) :=
  (isCompl_line_hyperplane g l).disjoint.symm.mono h (levelSpan_le _ j)

theorem other_line_le_hyperplane (g : BlockFrame p m) {l l' : ℕ} (h : l' ≠ l) : vectorSpan (frameVector g l') ≤ frameHyperplane g l :=
  Submodule.span_mono (Set.singleton_subset_iff.2 ⟨l', h, rfl⟩)

theorem isCompl_basis_hyperplane (a : ℕ) : IsCompl (vectorSpan (basisVector a) : BlockSubmodule p m) (frameHyperplane 1 a) := isCompl_line_hyperplane 1 a

theorem image_eraseCoordinate (B : BlockSubmodule p m) (a : ℕ) : B.map (eraseCoordinate a) = (B ⊔ vectorSpan (basisVector a)) ⊓ frameHyperplane 1 a := by
  have erase_apply : ∀ v : BlockVector p m, eraseCoordinate a v = v - v a • basisVector a := fun v => by simp [eraseCoordinate, basisVector]
  have line : ∀ r : ZMod (p ^ (m + 1)), r • basisVector a ∈ (vectorSpan (basisVector a) : BlockSubmodule p m) :=
    fun r => Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)
  ext w
  rw [Submodule.mem_map, Submodule.mem_inf, show w ∈ frameHyperplane (1 : BlockFrame p m) a ↔ w a = 0 from mem_standardHyperplane]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [erase_apply]
    exact ⟨Submodule.sub_mem _ (Submodule.mem_sup_left hv) (Submodule.mem_sup_right (line _)), by simp [basisVector]⟩
  · rintro ⟨hw, h0⟩
    obtain ⟨v, hv, z, hz, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have hr : r = -v a := eq_neg_of_add_eq_zero_right (by simpa [basisVector] using h0)
    exact ⟨v, hv, by rw [erase_apply, hr, neg_smul, sub_eq_add_neg]⟩

theorem gradedBy_single (h : N ≤ frameHyperplane 1 a) (h' : N' ≤ vectorSpan (basisVector a)) (c : ℤ) : GradedBy (Finsupp.single a c) (N ⊔ N') := by
  refine le_antisymm (sup_le ?_ ?_) (iSup_le fun _ => inf_le_left)
  · refine le_iSup_of_le 0 (le_inf le_sup_left fun v hv => ?_)
    refine (Finsupp.mem_supported' _ _).2 fun l hl => ?_
    obtain rfl : l = a := by_contra fun ne => hl (Finsupp.single_eq_of_ne ne)
    exact mem_standardHyperplane.1 (h hv)
  · refine le_iSup_of_le c (le_inf le_sup_right (h'.trans ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)))
    exact Finsupp.single_mem_supported _ _ Finsupp.single_eq_same

theorem off_coordinate {l : ℕ} (h : l ≠ a) : AvoidsOrContains 1 a (vectorSpan (basisVector l) : BlockSubmodule p m) ∧ AvoidsOrContains 1 a (frameHyperplane 1 l : BlockSubmodule p m) :=
  ⟨.inl ⟨Submodule.fg_span_singleton _, other_line_le_hyperplane 1 h⟩, .inr ⟨frameHyperplane_containsTail 1 l, Submodule.subset_span ⟨a, h.symm, rfl⟩⟩⟩

end LinearSystems.Coordinates.GaussianGrid.WeightProjection
end RationalAbcReading.LocalGeometry
end
