/- Reading edition
Constructs renamings and independent copies of nondegenerate variables, transfers shift
estimates from one pair and bounds displacement after projection onto stabilizer fixed
points.
-/

module

public import P.PrimeCoordinates.A.ApproximateShiftOrderAndStabilizerProjection

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.IteratedContraction
open MetricCone

variable {Γ Δ : Type}

theorem exists_rename_of_nondegenerate [Fintype Γ] {E E' : SampleDomain → Γ} (h : Uniform2 E) (h' : Uniform2 E') : ∃ g : RenamingGroup, rename2 g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm

theorem exists_rename_fixing_independent [Fintype Γ] {E E' : SampleDomain → Γ} {Z : SampleDomain → Δ} (h : Uniform2 E) (h' : Uniform2 E') (i : Indep E Z)
    (i' : Indep E' Z) : ∃ g : RenamingGroup, rename2 g E = E' ∧ rename2 g Z = Z := by
  have law : ApproxEqualJointLaws (pair2 E Z) (pair2 E' Z) := fun c => by
    simp only [Prod.ext_iff]
    rw [i.2.2, i'.2.2, h.2, h'.2]
  obtain ⟨g, hg⟩ := conj' (h.1.pair2 i.2.1) (h'.1.pair2 i.2.1) law
  exact ⟨g, congrArg (Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ ·) hg⟩

theorem rename_eq_of_determinedBy {g : RenamingGroup} {Z : SampleDomain → Γ} {E : SampleDomain → Δ} (h : determinedBy E Z) (hg : rename2 g Z = Z) : rename2 g E = E :=
  funext fun ω => h _ _ (congrFun hg ω)

theorem restrict_dependsOn (I : Finset CoordSlot) : DependsOn (restrictTo I) (I : Set CoordSlot) :=
  fun _ _ h => funext fun n => h n n.2

theorem exists_nondegenerate_disjoint_support (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset CoordSlot) :
    ∃ (E : SampleDomain → Γ) (J : Finset CoordSlot), Disjoint I J ∧ Uniform2 E ∧ DependsOn E (J : Set CoordSlot) := by
  obtain ⟨E, J, hd, hE, hB⟩ := exists_disjoint_uniform_copy Γ I
  refine ⟨E, J, hd, hE, fun ω ω' h => ?_⟩
  have ker : Setoid.ker E = Setoid.ker (restrictTo J) := hB.trans (ker_rename 1 (restrictTo J)).symm
  have : Setoid.ker E ω ω' := ker ▸ restrict_dependsOn J h
  exact this

theorem exists_shift_sequence_of_indep [Fintype Γ] {E : SampleDomain → Γ} {Z : SampleDomain → Δ} (hE : Uniform2 E) (hi : Indep E Z) :
    ∃ (weightedWittMinor : ℕ → SampleDomain → Γ) (g : ℕ → RenamingGroup), weightedWittMinor 0 = E ∧ IndependentCopiesOver Z weightedWittMinor g := by
  classical
  have : Nonempty Γ := ⟨E default⟩
  obtain ⟨I, hI⟩ := hE.1.pair2 hi.2.1
  obtain ⟨f, hf, hSeqSpec⟩ := exists_seq_of_forall_finset_exists
    (fun x : (SampleDomain → Γ) × Finset CoordSlot => Uniform2 x.1 ∧ DependsOn x.1 (x.2 : Set CoordSlot) ∧ Disjoint I x.2)
    (fun x y => Disjoint x.2 y.2) fun s _ => by
      obtain ⟨E', J, hd, hEPrime, dep⟩ := exists_nondegenerate_disjoint_support Γ (I ∪ s.biUnion Prod.snd)
      rw [Finset.disjoint_union_left, Finset.disjoint_biUnion_left] at hd
      exact ⟨(E', J), ⟨hEPrime, dep, hd.1⟩, hd.2⟩
  let weightedWittMinor : ℕ → SampleDomain → Γ := fun l => Nat.casesOn l E fun l => (f l).1
  have hFamily : ∀ l, Uniform2 (weightedWittMinor l) := fun l => by cases l; exacts [hE, (hf _).1]
  have ind : ∀ i, Indep (weightedWittMinor i) (pair2 Z fun ω (l : Fin i) => weightedWittMinor l ω) := by
    rintro (_ | i)
    · exact hi.mono (fun _ _ h => h) fun _ _ h => Prod.ext h (funext fun l => l.elim0)
    · refine indep_of_disjoint_supports (I' := I ∪ (Finset.range i).biUnion fun l => (f l).2) (hf i).2.1 ?_ ?_
      · intro ω ω' h
        have e := hI fun n hn => h n (by simp [Finset.mem_coe.1 hn])
        refine Prod.ext (congrArg Prod.snd e) (funext fun ⟨l, hl⟩ => ?_)
        cases l with
        | zero => exact congrArg Prod.fst e
        | succ l =>
          refine (hf l).2.1 fun n hn => h n ?_
          simp only [Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Set.mem_iUnion]
          exact .inr ⟨l, by simpa using hl, hn⟩
      · rw [Finset.disjoint_union_right, Finset.disjoint_biUnion_right]
        exact ⟨(hf i).2.2.symm, fun l hl => (hSeqSpec l i (Finset.mem_range.1 hl)).symm⟩
  choose g move keep using fun l => exists_rename_fixing_independent hE (hFamily l) hi
    ((ind l).mono (fun _ _ h => h) fun _ _ h => congrArg Prod.fst h)
  exact ⟨weightedWittMinor, g, rfl, keep, move, ind⟩

variable {K : Type} [Field K] {W : EquivariantModel K} [Fintype Γ] [AddCommGroup Γ] {δ : ℝ}

theorem approx_le_of_one_uniform_pair {x y : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : SampleDomain → Γ} (h : Uniform2 (pair2 E E'))
    (hd : dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ) : ApproxLe δ x y := fun F F' hF => by
  obtain ⟨g, hg⟩ := exists_rename_of_nondegenerate h hF
  obtain rfl : rename2 g E = F := congrArg (Prod.fst ∘ ·) hg
  obtain rfl : rename2 g E' = F' := congrArg (Prod.snd ∘ ·) hg
  obtain ⟨hE, hEPrime, hi⟩ := nondegenerate_pair_iff.1 h
  have sum : Uniform2 fun ω => E ω + E' ω := (hi.shearMatrix hE fun c => Equiv.addRight c).1
  rw [← dist_smul g, smul_box2, smul_box2, hx g _ sum, hx g _ hE, hy g _ hEPrime] at hd
  exact hd

theorem approx_shift_of_one_nondegenerate_pair [Fintype Δ] {x : (SampleDomain → Γ) → W.M.F} {y : (SampleDomain → Δ) → W.M.F} (hx : Eqv x) (hy : Eqv y)
    {f : Δ → Γ} {E : SampleDomain → Γ} {X : SampleDomain → Δ} (h : Uniform2 (pair2 E X))
    (hd : dist (x (fun ω => E ω + f (X ω)) ⊞₂ y X) (x E ⊞₂ y X) ≤ δ) (X' : SampleDomain → Δ) (hX' : Uniform2 X') :
    ApproxShiftInvariant δ x X' f (y X') := fun F hF hi' => by
  obtain ⟨g, hg⟩ := exists_rename_of_nondegenerate h (nondegenerate_pair_iff.2 ⟨hF, hX', hi'⟩)
  obtain rfl : rename2 g E = F := congrArg (Prod.fst ∘ ·) hg
  obtain rfl : rename2 g X = X' := congrArg (Prod.snd ∘ ·) hg
  obtain ⟨hE, hX, hi⟩ := nondegenerate_pair_iff.1 h
  have sum : Uniform2 fun ω => E ω + f (X ω) := (hi.shearMatrix hE fun c => Equiv.addRight (f c)).1
  rw [← dist_smul g, smul_box2, smul_box2, hx g _ sum, hx g _ hE, hy g _ hX] at hd
  exact hd

theorem stabilizer_proj_displacement_le {g : RenamingGroup} {Z : SampleDomain → Δ} (h : determinedBy Z (rename2 g Z)) (h' : determinedBy (rename2 g Z) Z) (v : W.M.F) :
    dist (g • stabilizerProj Z v) (stabilizerProj Z v) ≤ dist (g • v) v := by
  rw [smul_stabilizer_proj, ← stabilizer_proj_eq_of_mutual_dep h h']
  simpa [stabilizerProj] using (CompleteCATZeroSpace.lipschitz_proj ((stabilizer_fixed_closed_subcone Z).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone Z).2)).dist_le_mul (g • v) v

theorem fixed_proj (Z : SampleDomain → Δ) (v : W.M.F) : Invariant2 Z (stabilizerProj Z v) := (subcone_projection_estimates (stabilizer_fixed_closed_subcone Z).1 (stabilizer_fixed_closed_subcone Z).2 v).1

theorem stabilizer_proj_eq_of_fixed2 {Z : SampleDomain → Δ} {v : W.M.F} (h : Invariant2 Z v) : stabilizerProj Z v = v :=
  CompleteCATZeroSpace.proj_eq_self ((stabilizer_fixed_closed_subcone Z).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone Z).2) h

theorem fixed_box {Z : SampleDomain → Δ} {x y : W.M.F} (hx : Invariant2 Z x) (hy : Invariant2 Z y) : Invariant2 Z (x ⊞₂ y) :=
  (stabilizer_fixed_closed_subcone Z).1.box x hx y hy

theorem fixed_smul {Z : SampleDomain → Δ} {x : W.M.F} (hx : Invariant2 Z x) (c : ℝ≥0) : Invariant2 Z (c • x) := (stabilizer_fixed_closed_subcone Z).1.smul c x hx

end AuxiliaryTheory.PrimeCoordinates.IteratedContraction
