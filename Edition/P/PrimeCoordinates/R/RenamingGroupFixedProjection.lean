/- Reading edition
Shows that the renaming group acts transitively on nondegenerate variables and fixes their
determined functions. It also proves fixed-point projection properties and derives
approximate order and shift invariance from single displacement bounds.
-/

module

public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.EventMeasure
open MetricCone

variable {Γ Δ : Type}

theorem exists_rename_of_nondegenerate [Fintype Γ] {E E' : SampleDomain → Γ} (h : Uniform2 E) (h' : Uniform2 E') :
    ∃ g : RenamingGroup, rename2 g E = E' :=
  conj' h.1 h'.1 fun c => by rw [h.2, h'.2]

theorem exists_rename_fixing_independent [Fintype Γ] {E E' : SampleDomain → Γ} {Z : SampleDomain → Δ} (h : Uniform2 E) (h' : Uniform2 E')
    (i : Indep E Z) (i' : Indep E' Z) : ∃ g : RenamingGroup, rename2 g E = E' ∧ rename2 g Z = Z :=
  Locality.conj_pair (i.1.pair2 i.2.1) (i'.1.pair2 i'.2.1) fun c => by
    simp only [Prod.ext_iff]; rw [i.2.2, i'.2.2, h.2, h'.2]

theorem rename_eq_of_determinedBy {g : RenamingGroup} {Z : SampleDomain → Γ} {E : SampleDomain → Δ} (h : determinedBy E Z) (hg : rename2 g Z = Z) :
    rename2 g E = E :=
  funext fun ω => h _ _ (congrFun hg ω)

theorem restrict_dependsOn (I : Finset CoordSlot) : DependsOn (restrictTo I) (I : Set CoordSlot) :=
  Locality.restrict_dependsOn I

theorem exists_nondegenerate_disjoint_support (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset CoordSlot) :
    ∃ (E : SampleDomain → Γ) (J : Finset CoordSlot), Disjoint I J ∧ Uniform2 E ∧ DependsOn E (J : Set CoordSlot) :=
  let ⟨E, J, hd, hE, hIndexJ⟩ := exists_disjoint_uniform_copy Γ I
  ⟨E, J, hd, hE, Locality.dependsOn_of_copySupport_is hIndexJ⟩

theorem exists_shift_sequence_of_indep [Fintype Γ] {E : SampleDomain → Γ} {Z : SampleDomain → Δ} (hE : Uniform2 E) (hi : Indep E Z) :
    ∃ (familySeq : ℕ → SampleDomain → Γ) (g : ℕ → RenamingGroup), familySeq 0 = E ∧ IndependentCopiesOver Z familySeq g := by
  obtain ⟨A, hA⟩ := hi.2.1
  obtain ⟨B, hB⟩ := hi.1
  have : Nonempty Γ := ⟨E (Classical.arbitrary _)⟩
  choose F J hd hF hIndexJ using exists_nondegenerate_disjoint_support Γ
  let U : ℕ → Finset CoordSlot := fun n => Nat.rec (A ∪ B) (fun _ S => S ∪ J S) n
  have mono : Monotone U := monotone_nat_of_le_succ fun _ => Finset.subset_union_left
  let familySeq : ℕ → SampleDomain → Γ := fun i => Nat.casesOn i E fun k => F (U k)
  have hu : ∀ i, Uniform2 (familySeq i) := fun i => by cases i; exacts [hE, hF _]
  have ind : ∀ i, Indep (familySeq i) (pair2 Z fun ω (l : Fin i) => familySeq l ω) := fun i => by
    cases i with
    | zero => exact hi.mono (fun _ _ e => e) fun _ _ e => Prod.ext e (funext fun l => l.elim0)
    | succ k =>
      have hU : A ∪ B ⊆ U k := mono (Nat.zero_le k)
      refine indep_of_disjoint_supports (hIndexJ (U k)) (fun x y hxy => Prod.ext ?_ (funext fun l => ?_))
        (hd _).symm
      · exact hA fun n hn => hxy n (hU (Finset.mem_union_left _ hn))
      · obtain ⟨_ | m, hm⟩ := l
        · exact hB fun n hn => hxy n (hU (Finset.mem_union_right _ hn))
        · exact hIndexJ (U m) fun n hn =>
            hxy n (mono (show m + 1 ≤ k by omega) (Finset.mem_union_right _ hn))
  choose g hg using fun i =>
    exists_rename_fixing_independent hE (hu i) hi ((ind i).mono (fun _ _ e => e) fun _ _ e => congrArg Prod.fst e)
  exact ⟨familySeq, g, rfl, fun i => (hg i).2, fun i => (hg i).1, ind⟩

private theorem nondegenerate_add_of_pair [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] {E : SampleDomain → Γ} {X : SampleDomain → Δ}
    (f : Δ → Γ) (h : Uniform2 (pair2 E X)) : Uniform2 fun ω => E ω + f (X ω) :=
  Locality.nondegenerate_fst_of_pair (E' := X) (Locality.nondegenerate_comp_equiv h
    { toFun := fun p => (p.1 + f p.2, p.2), invFun := fun p => (p.1 - f p.2, p.2),
      left_inv := fun p => by simp, right_inv := fun p => by simp })

variable {K : Type} [Field K] {W : EquivariantModel K} [Fintype Γ] [AddCommGroup Γ] {δ : ℝ}

theorem approx_le_of_one_uniform_pair {x y : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : SampleDomain → Γ}
    (h : Uniform2 (pair2 E E'))
    (hd : dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ) : ApproxLe δ x y := by
  intro F F' hF
  obtain ⟨g, e1, e2⟩ := Locality.conj_pair h.1 hF.1 fun c => by rw [h.2, hF.2]
  have hRenameSum : rename2 g (fun ω => E ω + E' ω) = fun ω => F ω + F' ω := by rw [← e1, ← e2]; rfl
  rw [← hRenameSum, ← e1, ← e2, ← hx g (fun ω => E ω + E' ω) (nondegenerate_add_of_pair id h),
    ← hx g _ (Locality.nondegenerate_fst_of_pair h), ← hy g _ (Locality.nondegenerate_snd_of_pair h), ← smul_box2,
    ← smul_box2, _root_.dist_smul]
  exact hd

theorem approx_shift_of_one_nondegenerate_pair [Fintype Δ] {x : (SampleDomain → Γ) → W.M.F} {y : (SampleDomain → Δ) → W.M.F} (hx : Eqv x)
    (hy : Eqv y) {f : Δ → Γ} {E : SampleDomain → Γ} {X : SampleDomain → Δ} (h : Uniform2 (pair2 E X))
    (hd : dist (x (fun ω => E ω + f (X ω)) ⊞₂ y X) (x E ⊞₂ y X) ≤ δ) (X' : SampleDomain → Δ)
    (hX' : Uniform2 X') : ApproxShiftInvariant δ x X' f (y X') := by
  intro F hF hi
  have hp : Uniform2 (pair2 F X') := ⟨hF.1.pair2 hi.2.1, fun c => by
    simp only [Prod.ext_iff]
    rw [hi.2.2, hF.2, hX'.2, Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]⟩
  obtain ⟨g, e1, e2⟩ := Locality.conj_pair h.1 hp.1 fun c => by rw [h.2, hp.2]
  have hRenameSum : rename2 g (fun ω => E ω + f (X ω)) = fun ω => F ω + f (X' ω) := by rw [← e1, ← e2]; rfl
  rw [← hRenameSum, ← e1, ← e2, ← hx g _ (nondegenerate_add_of_pair f h), ← hx g _ (Locality.nondegenerate_fst_of_pair h),
    ← hy g _ (Locality.nondegenerate_snd_of_pair h), ← smul_box2, ← smul_box2, _root_.dist_smul]
  exact hd

theorem stabilizer_proj_displacement_le {g : RenamingGroup} {Z : SampleDomain → Δ} (h : determinedBy Z (rename2 g Z)) (h' : determinedBy (rename2 g Z) Z)
    (v : W.M.F) : dist (g • stabilizerProj Z v) (stabilizerProj Z v) ≤ dist (g • v) v := by
  rw [smul_stabilizer_proj, stabilizer_proj_eq_of_mutual_dep h' h]
  simpa [stabilizerProj] using (CompleteCATZeroSpace.lipschitz_proj ((stabilizer_fixed_closed_subcone Z).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone Z).2)).dist_le_mul (g • v) v

theorem fixed_proj (Z : SampleDomain → Δ) (v : W.M.F) : Invariant2 Z (stabilizerProj Z v) :=
  CompleteCATZeroSpace.proj_mem ((stabilizer_fixed_closed_subcone Z).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone Z).2) v

theorem stabilizer_proj_eq_of_fixed2 {Z : SampleDomain → Δ} {v : W.M.F} (h : Invariant2 Z v) : stabilizerProj Z v = v :=
  CompleteCATZeroSpace.proj_eq_self ((stabilizer_fixed_closed_subcone Z).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone Z).2) h

theorem fixed_box {Z : SampleDomain → Δ} {x y : W.M.F} (hx : Invariant2 Z x) (hy : Invariant2 Z y) : Invariant2 Z (x ⊞₂ y) :=
  fun g hg => by rw [smul_box2, hx g hg, hy g hg]

theorem fixed_smul {Z : SampleDomain → Δ} {x : W.M.F} (hx : Invariant2 Z x) (c : ℝ≥0) : Invariant2 Z (c • x) :=
  fun g hg => by rw [smul_comm, hx g hg]

end AuxiliaryTheory.PrimeCoordinates.EventMeasure
