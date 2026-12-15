import RationalAbc.TupleCoupling

/-!
# Renaming the coordinates of a sample

A permutation supported on I is a bijection on the finite tuples
read from I. An event may use other coordinates too. Enlarge I by
the support of the event before counting the tuples in it.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

noncomputable section

namespace RationalAbcReading.Preliminary.ResidueSampling

namespace Coordinates

-- Project 11 · P.M64137 · lines 35–44
-- The first clause fixes every coordinate outside I. The second
-- clause says that the new entries in I only use the old ones in I.
def Renaming (g : Equiv.Perm Outcome) (I : Finset Index) : Prop :=
  (∀ ω n, n ∉ I → g ω n = ω n) ∧ ∀ ω ω', read I ω = read I ω' → read I (g ω) = read I (g ω')

variable {g : Equiv.Perm Outcome} {I J : Finset Index}

-- Project 11 · P.M85227 · lines 21–22
theorem Renaming.mono (hg : Renaming g I) (sub : I ⊆ J) : Renaming g J := by
  refine ⟨fun ω n hn => hg.1 ω n fun h => hn (sub h), ?_⟩
  intro ω ω' agree
  funext n
  by_cases hn : n.val ∈ I
  · have eq : read I ω = read I ω' :=
      funext fun m => congrFun agree ⟨m, sub m.2⟩
    exact congrFun (hg.2 _ _ eq) ⟨n, hn⟩
  · exact (hg.1 ω n hn).trans ((congrFun agree n).trans (hg.1 ω' n hn).symm)

-- Project 11 · P.M17797 · lines 78–87, 126–135
-- The map on finite tuples is onto. Extend an arbitrary target by
-- zeros, take its preimage, and keep only the coordinates in I.
theorem Renaming.permutation (hg : Renaming g I) :
    ∃ e : Equiv.Perm (Values I), ∀ ω, read I (g ω) = e (read I ω) := by
  let f : Values I → Values I := fun x => read I (g (extend I x))
  have eq (ω) : read I (g ω) = f (read I ω) := hg.2 _ _ (read_extend I _).symm
  have onto : Function.Surjective f := by
    intro x
    refine ⟨read I (g.symm (extend I x)), ?_⟩
    rw [← eq, g.apply_symm_apply, read_extend]
  exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr onto, onto⟩, eq⟩

theorem IsLocal.rename {Γ : Type} {Z : Outcome → Γ} (hz : IsLocal Z) (hg : Renaming g I) :
    IsLocal (Z ∘ g) := by
  obtain ⟨J, hj⟩ := hz
  refine ⟨I ∪ J, fun ω ω' h => hj ?_⟩
  have eq := (hg.mono (J := I ∪ J) Finset.subset_union_left).2 ω ω'
    (funext fun n => h n n.2)
  exact fun n hn => congrFun eq ⟨n, Finset.mem_union_right _ hn⟩

-- Project 11 · P.M17797 · lines 126–135
theorem probability_rename {D : Outcome → Prop} (hd : IsLocal D) (hg : Renaming g I) :
    probability (D ∘ g) = probability D := by
  obtain ⟨J, hj⟩ := hd
  let K := I ∪ J
  have hk : DependsOn D (K : Set Index) := hj.mono (by simp [K])
  obtain ⟨e, he⟩ := (hg.mono (J := K) Finset.subset_union_left).permutation
  let B : Values K → Prop := D ∘ extend K
  have eq (ω) : B (read K ω) = D ω := extend_read hk ω
  calc
    probability (D ∘ g) = probability (fun ω => B (e (read K ω))) :=
      congrArg probability (funext fun ω => by rw [Function.comp_apply, ← he, eq])
    _ = FiniteLaw.probability (fun x => B (e x)) := probability_read K (fun x => B (e x))
    _ = FiniteLaw.probability B := probability_equiv e B
    _ = probability D := (probability_read K B).symm.trans (congrArg probability (funext eq))

-- Project 11 · P.M74183 · lines 18–19
theorem Uniform.rename {Γ : Type} [Fintype Γ] {E : Outcome → Γ} (hu : Uniform E)
    (hg : Renaming g I) : Uniform (E ∘ g) :=
  ⟨hu.1.rename hg, fun c => (probability_rename (hu.1.comp (· = c)) hg).trans (hu.2 c)⟩

end Coordinates

-- Reindexing is by the inverse permutation in the original action.
-- Here r denotes the map used in precomposition, including that inverse.
def Reindexes {X : Experiment} (h : X = Coordinates.experiment) (r : X.Ω → X.Ω) : Prop :=
  ∃ (g : Equiv.Perm Coordinates.Outcome) (I : Finset Coordinates.Index), Coordinates.Renaming g I ∧
    (congrArg (fun Y : Experiment => Y.Ω → Y.Ω) h).mp r = g

-- Project 11 · P.M66921 · lines 30–32, 113–118
theorem Reindexes.coupled {X : Experiment} {h : X = Coordinates.experiment} {r : X.Ω → X.Ω}
    {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q]
    {Z : σ → X.Ω → ℤ} {E : σ → X.Ω → ZMod q} {p : ℝ}
    (hR : Reindexes h r) (hl : ∀ α, X.localMap (Z α))
    (hu : X.uniform fun ω α => E α ω)
    (hp : X.probability (fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤ p) :
    (X.uniform fun ω α => E α (r ω)) ∧
      X.probability (fun ω => ∃ α, E α (r ω) ≠ (Z α (r ω) : ZMod q)) ≤ p := by
  subst X
  obtain ⟨g, I, hg, hr⟩ := hR
  change r = ⇑g at hr
  subst r
  change Coordinates.Uniform (fun ω α => E α ω) at hu
  have localZ : Coordinates.IsLocal (fun ω α => Z α ω) := Coordinates.IsLocal.tuple hl
  obtain ⟨J, hj, hj'⟩ := Coordinates.common_support hu.1 localZ
  have localPair : Coordinates.IsLocal fun ω => ((fun α => E α ω), fun α => Z α ω) :=
    ⟨J, fun _ _ e => Prod.ext (hj e) (hj' e)⟩
  have bad := localPair.comp fun x => ∃ α, x.1 α ≠ (x.2 α : ZMod q)
  exact ⟨hu.rename hg, (Coordinates.probability_rename bad hg).le.trans hp⟩

-- Project 11 · P.M17797 · lines 78–87
theorem Reindexes.local_map {X : Experiment} {h : X = Coordinates.experiment}
    {r : X.Ω → X.Ω} {Γ : Type} {Z : X.Ω → Γ} (hr : Reindexes h r)
    (hz : X.localMap Z) : X.localMap (Z ∘ r) := by
  subst X
  obtain ⟨g, I, hg, eq⟩ := hr
  change r = ⇑g at eq
  subst r
  exact Coordinates.IsLocal.rename hz hg

end RationalAbcReading.Preliminary.ResidueSampling
