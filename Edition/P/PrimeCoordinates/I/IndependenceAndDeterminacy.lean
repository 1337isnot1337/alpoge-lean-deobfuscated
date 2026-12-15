/- Reading edition
Develops determinacy and independence of random variables on a renamed point space,
including projection lemmas, renaming realisations of independence and a structure for
three mutually independent nondegenerate components.
-/

module

public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums

@[expose] public section

open scoped NNReal

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates.EquivariantIndependence

open MetricCone CompleteCATZeroSpace

variable {Γ Δ Θ : Type}

theorem factors_through_self (Z : SampleDomain → Γ) : determinedBy Z Z := fun _ _ h => h
theorem fst_factors_through_pair (Z : SampleDomain → Γ) (Z' : SampleDomain → Δ) : determinedBy Z (pair2 Z Z') :=
  fun _ _ h => congrArg Prod.fst h
theorem snd_factors_through_pair (Z : SampleDomain → Γ) (Z' : SampleDomain → Δ) : determinedBy Z' (pair2 Z Z') :=
  fun _ _ h => congrArg Prod.snd h
theorem determined_comp (f : Γ → Δ) (Z : SampleDomain → Γ) : determinedBy (fun ω => f (Z ω)) Z :=
  fun _ _ => congrArg f
theorem indep_fst_of_indep_pair {Z : SampleDomain → Γ} {Y : SampleDomain → Δ} {Y' : SampleDomain → Θ} (h : Indep Z (pair2 Y Y')) :
    Indep Z Y := h.mono (factors_through_self Z) (fst_factors_through_pair Y Y')
theorem indep_snd_of_indep_pair {Z : SampleDomain → Γ} {Y : SampleDomain → Δ} {Y' : SampleDomain → Θ} (h : Indep Z (pair2 Y Y')) :
    Indep Z Y' := h.mono (factors_through_self Z) (snd_factors_through_pair Y Y')

theorem exists_injective_variable_code {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') :
    ∃ (g : RenamingGroup) (I I' : Finset CoordSlot),
    Disjoint I I' ∧ DependsOn (rename2 g Z) (I : Set CoordSlot) ∧ DependsOn (rename2 g Z') (I' : Set CoordSlot) :=
  let ⟨g, I, hI, hCoordinateDependence⟩ := mutuallyIndep.exists_injective_variable_code (Γ := fun b : Bool => cond b Γ Δ)
    (Z := fun b => match b with | true => Z | false => Z') ⟨fun b => b.rec h.2.1 h.1, fun c => by
      rw [Fintype.prod_bool, ← h.2.2 (c true) (c false)]
      exact Locality.prob_congr fun ω => by simpa [Bool.forall_bool] using And.comm⟩
  ⟨g, I true, I false, hI (by decide), hCoordinateDependence true, hCoordinateDependence false⟩
theorem dependsOn_of_determinedBy {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {I : Set CoordSlot} (h : DependsOn Z I)
    (h' : determinedBy Z' Z) : DependsOn Z' I := fun _ _ e => h' _ _ (h e)
theorem determinedBy_rename {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : determinedBy Z' Z) (g : RenamingGroup) :
    determinedBy (rename2 g Z') (rename2 g Z) := fun _ _ e => h _ _ e

variable [Fintype Γ]

theorem exists_renaming_of_fiberCount_eq {E E' : SampleDomain → Γ} {Z : SampleDomain → Δ} (hE : Uniform2 E) (hRenamed : Uniform2 E') (h : Indep E Z)
    (h' : Indep E' Z) : ∃ g : RenamingGroup, rename2 g E = E' ∧ rename2 g Z = Z := by
  obtain ⟨g, hg⟩ := conj' (Loc.pair2 h.1 h.2.1) (Loc.pair2 h'.1 h'.2.1)
    fun c => by simp only [pair2, Prod.ext_iff]; rw [h.2.2, h'.2.2, hE.2, hRenamed.2]
  exact ⟨g, by simpa [funext_iff, Prod.ext_iff, forall_and, pair2, rename2] using hg⟩

theorem norm_eq_of_equivariant_nondegenerate {K : Type} [Field K] {W : EquivariantModel K} {x : (SampleDomain → Γ) → W.M.F} (hx : Eqv x)
    {E E' : SampleDomain → Γ} (hE : Uniform2 E) (hRenamed : Uniform2 E') : norm2 (x E) = norm2 (x E') := by
  obtain ⟨g, hg⟩ := conj' hE.1 hRenamed.1 fun c => by rw [hE.2, hRenamed.2]
  have hGSmulZero : g • (0 : W.M.F) = 0 := by
    simpa only [MetricCone.zero_smul'] using smul_comm g (0 : NNReal) (0 : W.M.F)
  rw [← hg, ← hx g E hE, norm2, norm2, ← dist_smul g (x E) 0, hGSmulZero]

variable [AddCommGroup Γ]

theorem shift {E : SampleDomain → Γ} {Z : SampleDomain → Δ} (hE : Uniform2 E) (h : Indep E Z) (κ : Δ → Γ) :
    Uniform2 (fun ω => E ω + κ (Z ω)) ∧ Indep (fun ω => E ω + κ (Z ω)) Z :=
  h.shearMatrix hE fun z => Equiv.addRight (κ z)

structure GridBoundary (A D : SampleDomain → Γ) (Z : SampleDomain → Δ) : Prop where
  nondegA : Uniform2 A
  nondegD : Uniform2 D
  indA : Indep A (pair2 D Z)
  indepDZ : Indep D Z

theorem exists_gridBoundary {A : SampleDomain → Γ} {Z : SampleDomain → Δ} (hA : Uniform2 A) (h : Indep A Z) :
    ∃ D, GridBoundary A D Z := by
  obtain ⟨D, hD, ind⟩ := exists_nondegenerate_indep Γ (Loc.pair2 hA.1 h.2.1)
  exact ⟨D, hA, hD, (ind.box_assoc2 h).2, indep_snd_of_indep_pair ind⟩

namespace GridBoundary

variable {A D : SampleDomain → Γ} {Z : SampleDomain → Δ} (h : GridBoundary A D Z)

include h

omit [AddCommGroup Γ] in
theorem indep_right_pair : Indep D (pair2 A Z) := (h.indA.box_assoc2 h.indepDZ).2
omit [AddCommGroup Γ] in
theorem indep_left_base : Indep A Z := indep_snd_of_indep_pair h.indA
omit [AddCommGroup Γ] in
theorem exists_uniform_multiplier_of_lifts : Uniform2 (pair2 A D) := nondegenerate_pair_iff.2 ⟨h.nondegA, h.nondegD, indep_fst_of_indep_pair h.indA⟩

theorem left (κ : Γ × Δ → Γ) : GridBoundary (fun ω => A ω + κ (D ω, Z ω)) D Z :=
  have h' := shift h.nondegA h.indA κ; ⟨h'.1, h.nondegD, h'.2, h.indepDZ⟩

theorem right (κ : Δ → Γ) : GridBoundary A (fun ω => D ω + κ (Z ω)) Z :=
  have h' := shift h.nondegD h.indepDZ κ
  ⟨h.nondegA, h'.1, h.indA.mono (factors_through_self A) fun _ _ e => by simp_all [pair2], h'.2⟩

end GridBoundary

end AuxiliaryTheory.PrimeCoordinates.EquivariantIndependence
