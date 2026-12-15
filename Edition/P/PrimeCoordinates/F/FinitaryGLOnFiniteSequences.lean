/- Reading edition
Defines the finitary general linear group over ZMod p acting on finitely supported
sequences and dual forms, with admissible forms, projective-line points, reindexing
homomorphisms, transitivity results and a duality involution.
-/

module
public import P.Analytic.L.LibraryRootAggregator
import P.PrimeCoordinates.E.EndomorphismExtensionAndDualBases
import P.PrimeCoordinates.P.ProjectiveLineTripleTransitivity
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable (p : ℕ) [Fact p.Prime]
abbrev CoordSpace := ℕ →₀ ZMod p
abbrev CoordDual := Module.Dual (ZMod p) (CoordSpace p)
def e (n : ℕ) : CoordSpace p := Finsupp.single n 1
def coordForm2 (n : ℕ) : CoordDual p := Finsupp.lapply n
theorem eventually_fix_basis_mul {g h : CoordSpace p ≃ₗ[ZMod p] CoordSpace p} (hg : ∀ᶠ n in atTop, g (e p n) = e p n)
    (hh : ∀ᶠ n in atTop, h (e p n) = e p n) : ∀ᶠ n in atTop, (g * h) (e p n) = e p n := by
  filter_upwards [hg, hh] with n h1 h2; show g (h (e p n)) = e p n; rw [h2, h1]
theorem eventually_fix_basis_inv {g : CoordSpace p ≃ₗ[ZMod p] CoordSpace p} (hg : ∀ᶠ n in atTop, g (e p n) = e p n) :
    ∀ᶠ n in atTop, (g⁻¹) (e p n) = e p n := by
  filter_upwards [hg] with n h1; exact (LinearEquiv.symm_apply_eq g).2 h1.symm
def finitaryGL : Subgroup (CoordSpace p ≃ₗ[ZMod p] CoordSpace p) where
  carrier := {g | ∀ᶠ n in atTop, g (e p n) = e p n}
  mul_mem' := eventually_fix_basis_mul p
  one_mem' := Eventually.of_forall fun _ => rfl
  inv_mem' := eventually_fix_basis_inv p
def IsAdmissibleForm (φ : CoordDual p) : Prop := φ ≠ 0 ∧ ∀ᶠ n in atTop, φ (e p n) = 0
variable {p}
abbrev dualAction (g : finitaryGL p) (φ : CoordDual p) : CoordDual p := φ ∘ₗ g.1.symm.toLinearMap
def projectiveVector : OnePoint (ZMod p) → CoordSpace p
  | OnePoint.infty => e p 1
  | (s : ZMod p) => e p 0 + s • e p 1
def projectiveForm2 : OnePoint (ZMod p) → CoordDual p
  | OnePoint.infty => coordForm2 p 0
  | (s : ZMod p) => s • coordForm2 p 0 - coordForm2 p 1
private theorem ext_basis2 {M : Type*} [AddCommGroup M] [Module (ZMod p) M] {f g : CoordSpace p →ₗ[ZMod p] M}
    (h : ∀ n, f (e p n) = g (e p n)) : f = g := by
  refine Finsupp.lhom_ext fun n b => ?_; rw [← Finsupp.smul_single_one, map_smul, map_smul]
  exact congrArg (b • ·) (h n)
private theorem finitaryGL.ext_basis2 {g h : finitaryGL p} (H : ∀ n, g.1 (e p n) = h.1 (e p n)) : g = h :=
  Subtype.ext (LinearEquiv.toLinearMap_injective
    (AuxiliaryTheory.PrimeCoordinates.ext_basis2 (f := g.1.toLinearMap) (g := h.1.toLinearMap) H))
private theorem coordForm_apply (n : ℕ) (v : CoordSpace p) : coordForm2 p n v = v n := rfl
private theorem dual_action_apply (g : finitaryGL p) (φ : CoordDual p) (v) : dualAction g φ v = φ (g.1.symm v) := rfl
private theorem dualAction_eq_iff {g : finitaryGL p} {φ ψ : CoordDual p} : dualAction g φ = ψ ↔ ∀ v, ψ (g.1 v) = φ v := by
  constructor
  · rintro rfl v; rw [dual_action_apply, LinearEquiv.symm_apply_apply]
  · intro h
    exact LinearMap.ext fun v => by rw [dual_action_apply, ← h, LinearEquiv.apply_symm_apply]
private theorem dualAction_eq_of_basis {g : finitaryGL p} {φ ψ : CoordDual p} (h : ∀ n, ψ (g.1 (e p n)) = φ (e p n)) :
    dualAction g φ = ψ :=
  dualAction_eq_iff.2 fun v => LinearMap.congr_fun (ext_basis2 (f := ψ ∘ₗ g.1.toLinearMap) (g := φ) h) v
private theorem dualAction_mul (g h : finitaryGL p) (φ : CoordDual p) : dualAction (g * h) φ = dualAction g (dualAction h φ) := rfl
private theorem eventually_coord_eq_zero (v : CoordSpace p) : ∀ᶠ n in atTop, v n = 0 := by
  have h : ∀ᶠ n in Filter.cofinite, v n = 0 := Filter.eventually_cofinite.2
    (v.support.finite_toSet.subset fun n hn => Finsupp.mem_support_iff.2 hn)
  rwa [Nat.cofinite_eq_atTop] at h
theorem e_ne_zero2 (n : ℕ) : e p n ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
@[simp] theorem coordForm_e (i j : ℕ) : coordForm2 p i (e p j) = if i = j then 1 else 0 := by
  rw [coordForm_apply, e, Finsupp.single_apply]
  split_ifs <;> first | rfl | (exfalso; omega)
theorem admissible_coordForm (n : ℕ) : IsAdmissibleForm p (coordForm2 p n) := by
  refine ⟨fun h => ?_, Filter.eventually_atTop.2 ⟨n + 1, fun m hm => ?_⟩⟩
  · have := LinearMap.congr_fun h (e p n)
    simp at this
  · rw [coordForm_e]
    split_ifs <;> first | rfl | (exfalso; omega)
theorem IsAdmissibleForm.dualAction {φ : CoordDual p} (h : IsAdmissibleForm p φ) (g : finitaryGL p) : IsAdmissibleForm p (dualAction g φ) := by
  have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2
  refine ⟨fun h0 => h.1 (LinearMap.ext fun v => ?_), ?_⟩
  · have := LinearMap.congr_fun h0 (g.1 v)
    rwa [dual_action_apply, LinearEquiv.symm_apply_apply] at this
  · filter_upwards [h.2, hg] with n h1 h2
    rw [dual_action_apply, (LinearEquiv.symm_apply_eq _).2 h2.symm, h1]
theorem IsAdmissibleForm.smul {φ : CoordDual p} (h : IsAdmissibleForm p φ) {c : ZMod p} (hc : c ≠ 0) : IsAdmissibleForm p (c • φ)
    := ⟨smul_ne_zero hc h.1, h.2.mono fun n hn => by rw [LinearMap.smul_apply, hn,
      _root_.smul_zero]⟩
private def planeInclusion : (Fin 2 → ZMod p) →ₗ[ZMod p] CoordSpace p :=
  (LinearMap.proj 1).smulRight (e p 0) + (LinearMap.proj 0).smulRight (e p 1)
private def planeProjection : CoordSpace p →ₗ[ZMod p] (Fin 2 → ZMod p) := LinearMap.pi ![coordForm2 p 1, coordForm2 p 0]
private theorem planeInclusion_apply (x : Fin 2 → ZMod p) : planeInclusion x = x 1 • e p 0 + x 0 • e p 1 := rfl
private theorem planeProjection_inclusion (x : Fin 2 → ZMod p) : planeProjection (planeInclusion x) = x := by
  ext i; fin_cases i <;> simp [planeProjection, planeInclusion_apply]
private theorem planeProjection_e_of_two_le {n : ℕ} (hn : 2 ≤ n) : planeProjection (e p n) = 0 := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  ext i
  fin_cases i <;> simp [planeProjection, h0.symm, h1.symm]
private theorem coordForm_inclusion_of_two_le {n : ℕ} (hn : 2 ≤ n) (x : Fin 2 → ZMod p) : coordForm2 p n (planeInclusion x) =
    0 := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp [planeInclusion_apply, h0, h1]
private theorem projectiveVector_eq_inclusion_rep (s : OnePoint (ZMod p)) : projectiveVector s = planeInclusion (ProjectiveLine4.rep s) := by
  induction s using OnePoint.rec <;> simp [projectiveVector, planeInclusion_apply]
private theorem projectiveForm_eq_wedge (s : OnePoint (ZMod p)) (v : CoordSpace p) :
    projectiveForm2 s v = ProjectiveLine4.wedge2 (ProjectiveLine4.rep s) (planeProjection v) := by
  induction s using OnePoint.rec <;> simp [projectiveForm2, ProjectiveLine4.wedge2, planeProjection, coordForm_apply]
private theorem projective_incidence_aux {s t : OnePoint (ZMod p)} : projectiveForm2 s (projectiveVector t) = 0 ↔ s = t := by
  rw [projectiveForm_eq_wedge, projectiveVector_eq_inclusion_rep, planeProjection_inclusion, ProjectiveLine4.cross_rep_eq_zero_iff]
private theorem exists_other_projective_point (s : OnePoint (ZMod p)) : ∃ t, t ≠ s := by
  induction s using OnePoint.rec
  · exact ⟨((0 : ZMod p) : OnePoint (ZMod p)), OnePoint.coe_ne_infty 0⟩
  · exact ⟨OnePoint.infty, OnePoint.infty_ne_coe _⟩
theorem projective_vector_ne_zero (s : OnePoint (ZMod p)) : projectiveVector s ≠ 0 := by
  intro h; obtain ⟨t, ht⟩ := exists_other_projective_point s; exact ht (projective_incidence_aux.1 (by rw [h, map_zero]))
theorem admissible_projectiveForm (s : OnePoint (ZMod p)) : IsAdmissibleForm p (projectiveForm2 s) := by
  obtain ⟨t, ht⟩ := exists_other_projective_point s
  refine ⟨fun h => ht.symm (projective_incidence_aux.1 (by rw [h, LinearMap.zero_apply])),
    Filter.eventually_atTop.2 ⟨2, fun n hn => ?_⟩⟩
  rw [projectiveForm_eq_wedge, planeProjection_e_of_two_le hn]; simp [ProjectiveLine4.wedge2]
theorem projectiveForm_vector_eq_zero_iff {s t : OnePoint (ZMod p)} : projectiveForm2 s (projectiveVector t) = 0 ↔ s = t := projective_incidence_aux
theorem finitaryGL.eventually_fix_coordForm (g : finitaryGL p) : ∀ᶠ n in atTop, dualAction g (coordForm2 p n) = coordForm2 p n := by
  have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hg
  have hfin : ∀ᶠ n in atTop, ∀ m : Fin N, g.1 (e p m) n = 0 :=
    Filter.eventually_all.2 fun m => eventually_coord_eq_zero _
  filter_upwards [hfin, Filter.eventually_ge_atTop N] with n hn hSizeCeilingEq
  refine dualAction_eq_of_basis fun m => ?_; rcases lt_or_ge m N with hm | hm
  · rw [coordForm_apply, (hn ⟨m, hm⟩ : g.1 (e p m) n = 0), coordForm_e]
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [hN m hm]
private theorem finitaryGL.exists_finitary_swap_of_dual_families {n : ℕ} (v w : Fin n → CoordSpace p) (φ ψ : Fin n → CoordDual p)
    (hφ : ∀ i, IsAdmissibleForm p (φ i)) (hψ : ∀ i, IsAdmissibleForm p (ψ i))
    (hPhiV2 : ∀ i j, φ i (v j) = if i = j then 1 else 0) (hPsiW : ∀ i j, ψ i (w j) = if i = j then 1
        else 0)
    (hφw : ∀ i j, φ i (w j) = 0) (hPsiV : ∀ i j, ψ i (v j) = 0) :
    ∃ g : finitaryGL p, ∀ i, g.1 (v i) = w i ∧ AuxiliaryTheory.PrimeCoordinates.dualAction g (φ i) = ψ i := by
  obtain ⟨g, hgFirst, hgSecond, hfix⟩ := ProjectiveLine4.exists_linear_equiv_swap_dual_families v w φ ψ hPhiV2 hPsiW hφw hPsiV
  have hmem : g ∈ finitaryGL p := by
    show ∀ᶠ m in atTop, g (e p m) = e p m
    filter_upwards [Filter.eventually_all.2 fun i => (hφ i).2,
      Filter.eventually_all.2 fun i => (hψ i).2] with m h1 h2
    exact hfix _ h1 h2
  exact ⟨⟨g, hmem⟩, fun i => ⟨hgFirst i, LinearMap.ext fun x => hgSecond i x⟩⟩
theorem finitaryGL.exists_uniform_realization {n : ℕ} (v : Fin n → CoordSpace p) (φ : Fin n → CoordDual p)
    (hφ : ∀ i, IsAdmissibleForm p (φ i)) (h : ∀ i j, φ i (v j) = if i = j then 1 else 0) :
    ∃ g : finitaryGL p, ∀ i : Fin n, g.1 (e p i) = v i ∧ dualAction g (coordForm2 p i) = φ i := by
  have hEventuallyZero : ∀ᶠ m in atTop, (∀ i, φ i (e p m) = 0) ∧ ∀ j, v j m = 0 :=
    (Filter.eventually_all.2 fun i => (hφ i).2).and
      (Filter.eventually_all.2 fun j => eventually_coord_eq_zero (v j))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hEventuallyZero
  have hδ : ∀ (a : ℕ) (i j : Fin n), coordForm2 p (a + i) (e p (a + j)) = if i = j then 1 else 0 := by
    intro a i j; rw [coordForm_e]; by_cases hij : i = j <;> simp [hij, Fin.val_inj]
  have hOffDiag : ∀ a b, a ≠ b → coordForm2 p a (e p b) = 0 := fun a b h => by rw [coordForm_e, ite_eq_right h]
  obtain ⟨g₁, hg₁⟩ := finitaryGL.exists_finitary_swap_of_dual_families (fun i : Fin n => e p i) (fun i => e p (N + n + i))
    (fun i => coordForm2 p i) (fun i => coordForm2 p (N + n + i)) (fun _ => admissible_coordForm _)
    (fun _ => admissible_coordForm _) (by simpa using hδ 0) (hδ _)
    (fun i j => hOffDiag _ _ (by have := i.isLt; omega))
    (fun i j => hOffDiag _ _ (by have := j.isLt; omega))
  obtain ⟨g₂, hg₂⟩ := finitaryGL.exists_finitary_swap_of_dual_families (fun i : Fin n => e p (N + n + i)) v
    (fun i => coordForm2 p (N + n + i)) φ (fun _ => admissible_coordForm _) hφ (hδ _) h
    (fun i j => by rw [coordForm_apply]; exact (hN _ (by omega)).2 j)
    (fun i j => (hN _ (by omega)).1 i)
  refine ⟨g₂ * g₁, fun i => ⟨?_, ?_⟩⟩
  · show g₂.1 (g₁.1 (e p i)) = v i; rw [(hg₁ i).1, (hg₂ i).1]
  · rw [dualAction_mul, (hg₁ i).2, (hg₂ i).2]
private theorem exists_finite_support_dual (φ : CoordDual p) (N : ℕ) : ∃ ψ : CoordDual p, (∀ᶠ n in atTop, ψ (e p n) = 0) ∧
    ∀ v : CoordSpace p, (∀ n ≥ N, v n = 0) → ψ v = φ v := by
  refine ⟨{ toFun := fun v => φ (v.filter (· < N))
            map_add' := fun v w => by rw [Finsupp.filter_add, map_add]
            map_smul' := fun c v => by rw [Finsupp.filter_smul, map_smul]; rfl },
    Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩, fun v hWitness => ?_⟩
  · show φ ((e p n).filter (· < N)) = 0
    rw [e, Finsupp.filter_single_of_neg (· < N) (show ¬ n < N by omega), map_zero]
  · show φ (v.filter (· < N)) = φ v
    rw [(Finsupp.filter_eq_self_iff _ _).2 fun x hx => ?_]; by_contra h; exact hx (hWitness x (by omega))
theorem exists_admissible_dual_forms {n : ℕ} (v : Fin n → CoordSpace p) (hWitness : LinearIndependent (ZMod p) v) :
    ∃ φ : Fin n → CoordDual p, (∀ i, IsAdmissibleForm p (φ i)) ∧ ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  obtain ⟨φ, hφ⟩ := ProjectiveLine4.exists_dual_of_linearIndependent v hWitness
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (Filter.eventually_all.2 fun j => eventually_coord_eq_zero (v j))
  choose ψ hψ using fun i => exists_finite_support_dual (φ i) N
  have hDual : ∀ i j, ψ i (v j) = if i = j then 1 else 0 := fun i j => by
    rw [(hψ i).2 _ fun m hm => hN m hm j, hφ]
  exact ⟨ψ, fun i => ⟨fun h0 => by simpa [h0] using hDual i i, (hψ i).1⟩, hDual⟩
theorem exists_dual_vectors {n : ℕ} (φ : Fin n → CoordDual p) (hφ : LinearIndependent (ZMod p) φ) :
    ∃ v : Fin n → CoordSpace p, ∀ i j, φ i (v j) = if i = j then 1 else 0 := ProjectiveLine4.exists_vectors_dual_of_linearIndependent φ hφ
theorem finitaryGL.exists_lift_projective_triple {s t u s' t' u' : OnePoint (ZMod p)} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ (g : finitaryGL p) (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) (π : Equiv.Perm (OnePoint (ZMod
        p))),
      π s = s' ∧ π t = t' ∧ π u = u' ∧ (∀ c, π c = γ • c) ∧
      (∀ n ≥ 2, g.1 (e p n) = e p n ∧ dualAction g (coordForm2 p n) = coordForm2 p n) ∧
      ∀ c, (∃ r : ZMod p, r ≠ 0 ∧ g.1 (projectiveVector c) = r • projectiveVector (π c)) ∧
        ∃ r : ZMod p, r ≠ 0 ∧ dualAction g (projectiveForm2 c) = r • projectiveForm2 (π c) := by
  obtain ⟨γ, hs, ht, hu⟩ := ProjectiveLine4.exists_gl_map_three_points h₁ h₂ h₃ h₁' h₂' h₃'
  let L := (Matrix.GeneralLinearGroup.toLin γ).toLinearEquiv
  obtain ⟨ρ, hρ⟩ := ProjectiveLine4.exists_extension_hom (K := ZMod p) (inc := planeInclusion) (pr := planeProjection)
    planeProjection_inclusion
  have hRhoFix : ∀ n ≥ 2, ρ L (e p n) = e p n := fun n hn => by rw [hρ, planeProjection_e_of_two_le hn]; simp
  have hmem : ρ L ∈ finitaryGL p := show ∀ᶠ n in atTop, ρ L (e p n) = e p n from
    Filter.eventually_atTop.2 ⟨2, hRhoFix⟩
  obtain ⟨g, hg⟩ : ∃ g : finitaryGL p, ∀ v, g.1 v = v + planeInclusion (Matrix.mulVec γ.val (planeProjection v) -
      planeProjection v) :=
    ⟨⟨ρ L, hmem⟩, fun v => hρ L v⟩
  have hpr : ∀ v, planeProjection (g.1 v) = Matrix.mulVec γ.val (planeProjection v) := fun v => by
    rw [hg, map_add, planeProjection_inclusion]; abel
  have hDetNe : γ.val.det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det (Units.mul_inv γ)
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this; exact zero_ne_one this
  refine ⟨g, γ, MulAction.toPerm γ, hs, ht, hu, fun c => rfl, fun n hn => ⟨?_, ?_⟩, fun c => ?_⟩
  · rw [hg, planeProjection_e_of_two_le hn]; simp
  · exact dualAction_eq_iff.2 fun v => by rw [hg, map_add, coordForm_inclusion_of_two_le hn, add_zero]
  · obtain ⟨r, hr0, hr⟩ := ProjectiveLine4.exists_mulVec_rep_eq_smul γ c
    refine ⟨⟨r, hr0, ?_⟩, γ.val.det⁻¹ * r, mul_ne_zero (inv_ne_zero hDetNe) hr0,
      dualAction_eq_iff.2 fun v => ?_⟩
    · show g.1 (projectiveVector c) = r • projectiveVector (γ • c)
      rw [hg, projectiveVector_eq_inclusion_rep, planeProjection_inclusion, hr, projectiveVector_eq_inclusion_rep, ← map_add, add_sub_cancel, map_smul]
    · have key : r * projectiveForm2 (γ • c) (g.1 v) = γ.val.det * projectiveForm2 c v := by
        rw [projectiveForm_eq_wedge, projectiveForm_eq_wedge, hpr, ← ProjectiveLine4.cross_mulVec, hr,
          ProjectiveLine4.cross_smul_left]
      show γ.val.det⁻¹ * r * projectiveForm2 (γ • c) (g.1 v) = projectiveForm2 c v
      rw [mul_assoc, key, inv_mul_cancel_left₀ hDetNe]
theorem domLCongr_mem_finitaryGL (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) :
    Finsupp.domLCongr (M := ZMod p) (R := ZMod p) σ ∈ finitaryGL p := by
  show ∀ᶠ n in atTop, Finsupp.domLCongr (M := ZMod p) (R := ZMod p) σ (e p n) = e p n
  filter_upwards [h] with n hn; rw [e, Finsupp.domLCongr_single, hn]
def ofFinitaryPerm (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) : finitaryGL p := ⟨_, domLCongr_mem_finitaryGL σ h⟩
theorem eventually_swap_eq_self2 (i j : ℕ) : ∀ᶠ n in atTop, Equiv.swap i j n = n := by
  filter_upwards [Filter.eventually_gt_atTop (i + j)] with n hn
  exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
def swapCoords (p : ℕ) [Fact p.Prime] (i j : ℕ) : finitaryGL p := ofFinitaryPerm (Equiv.swap i j) (eventually_swap_eq_self2 i j)
@[simp] theorem ofFinitaryPerm_e (σ h n) : (ofFinitaryPerm (p := p) σ h).1 (e p n) = e p (σ n) :=
  Finsupp.domLCongr_single σ n (1 : ZMod p)
@[simp] theorem dualAction_ofFinitaryPerm_coordForm (σ h n) : dualAction (ofFinitaryPerm (p := p) σ h) (coordForm2 p n) = coordForm2 p (σ n) :=
  dualAction_eq_of_basis fun m => by simp only [ofFinitaryPerm_e, coordForm_e, σ.injective.eq_iff]
def embedVector (ι : ℕ ↪ ℕ) : CoordSpace p →ₗ[ZMod p] CoordSpace p := Finsupp.lmapDomain _ _ ι
def embedForm (ι : ℕ ↪ ℕ) (φ : CoordDual p) : CoordDual p := φ ∘ₗ Finsupp.lcomapDomain ι ι.injective
def succEmbedding : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
@[simp] theorem succEmbedding_apply (n : ℕ) : succEmbedding n = n + 1 := rfl
private def restrictVector (ι : ℕ ↪ ℕ) : CoordSpace p →ₗ[ZMod p] CoordSpace p := Finsupp.lcomapDomain ι ι.injective
private theorem restrictVector_apply (ι : ℕ ↪ ℕ) (v : CoordSpace p) (n : ℕ) : restrictVector ι v n = v (ι n) := rfl
private theorem restrictVector_embedVector (ι : ℕ ↪ ℕ) (v : CoordSpace p) : restrictVector ι (embedVector ι v) = v := by
  ext n; rw [restrictVector_apply]; exact Finsupp.mapDomain_apply_of_injective ι.injective v n
private theorem restrictVector_e_of_notMem_range (ι : ℕ ↪ ℕ) {n : ℕ} (h : n ∉ Set.range ι) : restrictVector ι (e p n) = 0 := by
  ext m; rw [restrictVector_apply, e, Finsupp.single_apply, ite_eq_right fun hm => h ⟨m, hm.symm⟩]; rfl
private theorem embedForm_apply (ι : ℕ ↪ ℕ) (φ : CoordDual p) (v : CoordSpace p) : embedForm ι φ v = φ (restrictVector ι v) := rfl
private theorem embedForm_e_of_notMem_range (ι : ℕ ↪ ℕ) (φ : CoordDual p) {n : ℕ} (h : n ∉ Set.range ι) : embedForm ι φ (e p n) = 0
    := by rw [embedForm_apply, restrictVector_e_of_notMem_range ι h, map_zero]
private theorem embedVector_coord_of_notMem_range (ι : ℕ ↪ ℕ) {n : ℕ} (h : n ∉ Set.range ι) (v : CoordSpace p) : coordForm2 p n (embedVector ι
    v) = 0 := Finsupp.mapDomain_of_notMem_range _ _ h
private theorem eventually_of_range_and_complement (ι : ℕ ↪ ℕ) {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P (ι n))
    (h' : ∀ n ∉ Set.range ι, P n) : ∀ᶠ n in atTop, P n := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  refine Filter.eventually_atTop.2 ⟨(Finset.range N).sup ι + 1, fun m hm => ?_⟩
  by_cases hr : m ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hr
    refine hN k (not_lt.1 fun hk => ?_)
    have := Finset.le_sup (f := (ι : ℕ → ℕ)) (Finset.mem_range.2 hk); omega
  · exact h' m hr
@[simp] theorem embedVector_e (ι : ℕ ↪ ℕ) (n) : embedVector ι (e p n) = e p (ι n) := Finsupp.mapDomain_single
@[simp] theorem embedForm_coordForm (ι : ℕ ↪ ℕ) (n) : embedForm ι (coordForm2 p n) = coordForm2 p (ι n) :=
  LinearMap.ext fun v => by rw [embedForm_apply, coordForm_apply, coordForm_apply, restrictVector_apply]
@[simp] theorem embedForm_embedVector (ι : ℕ ↪ ℕ) (φ : CoordDual p) (v) : embedForm ι φ (embedVector ι v) = φ v := by
  rw [embedForm_apply, restrictVector_embedVector]
theorem up_injective (ι : ℕ ↪ ℕ) : Function.Injective (embedVector (p := p) ι) :=
  fun v w hvw => by rw [← restrictVector_embedVector ι v, hvw, restrictVector_embedVector]
theorem IsAdmissibleForm.embedForm {φ : CoordDual p} (h : IsAdmissibleForm p φ) (ι : ℕ ↪ ℕ) : IsAdmissibleForm p (embedForm ι φ) := by
  refine ⟨fun h0 => h.1 (LinearMap.ext fun v => ?_),
    eventually_of_range_and_complement ι ?_ fun n hn => embedForm_e_of_notMem_range ι φ hn⟩
  · rw [← embedForm_embedVector ι φ v, h0]; rfl
  · filter_upwards [h.2] with n hn
    rw [← embedVector_e, embedForm_embedVector, hn]
theorem exists_reindex_hom (ι : ℕ ↪ ℕ) : ∃ ρ : finitaryGL p →* finitaryGL p, ∀ g,
    (∀ v, (ρ g).1 (embedVector ι v) = embedVector ι (g.1 v)) ∧ ∀ n ∉ Set.range ι, (ρ g).1 (e p n) = e p n := by
  obtain ⟨ρ₀, hRho0⟩ := ProjectiveLine4.exists_extension_hom (K := ZMod p) (inc := embedVector (p := p) ι)
    (pr := restrictVector ι) (restrictVector_embedVector ι)
  have hfix : ∀ (g : CoordSpace p ≃ₗ[ZMod p] CoordSpace p) n, n ∉ Set.range ι → ρ₀ g (e p n) = e p n :=
    fun g n hn => by
      rw [hRho0, restrictVector_e_of_notMem_range ι hn]; simp
  have affine_height_linear_forms_le_add_const : ∀ (g : CoordSpace p ≃ₗ[ZMod p] CoordSpace p) v, ρ₀ g (embedVector ι v) = embedVector ι (g v) := fun g v => by
    rw [hRho0, restrictVector_embedVector, ← map_add, add_sub_cancel]
  have hmem : ∀ g : finitaryGL p, ρ₀ g.1 ∈ finitaryGL p := fun g => by
    have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2; show ∀ᶠ n in atTop, ρ₀ g.1 (e p n) = e p n
    refine eventually_of_range_and_complement ι ?_ fun n hn => hfix _ n hn; filter_upwards [hg] with n hn
    rw [← embedVector_e, affine_height_linear_forms_le_add_const, hn]
  exact ⟨(ρ₀.comp (finitaryGL p).subtype).codRestrict (finitaryGL p) hmem,
    fun g => ⟨fun v => affine_height_linear_forms_le_add_const g.1 v, fun n hn => hfix g.1 n hn⟩⟩
def reindexHom (p : ℕ) [Fact p.Prime] (ι : ℕ ↪ ℕ) : finitaryGL p →* finitaryGL p := (exists_reindex_hom ι).choose
theorem reindexHom_embedVector (ι : ℕ ↪ ℕ) (g : finitaryGL p) (v) : (reindexHom p ι g).1 (embedVector ι v) = embedVector ι (g.1 v) :=
  ((exists_reindex_hom ι).choose_spec g).1 v
theorem reindexHom_e_of_notMem_range (ι : ℕ ↪ ℕ) (g : finitaryGL p) {n} (h : n ∉ Set.range ι) : (reindexHom p ι g).1 (e p n) = e p n
    := ((exists_reindex_hom ι).choose_spec g).2 n h
theorem dualAction_reindexHom_embedForm (ι : ℕ ↪ ℕ) (g : finitaryGL p) (φ) : dualAction (reindexHom p ι g) (embedForm ι φ) = embedForm ι (dualAction g φ)
    := by
  refine dualAction_eq_of_basis fun n => ?_; by_cases hn : n ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hn
    rw [← embedVector_e, reindexHom_embedVector, embedForm_embedVector, embedForm_embedVector, dual_action_apply, LinearEquiv.symm_apply_apply]
  · rw [reindexHom_e_of_notMem_range ι g hn, embedForm_e_of_notMem_range ι _ hn, embedForm_e_of_notMem_range ι _ hn]
theorem reindexHom_fix_coordForm_off_range (ι : ℕ ↪ ℕ) (g : finitaryGL p) {n} (h : n ∉ Set.range ι) :
    dualAction (reindexHom p ι g) (coordForm2 p n) = coordForm2 p n := by
  refine dualAction_eq_of_basis fun m => ?_; by_cases hm : m ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hm; rw [← embedVector_e, reindexHom_embedVector, embedVector_coord_of_notMem_range ι h, embedVector_coord_of_notMem_range ι h]
  · rw [reindexHom_e_of_notMem_range ι g hm]
private theorem reindexHom_eq_of_basis {ι : ℕ ↪ ℕ} {g h : finitaryGL p} (h₁ : ∀ n, h.1 (e p (ι n)) = embedVector ι (g.1 (e p n)))
    (h₂ : ∀ n ∉ Set.range ι, h.1 (e p n) = e p n) : reindexHom p ι g = h := by
  refine finitaryGL.ext_basis2 fun n => ?_; by_cases hn : n ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hn; rw [h₁, ← embedVector_e, reindexHom_embedVector]
  · rw [reindexHom_e_of_notMem_range ι g hn, h₂ n hn]
theorem reindexHom_swapCoords (ι : ℕ ↪ ℕ) (i j) : reindexHom p ι (swapCoords p i j) = swapCoords p (ι i) (ι j) := by
  refine reindexHom_eq_of_basis (fun n => ?_) fun n hn => ?_
  · rw [swapCoords, swapCoords, ofFinitaryPerm_e, ofFinitaryPerm_e, embedVector_e, ι.injective.swap_apply]
  · rw [swapCoords, ofFinitaryPerm_e, Equiv.swap_apply_of_ne_of_ne (fun h => hn ⟨i, h.symm⟩)
      (fun h => hn ⟨j, h.symm⟩)]
private theorem notMem_range_succEmbedding {n : ℕ} : n ∉ Set.range succEmbedding ↔ n = 0 := by
  constructor
  · intro h
    by_contra h0; exact h ⟨n - 1, by rw [succEmbedding_apply]; omega⟩
  · rintro rfl ⟨k, hk⟩; rw [succEmbedding_apply] at hk; omega
private theorem embed_restrict_succ_of_coord_zero {v : CoordSpace p} (h : coordForm2 p 0 v = 0) : embedVector succEmbedding (restrictVector succEmbedding v) = v := by
  ext n; rcases n with _ | k
  · show coordForm2 p 0 (embedVector succEmbedding (restrictVector succEmbedding v)) = coordForm2 p 0 v
    rw [embedVector_coord_of_notMem_range succEmbedding (notMem_range_succEmbedding.2 rfl), h]
  · exact Finsupp.mapDomain_apply_of_injective succEmbedding.injective _ k
theorem exists_reindex_succ_of_fix_first (g : finitaryGL p) (h : g.1 (e p 0) = e p 0) (h' : dualAction g (coordForm2 p 0) = coordForm2
    p 0) :
    ∃ g', reindexHom p succEmbedding g' = g := by
  have hk : ∀ v, coordForm2 p 0 (g.1 v) = coordForm2 p 0 v := dualAction_eq_iff.1 h'
  have hk' : ∀ v, coordForm2 p 0 (g.1.symm v) = coordForm2 p 0 v := fun v => by
    rw [← hk, LinearEquiv.apply_symm_apply]
  have h0 : (0 : ℕ) ∉ Set.range succEmbedding := notMem_range_succEmbedding.2 rfl
  have affine_height_linear_forms_le_add_const : ∀ v, embedVector succEmbedding (restrictVector succEmbedding (g.1 (embedVector succEmbedding v))) = g.1 (embedVector succEmbedding v) := fun v =>
    embed_restrict_succ_of_coord_zero (by rw [hk, embedVector_coord_of_notMem_range succEmbedding h0])
  have hEmbedInv : ∀ v, embedVector succEmbedding (restrictVector succEmbedding (g.1.symm (embedVector succEmbedding v))) = g.1.symm (embedVector succEmbedding v) := fun v =>
    embed_restrict_succ_of_coord_zero (by rw [hk', embedVector_coord_of_notMem_range succEmbedding h0])
  let L : CoordSpace p ≃ₗ[ZMod p] CoordSpace p := LinearEquiv.ofLinearMap
    (restrictVector succEmbedding ∘ₗ g.1.toLinearMap ∘ₗ embedVector succEmbedding) (restrictVector succEmbedding ∘ₗ g.1.symm.toLinearMap ∘ₗ embedVector succEmbedding)
    (LinearMap.ext fun v => by
      simp [hEmbedInv, restrictVector_embedVector])
    (LinearMap.ext fun v => by
      simp [affine_height_linear_forms_le_add_const, restrictVector_embedVector])
  have hmem : L ∈ finitaryGL p := by
    have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2; show ∀ᶠ n in atTop, L (e p n) = e p n
    filter_upwards [(Filter.tendsto_add_atTop_nat 1).eventually hg] with n hn
    show restrictVector succEmbedding (g.1 (embedVector succEmbedding (e p n))) = e p n
    rw [embedVector_e, succEmbedding_apply, hn, ← succEmbedding_apply, ← embedVector_e, restrictVector_embedVector]
  refine ⟨⟨L, hmem⟩, reindexHom_eq_of_basis (fun n => ?_) fun n hn => ?_⟩
  · show g.1 (e p (succEmbedding n)) = embedVector succEmbedding (restrictVector succEmbedding (g.1 (embedVector succEmbedding (e p n)))); rw [affine_height_linear_forms_le_add_const, embedVector_e]
  · rw [notMem_range_succEmbedding.1 hn]; exact h
private theorem exists_finite_perm_extension (ι : ℕ ↪ ℕ) (n : ℕ) :
    ∃ σ : Equiv.Perm ℕ, (∀ᶠ m in atTop, σ m = m) ∧ ∀ i < n, σ i = ι i := by
  induction n with
  | zero => exact ⟨1, Filter.Eventually.of_forall fun _ => rfl, fun i hi => absurd hi
      (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨σ, hσ, hSigma⟩ := ih; refine ⟨Equiv.swap (σ n) (ι n) * σ, ?_, fun i hi => ?_⟩
    · filter_upwards [hσ, eventually_swap_eq_self2 (σ n) (ι n)] with x h1 h2
      rw [Equiv.Perm.mul_apply, h1, h2]
    · rw [Equiv.Perm.mul_apply]
      by_cases hBounds2 : i < n
      · rw [hSigma i hBounds2]
        refine Equiv.swap_apply_of_ne_of_ne ?_ (ι.injective.ne (by omega)); rw [← hSigma i hBounds2]
        exact σ.injective.ne (by omega)
      · obtain rfl : i = n := by omega
        exact Equiv.swap_apply_left _ _
private theorem perm_tail_outside_or_in_image_tail {ι : ℕ ↪ ℕ} {n : ℕ} {σ : Equiv.Perm ℕ} (hσ : ∀ i < n, σ i = ι i) {k : ℕ}
    (hk : n ≤ k) :
    σ k ∉ Set.range ι ∨ ∃ j ≥ n, σ k = ι j := by
  by_cases h : σ k ∈ Set.range ι
  · obtain ⟨j, hj⟩ := h
    refine Or.inr ⟨j, not_lt.1 fun hjn => ?_, hj.symm⟩
    have := σ.injective (hj.symm.trans (hσ j hjn).symm); omega
  · exact Or.inl h
private theorem perm_eq_embedVector_of_support_lt {ι : ℕ ↪ ℕ} {n : ℕ} {σ : Equiv.Perm ℕ} (hfin) (hσ : ∀ i < n, σ i = ι i)
    {v : CoordSpace p}
    (hWitness : ∀ m ≥ n, v m = 0) : (ofFinitaryPerm σ hfin).1 v = embedVector ι v := by
  have hsupp : ∀ m ∈ v.support, m < n := fun m hm => by
    by_contra h; exact (Finsupp.mem_support_iff.1 hm) (hWitness m (by omega))
  have hv' : v = v.sum fun m c => c • e p m :=
    (Finsupp.sum_single v).symm.trans (by simp only [e, Finsupp.smul_single_one])
  rw [hv', Finsupp.sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_smul, map_smul, ofFinitaryPerm_e, embedVector_e, hσ m (hsupp m hm)]
theorem exists_eventually_reindex_sequence (ι : ℕ ↪ ℕ) : ∃ c : ℕ → finitaryGL p, (∀ v, ∀ᶠ n in atTop, (c n).1 v = embedVector ι v) ∧
    (∀ φ, IsAdmissibleForm p φ → ∀ᶠ n in atTop, dualAction (c n) φ = embedForm ι φ) ∧
    (∀ g, ∀ᶠ n in atTop, c n * g * (c n)⁻¹ = reindexHom p ι g) ∧
    ∀ m ∉ Set.range ι, ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ∀ n, (c n).1 (e p (f n)) = e p m ∧ dualAction (c n) (coordForm2 p (f n)) = coordForm2 p m := by
  choose σ hSigmaPeriodic hσ using exists_finite_perm_extension ι
  have hinv : ∀ n x, (ofFinitaryPerm (p := p) (σ n) (hSigmaPeriodic n))⁻¹.1 (e p x) = e p ((σ n).symm x) := by
    intro n x; show (ofFinitaryPerm (σ n) (hSigmaPeriodic n)).1.symm (e p x) = _
    rw [LinearEquiv.symm_apply_eq, ofFinitaryPerm_e, Equiv.apply_symm_apply]
  have hSigmaInv : ∀ n x, x < n → (σ n).symm (ι x) = x := fun n x hx => by
    rw [← hσ n x hx, Equiv.symm_apply_apply]
  have hout : ∀ n m, m ∉ Set.range ι → n ≤ (σ n).symm m := fun n m hm => by
    by_contra hk; have := hσ n _ (not_le.1 hk)
    rw [Equiv.apply_symm_apply] at this; exact hm ⟨_, this.symm⟩
  refine ⟨fun n => ofFinitaryPerm (σ n) (hSigmaPeriodic n), fun v => ?_, fun φ hφ => ?_, fun g => ?_, fun m hm => ?_⟩
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (eventually_coord_eq_zero v)
    exact Filter.eventually_atTop.2
      ⟨N, fun n hn => perm_eq_embedVector_of_support_lt (hSigmaPeriodic n) (hσ n) fun m hm => hN m (by omega)⟩
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hφ.2
    refine Filter.eventually_atTop.2 ⟨N, fun n hn => dualAction_eq_of_basis fun m => ?_⟩; rw [ofFinitaryPerm_e]
    by_cases hm : m < n
    · rw [hσ n m hm, ← embedVector_e, embedForm_embedVector]
    · rcases perm_tail_outside_or_in_image_tail (hσ n) (not_lt.1 hm) with h | ⟨j, hj, h⟩
      · rw [embedForm_e_of_notMem_range ι φ h, hN m (by omega)]
      · rw [h, ← embedVector_e, embedForm_embedVector, hN m (by omega), hN j (by omega)]
  · have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hg
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
      (Filter.eventually_all.2 fun k : Fin N => eventually_coord_eq_zero (g.1 (e p k)))
    filter_upwards [Filter.eventually_ge_atTop (N + M)] with n hn
    have hsupp : ∀ m < n, ∀ x ≥ n, g.1 (e p m) x = 0 := fun m hm x hx => by
      rcases lt_or_ge m N with hmN | hmN
      · exact (hM x (by omega) ⟨m, hmN⟩ : g.1 (e p m) x = 0)
      · rw [hN m hmN, e, Finsupp.single_apply]
        split_ifs <;> first | rfl | (exfalso; omega)
    refine (reindexHom_eq_of_basis (fun m => ?_) fun m hm => ?_).symm
    · show (ofFinitaryPerm (σ n) (hSigmaPeriodic n)).1 (g.1 ((ofFinitaryPerm (σ n) (hSigmaPeriodic n))⁻¹.1 (e p (ι m)))) =
        embedVector ι (g.1 (e p m))
      rw [hinv]; by_cases hm : m < n
      · rw [hSigmaInv n m hm]; exact perm_eq_embedVector_of_support_lt (hSigmaPeriodic n) (hσ n) (hsupp m hm)
      · have hk : n ≤ (σ n).symm (ι m) := by
          by_contra hk; have := hσ n _ (not_le.1 hk); rw [Equiv.apply_symm_apply] at this
          have := ι.injective this; omega
        rw [hN ((σ n).symm (ι m)) (by omega), ofFinitaryPerm_e, Equiv.apply_symm_apply, hN m (by omega),
            embedVector_e]
    · show (ofFinitaryPerm (σ n) (hSigmaPeriodic n)).1 (g.1 ((ofFinitaryPerm (σ n) (hSigmaPeriodic n))⁻¹.1 (e p m))) = e p m
      have := hout n m hm; rw [hinv, hN ((σ n).symm m) (by omega), ofFinitaryPerm_e, Equiv.apply_symm_apply]
  · refine ⟨fun n => (σ n).symm m, Filter.tendsto_atTop_mono (fun n => hout n m hm)
      Filter.tendsto_id,
      fun n => ⟨?_, ?_⟩⟩
    · rw [ofFinitaryPerm_e, Equiv.apply_symm_apply]
    · rw [dualAction_ofFinitaryPerm_coordForm, Equiv.apply_symm_apply]
def vectorToForm (u : CoordSpace p) : CoordDual p := Finsupp.linearCombination (ZMod p) u
private theorem vectorToForm_e_apply (u : CoordSpace p) (n : ℕ) : vectorToForm u (e p n) = u n := by
  show Finsupp.linearCombination (ZMod p) u (Finsupp.single n 1) = u n
  rw [Finsupp.linearCombination_single, one_smul]
private theorem vectorToForm_injective : Function.Injective (vectorToForm (p := p)) := by
  intro u w h; refine Finsupp.ext fun n => ?_; have := LinearMap.congr_fun h (e p n)
  rwa [vectorToForm_e_apply, vectorToForm_e_apply] at this
private theorem vectorToForm_zero : vectorToForm (0 : CoordSpace p) = 0 := ext_basis2 fun n => by simp [vectorToForm_e_apply]
private theorem exists_vector_of_eventually_zero {φ : CoordDual p} (h : ∀ᶠ n in atTop, φ (e p n) = 0) : ∃ u, vectorToForm u =
    φ := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  refine ⟨Finsupp.ofSupportFinite (fun n => φ (e p n))
    ((Set.finite_Iio N).subset fun n hn => ?_), ext_basis2 fun n => ?_⟩
  · by_contra h'
    exact hn (hN n (by simpa using h'))
  · rw [vectorToForm_e_apply]; rfl
theorem exists_vector_if_admissible (φ : CoordDual p) : ∃ u : CoordSpace p, IsAdmissibleForm p φ → vectorToForm u = φ := by
  by_cases h : IsAdmissibleForm p φ
  · obtain ⟨u, hu⟩ := exists_vector_of_eventually_zero h.2; exact ⟨u, fun _ => hu⟩
  · exact ⟨0, fun h' => absurd h' h⟩
def formToVector (φ : CoordDual p) : CoordSpace p := (exists_vector_if_admissible φ).choose
theorem vectorToForm_formToVector {φ : CoordDual p} (h : IsAdmissibleForm p φ) : vectorToForm (formToVector φ) = φ :=
  (exists_vector_if_admissible φ).choose_spec h
theorem admissible_vectorToForm {u : CoordSpace p} (h : u ≠ 0) : IsAdmissibleForm p (vectorToForm u) := by
  refine ⟨fun h0 => h (vectorToForm_injective (h0.trans vectorToForm_zero.symm)), ?_⟩
  exact (eventually_coord_eq_zero u).mono fun n hn => by rw [vectorToForm_e_apply, hn]
theorem formToVector_vectorToForm {u : CoordSpace p} (h : u ≠ 0) : formToVector (vectorToForm u) = u :=
  vectorToForm_injective (vectorToForm_formToVector (admissible_vectorToForm h))
theorem formToVector_ne_zero {φ : CoordDual p} (h : IsAdmissibleForm p φ) : formToVector φ ≠ 0 :=
  fun h0 => h.1 (by rw [← vectorToForm_formToVector h, h0, vectorToForm_zero])
theorem vectorToForm_add (u v : CoordSpace p) : vectorToForm (u + v) = vectorToForm u + vectorToForm v :=
  ext_basis2 fun n => by
    rw [LinearMap.add_apply, vectorToForm_e_apply, vectorToForm_e_apply, vectorToForm_e_apply, Finsupp.add_apply]
theorem vectorToForm_smul (c : ZMod p) (u : CoordSpace p) : vectorToForm (c • u) = c • vectorToForm u :=
  ext_basis2 fun n => by
    rw [LinearMap.smul_apply, vectorToForm_e_apply, vectorToForm_e_apply, Finsupp.smul_apply]
@[simp] theorem vectorToForm_e (n) : vectorToForm (e p n) = coordForm2 p n :=
  ext_basis2 fun m => by rw [vectorToForm_e_apply, coordForm_e, e, Finsupp.single_apply]
private def vectorToFormLinear : CoordSpace p →ₗ[ZMod p] CoordDual p where
  toFun := vectorToForm
  map_add' := vectorToForm_add
  map_smul' := vectorToForm_smul
theorem vectorToForm_symm (u v : CoordSpace p) : vectorToForm u v = vectorToForm v u := by
  refine LinearMap.congr_fun
    (ext_basis2 (f := vectorToForm u) (g := LinearMap.applyₗ u ∘ₗ vectorToFormLinear) fun n => ?_) v
  rw [vectorToForm_e_apply]; show u n = vectorToForm (e p n) u; rw [vectorToForm_e, coordForm_apply]
@[simp] theorem formToVector_coordForm (n) : formToVector (coordForm2 p n) = e p n := by
  rw [← vectorToForm_e, formToVector_vectorToForm (e_ne_zero2 n)]
theorem vectorToForm_embedVector (ι : ℕ ↪ ℕ) (u : CoordSpace p) : vectorToForm (embedVector ι u) = embedForm ι (vectorToForm u) := by
  refine ext_basis2 fun m => ?_; rw [vectorToForm_e_apply]; by_cases hm : m ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hm
    rw [← embedVector_e, embedForm_embedVector, vectorToForm_e_apply]; exact Finsupp.mapDomain_apply_of_injective ι.injective u k
  · rw [embedForm_e_of_notMem_range ι _ hm]; exact embedVector_coord_of_notMem_range ι hm u
private theorem exists_linear_dual_action (g : finitaryGL p) :
    ∃ T : CoordSpace p →ₗ[ZMod p] CoordSpace p, ∀ v, vectorToForm (T v) = dualAction g (vectorToForm v) := by
  let T : CoordSpace p →ₗ[ZMod p] CoordSpace p :=
    Finsupp.linearCombination (ZMod p) fun n => formToVector (dualAction g (coordForm2 p n))
  have key : vectorToFormLinear ∘ₗ T = g.1.symm.toLinearMap.dualMap ∘ₗ vectorToFormLinear := ext_basis2 fun n => by
    show vectorToForm (T (e p n)) = dualAction g (vectorToForm (e p n))
    have hT : T (e p n) = formToVector (dualAction g (coordForm2 p n)) := by
      simp only [T, e, Finsupp.linearCombination_single, one_smul]
    rw [hT, vectorToForm_formToVector ((admissible_coordForm n).dualAction g), vectorToForm_e]
  exact ⟨T, fun v => LinearMap.congr_fun key v⟩
theorem exists_prime_weights_pairing_lower : ∃ τ : finitaryGL p →* finitaryGL p, ∀ g u, dualAction (τ g) (vectorToForm u) = vectorToForm (g.1 u) := by
  choose T hT using fun g : finitaryGL p => exists_linear_dual_action g
  have hTEq : ∀ g v w, vectorToForm v = dualAction g (vectorToForm w) → T g w = v := fun g v w h =>
    vectorToForm_injective ((hT g w).trans h.symm)
  have hmul : ∀ g h v, T (g * h) v = T g (T h v) := fun g h v =>
    hTEq _ _ _ (by rw [hT, hT, dualAction_mul])
  have hTOne : ∀ v, T 1 v = v := fun v => hTEq 1 v v (LinearMap.ext fun _ => rfl)
  let E : finitaryGL p → (CoordSpace p ≃ₗ[ZMod p] CoordSpace p) := fun g => LinearEquiv.ofLinearMap (T g) (T g⁻¹)
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, ← hmul, mul_inv_cancel, hTOne, LinearMap.id_apply])
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, ← hmul, inv_mul_cancel, hTOne, LinearMap.id_apply])
  have hmem : ∀ g, E g ∈ finitaryGL p := fun g => by
    show ∀ᶠ n in atTop, T g (e p n) = e p n; filter_upwards [finitaryGL.eventually_fix_coordForm g] with n hn
    exact hTEq _ _ _ (by rw [vectorToForm_e, hn])
  refine ⟨{ toFun := fun g => ⟨E g, hmem g⟩
            map_one' := Subtype.ext (LinearEquiv.ext fun v => hTOne v)
            map_mul' := fun g h => Subtype.ext (LinearEquiv.ext fun v => hmul g h v) },
    fun g u => dualAction_eq_iff.2 fun w => ?_⟩
  show vectorToForm (g.1 u) (T g w) = vectorToForm u w
  rw [vectorToForm_symm, hT, dual_action_apply, LinearEquiv.symm_apply_apply, vectorToForm_symm]
def tau2 (p : ℕ) [Fact p.Prime] : finitaryGL p →* finitaryGL p := exists_prime_weights_pairing_lower.choose
theorem dualAction_tau_vectorToForm (g : finitaryGL p) (u) : dualAction (tau2 p g) (vectorToForm u) = vectorToForm (g.1 u) :=
  exists_prime_weights_pairing_lower.choose_spec g u
private theorem vector_to_form_equivariant (g : finitaryGL p) (v) : vectorToForm ((tau2 p g).1 v) = dualAction g (vectorToForm v) := by
  refine LinearMap.ext fun w => ?_; have := dualAction_eq_iff.1 (dualAction_tau_vectorToForm g (g.1.symm w)) v
  rw [LinearEquiv.apply_symm_apply] at this; rw [vectorToForm_symm, this, vectorToForm_symm, dual_action_apply]
private theorem ext_of_basis {g h : finitaryGL p} (H : ∀ n, dualAction g (coordForm2 p n) = vectorToForm (h.1 (e p n))) : tau2 p
    g = h := by
  refine finitaryGL.ext_basis2 fun n => vectorToForm_injective ?_; rw [vector_to_form_equivariant, vectorToForm_e, H]
theorem tau_tau (g : finitaryGL p) : tau2 p (tau2 p g) = g := ext_of_basis fun n => by rw [← vectorToForm_e, dualAction_tau_vectorToForm]
theorem tau_apply_formToVector (g : finitaryGL p) {φ} (h : IsAdmissibleForm p φ) : (tau2 p g).1 (formToVector φ) = formToVector (dualAction g φ) :=
  vectorToForm_injective (by rw [vector_to_form_equivariant, vectorToForm_formToVector h, vectorToForm_formToVector (h.dualAction g)])
theorem tau_reindexHom (ι : ℕ ↪ ℕ) (g : finitaryGL p) : tau2 p (reindexHom p ι g) = reindexHom p ι (tau2 p g) := by
  refine ext_of_basis fun n => ?_; by_cases hn : n ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hn
    rw [← embedForm_coordForm, dualAction_reindexHom_embedForm, ← embedVector_e, reindexHom_embedVector, vectorToForm_embedVector, vector_to_form_equivariant, vectorToForm_e]
  · rw [reindexHom_fix_coordForm_off_range ι g hn, reindexHom_e_of_notMem_range ι _ hn, vectorToForm_e]
end AuxiliaryTheory.PrimeCoordinates
