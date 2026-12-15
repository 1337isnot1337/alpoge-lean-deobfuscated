/- Reading edition
Develops coordinate subspaces over finite prime fields, proves induction by adjoining
lines, and shows that finitary automorphisms eventually stabilize initial coordinate
subspaces.
-/

module

public import P.PrimeCoordinates.F.FinitaryGLOnFiniteSequences

@[expose] public section

open Filter Module Submodule
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Top
variable {p : ℕ} [Fact p.Prime]

abbrev SubFamily (p : ℕ) [Fact p.Prime] := Submodule (ZMod p) (CoordSpace p)
abbrev joinedRays (d : CoordSpace p) : SubFamily p := span (ZMod p) {d}
abbrev coord2 (p : ℕ) [Fact p.Prime] (s : Finset ℕ) : SubFamily p :=
  Finsupp.supported (ZMod p) (ZMod p) (s : Set ℕ)
abbrev A (p : ℕ) [Fact p.Prime] (n : ℕ) : SubFamily p := coord2 p (Finset.range n)

theorem mem_coord_iff {s : Finset ℕ} {v : CoordSpace p} : v ∈ coord2 p s ↔ ∀ i ∉ s, v i = 0 :=
  Finsupp.mem_supported' _ _
theorem mem_initial_coord_iff {n : ℕ} {v : CoordSpace p} : v ∈ A p n ↔ ∀ i ≥ n, v i = 0 := by simp [mem_coord_iff]
theorem coord_apply2 (i : ℕ) (v : CoordSpace p) : coordForm2 p i v = v i := rfl
instance (s : Finset ℕ) : FiniteDimensional (ZMod p) (coord2 p s) := by
  rw [coord2, Finsupp.supported_eq_span_single]
  exact FiniteDimensional.span_of_finite _ (s.finite_toSet.image _)
theorem coord_empty : coord2 p ∅ = ⊥ := by rw [coord2, Finset.coe_empty, Finsupp.supported_empty]
theorem coord_insert (i : ℕ) (s : Finset ℕ) :
    coord2 p (insert i s) = joinedRays (e p i) ⊔ coord2 p s := by
  rw [coord2, coord2, Finset.coe_insert, Set.insert_eq, Finsupp.supported_union]
  congr 1
  rw [Finsupp.supported_eq_span_single, Set.image_singleton]
  rfl
theorem basis_mem_coord_iff {i : ℕ} {s : Finset ℕ} : e p i ∈ coord2 p s ↔ i ∈ s := by
  simp [mem_coord_iff, e, Finsupp.single_apply]; grind
theorem coord_inf_ker_eq_erase (s : Finset ℕ) (i : ℕ) :
    coord2 p s ⊓ LinearMap.ker (coordForm2 p i) = coord2 p (s.erase i) := by
  ext v; simp [mem_coord_iff, coord_apply2]; grind
theorem eventually_mem_initial_coord (v : CoordSpace p) : ∀ᶠ n in atTop, v ∈ A p n :=
  ((eventually_all_finset v.support).2 fun i _ => eventually_gt_atTop i).mono fun _ hn =>
    mem_initial_coord_iff.2 fun i hi => by_contra fun h => (hn i (Finsupp.mem_support_iff.2 h)).not_ge hi
theorem eventually_le_initial_coord (B : SubFamily p) [FiniteDimensional (ZMod p) B] : ∀ᶠ n in atTop, B ≤ A p n := by
  obtain ⟨S, hS⟩ := Module.Finite.iff_fg.1 ‹FiniteDimensional (ZMod p) B›
  filter_upwards [(eventually_all_finset S).2 fun v _ => eventually_mem_initial_coord v] with n hn
  exact hS ▸ span_le.2 fun v hWitness => hn v hWitness

theorem finrank_sup_line_of_notMem {B : SubFamily p} [FiniteDimensional (ZMod p) B] {d : CoordSpace p} (hd : d ∉ B) :
    (finrank (ZMod p) ↥(joinedRays d ⊔ B) : ℝ) = finrank (ZMod p) B + 1 := by
  have h0 : d ≠ 0 := fun h => hd (h ▸ B.zero_mem)
  have := Submodule.finrank_sup_add_finrank_inf_eq (joinedRays d) B
  rw [disjoint_iff.1 ((disjoint_span_singleton' h0).2 hd).symm, finrank_bot,
    finrank_span_singleton h0] at this
  norm_cast; omega
theorem line_sup_inf_ker_eq {B : SubFamily p} {d : CoordSpace p} {φ : CoordDual p} (hd : d ∈ B) (h : φ d ≠ 0) :
    joinedRays d ⊔ B ⊓ LinearMap.ker φ = B := by
  refine le_antisymm (sup_le ((span_singleton_le_iff_mem _ _).2 hd) inf_le_left) fun v hWitness => ?_
  have hw : v - (φ v / φ d) • d ∈ B ⊓ LinearMap.ker φ :=
    mem_inf.2 ⟨B.sub_mem hWitness (B.smul_mem _ hd), by simp [div_mul_cancel₀ _ h]⟩
  simpa using add_mem (mem_sup_left (smul_mem _ (φ v / φ d) (mem_span_singleton_self d)))
    (mem_sup_right hw)
theorem finrank_eq_finrank_inf_ker_add_one {B : SubFamily p} [FiniteDimensional (ZMod p) B] {d : CoordSpace p} {φ : CoordDual p}
    (hd : d ∈ B) (h : φ d ≠ 0) :
    (finrank (ZMod p) B : ℝ) = finrank (ZMod p) ↥(B ⊓ LinearMap.ker φ) + 1 := by
  have := finrank_sup_line_of_notMem (B := B ⊓ LinearMap.ker φ) (d := d) fun h' => h (mem_inf.1 h').2
  rwa [line_sup_inf_ker_eq hd h] at this
theorem notMem_sup_line_swap {C : SubFamily p} {u v : CoordSpace p} (hu : u ∉ C) (hWitness : v ∉ joinedRays u ⊔ C) :
    u ∉ joinedRays v ⊔ C := fun h => hWitness <| by
  have key (w : CoordSpace p) : joinedRays w ⊔ C = span (ZMod p) (insert w (C : Set (CoordSpace p))) := by
    rw [span_insert, span_eq]
  rw [key] at h ⊢
  exact mem_span_insert_exchange h (by rwa [span_eq])
theorem induction_by_adjoining_lines {P : SubFamily p → Prop} {C B : SubFamily p} [FiniteDimensional (ZMod p) B] (le : C ≤ B)
    (base : P C) (step : ∀ D d, D ≤ B → d ∈ B → d ∉ D → P D → P (joinedRays d ⊔ D)) : P B := by
  suffices H : ∀ n D, D ≤ B → P D → finrank (ZMod p) B - finrank (ZMod p) D = n → P B from
    H _ C le base rfl
  intro n
  induction n with
  | zero => exact fun D hD hP hn => eq_of_le_of_finrank_le hD (by omega) ▸ hP
  | succ n ih =>
    intro D hD hP hn
    have := finiteDimensional_of_le hD
    obtain ⟨d, hDMem, hDNotMem⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hD fun h => by subst h; omega)
    have hle := sup_le ((span_singleton_le_iff_mem _ _).2 hDMem) hD
    have h2 := finrank_sup_line_of_notMem hDNotMem
    norm_cast at h2
    have h3 : finrank (ZMod p) ↥(joinedRays d ⊔ D) ≤ finrank (ZMod p) B := finrank_mono hle
    exact ih _ hle (step D d hD hDMem hDNotMem hP) (by rw [h2] at h3 ⊢; omega)

theorem exists_homogeneous_chart_numerator {B : SubFamily p} [FiniteDimensional (ZMod p) B] {d : CoordSpace p} (hd : d ∉ B) :
    ∃ φ : CoordDual p, IsAdmissibleForm p φ ∧ φ d = 1 ∧ ∀ v ∈ B, φ v = 0 := by
  let b := Module.finBasis (ZMod p) B
  have hSpanEqB : span (ZMod p) (Set.range fun i => (b i : CoordSpace p)) = B := by
    have := congrArg (Submodule.map B.subtype) b.span_eq
    rwa [map_span, ← Set.range_comp, Submodule.map_top, range_subtype] at this
  have hw : LinearIndependent (ZMod p) (Fin.cons d fun i => (b i : CoordSpace p) :
      Fin (finrank (ZMod p) B + 1) → CoordSpace p) :=
    linearIndependent_finCons.2 ⟨b.linearIndependent.map' B.subtype B.ker_subtype, by rwa [hSpanEqB]⟩
  obtain ⟨φ, hφ, h⟩ := exists_admissible_dual_forms _ hw
  have hB : span (ZMod p) (Set.range fun i => (b i : CoordSpace p)) ≤ LinearMap.ker (φ 0) :=
    span_le.2 <| by rintro _ ⟨i, rfl⟩; simpa [(Fin.succ_ne_zero i).symm] using h 0 i.succ
  exact ⟨φ 0, hφ 0, by simpa using h 0 0, fun v hWitness => hB (by rwa [hSpanEqB])⟩
theorem exists_doubling_element {B : SubFamily p} [FiniteDimensional (ZMod p) B] {d : CoordSpace p} (hd : d ∉ B) :
    ∃ g : finitaryGL p, g.1 (e p 0) = d ∧
      ∀ᶠ n in atTop, ∀ v ∈ B.map (g⁻¹).1.toLinearMap, (swapCoords p 0 n).1 v = v := by
  obtain ⟨φ, hφ, hPhiCompat, hPhiAux⟩ := exists_homogeneous_chart_numerator hd
  obtain ⟨g, hg⟩ := finitaryGL.exists_uniform_realization ![d] ![φ] (by simpa using hφ) (by simpa using hPhiCompat)
  simp at hg
  refine ⟨g, hg.1, ?_⟩
  filter_upwards [eventually_le_initial_coord (B.map (g⁻¹).1.toLinearMap)] with n hn v hWitness
  have hVZero : v 0 = 0 := by
    obtain ⟨w, hw, rfl⟩ := mem_map.1 hWitness
    exact (hg.2 ▸ hPhiAux w hw : dualAction g (coordForm2 p 0) w = 0)
  have hVNZero : v n = 0 := mem_initial_coord_iff.1 (hn hWitness) n le_rfl
  ext j; simp [swapCoords, ofFinitaryPerm, Equiv.swap_apply_def]; grind
theorem exists_jointly_surjective_system {u v : CoordSpace p} (hWitness : v ≠ 0) (hu : u ∉ joinedRays v) :
    ∃ g : finitaryGL p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v := by
  obtain ⟨φ, hφ, hPhiSpec⟩ := exists_admissible_dual_forms ![u, v] <| linearIndependent_fin2.2 ⟨by simpa using hWitness,
    fun a h => hu (by simp at h; exact h ▸ smul_mem _ a (mem_span_singleton_self v))⟩
  obtain ⟨g, hg⟩ := finitaryGL.exists_uniform_realization _ φ hφ hPhiSpec
  simp [Fin.forall_fin_two] at hg
  exact ⟨g, hg.1.1, hg.2.1⟩

def diagonal_equalizer_stable (B : SubFamily p) : Subgroup (finitaryGL p) where
  carrier := {g | ∀ v, g.1 v ∈ B ↔ v ∈ B}
  mul_mem' hg hh v := (hg _).trans (hh v)
  one_mem' _ := Iff.rfl
  inv_mem' {g} hg v := by simpa using (hg ((g⁻¹).1 v)).symm
private theorem eventually_initial_coord_le_comap (g : finitaryGL p) :
    ∀ᶠ n in atTop, A p n ≤ (A p n).comap g.1.toLinearMap := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (show ∀ᶠ n in atTop, g.1 (e p n) = e p n from g.2)
  filter_upwards [eventually_le_initial_coord ((A p N).map g.1.toLinearMap)] with n hn
  conv_lhs => rw [A, coord2, Finsupp.supported_eq_span_single]
  refine span_le.2 ?_
  rintro _ ⟨i, hi, rfl⟩
  show g.1 (e p i) ∈ A p n
  rcases lt_or_ge i N with hIndexCase | hIndexCase
  · exact hn (mem_map_of_mem (basis_mem_coord_iff.2 (Finset.mem_range.2 hIndexCase)))
  · rw [hN i hIndexCase]; exact basis_mem_coord_iff.2 hi
theorem eventually_stabilizes_initial_coord (g : finitaryGL p) : ∀ᶠ n in atTop, g ∈ diagonal_equalizer_stable (A p n) := by
  filter_upwards [eventually_initial_coord_le_comap g, eventually_initial_coord_le_comap g⁻¹] with n h₁ h₂
  exact fun v => ⟨fun hWitness => g.1.symm_apply_apply v ▸ h₂ hWitness, fun hWitness => h₁ hWitness⟩
theorem map_eq_of_stabilizer {B : SubFamily p} {g : finitaryGL p} (hg : g ∈ diagonal_equalizer_stable B) : B.map g.1.toLinearMap = B :=
  le_antisymm (map_le_iff_le_comap.2 fun v => (hg v).2) fun v hWitness =>
    mem_map.2 ⟨g.1.symm v, (hg _).1 (by simpa using hWitness), by simp⟩
theorem map_inf_ker_of_stabilizer {B : SubFamily p} {g : finitaryGL p} (hg : g ∈ diagonal_equalizer_stable B) (φ : CoordDual p) :
    (B ⊓ LinearMap.ker φ).map g.1.toLinearMap = B ⊓ LinearMap.ker (dualAction g φ) := by
  rw [map_inf _ g.1.injective, map_eq_of_stabilizer hg, map_equiv_eq_comap_symm, dualAction, LinearMap.ker_comp]

end AuxiliaryTheory.PrimeCoordinates.Top
