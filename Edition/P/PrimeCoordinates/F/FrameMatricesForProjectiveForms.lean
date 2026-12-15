/- Reading edition
Defines frames pairing two vectors with two admissible dual forms, proves invariance of
bilinear quantities under change of basis, and constructs frames and finitary transports
from nonvanishing evaluations and linear independence.
-/

module

public import P.PrimeCoordinates.F.FinitaryGLOnFiniteSequences

@[expose] public section

open Filter
namespace AuxiliaryTheory.PrimeCoordinates.FrameGeometry
section SpanningPairInvariance
variable {k V X : Type*} [Field k] [AddCommGroup V] [Module k V] {P : Submodule k V}
  {B : V → V → X} (symm : ∀ u v, B u v = B v u)
  (scale : ∀ (c : k) u v, c ≠ 0 → B (c • u) v = B u v)
  (shearMatrix : ∀ u ∈ P, ∀ v ∈ P, LinearIndependent k ![u, v] → B (u + v) v = B u v)
include symm scale shearMatrix
theorem pair_eq_of_left_linear_combination {u v : V} (hu : u ∈ P) (hWitness : v ∈ P) (h : LinearIndependent k ![u, v])
    {a : k} (ha : a ≠ 0) (b : k) : B (a • u + b • v) v = B u v := by
  by_cases hb : b = 0
  · rw [hb, zero_smul, add_zero, scale a u v ha]
  calc B (a • u + b • v) v = B (a • u + b • v) (b • v) := by
        rw [symm _ (b • v), scale b v _ hb, symm]
    _ = B (a • u) (b • v) := shearMatrix _ (P.smul_mem a hu) _ (P.smul_mem b hWitness)
        ((LinearIndependent.pair_smul_smul_iff ha.isUnit (Ne.isUnit hb)).2 h)
    _ = B u v := by rw [scale a u _ ha, symm u (b • v), scale b v u hb, symm]
theorem pair_eq_of_invertible_change_ne_zero {u v : V} (hu : u ∈ P) (hWitness : v ∈ P) (h : LinearIndependent k ![u, v])
    {a b c d : k} (ha : a ≠ 0) (det : a * d ≠ b * c) :
    B (a • u + b • v) (c • u + d • v) = B u v := by
  have hvx : LinearIndependent k ![v, a • u + b • v] := by
    simpa using (LinearIndependent.pair_add_smul_add_smul_iff (0 : k) 1 a b).2
      ⟨h, by simpa using ha.symm⟩
  have e : a • (c • u + d • v) = (a * d - b * c) • v + c • (a • u + b • v) := by module
  calc B (a • u + b • v) (c • u + d • v)
      = B ((a * d - b * c) • v + c • (a • u + b • v)) (a • u + b • v) := by
        rw [← e, scale a _ _ ha, symm]
    _ = B (a • u + b • v) v := by
        rw [pair_eq_of_left_linear_combination symm scale shearMatrix hWitness (P.add_mem (P.smul_mem a hu) (P.smul_mem b hWitness)) hvx
          (sub_ne_zero.mpr det) c, symm]
    _ = B u v := pair_eq_of_left_linear_combination symm scale shearMatrix hu hWitness h ha b
theorem span_add_sup_span_eq {u v u' v' : V} (hu : u ∈ P) (hWitness : v ∈ P) (h : LinearIndependent k ![u, v])
    (hs : Submodule.span k {u, v} = Submodule.span k {u', v'}) : B u v = B u' v' := by
  have m : ∀ {x y z w : V}, Submodule.span k {x, y} = Submodule.span k {z, w} →
      ∃ a b c d : k, a • x + b • y = z ∧ c • x + d • y = w := fun {x y z w} hs => by
    have m := fun {q} (hq : q ∈ ({z, w} : Set V)) => Submodule.mem_span_pair.1
      (hs.ge (Submodule.subset_span hq) : q ∈ Submodule.span k {x, y})
    obtain ⟨⟨a, b, h₁⟩, c, d, h₂⟩ := And.intro (m (q := z) (by simp)) (m (q := w) (by simp))
    exact ⟨a, b, c, d, h₁, h₂⟩
  obtain ⟨a, b, c, d, rfl, rfl⟩ := m hs
  obtain ⟨α, β, γ, δ, hα, hγ⟩ := m hs.symm
  have det := ((LinearIndependent.pair_add_smul_add_smul_iff a b c d).1
    ((LinearIndependent.pair_add_smul_add_smul_iff α β γ δ).1 (by rwa [hα, hγ])).1).2
  by_cases ha : a = 0
  · have hbc : b * c ≠ 0 := by simpa [ha] using det.symm
    rw [ha, zero_smul, zero_add, scale b v _ (left_ne_zero_of_mul hbc), symm v,
      pair_eq_of_left_linear_combination symm scale shearMatrix hu hWitness h (right_ne_zero_of_mul hbc) d]
  · exact (pair_eq_of_invertible_change_ne_zero symm scale shearMatrix hu hWitness h ha det).symm
end SpanningPairInvariance
variable {p : ℕ} [Fact p.Prime] {u v : CoordSpace p} {φ ψ : CoordDual p}
structure Frame2 (u v : CoordSpace p) (φ ψ : CoordDual p) : Prop where
  integrableShift : IsAdmissibleForm p φ
  integrablePt : IsAdmissibleForm p ψ
  hPhiNe5 : φ u ≠ 0
  hPsiNe : ψ v ≠ 0
  eq₁ : φ v = 0
  eq₂ : ψ u = 0
theorem Frame2.symm (h : Frame2 u v φ ψ) : Frame2 v u ψ φ :=
  ⟨h.integrablePt, h.integrableShift, h.hPsiNe, h.hPhiNe5, h.eq₂, h.eq₁⟩
theorem frameMatrix_coord {i j : ℕ} (h : i ≠ j) : Frame2 (e p i) (e p j) (coordForm2 p i) (coordForm2 p j) :=
  ⟨admissible_coordForm i, admissible_coordForm j, by simp, by simp, by simp [h], by simp [Ne.symm h]⟩
theorem frameMatrix_projective {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    Frame2 (projectiveVector s) (projectiveVector t) (projectiveForm2 t) (projectiveForm2 s) :=
  ⟨admissible_projectiveForm t, admissible_projectiveForm s, fun h' => h (projectiveForm_vector_eq_zero_iff.mp h').symm,
    fun h' => h (projectiveForm_vector_eq_zero_iff.mp h'), projectiveForm_vector_eq_zero_iff.mpr rfl, projectiveForm_vector_eq_zero_iff.mpr rfl⟩
theorem span_pair_eq_add_smul {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (x y : V) (c : k) :
    Submodule.span k {x, y} = Submodule.span k {x + c • y, y} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
    rintro _ (rfl | rfl) <;> simp only [SetLike.mem_coe, Submodule.mem_span_pair]
  exacts [⟨1, -c, by module⟩, ⟨0, 1, by module⟩, ⟨1, c, by module⟩, ⟨0, 1, by module⟩]
theorem span_projectiveVector_infty (c : ZMod p) : Submodule.span (ZMod p) {e p 0, e p 1} =
    Submodule.span (ZMod p) {projectiveVector c, projectiveVector OnePoint.infty} :=
  span_pair_eq_add_smul (e p 0) (e p 1) c
theorem span_projectiveForm_infty (c : ZMod p) : Submodule.span (ZMod p) {coordForm2 p 0, coordForm2 p 1} =
    Submodule.span (ZMod p) {projectiveForm2 OnePoint.infty, projectiveForm2 c} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
    rintro _ (rfl | rfl) <;> simp only [SetLike.mem_coe, Submodule.mem_span_pair]
  exacts [⟨1, 0, by simp [projectiveForm2]⟩, ⟨c, -1, by simp [projectiveForm2]⟩, ⟨1, 0, by simp [projectiveForm2]⟩,
    ⟨c, -1, by simp [projectiveForm2, sub_eq_add_neg]⟩]
theorem Frame2.exists_finitaryGL_of_normalized (h : Frame2 u v φ ψ) (h₁ : φ u = 1) (h₂ : ψ v = 1) : ∃ g : finitaryGL p,
    g.1 (e p 0) = u ∧ g.1 (e p 1) = v ∧ dualAction g (coordForm2 p 0) = φ ∧ dualAction g (coordForm2 p 1) = ψ := by
  obtain ⟨g, hg⟩ := finitaryGL.exists_uniform_realization (n := 2) ![u, v] ![φ, ψ]
    (fun i => by fin_cases i; exacts [h.integrableShift, h.integrablePt])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [h₁, h₂, h.eq₁, h.eq₂])
  simp [Fin.forall_fin_two] at hg
  exact ⟨g, hg.1.1, hg.2.1, hg.1.2, hg.2.2⟩
theorem exists_normalized_frame_forms (h : LinearIndependent (ZMod p) ![u, v]) :
    ∃ φ ψ, Frame2 u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨φ, hfin, hφ⟩ := exists_admissible_dual_forms (n := 2) ![u, v] h
  simp [Fin.forall_fin_two] at hφ
  exact ⟨φ 0, φ 1, ⟨hfin 0, hfin 1, by simp [hφ], by simp [hφ], hφ.1.2, hφ.2.1⟩, hφ.1.1, hφ.2.2⟩
theorem exists_normalized_frame_vectors (hφ : IsAdmissibleForm p φ) (hψ : IsAdmissibleForm p ψ)
    (h : LinearIndependent (ZMod p) ![φ, ψ]) : ∃ u v, Frame2 u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨w, hw⟩ := exists_dual_vectors (n := 2) ![φ, ψ] h
  simp [Fin.forall_fin_two] at hw
  exact ⟨w 0, w 1, ⟨hφ, hψ, by simp [hw], by simp [hw], hw.1.2, hw.2.1⟩, hw.1.1, hw.2.2⟩
theorem linearIndependent_of_separating_form {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (l : V →ₗ[k] k) {x y : V}
    (hx : l x ≠ 0) (hy : y ≠ 0) (h : l y = 0) : LinearIndependent k ![x, y] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  obtain rfl : s = 0 := by simpa [h, hx] using congrArg l hst
  simpa [hy] using hst
theorem Frame2.linear_independent_of_cover (h : Frame2 u v φ ψ) : LinearIndependent (ZMod p) ![u, v] :=
  linearIndependent_of_separating_form φ h.hPhiNe5 (fun hWitness => h.hPsiNe (by rw [hWitness, map_zero])) h.eq₁
theorem Frame2.indep' (h : Frame2 u v φ ψ) : LinearIndependent (ZMod p) ![φ, ψ] :=
  linearIndependent_of_separating_form (Module.Dual.eval (ZMod p) (CoordSpace p) u) h.hPhiNe5 h.integrablePt.1 h.eq₂
theorem exists_frame_second_form (hφ : IsAdmissibleForm p φ) (hu : φ u ≠ 0) (hWitness : v ≠ 0) (h : φ v = 0) :
    ∃ ψ, Frame2 u v φ ψ := by
  obtain ⟨_, ψ, hfr, _, _⟩ := exists_normalized_frame_forms (linearIndependent_of_separating_form φ hu hWitness h)
  exact ⟨ψ, hφ, hfr.integrablePt, hu, hfr.hPsiNe, h, hfr.eq₂⟩
theorem exists_frame_second_vector (hφ : IsAdmissibleForm p φ) (hu : φ u ≠ 0) (hψ : IsAdmissibleForm p ψ) (h : ψ u = 0) :
    ∃ v, Frame2 u v φ ψ := by
  obtain ⟨_, v, hfr, _, _⟩ :=
    exists_normalized_frame_vectors hφ hψ (linearIndependent_of_separating_form (Module.Dual.eval (ZMod p) (CoordSpace p) u) hu hψ.1 h)
  exact ⟨v, hφ, hψ, hu, hfr.hPsiNe, hfr.eq₁, h⟩
theorem exists_frame_of_eval_ne_zero (hφ : IsAdmissibleForm p φ) (hu : φ u ≠ 0) : ∃ v ψ, Frame2 u v φ ψ := by
  obtain ⟨n, hn⟩ := hφ.2.exists
  exact ⟨e p n, exists_frame_second_form hφ hu (e_ne_zero2 n) hn⟩
theorem exists_eval_ne_zero_of_admissible (hφ : IsAdmissibleForm p φ) : ∃ u, φ u ≠ 0 := by
  by_contra! hc
  exact hφ.1 (LinearMap.ext hc)
theorem exists_frame_of_vector_ne_zero (hu : u ≠ 0) : ∃ v φ ψ, Frame2 u v φ ψ := by
  obtain ⟨n, hn⟩ := Finsupp.ne_iff.1 hu
  obtain ⟨v, ψ, h⟩ := exists_frame_of_eval_ne_zero (admissible_coordForm n) (u := u) hn
  exact ⟨v, _, ψ, h⟩
theorem exists_frame_of_admissible_form (hφ : IsAdmissibleForm p φ) : ∃ u v ψ, Frame2 u v φ ψ := by
  obtain ⟨u, hu⟩ := exists_eval_ne_zero_of_admissible hφ
  exact ⟨u, exists_frame_of_eval_ne_zero hφ hu⟩
theorem exists_frame_of_mem_ker (hφ : IsAdmissibleForm p φ) (hWitness : v ≠ 0) (h : φ v = 0) : ∃ u ψ, Frame2 u v φ ψ := by
  obtain ⟨u, hu⟩ := exists_eval_ne_zero_of_admissible hφ
  exact ⟨u, exists_frame_second_form hφ hu hWitness h⟩
def finitelySupportedDual (p : ℕ) [Fact p.Prime] : Submodule (ZMod p) (CoordDual p) where
  carrier := {φ | ∀ᶠ n in atTop, φ (e p n) = 0}
  add_mem' hφ hψ := (hφ.and hψ).mono fun n h => by rw [LinearMap.add_apply, h.1, h.2, add_zero]
  zero_mem' := .of_forall fun _ => rfl
  smul_mem' c _ hφ := hφ.mono fun n h => by rw [LinearMap.smul_apply, h, smul_zero]
theorem exists_doubling_element {χ : CoordDual p} (hχ : χ = 0 ∨ IsAdmissibleForm p χ) (hψ : IsAdmissibleForm p ψ) (h : ψ v ≠ 0) :
    ∃ N, ∀ n ≥ N, χ (e p n) = 0 ∧ ∃ ψ', IsAdmissibleForm p ψ' ∧ ψ' v ≠ 0 ∧ ψ' (e p n) ≠ 0 := by
  obtain ⟨M, hM⟩ := v.support.bddAbove
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hχ.elim (fun h => .of_forall fun n => by simp [h]) (·.2)).and (hψ.2.and
      ((eventually_gt_atTop M).mono fun n hn =>
      Finsupp.notMem_support_iff.1 fun h => (hM h).not_gt hn)))
  refine ⟨N, fun n hn => ⟨(hN n hn).1, ψ + coordForm2 p n, ?_⟩⟩
  have h₁ : (ψ + coordForm2 p n) v ≠ 0 := by simpa [coordForm2, (hN n hn).2.2]
  refine ⟨⟨fun h₀ => h₁ (by rw [h₀, LinearMap.zero_apply]), ?_⟩, h₁, by simp [(hN n hn).2.1]⟩
  filter_upwards [hψ.2, eventually_gt_atTop n] with m hm hmn
  simp [hm, hmn.ne]
end AuxiliaryTheory.PrimeCoordinates.FrameGeometry
