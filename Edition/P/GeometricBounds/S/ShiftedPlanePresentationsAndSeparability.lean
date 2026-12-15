/- Reading edition
Constructs unique presentations for shifted generators and shows that separability of the
associated monic polynomial is detected by a polynomial in the first shift alone.
-/

import P.GeometricBounds.L.LaurentPoleOrderToolkit

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

variable {g k d : ℕ}

def IsShiftedPlanePresentation (C : SaturatedFiltration ℂ g) (a : Fin k → ℂ) (a' : Fin (k + 1) → ℂ) (u : WeightedPlaneAndMonicCoefficients k d) : Prop :=
  ∀ φ f : C.ring, φ.1 = shift C k a → f.1 = shift C (k + 1) a' → IsPlaneModel2 φ f u

theorem shift_zero2 {R : Type} [CommRing R] (C : SaturatedFiltration R g) (k : ℕ) : shift C k 0 = C.f k := by
  simp [shift]

theorem monicPolynomial_separable_iff (b : Fin d → ℂ) : (monicPolyOfCoeffs b).Separable ↔ (monicPolyOfCoeffs b).discr ≠ 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h : monicPolyOfCoeffs b = C 1 := by simp [monicPolyOfCoeffs]
    rw [h, discr_C]
    simp [separable_one]
  · have hm := monicPolynomial_monic b
    have hpos : 0 < (monicPolyOfCoeffs b).degree := natDegree_pos_iff_degree_pos.1 (by rw [natDegree_monicPolynomial]; exact hd)
    rw [separable_def, ← isUnit_resultant_iff_isCoprime hm, isUnit_iff_ne_zero, natDegree_derivative,
      resultant_deriv hpos, hm.leadingCoeff]
    simp

theorem StandardFiltrationSpan.exists_shift_weighted_dist_le (cl : StandardFiltrationSpan) {R : Type} [CommRing R] {C : SaturatedFiltration R g} (hC : C.IsStandard) (hk : 2 * g ≤ k)
    (a : Fin k → R) : ∃ φ : C.ring, φ.1 = shift C k a ∧ IsMonicPole k φ.1 := by
  obtain ⟨h₁, h₂⟩ := ((cl g R C hC).2.2.2.1 k hk (shift C k a)).2 ⟨a, rfl⟩
  exact ⟨⟨_, h₁⟩, rfl, h₂⟩

theorem FamilyPresentationRegular.exists_planeModel_family_mem (pf : FamilyPresentationRegular) {P : Type} {O : Set P} (hO : O.Nonempty) (S : Subalgebra ℂ (P → ℂ))
    (hS : ∀ F ∈ S, ∀ F', EqOn F F' O → F' ∈ S) {G : Finset ℕ} {C : P → SaturatedFiltration ℂ g} {a : P → Fin k → ℂ}
    {a' : P → Fin (k + 1) → ℂ} (hk : 0 < k) (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k)
    (hC : ∀ p ∈ O, (C p).IsStandard ∧ (C p).order_nonpos_and_gap_encard_eq = G) (hc : ∀ j w, (fun p => (C p).c j w) ∈ S)
    (ha : ∀ j, (fun p => a p j) ∈ S) (ha' : ∀ j, (fun p => a' p j) ∈ S) :
    ∃ u : P → WeightedPlaneAndMonicCoefficients k d, (∀ i, (fun p => (u p).1 i) ∈ S) ∧ (∀ i, (fun p => (u p).2 i) ∈ S) ∧
      (fun p => (monicPolyOfCoeffs (u p).2).discr) ∈ S ∧ ∀ p ∈ O, IsShiftedPlanePresentation (C p) (a p) (a' p) (u p) := by
  classical
  obtain ⟨p₀, hp₀⟩ := hO
  obtain ⟨u, h₁, h₂, h₃, h₄⟩ := pf g k d P S G (fun p => if p ∈ O then C p else C p₀) a a' hk hg hd
    (fun p => by
      by_cases hp : p ∈ O
      · simpa [hp] using hC p hp
      · simpa [hp] using hC p₀ hp₀)
    (fun j w => hS _ (hc j w) _ fun p hp => by simp [hp]) ha ha'
  refine ⟨u, h₁, h₂, h₃, fun p hp => ?_⟩
  have h : IsShiftedPlanePresentation (if p ∈ O then C p else C p₀) (a p) (a' p) (u p) := fun φ f hφ hf => (h₄ p φ f hφ hf _).2 rfl
  simpa only [hp, ↓reduceIte] using h

theorem IsShiftedPlanePresentation.unique2 (cl : StandardFiltrationSpan) (pf : FamilyPresentationRegular) {C : SaturatedFiltration ℂ g} (hC : C.IsStandard) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) {a : Fin k → ℂ} {a' : Fin (k + 1) → ℂ} {u v : WeightedPlaneAndMonicCoefficients k d}
    (hu : IsShiftedPlanePresentation C a a' u) (hWitness : IsShiftedPlanePresentation C a a' v) : u = v := by
  obtain ⟨φ, hφ, -⟩ := cl.exists_shift_weighted_dist_le hC hg a
  obtain ⟨f, hf, -⟩ := cl.exists_shift_weighted_dist_le hC (hg.trans k.le_succ) a'
  obtain ⟨w, -, -, -, hw⟩ := pf g k d Unit ⊤ C.order_nonpos_and_gap_encard_eq (fun _ => C) (fun _ => a) (fun _ => a') hk hg hd
    (fun _ => ⟨hC, rfl⟩) (fun _ _ => Algebra.mem_top) (fun _ => Algebra.mem_top) fun _ => Algebra.mem_top
  rw [(hw () φ f hφ hf u).1 (hu φ f hφ hf), (hw () φ f hφ hf v).1 (hWitness φ f hφ hf)]

def polynomialFunctionHom (k : ℕ) : MvPolynomial (Fin k) ℂ →ₐ[ℂ] (Fin k → ℂ) → ℂ :=
  AlgHom.pi fun a => MvPolynomial.aeval a

theorem IsShiftedPlanePresentation.snd_eq_of_same_first_shift (cl : StandardFiltrationSpan) (pf : FamilyPresentationRegular) {C : SaturatedFiltration ℂ g} (hC : C.IsStandard) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) {a : Fin k → ℂ} {a' a'' : Fin (k + 1) → ℂ} {u v : WeightedPlaneAndMonicCoefficients k d}
    (hu : IsShiftedPlanePresentation C a a' u) (hWitness : IsShiftedPlanePresentation C a a'' v) : u.2 = v.2 := by
  obtain ⟨f, hf, -⟩ := cl.exists_shift_weighted_dist_le hC (hg.trans k.le_succ) a'
  have h : IsShiftedPlanePresentation C a a'' (v.1, u.2) := fun φ f' hφ hf' =>
    have h := hWitness φ f' hφ hf'
    ⟨h.1, h.2.1, h.2.2.1, (hu φ f hφ hf).2.2.2⟩
  exact (Prod.ext_iff.1 (h.unique2 cl pf hC hk hg hd hWitness)).2

theorem exists_separable_iff_eval_ne_zero (cl : StandardFiltrationSpan) (pf : FamilyPresentationRegular) {C : SaturatedFiltration ℂ g} (hC : C.IsStandard) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) : ∃ Q : MvPolynomial (Fin k) ℂ, ∀ (a : Fin k → ℂ) (a' : Fin (k + 1) → ℂ)
      (u : WeightedPlaneAndMonicCoefficients k d), IsShiftedPlanePresentation C a a' u → ((monicPolyOfCoeffs u.2).Separable ↔ MvPolynomial.eval a Q ≠ 0) := by
  have hconst : ∀ c : ℂ, (fun _ => c) ∈ (polynomialFunctionHom k).range := fun c =>
    (polynomialFunctionHom k).range.algebraMap_mem c
  have hX : ∀ j, (fun p : Fin k → ℂ => p j) ∈ (polynomialFunctionHom k).range := fun j =>
    (AlgHom.mem_range _).2 ⟨MvPolynomial.X j, funext fun p => MvPolynomial.aeval_X p j⟩
  obtain ⟨w, -, -, hQ, hw⟩ := pf.exists_planeModel_family_mem (O := univ) ⟨0, trivial⟩ (polynomialFunctionHom k).range
    (fun F hF F' h => (eqOn_univ _ _).1 h ▸ hF) (G := C.order_nonpos_and_gap_encard_eq)
    (C := fun _ => C) (a := fun p => p) (a' := fun _ => 0) hk hg hd (fun _ _ => ⟨hC, rfl⟩)
    (fun j w => hconst (C.c j w)) hX fun _ => hconst 0
  obtain ⟨Q, hQ⟩ := (AlgHom.mem_range _).1 hQ
  refine ⟨Q, fun a a' u hu => ?_⟩
  have h : MvPolynomial.aeval a Q = (monicPolyOfCoeffs (w a).2).discr := congrFun hQ a
  rw [hu.snd_eq_of_same_first_shift cl pf hC hk hg hd (hw a trivial), monicPolynomial_separable_iff, ← h, MvPolynomial.aeval_eq_eval]

theorem IsShiftedPlanePresentation.matched_iff_integrally_closed (cl : StandardFiltrationSpan) (genusGap : GenusGapProperties) (nm : MatchedIffNormal) {C : SaturatedFiltration ℂ g} (hC : C.IsStandard)
    (hk : 0 < k) (hg : 2 * g ≤ k) {a : Fin k → ℂ} {a' : Fin (k + 1) → ℂ} {u : WeightedPlaneAndMonicCoefficients k d} (hu : IsShiftedPlanePresentation C a a' u) :
    u.MatchedGenerated ↔ IsIntegrallyClosed C.ring := by
  obtain ⟨φ, hφ, -⟩ := cl.exists_shift_weighted_dist_le hC hg a
  obtain ⟨f, hf, -⟩ := cl.exists_shift_weighted_dist_le hC (hg.trans k.le_succ) a'
  exact (nm C.ring g k d φ f u (genusGap.1 g C hC) hk (hu φ f hφ hf)).1

end ArithmeticCore.MilnorWood2.LaurentBasics
