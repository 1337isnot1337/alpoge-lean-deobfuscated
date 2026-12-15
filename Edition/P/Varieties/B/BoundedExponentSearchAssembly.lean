/- Reading edition
Combines a computable search hypothesis with lattice bounds from the bundled estimates to
prove a cautious uniform statement, noting that nonzero coefficients of bounded-degree
forms have exponents at most d.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.E.EnumeratingFormCoefficients
set_option autoImplicit false

namespace ProjectiveVarieties2.E
open MvPolynomial SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta

theorem CoeffBounds.small {s N d : ℕ} {K : Type} [Field K] {F : MultiForm s N K} (m : IsMultihomogeneous d F) {α : CoordIndex s N →₀ ℕ} (n : F.coeff α ≠ 0)
    (q : CoordIndex s N) : α q ≤ d :=
  (Finset.single_le_sum (f := fun i => α (q.1, i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q.2)).trans_eq
    ((Finset.mem_filter.1 (m (mem_support_iff.2 n))).2 q.1)

attribute [local irreducible] multiDegreeSupport linearSubst4 ofCoeffs2

theorem uniform_bound_of_computable_search : DirectionsIncluded → ArithmeticToolkit → UniformlyBounded2 StabilizerEntriesBounded → StabilizerEntryHeightBound := by
  intro o e f
  obtain ⟨c1, h1, H1⟩ := f (fun _ _ => 0) (Computable.const 0)
  obtain ⟨c2, h2, H2⟩ := e.latticeBound2
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have hSuccComp : Computable fun σ : ℕ => σ + 1 := Computable.succ
  have hPowComp : Computable fun σ : ℕ => (σ + 1) ^ ((σ + 1) * σ) := ((e.addClosure _ _).2 hSuccComp ((e.addClosure _ _).2 hSuccComp i0).2.1).2.2.1
  have hBoundComp : Computable fun σ : ℕ => σ + 2 * (σ + 1) ^ ((σ + 1) * σ) :=
    ((e.addClosure _ _).2 i0 ((e.addClosure _ _).2 (Computable.const 2) hPowComp).2.1).1
  obtain ⟨u, huComp, hu⟩ : ∃ u : ℕ → ℕ, Computable u ∧ ∀ σ, σ + 2 * (σ + 1) ^ ((σ + 1) * σ) ≤ u σ := ⟨_, hBoundComp, fun _ => le_rfl⟩
  have hCuComp : Computable fun σ : ℕ => c1 (u σ) + u σ := ((e.addClosure _ _).2 (h1.comp huComp) huComp).1
  refine ⟨fun σ => c2 (c1 (u σ) + u σ), h2.comp hCuComp, ?_⟩
  intro σ s N n d a b K _ _ F l _ hInput g H H0 sz i j
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  have hEmbedSpec := ((o.combineInputs s N n d a b K F).2 ℂ φ).2 hInput
  obtain ⟨G, hGMem, hG⟩ := o.tangentInput s N n d a b ℂ _ hEmbedSpec
  obtain ⟨T, y, hTBasic, hYSpec, y2⟩ := CoeffBounds.exists_coefficient_enumeration d (fun b α => cond b (F.coeff α) ((linearSubst4 g.val F).coeff α)) (by
    rintro (_ | _) α m
    · exact CoeffBounds.small (((o.linearSubst4 s N K F).2.2.2.1 d hInput.isMultihomogeneous_action).1 g.val) m
    · exact CoeffBounds.small hInput.isMultihomogeneous_action m)
  have hTSizeLe := hTBasic.trans (CoeffBounds.size (σ := σ) (by omega) (by omega) (by omega))
  have hσ := hu σ
  have en : ∀ t : K, (t = 0 ∨ ∃ i, y i = t) → φ t ∈ rangeWithZero (φ ∘ y) := fun t h =>
    h.imp (fun z => (congrArg φ z).trans (map_zero φ)) fun ⟨i, z⟩ => ⟨i, congrArg φ z⟩
  obtain ⟨k, hkLe, hkSpec⟩ := H1 (u σ) ⟨s, N, n, d, a, b, 0, T, G, φ ∘ y, g.val.map φ⟩
    ⟨show s + N + n + d + a + b + 0 + T ≤ u σ by omega,
      fun j => ((hG _).1 (Submodule.subset_span ⟨j, rfl⟩)).2.totalDegree_le.trans (by omega)⟩
  have p1 : (g.val.map φ).det ≠ 0 := fun z => g.det_ne_zero ((map_eq_zero φ).1 ((φ.map_det g.val).trans z))
  have p2 : ∀ Y, matrixAction2 Y (determinantForm G) = 0 → Y = 0 := fun Y z => by
    obtain ⟨I, t⟩ := hEmbedSpec.trans
    rw [← hGMem] at z
    have w := Matrix.eq_zero_of_mulVec_eq_zero t (v := fun r => Y r.1 r.2) (_root_.funext fun q =>
      ((o.linearSubst4 s N ℂ (map φ F)).2.2.2.2.2.2.1 Y I q).symm.trans (by rw [z]; rfl))
    exact Matrix.ext fun p q => congrFun w (p, q)
  have hCoeffMem : ∀ α, (determinantForm G).coeff α ∈ rangeWithZero (φ ∘ y) := fun α => by
    rw [← hGMem, coeff_map]
    exact en _ (hYSpec true α)
  have hMapCoeffMem : ∀ α, (linearSubst4 (g.val.map φ) (determinantForm G)).coeff α ∈ rangeWithZero (φ ∘ y) := fun α => by
    rw [← hGMem, ← ((o.linearSubst4 s N K F).2.2.2.2.2.1 ℂ φ).1, coeff_map]
    exact en _ (hYSpec false α)
  refine H2 _ k (by omega) T (by omega) K y _ H H0 (fun t => ?_)
    (((e.transfer _ K ℂ φ 0 k 0 y).1 (g.val i j)).1 (hkSpec p1 p2 hCoeffMem hMapCoeffMem i j))
  obtain ⟨_ | _, α, z⟩ := y2 t
  · exact z ▸ (sz α).2
  · exact z ▸ (sz α).1

end ProjectiveVarieties2.E
