/- Reading edition
Shows that discarding unit ideal entries from a boundary divisor list preserves normal
crossings at points, simple normal crossings, and normal crossings with a center, by
transporting chart index assignments.
-/

import Mathlib
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

variable {X : Scheme.{u}} {k : Type u} [Field k]

noncomputable def dropTrivial (E : List X.IdealSheafData) : List X.IdealSheafData :=
  E.filter (fun D => @decide (D ≠ ⊤) (Classical.propDecidable _))

private theorem drop_trivial_nil : dropTrivial ([] : List X.IdealSheafData) = [] := rfl

private theorem drop_trivial_cons_of_ne_top (D : X.IdealSheafData) (T : List X.IdealSheafData)
    (h : D ≠ ⊤) : dropTrivial (D :: T) = D :: dropTrivial T := by
  simp [dropTrivial, h]

private theorem drop_trivial_cons_top (T : List X.IdealSheafData) :
    dropTrivial ((⊤ : X.IdealSheafData) :: T) = dropTrivial T := by
  simp [dropTrivial]

private theorem mem_of_mem_drop_trivial {D : X.IdealSheafData} {E : List X.IdealSheafData}
    (h : D ∈ dropTrivial E) : D ∈ E := by
  simp only [dropTrivial, List.mem_filter] at h
  exact h.1

private theorem mem_drop_trivial_of_ne_top {D : X.IdealSheafData} {E : List X.IdealSheafData}
    (hD : D ∈ E) (h : D ≠ ⊤) : D ∈ dropTrivial E := by
  simp only [dropTrivial, List.mem_filter]
  exact ⟨hD, by simpa using h⟩

private def shiftIndex2 (g₀ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => g₀ i

private def shiftIndexSucc (g₀ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => g₀ i + 1

private theorem exists_index_map_of_drop_trivial_eq (n : ℕ) :
    ∀ (E E' : List X.IdealSheafData),
    E.length + E'.length ≤ n → dropTrivial E' = dropTrivial E →
    ∃ g : ℕ → ℕ,
      (∀ i, i < E'.length → E'[i]? ≠ some ⊤ → g i < E.length ∧ E[g i]? = E'[i]?) ∧
      (∀ i j, i < E'.length → j < E'.length → E'[i]? ≠ some ⊤ → E'[j]? ≠ some ⊤ →
        g i = g j → i = j) := by
  induction n with
  | zero =>
    intro E E' hlen _
    have h0 : E'.length = 0 := by omega
    exact ⟨id, fun i hi _ => absurd hi (by omega), fun i j hi _ _ _ _ => absurd hi (by omega)⟩
  | succ n ih =>
    intro E E' hlen hCompat
    cases E' with
    | nil =>
      exact ⟨id, fun i hi _ => absurd hi (by simp), fun i j hi _ _ _ _ => absurd hi (by simp)⟩
    | cons D T' =>
      by_cases hD : D = ⊤
      · subst hD
        rw [drop_trivial_cons_top] at hCompat
        have hlen' : E.length + T'.length ≤ n := by
          simp only [List.length_cons] at hlen
          omega
        obtain ⟨g₀, h1, h2⟩ := ih E T' hlen' hCompat
        refine ⟨shiftIndex2 g₀, ?_, ?_⟩
        · intro i hi hNonzero
          cases i with
          | zero => simp at hNonzero
          | succ i =>
            simp only [List.getElem?_cons_succ] at hNonzero
            simp only [List.length_cons] at hi
            simp only [shiftIndex2, List.getElem?_cons_succ]
            exact h1 i (by omega) hNonzero
        · intro i j hi hj hni hnj hgij
          cases i with
          | zero => simp at hni
          | succ i =>
            cases j with
            | zero => simp at hnj
            | succ j =>
              have e1 : shiftIndex2 g₀ (i + 1) = g₀ i := rfl
              have e2 : shiftIndex2 g₀ (j + 1) = g₀ j := rfl
              have hij : g₀ i = g₀ j := by omega
              simp only [List.getElem?_cons_succ] at hni hnj
              simp only [List.length_cons] at hi hj
              have := h2 i j (by omega) (by omega) hni hnj hij
              omega
      · rw [drop_trivial_cons_of_ne_top D T' hD] at hCompat
        cases E with
        | nil =>
          rw [drop_trivial_nil] at hCompat
          exact absurd hCompat (List.cons_ne_nil _ _)
        | cons C T =>
          by_cases hC : C = ⊤
          · subst hC
            rw [drop_trivial_cons_top] at hCompat
            have hlen' : T.length + (D :: T').length ≤ n := by
              simp only [List.length_cons] at hlen ⊢
              omega
            have hConsEq : dropTrivial (D :: T') = dropTrivial T := by
              rw [drop_trivial_cons_of_ne_top D T' hD]
              exact hCompat
            obtain ⟨g₀, h1, h2⟩ := ih T (D :: T') hlen' hConsEq
            refine ⟨fun i => g₀ i + 1, ?_, ?_⟩
            · intro i hi hNonzero
              obtain ⟨ha, hb⟩ := h1 i hi hNonzero
              refine ⟨by simp only [List.length_cons]; omega, ?_⟩
              simpa using hb
            · intro i j hi hj hni hnj hgij
              have hSuccEq2 : g₀ i + 1 = g₀ j + 1 := hgij
              exact h2 i j hi hj hni hnj (by omega)
          · rw [drop_trivial_cons_of_ne_top C T hC] at hCompat
            simp only [List.cons.injEq] at hCompat
            obtain ⟨hFst, hSnd⟩ := hCompat
            have hlen' : T.length + T'.length ≤ n := by
              simp only [List.length_cons] at hlen
              omega
            obtain ⟨g₀, h1, h2⟩ := ih T T' hlen' hSnd
            refine ⟨shiftIndexSucc g₀, ?_, ?_⟩
            · intro i hi hNonzero
              cases i with
              | zero =>
                simp only [shiftIndexSucc]
                refine ⟨by simp, ?_⟩
                simp [hFst]
              | succ i =>
                simp only [List.getElem?_cons_succ] at hNonzero
                simp only [List.length_cons] at hi
                obtain ⟨ha, hb⟩ := h1 i (by omega) hNonzero
                simp only [shiftIndexSucc, List.getElem?_cons_succ]
                exact ⟨by simp only [List.length_cons]; omega, hb⟩
            · intro i j hi hj hni hnj hgij
              cases i with
              | zero =>
                cases j with
                | zero => rfl
                | succ j =>
                  have e1 : shiftIndexSucc g₀ 0 = 0 := rfl
                  have e2 : shiftIndexSucc g₀ (j + 1) = g₀ j + 1 := rfl
                  omega
              | succ i =>
                cases j with
                | zero =>
                  have e1 : shiftIndexSucc g₀ 0 = 0 := rfl
                  have e2 : shiftIndexSucc g₀ (i + 1) = g₀ i + 1 := rfl
                  omega
                | succ j =>
                  have e1 : shiftIndexSucc g₀ (i + 1) = g₀ i + 1 := rfl
                  have e2 : shiftIndexSucc g₀ (j + 1) = g₀ j + 1 := rfl
                  have hij : g₀ i = g₀ j := by omega
                  simp only [List.getElem?_cons_succ] at hni hnj
                  simp only [List.length_cons] at hi hj
                  have := h2 i j (by omega) (by omega) hni hnj hij
                  omega

open Classical in
private def transferAssignment {m : ℕ} (E' : List X.IdealSheafData) (a : ℕ → Option (Fin m))
    (g : ℕ → ℕ) : ℕ → Option (Fin m) :=
  fun i => if E'[i]? = some ⊤ then none else a (g i)

private theorem transfer_assignment_of_top {m : ℕ} (E' : List X.IdealSheafData)
    (a : ℕ → Option (Fin m)) (g : ℕ → ℕ) (i : ℕ) (h : E'[i]? = some ⊤) :
    transferAssignment E' a g i = none := by
  simp [transferAssignment, h]

private theorem transfer_assignment_of_ne_top {m : ℕ} (E' : List X.IdealSheafData)
    (a : ℕ → Option (Fin m)) (g : ℕ → ℕ) (i : ℕ) (h : E'[i]? ≠ some ⊤) :
    transferAssignment E' a g i = a (g i) := by
  simp [transferAssignment, h]

private theorem transfer_chart_assignment {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c : EtaleCoordinateChart p U m) (E E' : List X.IdealSheafData) (a : ℕ → Option (Fin m)) (g : ℕ → ℕ)
    (hg1 : ∀ i, i < E'.length → E'[i]? ≠ some ⊤ → g i < E.length ∧ E[g i]? = E'[i]?)
    (hg2 : ∀ i j, i < E'.length → j < E'.length → E'[i]? ≠ some ⊤ → E'[j]? ≠ some ⊤ →
      g i = g j → i = j)
    (hinj : ∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j)
    (hnone : ∀ (i : ℕ) (hi : i < E.length), a i = none → restrictIdeal2 E[i] U = ⊤)
    (hsome : ∀ (i : ℕ) (hi : i < E.length) (t : Fin m), a i = some t →
      restrictIdeal2 E[i] U = c.coordinateIdeal {t}) :
    (∀ i < E'.length, ∀ j < E'.length, ∀ t : Fin m,
        transferAssignment E' a g i = some t → transferAssignment E' a g j = some t → i = j) ∧
      (∀ (i : ℕ) (hi : i < E'.length), transferAssignment E' a g i = none →
        restrictIdeal2 E'[i] U = ⊤) ∧
      (∀ (i : ℕ) (hi : i < E'.length) (t : Fin m), transferAssignment E' a g i = some t →
        restrictIdeal2 E'[i] U = c.coordinateIdeal {t}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj t hti htj
    have hni : E'[i]? ≠ some ⊤ := by
      intro hc
      rw [transfer_assignment_of_top E' a g i hc] at hti
      simp at hti
    have hnj : E'[j]? ≠ some ⊤ := by
      intro hc
      rw [transfer_assignment_of_top E' a g j hc] at htj
      simp at htj
    rw [transfer_assignment_of_ne_top E' a g i hni] at hti
    rw [transfer_assignment_of_ne_top E' a g j hnj] at htj
    obtain ⟨hgi, -⟩ := hg1 i hi hni
    obtain ⟨hgj, -⟩ := hg1 j hj hnj
    exact hg2 i j hi hj hni hnj (hinj (g i) hgi (g j) hgj t hti htj)
  · intro i hi hn
    by_cases hc : E'[i]? = some ⊤
    · have he : E'[i] = ⊤ := by
        rw [List.getElem?_eq_getElem hi] at hc
        exact Option.some_inj.mp hc
      rw [he]
      exact Scheme.IdealSheafData.comap_top U.ι
    · rw [transfer_assignment_of_ne_top E' a g i hc] at hn
      obtain ⟨hgi, hb⟩ := hg1 i hi hc
      have he : E[g i] = E'[i] := by
        rw [List.getElem?_eq_getElem hgi, List.getElem?_eq_getElem hi] at hb
        exact Option.some_inj.mp hb
      rw [← he]
      exact hnone (g i) hgi hn
  · intro i hi t hti
    have hc : E'[i]? ≠ some ⊤ := by
      intro hc
      rw [transfer_assignment_of_top E' a g i hc] at hti
      simp at hti
    rw [transfer_assignment_of_ne_top E' a g i hc] at hti
    obtain ⟨hgi, hb⟩ := hg1 i hi hc
    have he : E[g i] = E'[i] := by
      rw [List.getElem?_eq_getElem hgi, List.getElem?_eq_getElem hi] at hb
      exact Option.some_inj.mp hb
    rw [← he]
    exact hsome (g i) hgi t hti

theorem smooth_divisor_top (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] :
    IsSmoothEffectiveCartierDivisor p (⊤ : X.IdealSheafData) := by
  refine smooth_cartier_of_local_coordinate (p := p) ⊤ ?_
  intro x
  obtain ⟨U, m, hxU, hU, ⟨c⟩⟩ := exists_affine_jacobian_chart p x
  exact ⟨U, hxU, m, c, Or.inl (Scheme.IdealSheafData.comap_top U.ι)⟩

theorem normal_crossings_at_of_drop_trivial_eq (p : X ⟶ Spec (CommRingCat.of k))
    (E E' : List X.IdealSheafData) (h : dropTrivial E = dropTrivial E') (x : X)
    (hE : HasNormalCrossingsAt p E x) : HasNormalCrossingsAt p E' x := by
  obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := hE.exists_adapted_coordinates
  obtain ⟨g, hg1, hg2⟩ :=
    exists_index_map_of_drop_trivial_eq (E.length + E'.length) E E' le_rfl h.symm
  obtain ⟨hAssignInj, hAssignSpec, hIdealEq16⟩ := transfer_chart_assignment c E E' a g hg1 hg2 hinj hnone hsome
  exact normal_crossings_at_of_chart ⟨U, hxU, m, c, transferAssignment E' a g, hAssignInj, hAssignSpec, hIdealEq16⟩

theorem snc_of_drop_trivial_eq (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (E E' : List X.IdealSheafData)
    (h : dropTrivial E = dropTrivial E') (hE : IsSimpleNormalCrossings p E) :
    IsSimpleNormalCrossings p E' := by
  rw [simple_normal_crossings_iff] at hE ⊢
  obtain ⟨hMain, hpos⟩ := hE
  refine ⟨?_, fun x => normal_crossings_at_of_drop_trivial_eq p E E' h x (hpos x)⟩
  intro D hD
  by_cases hDTop2 : D = ⊤
  · rw [hDTop2]
    exact smooth_divisor_top p
  · have h1 : D ∈ dropTrivial E' := mem_drop_trivial_of_ne_top hD hDTop2
    rw [← h] at h1
    exact hMain D (mem_of_mem_drop_trivial h1)

theorem center_normal_crossings_of_drop_trivial_eq (p : X ⟶ Spec (CommRingCat.of k))
    (Z : X.IdealSheafData) (E E' : List X.IdealSheafData)
    (h : dropTrivial E = dropTrivial E') (hE : CenterHasNormalCrossings p Z E) :
    CenterHasNormalCrossings p Z E' := by
  obtain ⟨g, hg1, hg2⟩ :=
    exists_index_map_of_drop_trivial_eq (E.length + E'.length) E E' le_rfl h.symm
  refine center_normal_crossings_of_charts ?_
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, hinj, hnone, hsome, hCond⟩ := hE.exists_adapted_coordinates hx
  obtain ⟨hAssignInj, hAssignSpec, hIdealEq16⟩ := transfer_chart_assignment c E E' a g hg1 hg2 hinj hnone hsome
  exact ⟨U, hxU, m, c, transferAssignment E' a g, S, hAssignInj, hAssignSpec, hIdealEq16, hCond⟩

end SchemeGeometry
