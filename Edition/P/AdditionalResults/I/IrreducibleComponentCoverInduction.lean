/- Reading edition
Develops vanishing ideals of point sets, primality and height bounds for irreducible
pieces, then inducts on codimension to cover points of bounded complexity by boundedly
many non-dominated components.
-/

import P.AdditionalResults.U.UniformBoundsDeductionPipeline

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.ComponentCoverInduction
open MvPolynomial IntermediateField Coordinates4 Set UniformBounds2.GeneralPosition2
variable {k : Type} [Field k] {N : ℕ}

theorem encard_biUnion_le_mul2 {α β : Type} {s : Set α} (hs : s.Finite) (f : α → Set β) (b : ℕ∞) (h : ∀ i ∈ s, (f i).encard ≤ b) : (⋃ i ∈ s, f i).encard ≤ s.encard * b := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | insert ha _ ih =>
    rw [biUnion_insert, encard_insert_of_notMem ha, add_mul, one_mul, add_comm]
    exact (encard_union_le _ _).trans (add_le_add (h _ (mem_insert _ _)) (ih fun i hi => h i (mem_insert_of_mem _ hi)))

def vanishingIdeal3 (Z : Set (Fin N → k)) : Ideal (MvPolynomial (Fin N) k) := ⨅ x ∈ Z, RingHom.ker (eval x)
theorem mem_vanishingIdeal_iff8 {Z : Set (Fin N → k)} {P : MvPolynomial (Fin N) k} : P ∈ vanishingIdeal3 Z ↔ ∀ x ∈ Z, eval x P = 0 := by
  simp only [vanishingIdeal3, Ideal.mem_iInf, RingHom.mem_ker]
theorem vanishingIdeal_isPrime_of_irred {X Z : Set (Fin N → k)} (h : Irred2 X Z) : (vanishingIdeal3 Z).IsPrime := by
  refine ⟨fun e => ?_, fun {A B} q => ?_⟩
  · obtain ⟨x, hx⟩ := h.2.1
    simpa using mem_vanishingIdeal_iff8.1 ((Ideal.eq_top_iff_one _).1 e) x hx
  · simpa only [mem_vanishingIdeal_iff8] using h.2.2 A B (mem_vanishingIdeal_iff8.1 q)
theorem vanishingIdeal_height_le {X Z : Set (Fin N → k)} (h : Irred2 X Z) : (vanishingIdeal3 Z).height ≤ N := by
  have := Ideal.height_le_ringKrullDim_of_ne_top (vanishingIdeal_isPrime_of_irred h).ne_top
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at this
  exact WithBot.coe_le_coe.1 this
theorem subset_of_irred {X Z : Set (Fin N → k)} (h : Irred2 X Z) : Z ⊆ X := by
  obtain ⟨T, rfl⟩ := h.1
  exact fun _ hx => hx.1
theorem cutOutInWeight_mono3 {δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : GeneralPosition2.CutOutInWeight2 δ X) : GeneralPosition2.CutOutInWeight2 δ' X := c.imp fun _ c => ⟨fun A hA => (c.1 A hA).trans h, c.2⟩
theorem dominates_mono {δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : GeneralPosition2.Dominates2 δ X) : GeneralPosition2.Dominates2 δ' X := by
  obtain ⟨L, _, _, ξ, a, b, W, h1, h2, h3, h4, h5⟩ := c
  refine ⟨L, inferInstance, inferInstance, ξ, fun i => if q : i.1 < δ then a ⟨i, q⟩ else 0, b, W, h1, fun i => ?_, h3.trans h, h4.trans (le_antisymm ?_ ?_), h5⟩
  · by_cases q : i.1 < δ
    · simpa only [q, dite_true] using (h2 _).trans h
    · simp [q]
  · refine adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨⟨i, i.2.trans_le h⟩, ?_⟩)
    simp only [i.2, dite_true]
  · refine adjoin_le_iff.2 (range_subset_iff.2 fun i => ?_)
    by_cases q : i.1 < δ
    · simp only [q, dite_true]
      exact subset_adjoin k _ ⟨⟨i, q⟩, rfl⟩
    · simp only [q, dite_false, map_zero, zero_div]
      exact zero_mem _

theorem covering_iteration (μ : ℕ → ℕ) (Q : Set k → Prop)
    (comp : ∀ δ, ∃ B : ℕ, ∀ X : Set (Fin N → k), GeneralPosition2.CutOutInWeight2 δ X → ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, Irred2 X Z ∧ GeneralPosition2.CutOutInWeight2 B Z)
    (wittVariables : ∀ δ, ∃ B : ℕ, ∀ K, Q K → ∀ X : Set (Fin N → k), GeneralPosition2.CutOutInWeight2 δ X → GeneralPosition2.Dominates2 δ X → ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧
      ∀ x ∈ GeneralPosition2.points2 K X, eval x P = 0) (n : ℕ) : ∀ δ, ∃ B : ℕ, ∀ K, Q K → ∀ X : Set (Fin N → k), GeneralPosition2.CutOutInWeight2 δ X → (∀ Z, Irred2 X Z → (N : ℕ∞) < (vanishingIdeal3 Z).height + n) →
      ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ B ∧ GeneralPosition2.points2 K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred2 X Z ∧ ∃ e ≤ B, GeneralPosition2.CutOutInWeight2 e Z ∧ ¬ GeneralPosition2.Dominates2 (μ e) Z := by
  induction n with
  | zero =>
    intro δ
    obtain ⟨B, hB⟩ := comp δ
    refine ⟨B, fun K _ X c h => ?_⟩
    obtain ⟨𝒵, h1, h2, h3⟩ := hB X c
    refine ⟨𝒵, h1, fun x hx => h2.ge hx.1, fun Z hDataZ => ((h Z (h3 Z hDataZ).1).not_ge ?_).elim⟩
    simpa using vanishingIdeal_height_le (h3 Z hDataZ).1
  | succ n ih =>
    intro δ
    obtain ⟨B₁, h₁⟩ := comp δ
    obtain ⟨B₂, h₂⟩ := wittVariables (max B₁ (μ B₁))
    obtain ⟨B₃, h₃⟩ := ih (max B₁ B₂)
    refine ⟨B₁ * (B₃ + 1) + (B₁ + B₃), fun K hK X c h => ?_⟩
    obtain ⟨𝒵, hZCard, hCover, hIndexed⟩ := h₁ X c
    have : ∀ Z ∈ 𝒵, ∃ 𝒴 : Set (Set (Fin N → k)), 𝒴.encard ≤ (B₃ + 1 : ℕ) ∧ GeneralPosition2.points2 K Z ⊆ ⋃₀ 𝒴 ∧
        ∀ Y ∈ 𝒴, Irred2 X Y ∧ ∃ e ≤ B₁ + B₃, GeneralPosition2.CutOutInWeight2 e Y ∧ ¬ GeneralPosition2.Dominates2 (μ e) Y := fun Z hDataZ => by
      obtain ⟨iZ, hIndexSpec⟩ := hIndexed Z hDataZ
      by_cases q : GeneralPosition2.Dominates2 (μ B₁) Z
      · obtain ⟨P, p1, ⟨x, hx, p2⟩, hPSpec⟩ := h₂ K hK Z (cutOutInWeight_mono3 (le_max_left _ _) hIndexSpec) (dominates_mono (le_max_right _ _) q)
        obtain ⟨𝒴, hYCard, y2, hYCover⟩ := h₃ K hK {x ∈ Z | eval x P = 0} (by
          obtain ⟨T, hT, rfl⟩ := hIndexSpec
          refine ⟨insert P T, forall_mem_insert.2 ⟨p1.trans (le_max_right _ _), fun A hA => (hT A hA).trans (le_max_left _ _)⟩, Set.ext fun y => ?_⟩
          exact and_comm.trans (forall_mem_insert (P := fun A => eval y A = 0)).symm) fun Y iY => by
            have := vanishingIdeal_isPrime_of_irred iZ
            have := vanishingIdeal_isPrime_of_irred iY
            have lt : vanishingIdeal3 Z < vanishingIdeal3 Y := ⟨fun A hA => mem_vanishingIdeal_iff8.2 fun y hy => mem_vanishingIdeal_iff8.1 hA y (subset_of_irred iY hy).1,
              fun le => p2 (mem_vanishingIdeal_iff8.1 (le (mem_vanishingIdeal_iff8.2 fun y hy => (subset_of_irred iY hy).2)) x hx)⟩
            refine (h Z iZ).trans_le ?_
            rw [Nat.cast_succ, add_comm (n : ℕ∞), ← add_assoc]
            exact add_le_add (Ideal.height_add_one_le_of_lt_of_isPrime lt) le_rfl
        refine ⟨𝒴, hYCard.trans (Nat.cast_le.2 B₃.le_succ), fun y hy => y2 ⟨⟨hy.1, hPSpec y hy⟩, hy.2⟩, fun Y hY => ?_⟩
        obtain ⟨iY, e, he, hIYSpec, hYSpec⟩ := hYCover Y hY
        refine ⟨⟨?_, iY.2⟩, e, he.trans (Nat.le_add_left _ _), hIYSpec, hYSpec⟩
        obtain ⟨T, -, hT⟩ := hIYSpec
        exact ⟨T, Set.ext fun y => ⟨fun hy => ⟨subset_of_irred iZ (subset_of_irred iY hy).1, hT.le hy⟩, fun hy => hT.ge hy.2⟩⟩
      · refine ⟨{Z}, by rw [encard_singleton]; exact Nat.one_le_cast.2 B₃.succ_pos, fun y hy => ⟨Z, rfl, hy.1⟩, ?_⟩
        rintro _ rfl
        exact ⟨iZ, B₁, Nat.le_add_right _ _, hIndexSpec, q⟩
    choose! f f1 f2 hCombined3 using this
    refine ⟨⋃ Z ∈ 𝒵, f Z, (encard_biUnion_le_mul2 (finite_of_encard_le_coe hZCard) f _ f1).trans ?_, fun x hx => ?_, fun Y hY => ?_⟩
    · refine (mul_le_mul' hZCard le_rfl).trans ?_
      rw [← Nat.cast_mul]
      exact Nat.cast_le.2 (Nat.le_add_right _ _)
    · obtain ⟨Z, hDataZ, hXMemZ⟩ := hCover.ge hx.1
      obtain ⟨Y, hY, hXMemY⟩ := f2 Z hDataZ ⟨hXMemZ, hx.2⟩
      exact ⟨Y, mem_biUnion hDataZ hY, hXMemY⟩
    · obtain ⟨Z, hDataZ, hY⟩ := mem_iUnion₂.1 hY
      obtain ⟨iY, e, he, q⟩ := hCombined3 Z hDataZ Y hY
      exact ⟨iY, e, he.trans (Nat.le_add_left _ _), q⟩

theorem special_cover_of_degree_inputs : UniformBounds2.UniformCoveringStep := by
  intro comp wittVariables μ k _ _ _ N δ d
  obtain ⟨B, hB⟩ := covering_iteration μ (fun K => ∃ t : Set k, AlgebraicIndepOn ℚ id t ∧ ∃ K' : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K' ≤ d ∧ K = K') (comp k N)
    (fun δ => (wittVariables k N δ d).imp fun B hB K ⟨t, ht, K', hK, e⟩ => e ▸ hB t ht K' hK) (N + 1) δ
  exact ⟨B, fun t ht K hK X c => hB K ⟨t, ht, K, hK, rfl⟩ X c fun Z _ => (Nat.cast_lt.2 N.lt_succ_self).trans_le le_add_self⟩

end UniformBounds2.ComponentCoverInduction
