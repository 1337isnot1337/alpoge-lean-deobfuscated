/- Reading edition
Combines monotonicity of dominance, recursive irreducible covers and computable iteration
to bound covers of subfield points by sets failing a prescribed dominance condition.
-/

import P.UniformPoints.Q.QuantitativeReductionFramework
import P.AdditionalResults.I.IrreducibleComponentCoverInduction
import P.AdditionalResults.G.GenericPointsAndCosetCovers

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.ComputablePointCovers
open MvPolynomial IntermediateField Coordinates4 Set
open UniformBounds2.GeneralPosition2 (CutOutInWeight2 points2)
open UniformBounds2.ComponentCoverInduction (vanishingIdeal3 mem_vanishingIdeal_iff8 vanishingIdeal_isPrime_of_irred vanishingIdeal_height_le subset_of_irred cutOutInWeight_mono3 encard_biUnion_le_mul2)
variable {k : Type} [Field k] {N : ℕ}

theorem level2 {K : Type} [Field K] [Algebra k K] {δ δ' : ℕ} (h : δ ≤ δ') (c : recursiveStep δ k K) : recursiveStep δ' k K := by
  obtain ⟨n, z, D, m, g, h1, h2, h3, h4, h5⟩ := c
  exact ⟨n, z, D, m, g, h1, h2, h3, h4.trans h, h5⟩

theorem dominates_of_recursive_step {δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} {L : Type} [Field L] [Algebra k L] {ξ : Fin N → L} {a : Fin δ → MvPolynomial (Fin N) k}
    {b : MvPolynomial (Fin N) k} {W : IntermediateField k L} (h1 : ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) (h2 : ∀ i, (a i).totalDegree ≤ δ')
    (h3 : b.totalDegree ≤ δ') (h4 : W = adjoin k (range fun i => aeval ξ (a i) / aeval ξ b)) (h5 : W ≠ ⊥) (hBounded29 : recursiveStep δ' k W) : Dominates2 δ' X := by
  refine ⟨L, inferInstance, inferInstance, ξ, fun i => if q : i.1 < δ then a ⟨i, q⟩ else 0, b, W, h1, fun i => ?_, h3, h4.trans (le_antisymm ?_ ?_), h5, hBounded29⟩
  · by_cases q : i.1 < δ
    · simpa only [q, dite_true] using h2 _
    · simp [q]
  · refine adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨⟨i, i.2.trans_le h⟩, ?_⟩)
    simp only [i.2, dite_true]
  · refine adjoin_le_iff.2 (range_subset_iff.2 fun i => ?_)
    by_cases q : i.1 < δ
    · simp only [q, dite_true]
      exact subset_adjoin k _ ⟨⟨i, q⟩, rfl⟩
    · simp only [q, dite_false, map_zero, zero_div]
      exact zero_mem _

theorem hermitianDomain2 {δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : Dominates2 δ X) : Dominates2 δ' X := by
  obtain ⟨L, _, _, ξ, a, b, W, h1, h2, h3, h4, h5, hBounded29⟩ := c
  exact dominates_of_recursive_step h h1 (fun i => (h2 i).trans h) (h3.trans h) h4 h5 (level2 h hBounded29)

theorem covering_iteration {σ : ℕ} {s : ℕ → ℕ} (s0 : ∀ δ, δ ≤ s δ) {D : ℕ → Set (Fin N → k) → Prop} {K : Set k}
    (st : ∀ δ, σ ≤ δ → ∀ X : Set (Fin N → k), CutOutInWeight2 δ X → ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ s δ ∧ ⋃₀ 𝒵 = X ∧
      ∀ Z ∈ 𝒵, Irred2 X Z ∧ ∃ e, σ ≤ e ∧ e ≤ s δ ∧ CutOutInWeight2 e Z ∧ (D e Z → PointsInBoundedHypersurface (s δ) K Z)) (n : ℕ) :
    ∀ δ, σ ≤ δ → ∀ X : Set (Fin N → k), CutOutInWeight2 δ X → (∀ Z, Irred2 X Z → (N : ℕ∞) < (vanishingIdeal3 Z).height + n) →
      ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ ((s^[n] δ + 1) ^ n : ℕ) ∧ points2 K X ⊆ ⋃₀ 𝒵 ∧
        ∀ Z ∈ 𝒵, Irred2 X Z ∧ ∃ e, σ ≤ e ∧ e ≤ s^[n] δ ∧ CutOutInWeight2 e Z ∧ ¬ D e Z := by
  induction n with
  | zero =>
    intro δ l X c h
    obtain ⟨𝒵, -, h2, h3⟩ := st δ l X c
    refine ⟨∅, by simp, fun x hx => ?_, fun Z hDataZ => hDataZ.elim⟩
    obtain ⟨Z, hDataZ, -⟩ := h2.ge hx.1
    refine ((h Z (h3 Z hDataZ).1).not_ge ?_).elim
    simpa using vanishingIdeal_height_le (h3 Z hDataZ).1
  | succ n ih =>
    intro δ l X c h
    have h₃ := ih (s δ) (l.trans (s0 δ))
    have le : s δ ≤ s^[n] (s δ) := Function.id_le_iterate_of_id_le s0 n (s δ)
    rw [Function.iterate_succ_apply]
    generalize s^[n] (s δ) = M at h₃ le ⊢
    obtain ⟨𝒵, hCard25, hCover52, hDominates6⟩ := st δ l X c
    have : ∀ Z ∈ 𝒵, ∃ 𝒴 : Set (Set (Fin N → k)), 𝒴.encard ≤ ((M + 1) ^ n : ℕ) ∧ points2 K Z ⊆ ⋃₀ 𝒴 ∧
        ∀ Y ∈ 𝒴, Irred2 X Y ∧ ∃ e, σ ≤ e ∧ e ≤ M ∧ CutOutInWeight2 e Y ∧ ¬ D e Y := fun Z hDataZ => by
      obtain ⟨iZ, e, e1, e2, hZSpec, t⟩ := hDominates6 Z hDataZ
      by_cases q : D e Z
      · obtain ⟨P, p1, ⟨x, hx, p2⟩, hPSpec⟩ := t q
        obtain ⟨𝒴, hCard24, y2, hEach8⟩ := h₃ {x ∈ Z | eval x P = 0} (by
          obtain ⟨T, hT, rfl⟩ := hZSpec
          refine ⟨insert P T, forall_mem_insert.2 ⟨p1, fun A hA => (hT A hA).trans e2⟩, Set.ext fun y => ?_⟩
          exact and_comm.trans (forall_mem_insert (P := fun A => eval y A = 0)).symm) fun Y iY => by
            have := vanishingIdeal_isPrime_of_irred iZ
            have := vanishingIdeal_isPrime_of_irred iY
            have lt : vanishingIdeal3 Z < vanishingIdeal3 Y := ⟨fun A hA => mem_vanishingIdeal_iff8.2 fun y hy => mem_vanishingIdeal_iff8.1 hA y (subset_of_irred iY hy).1,
              fun le => p2 (mem_vanishingIdeal_iff8.1 (le (mem_vanishingIdeal_iff8.2 fun y hy => (subset_of_irred iY hy).2)) x hx)⟩
            refine (h Z iZ).trans_le ?_
            rw [Nat.cast_succ, add_comm (n : ℕ∞), ← add_assoc]
            exact add_le_add (Ideal.height_add_one_le_of_lt_of_isPrime lt) le_rfl
        refine ⟨𝒴, hCard24, fun y hy => y2 ⟨⟨hy.1, hPSpec y hy⟩, hy.2⟩, fun Y hY => ?_⟩
        obtain ⟨iY, e, he, hYSpec, hY9, hYBound⟩ := hEach8 Y hY
        refine ⟨⟨?_, iY.2⟩, e, he, hYSpec, hY9, hYBound⟩
        obtain ⟨T, -, hT⟩ := hY9
        exact ⟨T, Set.ext fun y => ⟨fun hy => ⟨subset_of_irred iZ (subset_of_irred iY hy).1, hT.le hy⟩, fun hy => hT.ge hy.2⟩⟩
      · refine ⟨{Z}, by rw [encard_singleton]; exact Nat.one_le_cast.2 (Nat.one_le_pow _ _ M.succ_pos), fun y hy => ⟨Z, rfl, hy.1⟩, ?_⟩
        rintro _ rfl
        exact ⟨iZ, e, e1, e2.trans le, hZSpec, q⟩
    choose! f f1 f2 hCombined3 using this
    refine ⟨⋃ Z ∈ 𝒵, f Z, (encard_biUnion_le_mul2 (finite_of_encard_le_coe hCard25) f _ f1).trans ?_, fun x hx => ?_, fun Y hY => ?_⟩
    · refine (mul_le_mul' hCard25 le_rfl).trans ?_
      rw [← Nat.cast_mul, pow_succ']
      exact Nat.cast_le.2 (Nat.mul_le_mul_right _ (le.trans M.le_succ))
    · obtain ⟨Z, hDataZ, hXMemZ⟩ := hCover52.ge hx.1
      obtain ⟨Y, hY, hXMemY⟩ := f2 Z hDataZ ⟨hXMemZ, hx.2⟩
      exact ⟨Y, mem_biUnion hDataZ hY, hXMemY⟩
    · obtain ⟨Z, hDataZ, hY⟩ := mem_iUnion₂.1 hY
      exact hCombined3 Z hDataZ Y hY

theorem computable_succ_iterate_self {s : ℕ → ℕ} (c : Computable s) : Computable fun σ => s^[σ + 1] σ :=
  (Computable.nat_rec (h := fun (_ : ℕ) (p : ℕ × ℕ) => s p.2) Computable.succ Computable.id
    (c.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun σ => by
    have : ∀ n : ℕ, Nat.rec (motive := fun _ => ℕ) σ (fun _ ih => s ih) n = s^[n] σ := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => exact (congrArg s ih).trans (Function.iterate_succ_apply' s n σ).symm
    exact this (σ + 1)

theorem uniform_nondominating_cover (hComputable14 : SmoothHypersurfaces2.Vojta.ArithmeticComputability2) (cmp : UniformPoints2.HolomorphicCoordinateHeightComparison) (wittVariables : Uniform3) {μ : ℕ → ℕ} (hMuComputable : Computable μ) : Uniformly2 fun σ B K X =>
    ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ points2 K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred2 X Z ∧ ∃ e, σ ≤ e ∧ e ≤ B ∧ CutOutInWeight2 e Z ∧ ¬ Dominates2 (μ e) Z := by
  obtain ⟨c, cc, hc⟩ := cmp
  obtain ⟨G, cG, hG⟩ := wittVariables
  have c1 : Computable fun δ => δ + c δ := ((hComputable14 id c).2 Computable.id cc).1
  have c2 : Computable fun δ => δ + c δ + μ (δ + c δ) := ((hComputable14 _ fun δ => μ (δ + c δ)).2 c1 (hMuComputable.comp c1)).1
  have hComputable : Computable fun δ => δ + c δ + G (δ + c δ + μ (δ + c δ)) := ((hComputable14 _ fun δ => G (δ + c δ + μ (δ + c δ))).2 c1 (cG.comp c2)).1
  obtain ⟨s, cs, hs⟩ : ∃ s : ℕ → ℕ, Computable s ∧ ∀ δ, s δ = δ + c δ + G (δ + c δ + μ (δ + c δ)) := ⟨_, hComputable, fun _ => rfl⟩
  refine ⟨fun σ => (s^[σ + 1] σ + 1) ^ (σ + 1), ((hComputable14 (fun σ => s^[σ + 1] σ + 1) fun σ => σ + 1).2 (Computable.succ.comp (computable_succ_iterate_self cs)) Computable.succ).2.2.1,
    fun k _ _ _ σ N l t ht K hK X hX10 => ?_⟩
  obtain ⟨𝒵, hCard25, hCover52, hDominates6⟩ := covering_iteration (σ := σ) (s := s) (fun δ => by rw [hs]; omega) (D := fun e Z => Dominates2 (μ e) Z) (K := (K : Set k)) (fun δ d Y hY9 => by
    obtain ⟨𝒴, hCard24, y2, hEach8⟩ := hc δ k N (l.trans d) Y hY9
    refine ⟨𝒴, hCard24.trans (Nat.cast_le.2 (by rw [hs]; omega)), y2, fun Z m => ⟨(hEach8 Z m).1, δ + c δ, by omega, by rw [hs]; omega,
      cutOutInWeight_mono3 (by omega) (hEach8 Z m).2, fun q => ?_⟩⟩
    obtain ⟨P, p, r⟩ := hG k (δ + c δ + μ (δ + c δ)) N (by omega) t ht K (hK.trans (Nat.cast_le.2 (by omega))) Z
      (cutOutInWeight_mono3 (by omega) (hEach8 Z m).2) (hermitianDomain2 (by omega) q)
    exact ⟨P, p.trans (by rw [hs]; omega), r⟩) (σ + 1) σ le_rfl X hX10 fun Z _ => (Nat.cast_lt.2 (Nat.lt_succ_of_le l)).trans_le le_add_self
  refine ⟨𝒵, hCard25, hCover52, fun Z m => ⟨(hDominates6 Z m).1, ?_⟩⟩
  obtain ⟨e, e1, e2, hBound⟩ := (hDominates6 Z m).2
  exact ⟨e, e1, (e2.trans (Nat.le_succ _)).trans (Nat.le_self_pow σ.succ_ne_zero _), hBound⟩

theorem cast_val_of_dvd (hComputable14 : SmoothHypersurfaces2.Vojta.ArithmeticComputability2) : UniformPoints2.PeriodRepresentationOfChartBounds := by
  intro cmp wittVariables
  refine ⟨fun μ hMuComputable => ?_, ?_⟩
  · obtain ⟨G, cG, h⟩ := uniform_nondominating_cover hComputable14 cmp wittVariables hMuComputable
    refine ⟨G, cG, fun k _ _ _ σ N l t ht K hK X hX10 => ?_⟩
    obtain ⟨𝒵, hCard25, hCover52, hDominates6⟩ := h k σ N l t ht K hK X hX10
    exact ⟨𝒵, hCard25, hCover52, fun Z m => ⟨(hDominates6 Z m).1, (hDominates6 Z m).2.imp fun _ q => q.2⟩⟩
  obtain ⟨G, cG, h⟩ := uniform_nondominating_cover hComputable14 cmp wittVariables Computable.id
  refine ⟨G, cG, fun k _ _ _ σ N l t ht K hK X hX10 hg => ?_⟩
  obtain ⟨𝒵, hc, hu, hz⟩ := h k σ N l t ht K hK X hX10
  refine (UniformBounds2.genericPoint4.encard_le_encard_of_subset_sUnion_subsingleton 𝒵 _ hu fun Z hDataZ => ?_).trans hc
  obtain ⟨iZ, e, e1, -, -, hd⟩ := hz Z hDataZ
  obtain ⟨L, _, _, ξ, hξ⟩ := UniformBounds2.genericPoint4.gen Z iZ.2.1 iZ.2.2
  have hb : adjoin k (range ξ) = ⊥ := by
    by_contra hb
    refine hd (dominates_of_recursive_step (δ' := e) (l.trans e1) (a := MvPolynomial.X) (b := 1) hξ (fun i => ?_) ?_ ?_ hb
      (level2 e1 (hg L ξ fun P hP => (hξ P).2 fun x hx => hP x (subset_of_irred iZ hx))))
    · rw [totalDegree_X]
      exact i.pos.trans_le (l.trans e1)
    · rw [totalDegree_one]
      exact Nat.zero_le _
    · simp only [aeval_X, map_one, div_one]
  intro x hx y hy
  funext i
  have hi : ξ i ∈ (⊥ : IntermediateField k L) := hb ▸ subset_adjoin k _ (mem_range_self i)
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hi
  have h0 := (hξ (MvPolynomial.X i - C c)).1 (by rw [map_sub, aeval_X, aeval_C, hc, sub_self])
  have h1 := h0 x hx
  have h2 := h0 y hy
  rw [map_sub, eval_X, eval_C, sub_eq_zero] at h1 h2
  rw [h1, h2]

end UniformPoints2.ComputablePointCovers
