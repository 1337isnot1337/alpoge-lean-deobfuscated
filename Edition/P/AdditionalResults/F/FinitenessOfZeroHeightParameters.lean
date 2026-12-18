/- Reading edition
Combines height and model hypotheses to prove finiteness of parameters whose coordinates
satisfy the field condition and whose canonical height vanishes.
-/

import P.Heights.P.ProjectiveClosureAndHeightDescent
set_option autoImplicit false

open Module in
theorem CanonicalHeights2.P.ThreeTerm.finite_corresponds_and_canonicalHeight_eq_zero (he : CanonicalHeights2.HeightNormalization) (hk : CanonicalHeights2.ProjectiveHeightLaws) (mod : CanonicalHeights2.DefiningMatrixHeightBound) (height_comparison_of_addition_law : CanonicalHeights2.CanonicalHeightComparison) :
    ForAllProjectiveHeightData fun k _ _ x _ => {a | Corresponds k (x a) ∧ canonicalHeight3 (ht ∘ x) a = 0}.Finite := by
  intro ι T D _ _ _ k R β x ξ τ M
  obtain ⟨L, G, eq, -, -⟩ := mod ι T D k R β x ξ τ M
  have u := (height_comparison_of_addition_law ι T D k R β x ξ τ M L G eq).2
  generalize (slotDegree 3 R : ℝ) * (ht (co L G) + 1) = U at u
  have := M.fd
  have : NumberField k := {}
  have d0 : (0 : ℝ) < finrank ℚ k := Nat.cast_pos.2 finrank_pos
  have f := Set.Finite.pi' fun _ : ι => NumberField.finite_setOfPred_logHeight₁_le k (U * finrank ℚ k)
  have ex : ∀ a, Corresponds k (x a) ∧ canonicalHeight3 (ht ∘ x) a = 0 → ∃ y : ι → k, NonzeroScalarProportional (x a) (fun i => y i) ∧ ∀ i, Height.logHeight₁ (y i) ≤ U * finrank ℚ k := by
    rintro a ⟨⟨y, m, c, c0, hc⟩, q⟩
    obtain ⟨j, hjNe⟩ := Function.ne_iff.1 (eq.ResidueVector.ne a)
    have hyjNeZero : y j ≠ 0 := fun z => hjNe (by rw [hc]; simp [z])
    have p : NonzeroScalarProportional (x a) fun i => y i / y j := ⟨c * y j, mul_ne_zero c0 hyjNeZero, funext fun i => by
      rw [hc]; simp only [Pi.smul_apply, smul_eq_mul]; field_simp⟩
    refine ⟨fun i => ⟨_, div_mem (m i) (m j)⟩, p, fun i => ?_⟩
    rw [Height.logHeight₁_eq_logHeight, ← div_le_iff₀ d0, ← he _ k (algebraMap k Q)]
    refine ((hk ι (Fin 2) (fun i => y i / y j) _).2.2.2.2.2.1 fun l => .inr ?_).trans (((hk ι ι _ 0).2.1 _ p).ge.trans (by simpa [q] using u a))
    fin_cases l
    exacts [⟨i, 1, .one, by simp⟩, ⟨j, 1, .one, by simp [hyjNeZero]⟩]
  choose! y hy using ex
  refine Set.Finite.of_injOn (f := y) (t := {g | ∀ i, Height.logHeight₁ (g i) ≤ U * finrank ℚ k}) (fun a m => (hy a m).2)
    (fun a m b n q => M.inj a b ?_) f
  obtain ⟨c, c0, hc⟩ := (hy a m).1
  obtain ⟨c', c1, hc'⟩ := (hy b n).1
  exact ⟨c / c', div_ne_zero c0 c1, by rw [hc, hc', q, smul_smul, div_mul_cancel₀ _ c1]⟩
