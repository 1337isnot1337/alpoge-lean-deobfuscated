/- Reading edition
Shows that two valuation rings coincide when generators have matching residues and
elements of the second ring admit suitable fractions in those generators.
-/

import P.Curves.L.LogHeightEstimateAssembly

namespace ArithmeticCore.SmoothCurveData.MainAssembly
open CategoryTheory AlgebraicGeometry WeightedCopyFamily NodalFamily2 IntermediateField

namespace valuation_ring_comparison
variable {E K : Type} [Field E] [Field K] [Algebra E K] {W W' : ValuationSubring K} {s s' : K} {a a' : E}

theorem mem_hom_iff_intertwines (o : Over E W) (h : W.valuation (s - algebraMap E K a) < 1) : s ∈ W := by
  simpa using add_mem ((W.valuation_le_one_iff _).1 h.le) (o a)

theorem mul (o : Over E W) (h : W.valuation (s - algebraMap E K a) < 1) (h' : W.valuation (s' - algebraMap E K a') < 1) :
    W.valuation (s * s' - algebraMap E K (a * a')) < 1 := by
  rw [show s * s' - algebraMap E K (a * a') = s * (s' - algebraMap E K a') + algebraMap E K a' * (s - algebraMap E K a) by
    rw [map_mul]; ring]
  refine W.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
  exacts [(mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (mem_hom_iff_intertwines o h))).trans_lt h',
    (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (o _))).trans_lt h]

theorem not_valuation_lt_one_of_inv_mem (n : s ≠ 0) (h : s⁻¹ ∈ W) : ¬ W.valuation s < 1 := fun e => by
  have := (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 h)).trans_lt e
  rw [← map_mul, inv_mul_cancel₀ n, map_one] at this
  exact this.false

theorem valuation_lt_one_iff_residue_eq_zero (o : Over E W) (h : W.valuation (s - algebraMap E K a) < 1) : W.valuation s < 1 ↔ a = 0 := by
  refine ⟨fun e => by_contra fun n => not_valuation_lt_one_of_inv_mem (W := W) (s := algebraMap E K a) (by simpa using n)
    (by simpa using o a⁻¹) ?_, fun e => by simpa [e] using h⟩
  simpa using W.valuation.map_sub_lt e h

theorem eq (o : Over E W) (o' : Over E W') (S : Set K)
    (h : ∀ s ∈ S, ∃ a, W.valuation (s - algebraMap E K a) < 1 ∧ W'.valuation (s - algebraMap E K a) < 1)
    (l : ∀ f ∈ W', ∃ s ∈ Algebra.adjoin E S, s ≠ 0 ∧ s⁻¹ ∈ W' ∧ s * f ∈ Algebra.adjoin E S) : W = W' := by
  have H : ∀ s ∈ Algebra.adjoin E S, ∃ a, W.valuation (s - algebraMap E K a) < 1 ∧
      W'.valuation (s - algebraMap E K a) < 1 := fun s hs => by
    induction hs using Algebra.adjoin_induction with
    | mem s hs => exact h s hs
    | algebraMap a => exact ⟨a, by simp, by simp⟩
    | add s s' _ _ h h' =>
      obtain ⟨a, h1, h2⟩ := h
      obtain ⟨a', hLeftMem4, hRightMem3⟩ := h'
      refine ⟨a + a', ?_⟩
      rw [map_add, add_sub_add_comm]
      exact ⟨W.valuation.map_add_lt h1 hLeftMem4, W'.valuation.map_add_lt h2 hRightMem3⟩
    | mul s s' _ _ h h' =>
      obtain ⟨a, h1, h2⟩ := h
      obtain ⟨a', hLeftMem4, hRightMem3⟩ := h'
      exact ⟨a * a', mul o h1 hLeftMem4, mul o' h2 hRightMem3⟩
  have k : ∀ f ∈ W', f ∈ W ∧ (W'.valuation f < 1 → W.valuation f < 1) := fun f hf => by
    obtain ⟨s, hs, n, u, r⟩ := l f hf
    obtain ⟨a, h1, h2⟩ := H s hs
    obtain ⟨c, hLeftMem4, hRightMem3⟩ := H _ r
    have e : W.valuation (s * f) = W.valuation f := by
      rw [map_mul, le_antisymm ((W.valuation_le_one_iff _).2 (mem_hom_iff_intertwines o h1))
        (le_of_not_gt fun e => not_valuation_lt_one_of_inv_mem n u ((valuation_lt_one_iff_residue_eq_zero o' h2).2 ((valuation_lt_one_iff_residue_eq_zero o h1).1 e))), one_mul]
    rw [← W.valuation_le_one_iff, ← e, W.valuation_le_one_iff]
    refine ⟨mem_hom_iff_intertwines o hLeftMem4, fun v => (valuation_lt_one_iff_residue_eq_zero o hLeftMem4).2 ((valuation_lt_one_iff_residue_eq_zero o' hRightMem3).1 ?_)⟩
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((W'.valuation_le_one_iff _).2 (mem_hom_iff_intertwines o' h2))).trans_lt v
  refine le_antisymm (fun g hg => by_contra fun n => ?_) fun f hf => (k f hf).1
  have hgNe : g ≠ 0 := by rintro rfl; exact n (zero_mem _)
  refine not_valuation_lt_one_of_inv_mem (inv_ne_zero hgNe) (by rwa [inv_inv]) ((k _ ((W'.mem_or_inv_mem g).resolve_left n)).2 ?_)
  rw [← W'.valuation_le_one_iff, not_le] at n
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ n

end valuation_ring_comparison

theorem valuation_ring_comparison : SmoothFiberSpecializationInput := by
  intro b Φ E _ _ φ
  obtain ⟨p1, p2, hPairProps⟩ := b.curvePointPair E φ.C
  obtain ⟨r1, r2⟩ := b.functionExtension _ _ φ.i
  obtain ⟨⟨τ, hτ, -⟩, e, he⟩ := b.hKernelInput E φ.C
  have back : ∀ (x : φ.C.RationalPoint2) W, W.toSubring = localRing2 x.centre2 → Specialises2 φ.q W (x.1 ≫ φ.i) := fun x W h => by
    refine ⟨fun a => h.ge (p2 a _), fun f a hf => ?_⟩
    obtain ⟨f', h1, -, -, h2⟩ := r2 x.centre2 f (hf.imp fun _ e => e.1)
    exact ⟨f', h1, ((b.vanishing_of_vanishing_on_generators E φ.C _ W h).1 _).1 ((hPairProps x f' a).1 ((h2 E x.1 a rfl).1 hf))⟩
  refine ⟨⟨by rw [Category.assoc, φ.isPullback.w, ← Category.assoc, p1], ?_, ⟨⟨τ, hτ⟩⟩, (b.pointRepresentation Φ E φ).2⟩,
    fun x y h => Subtype.ext (φ.isPullback.hom_ext h (by rw [x.2, y.2])), fun p => ⟨fun h =>
      ⟨⟨φ.isPullback.lift p (𝟙 _) (by rw [h, Category.id_comp]), φ.isPullback.lift_snd _ _ _⟩,
        φ.isPullback.lift_fst _ _ _⟩, ?_⟩, fun x W => ⟨fun h => ?_, back x W⟩⟩
  · obtain ⟨χ, hχ⟩ := Φ.exists_chart_containing (pointImage φ.q)
    obtain ⟨t, ρ, h⟩ := (b.chartCoordinates2 Φ E φ χ.toAffineChartData).1 hχ
    rw [eq_top_iff, ← ((b.chartCoordinates2 Φ E φ χ.toAffineChartData).2 t ρ h).1.2]
    exact adjoin.mono _ _ _ (by rintro _ ⟨a, rfl⟩; exact ⟨_, h.2.2 a⟩)
  · rintro ⟨x, rfl⟩
    rw [Category.assoc, φ.isPullback.w, ← Category.assoc, x.2, Category.id_comp]
  obtain ⟨χ, hχ⟩ := Φ.exists_chart_containing (φ.i x.centre2)
  have g : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ χ.U := (genericPoint_specializes x.centre2).mem_open (φ.i ⁻¹ᵁ χ.U).2 hχ
  obtain ⟨t, ρ, k⟩ := (b.chartCoordinates2 Φ E φ χ.toAffineChartData).1 (r1.symm.subst (motive := (· ∈ χ.U)) g)
  obtain ⟨-, hLeftMem4, hRightMem3, -⟩ := (b.chartCoordinates2 Φ E φ χ.toAffineChartData).2 t ρ k
  have h' := back x _ (he x.centre2).1
  obtain ⟨ψ, hψ, -⟩ := (b.placeResidueProperties Φ.X _ φ.q).1
  have un : ∀ f z z', HasValueAt φ.q f z → HasValueAt φ.q f z' → z = z' := fun f z z' h h' =>
    ((hψ _ _).1 h).2.symm.trans ((hψ _ _).1 h').2
  rw [valuation_ring_comparison.eq h.1 h'.1 (Set.range ρ) ?_ fun f hf => ?_, (he _).1]
  · rintro _ ⟨c, rfl⟩
    obtain ⟨d, hd⟩ := ((b.localEquation Φ.X).2.2 _ χ.mem c _ hχ).1
    obtain ⟨w, hwMem, hwProp⟩ := h.2 (χ.ι c) _ ⟨d, hd, rfl⟩
    obtain ⟨w', hwMem2, hwProp2⟩ := h'.2 (χ.ι c) _ ⟨d, hd, rfl⟩
    exact ⟨_, un _ _ _ hwMem (k.2.2 c) ▸ hwProp, un _ _ _ hwMem2 (k.2.2 c) ▸ hwProp2⟩
  · obtain ⟨s, s1, s2, hsSpec, hsBound⟩ := ((b.sections' E φ.C.X φ.C.hom _ g).2.2 hLeftMem4).1 x.centre2 hχ f ((he _).1.le hf)
    exact ⟨s, hRightMem3.ge s1, s2, (he _).1.ge hsSpec, hRightMem3.ge hsBound⟩

end ArithmeticCore.SmoothCurveData.MainAssembly
