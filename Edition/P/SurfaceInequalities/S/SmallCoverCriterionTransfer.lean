/- Reading edition
Gives filter lemmas moving eventual equivalences through ultrafilters, characterizes the
small cover polynomial condition by explicit place conditions, and transfers it and
admissibility along specializations.
-/

import P.SurfaceInequalities.U.UltraproductTransferInterface

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers

open ValuedFunctionFields Filter

namespace SmallCoverTransfer

theorem eventually_iff_of_eventually_iff {I : Type} {l : Filter I} [l.NeBot] {A : I → Prop} {B : Prop}
    (h : ∀ᶠ i in l, (A i ↔ B)) : (∀ᶠ i in l, A i) ↔ B := by
  refine ⟨fun hA => ?_, fun hB => h.mono fun i hi => hi.2 hB⟩
  obtain ⟨i, h1, h2⟩ := (hA.and h).exists
  exact h2.1 h1

theorem eventually_iff_of_ultrafilter {I : Type} (U : Ultrafilter I) {A : I → Prop} {B : Prop}
    (h : (∀ᶠ i in U, A i) ↔ B) : ∀ᶠ i in U, (A i ↔ B) := by
  by_cases hB : B
  · exact (h.2 hB).mono fun i hi => iff_of_true hi hB
  · have hn : ∀ᶠ i in U, ¬A i := Ultrafilter.eventually_not.2 (mt h.1 hB)
    exact hn.mono fun i hi => iff_of_false hi hB

theorem order_ge_of_mem_ring_of_nonpos {k F : Type} [Field k] [Field F] [Algebra k F] (P : Place5 k F) {n : ℤ} {a : F}
    (ha : a ∈ P.R) (hn : n ≤ 0) : P.OrderAtLeast3 n a := by
  refine Or.inr ?_
  unfold Place5.order3
  simp only [ha, ↓reduceIte]
  exact hn.trans (Int.natCast_nonneg _)

theorem small_cover_iff {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) {s : ℕ}
    (b : Fin s → k) : GoodReductionData X b ↔ Function.Injective b ∧ 2 ≤ s ∧
      (∀ y : Place5 k K, y.OrderAtLeast3 0 X.x → X.K y ≠ 0 → y.val X.x ∈ Set.range b) ∧
      ∀ y : Place5 k K, y.OrderAtLeast3 (-1) X.x :=
  ⟨fun h => ⟨h.inj, h.two, h.ramificationIndex, h.inf⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

end SmallCoverTransfer

open SmallCoverTransfer in
theorem small_cover_transfer_step : CoverTransferOfCanonicalDivisor := by
  intro hL hC I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hMap X₀ X sp hx hHomogeneous s b
  obtain ⟨hK, hFieldAux10, -⟩ := hC I U k₀ F₀ k F φ Φ hMap X₀ X sp hx hHomogeneous
  have hinj : ∀ᶠ i in U, (Function.Injective (fun j => φ i (b j)) ↔ Function.Injective b) := by
    have h2 : ∀ᶠ i in U, ∀ p : Fin s × Fin s, (φ i (b p.1) = φ i (b p.2) ↔ b p.1 = b p.2) :=
      eventually_all.2 fun p => hMap.const.eventually_eq_iff (b p.1) (b p.2)
    filter_upwards [h2] with i hi
    exact ⟨fun h j j' e => h ((hi (j, j')).2 e), fun h j j' e => h ((hi (j, j')).1 e)⟩
  have hEventually : (∀ᶠ i in U, ∀ y : Place5 k (F i), y.OrderAtLeast3 0 (X i).x → (X i).K y ≠ 0 →
      y.val (X i).x ∈ Set.range (fun j => φ i (b j))) ↔
      ∀ y : Place5 k₀ F₀, y.OrderAtLeast3 0 X₀.x → X₀.K y ≠ 0 → y.val X₀.x ∈ Set.range b := by
    constructor
    · intro h P hP hKP
      have h1 : ∀ᶠ i in (U : Filter I), P.val X₀.x ∈ Set.range b := by
        filter_upwards [h, hx, hHomogeneous.ge P 0 X₀.x, hK P, hHomogeneous.val P X₀.x,
          eventually_all.2 fun j => hMap.const.eventually_eq_iff (P.val X₀.x) (b j)] with i hi hxi hSpecMem2 hKEq7 hWitness heq
        obtain ⟨j, hj⟩ := hi (sp i P) (by rw [hxi]; exact hSpecMem2.2 hP) (by rw [hKEq7]; exact hKP)
        rw [hxi, hWitness] at hj
        exact ⟨j, ((heq j).1 hj.symm).symm⟩
      exact h1.exists.elim fun _ h => h
    · intro h0
      filter_upwards [hFieldAux10, hx, (eventually_all_finset X₀.K.support).2 fun P _ => hHomogeneous.ge P 0 X₀.x,
        (eventually_all_finset X₀.K.support).2 fun P _ => hHomogeneous.val P X₀.x] with i h1 hxi h2 h3
      intro y hy hKNe
      obtain ⟨P, hP, rfl⟩ := h1 y hKNe
      have hPSupport : P ∈ X₀.K.support := Finsupp.mem_support_iff.2 hP
      rw [hxi] at hy ⊢
      obtain ⟨j, hj⟩ := h0 P ((h2 P hPSupport).1 hy) hP
      exact ⟨j, by rw [h3 P hPSupport, ← hj]⟩
  have hinf : (∀ᶠ i in U, ∀ y : Place5 k (F i), y.OrderAtLeast3 (-1) (X i).x) ↔ ∀ y : Place5 k₀ F₀, y.OrderAtLeast3 (-1) X₀.x := by
    constructor
    · intro h P
      have h1 : ∀ᶠ i in (U : Filter I), P.OrderAtLeast3 (-1) X₀.x := by
        filter_upwards [h, hx, hHomogeneous.ge P (-1) X₀.x] with i hi hxi hSpecMem2
        exact hSpecMem2.1 (hxi ▸ hi (sp i P))
      exact h1.exists.elim fun _ h => h
    · intro h0
      have : ∀ i, Nonempty (Place5 k (F i)) := fun i => @Infinite.nonempty _ (hL.liftExt k (F i))
      refine eventually_forall_of_forall_choice U (fun i (y : Place5 k (F i)) => y.OrderAtLeast3 (-1) (X i).x) fun Q => ?_
      rcases hHomogeneous.all Q with hAllZero | ⟨P, hP⟩
      · filter_upwards [hAllZero X₀.x, hx] with i h1 h2
        rw [h2]
        exact order_ge_of_mem_ring_of_nonpos (Q i) h1 (by norm_num)
      · filter_upwards [hP, hx, hHomogeneous.ge P (-1) X₀.x] with i h1 h2 h3
        rw [h1, h2]
        exact h3.2 (h0 P)
  refine ⟨eventually_iff_of_ultrafilter U ?_, fun h => eventually_all.2 fun j => ?_⟩
  · simp only [small_cover_iff, eventually_and, eventually_const]
    rw [eventually_iff_of_eventually_iff hinj, hEventually, hinf]
  · rcases h j with ⟨n, hn⟩ | ⟨y, hy0, hYMem32, hyv⟩
    · filter_upwards [hMap.const.natCast n] with i hi
      exact Or.inl ⟨n, by rw [hn, hi]⟩
    · filter_upwards [hx, hHomogeneous.ge y 0 X₀.x, hK y, hHomogeneous.val y X₀.x] with i h1 h2 h3 h4
      exact Or.inr ⟨sp i y, by rw [h1]; exact h2.2 hy0, by rw [h3]; exact hYMem32, by rw [h1, h4, hyv]⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers
