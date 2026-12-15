/- Reading edition
Derives vanishing of Čech-type cohomology classes below the variable count by descending
induction from the top cardinality, then makes the degree threshold uniform using a bound
on all twists.
-/

module
public import P.AbelianHeights.S.SmallIndexCechStatements

@[expose] public section

universe u

namespace ArithmeticCore.AbelianHeights2.AlgebraicTools

open GradedFreeComplex

theorem descent_at_top_card (hacyc : CechAcyclicitySmall.{u}) (hdiff : CechDiffBoundsSmall.{u})
    {ι B : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : GradedFreeComplex ι B) (q : ℕ) (m : ℤ)
    (hTwistLt : ∀ l, C.twist q l < m + Fintype.card ι) :
    C.hasCechLift q (Fintype.card ι) m := by
  intro c e hc hhom _ _
  have hBoundaryZero : cechDiff c = 0 := by
    funext J
    by_contra hIndexJ
    have := ((hdiff ι B _ _ (C.degreeShift q m) c).1 hc).card_eq J (by simpa using hIndexJ)
    have := J.card_le_univ
    omega
  obtain ⟨b, hb, hbEq, hbc⟩ := hacyc ι B _ (Fintype.card ι) (C.degreeShift q m) c hc hhom hBoundaryZero
    (fun _ l => by simp only [degreeShift]; linarith [hTwistLt l])
  refine ⟨b, 0, hb, hbEq, ⟨fun J h => absurd rfl h, fun J l a ha => by simp at ha⟩,
    fun J l a ha => by simp at ha, ?_⟩
  funext J
  simp [hbc, resolutionDiff]

theorem cech_vanishing_of_descent (hStep17 : DoubleComplexDescent.{u}) (hacyc : CechAcyclicitySmall.{u})
    (hdiff : CechDiffBoundsSmall.{u}) : CechVanishingBelowCard.{u} := by
  intro ι B _ _ _ _ C n m d₀ hn hex hTwistLt
  have key : ∀ s k, k + s = Fintype.card ι - n → C.hasCechLift k (n + k) m := by
    intro s
    induction s with
    | zero =>
      intro k hk
      have hk' : n + k = Fintype.card ι := by omega
      rw [hk']
      subst hk
      exact descent_at_top_card hacyc hdiff C _ m (by simpa using hTwistLt)
    | succ s ih =>
      intro k hk
      have h1 := ih (k + 1) (by omega)
      exact hStep17 ι B C k (n + k) m d₀ (by omega) (fun h => hex k (by omega))
        (by simpa [Nat.add_assoc] using h1)
  simpa using key (Fintype.card ι - n) 0 (by omega)

theorem exists_twist_bound {ι B : Type u} [Fintype ι] [CommRing B] (C : GradedFreeComplex ι B) :
    ∃ n₀ : ℤ, ∀ m, n₀ ≤ m → ∀ q ≤ Fintype.card ι, ∀ l, C.twist q l < m + Fintype.card ι := by
  refine ⟨(∑ q ∈ Finset.range (Fintype.card ι + 1), ∑ l, |C.twist q l|) + 1 - Fintype.card ι,
    fun m hm q hq l => ?_⟩
  have h1 : |C.twist q l| ≤ ∑ l', |C.twist q l'| :=
    Finset.single_le_sum (f := fun l' => |C.twist q l'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)
  have h2 : ∑ l', |C.twist q l'| ≤
      ∑ q' ∈ Finset.range (Fintype.card ι + 1), ∑ l', |C.twist q' l'| :=
    Finset.single_le_sum (f := fun q' => ∑ l', |C.twist q' l'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
  linarith [le_abs_self (C.twist q l)]

theorem eventual_vanishing_of_bounded (h : CechVanishingBelowCard.{u}) : EventualCechVanishing.{u} := by
  intro ι B _ _ _ _ C d₀ hex
  obtain ⟨n₀, hn₀⟩ := exists_twist_bound C
  exact ⟨n₀, fun m hm n hn => h ι B C n m d₀ hn (fun j hj => hex j (by omega))
    (hn₀ m hm _ (Nat.sub_le _ _))⟩

theorem uniform_vanishing_of_bounded (h : CechVanishingBelowCard.{u}) : UniformCechVanishingBaseChange.{u} := by
  intro ι B _ _ _ _ C
  obtain ⟨n₀, hn₀⟩ := exists_twist_bound C
  exact ⟨n₀, fun B' _ φ d₀ hex m hm n hn => h ι B' (C.baseChange2 φ) n m d₀ hn
    (fun j hj => hex j (by omega)) (hn₀ m hm _ (Nat.sub_le _ _))⟩

end ArithmeticCore.AbelianHeights2.AlgebraicTools
