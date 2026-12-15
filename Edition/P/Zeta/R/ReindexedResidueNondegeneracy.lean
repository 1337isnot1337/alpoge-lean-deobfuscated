/- Reading edition
Transfers joint nondegeneracy through residue reindexing, separation into earlier and
later ranks, and triangular transformations restricted to earlier ranks.
-/

module

public import P.Zeta.I.IteratedContractionDistance
public import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
public import P.PrimeCoordinates.G.GeneralPositionDigitPartitions

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GridApproximation.ResidueReconstruction

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone

variable {p : ℕ} [Fact p.Prime] {n r : ℕ} [NeZero (p ^ n)] {ν Θ D : Type} [Fintype ν] [DecidableEq ν]
  [Fintype Θ] [Fintype D] [DecidableEq D] {q₁ : ℕ} [NeZero q₁] {Λ : Type} [Fintype Λ] [DecidableEq Λ]

theorem nondegenerate_reindexed_with_quotients (F₀ : Fin (r + 1) × ν → SampleDomain → D → ZMod (p ^ n))
    (Q : Fin (r + 1) × ν → SampleDomain → D → Fin (q₁ / p ^ n)) {T : SampleDomain → Θ}
    (hNondegFQT : Uniform2 (pair2 (pair2 (fun o x => F₀ x o) fun o x => Q x o) T))
    (R : (D → ZMod (p ^ n)) ≃ (Λ → ZMod (p ^ n))) :
    Uniform2 (pair2 (fun o (i : (Fin (r + 1) × ν) × Λ) => R (F₀ i.1 o) i.2) fun o => (T o, fun x j => Q x o j)) := by
  classical
  set Φ : ((Fin (r + 1) × ν → D → ZMod (p ^ n)) × (Fin (r + 1) × ν → D → Fin (q₁ / p ^ n))) × Θ →
      ((Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) × (Θ × (Fin (r + 1) × ν → D → Fin (q₁ / p ^ n))) :=
    fun z => (fun i => R (z.1.1 i.1) i.2, (z.2, z.1.2)) with hΦ
  have hb : Function.Bijective Φ := by
    refine ⟨fun a b h => ?_, fun y => ?_⟩
    · simp only [hΦ, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      have hf : a.1.1 = b.1.1 := funext fun x => R.injective (funext fun k => congrFun h1 (x, k))
      exact Prod.ext (Prod.ext hf h3) h2
    · refine ⟨((fun x => R.symm fun k => y.1 (x, k), y.2.2), y.2.1), ?_⟩
      simp only [hΦ, Equiv.apply_symm_apply]
  exact DigitPartitions.nondegenerate_comp_bijective hNondegFQT hb

theorem nondegenerate_tail_with_prefix_data (F₀ : Fin (r + 1) × ν → SampleDomain → D → ZMod (p ^ n))
    (Q : Fin (r + 1) × ν → SampleDomain → D → Fin (q₁ / p ^ n)) {T : SampleDomain → Θ}
    (hNondegFQT : Uniform2 (pair2 (pair2 (fun o x => F₀ x o) fun o x => Q x o) T))
    (R : (D → ZMod (p ^ n)) ≃ (Λ → ZMod (p ^ n))) (l : Fin (r + 1)) :
    Uniform2 (pair2 (fun o (i : {i : (Fin (r + 1) × ν) × Λ // l ≤ i.1.1}) => R (F₀ i.1.1 o) i.1.2)
      (pair2 T (pair2 (fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => F₀ x o)
        fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => Q x o))) := by
  classical
  set Φ : ((Fin (r + 1) × ν → D → ZMod (p ^ n)) × (Fin (r + 1) × ν → D → Fin (q₁ / p ^ n))) × Θ →
      (({i : (Fin (r + 1) × ν) × Λ // l ≤ i.1.1} → ZMod (p ^ n)) ×
        (Θ × (({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod (p ^ n)) ×
          ({x : Fin (r + 1) × ν // x.1 < l} → D → Fin (q₁ / p ^ n))))) ×
      ({x : Fin (r + 1) × ν // ¬x.1 < l} → D → Fin (q₁ / p ^ n)) :=
    fun z => ((fun i => R (z.1.1 i.1.1) i.1.2, (z.2, ((fun x => z.1.1 x), fun x => z.1.2 x))), fun x => z.1.2 x)
    with hΦ
  have hb : Function.Bijective Φ := by
    refine ⟨fun a b h => ?_, fun y => ?_⟩
    · simp only [hΦ, Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
      have hf : a.1.1 = b.1.1 := by
        funext x
        by_cases hx : x.1 < l
        · exact congrFun h3 ⟨x, hx⟩
        · exact R.injective (funext fun k => congrFun h1 ⟨(x, k), not_lt.1 hx⟩)
      have hq : a.1.2 = b.1.2 := by
        funext x
        by_cases hx : x.1 < l
        · exact congrFun h4 ⟨x, hx⟩
        · exact congrFun h5 ⟨x, hx⟩
      exact Prod.ext (Prod.ext hf hq) h2
    · refine ⟨((fun x => if hx : x.1 < l then y.1.2.2.1 ⟨x, hx⟩ else R.symm fun k => y.1.1 ⟨(x, k), not_lt.1 hx⟩,
        fun x => if hx : x.1 < l then y.1.2.2.2 ⟨x, hx⟩ else y.2 ⟨x, hx⟩), y.1.2.1), ?_⟩
      obtain ⟨⟨g, t, fl, ql⟩, yRest⟩ := y
      refine Prod.ext (Prod.ext (funext fun i => ?_) (Prod.ext rfl (Prod.ext (funext fun x => ?_) (funext fun x => ?_))))
        (funext fun x => ?_)
      · have hi : ¬i.1.1.1 < l := not_lt.2 i.2
        simp only [hΦ, dif_neg hi, Equiv.apply_symm_apply]
      · simp only [hΦ, dif_pos x.2]
      · simp only [hΦ, dif_pos x.2]
      · simp only [hΦ, dif_neg x.2]
  have hNondegComp : Uniform2 (Φ ∘ fun o => ((fun x => F₀ x o, fun x => Q x o), T o)) := DigitPartitions.nondegenerate_comp_bijective hNondegFQT hb
  exact Uniform2.toPaired (E' := fun o => (Φ ((fun x => F₀ x o, fun x => Q x o), T o)).2) hNondegComp

theorem nondegenerate_triangular_prefix (F₀ : Fin (r + 1) × ν → SampleDomain → D → ZMod (p ^ n))
    (Q : Fin (r + 1) × ν → SampleDomain → D → Fin (q₁ / p ^ n)) {T : SampleDomain → Θ}
    (hNondegFQT : Uniform2 (pair2 (pair2 (fun o x => F₀ x o) fun o x => Q x o) T))
    (R : (D → ZMod (p ^ n)) ≃ (Λ → ZMod (p ^ n))) (u : (Fin (r + 1) × ν) × Λ → (ZMod (p ^ n))ˣ)
    (φ : (Fin (r + 1) × ν) × Λ → Θ → ((Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) →
      (Fin (r + 1) × ν → D → Fin (q₁ / p ^ n)) → ZMod (p ^ n))
    (hφ : ∀ i t (Y Y' : (Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) (digits2 digitsPrime : Fin (r + 1) × ν → D → Fin (q₁ / p ^ n)),
      (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → (∀ x, x.1 < i.1.1 → digits2 x = digitsPrime x) → φ i t Y digits2 = φ i t Y' digitsPrime)
    (l : Fin (r + 1)) :
    Uniform2 (fun o (i : {i : (Fin (r + 1) × ν) × Λ // i.1.1 < l}) =>
      (u i : ZMod (p ^ n)) * R (F₀ i.1.1 o) i.1.2 + φ i (T o) (fun j => R (F₀ j.1 o) j.2) fun x => Q x o) := by
  classical
  have h0 := nondegenerate_reindexed_with_quotients F₀ Q hNondegFQT R
  set Ψ : ((Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) × (Θ × (Fin (r + 1) × ν → D → Fin (q₁ / p ^ n))) →
      ((Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) × (Θ × (Fin (r + 1) × ν → D → Fin (q₁ / p ^ n))) :=
    fun z => (fun i => if i.1.1 < l then (u i : ZMod (p ^ n)) * z.1 i + φ i z.2.1 z.1 z.2.2 else z.1 i, z.2)
    with hΨ
  have hinj : Function.Injective Ψ := by
    intro a b h
    simp only [hΨ, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    suffices H : ∀ m : ℕ, ∀ i : (Fin (r + 1) × ν) × Λ, (i.1.1 : ℕ) < m → a.1 i = b.1 i by
      exact Prod.ext (funext fun i => H _ i (Nat.lt_succ_self _)) h2
    intro m
    induction m with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ m ih =>
      intro i hi
      have hAgreeBelow : ∀ j : (Fin (r + 1) × ν) × Λ, j.1.1 < i.1.1 → a.1 j = b.1 j := fun j hj =>
        ih j (lt_of_lt_of_le (Fin.lt_def.1 hj) (Nat.lt_succ_iff.1 hi))
      have hi' := congrFun h1 i
      split_ifs at hi' with hk
      · rw [hφ i a.2.1 a.1 b.1 a.2.2 a.2.2 hAgreeBelow (fun _ _ => rfl), h2] at hi'
        exact (Units.mul_right_inj (u i)).1 (add_right_cancel hi')
      · exact hi'
  have hb : Function.Bijective Ψ := Finite.injective_iff_bijective.1 hinj
  have hNondegPsi : Uniform2 (Ψ ∘ fun o => ((fun i : (Fin (r + 1) × ν) × Λ => R (F₀ i.1 o) i.2), (T o, fun x j => Q x o j))) :=
    DigitPartitions.nondegenerate_comp_bijective h0 hb
  have h1 := Uniform2.toPaired (E := fun o => (Ψ ((fun i : (Fin (r + 1) × ν) × Λ => R (F₀ i.1 o) i.2), (T o, fun x j => Q x o j))).1)
    (E' := fun o => (Ψ ((fun i : (Fin (r + 1) × ν) × Λ => R (F₀ i.1 o) i.2), (T o, fun x j => Q x o j))).2) hNondegPsi
  have h2 := Uniform2.toPaired (nondegenerate_split_family (e := fun i o => (Ψ ((fun i => R (F₀ i.1 o) i.2), (T o, fun x j => Q x o j))).1 i) h1
    fun i : (Fin (r + 1) × ν) × Λ => i.1.1 < l)
  refine Uniform2.of_same_fibers h2 fun ω ω' => ?_
  have e : ∀ ω, (fun (i : {i : (Fin (r + 1) × ν) × Λ // i.1.1 < l}) =>
      (Ψ ((fun i => R (F₀ i.1 ω) i.2), (T ω, fun x j => Q x ω j))).1 i) =
      fun (i : {i : (Fin (r + 1) × ν) × Λ // i.1.1 < l}) =>
        (u i : ZMod (p ^ n)) * R (F₀ i.1.1 ω) i.1.2 + φ i (T ω) (fun j => R (F₀ j.1 ω) j.2) fun x => Q x ω := by
    intro ω
    funext i
    simp only [hΨ, if_pos i.2]
  rw [e ω, e ω']

end ZetaTheory.GridApproximation.ResidueReconstruction
