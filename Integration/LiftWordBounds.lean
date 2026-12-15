import P.M57609

/-!
# Propagate lift errors through a lattice expression

A word is built from threshold and weight constraints using joins and
meets. The induction keeps the evaluation in its allowed interval and
compares the two ways of lifting it. Reserve 2η in the error inequality
at every node. The two child reserves pay for the join error and the
parent reserve. Meets lift exactly on the allowed interval.
-/

open scoped NNReal BigOperators
noncomputable section

namespace RationalAbcReading.Original

open w357961 renaming w694147 → ValuedLattice
open w357961.w919496 renaming
  v560712 → latticeDistance, rel → relativeLength, w654087 → distance_triangle,
  w886451 → distance_sup_right, w899867 → distance_inf_right,
  w189959 → distance_eq_sum, w644840 → relative_zero
open w357961.w560388 renaming w689164 → Word
open w357961.w560388.w779380 renaming w756867 → leafCount
open w357961.w560388.w846893 renaming v973332 → Coordinate
open w439130.w873140 renaming
  w805284 → WordBoundInput, v394629 → boxParameters, w614340 → coordinateWeight,
  w185648 → originalAtom, v732368 → admissible
open w439130 renaming w667447 → Constraint

-- Project 11 · P.M83716 · lines 11–29
section LatticeDistance
variable {L : Type} [ValuedLattice L]

private theorem distance_sup_le (a a' b b' : L) :
    latticeDistance (a ⊔ b) (a' ⊔ b') ≤ latticeDistance a a' + latticeDistance b b' := by
  have h := distance_sup_right b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [distance_triangle (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), distance_sup_right a a' b]

private theorem distance_inf_le (a a' b b' : L) :
    latticeDistance (a ⊓ b) (a' ⊓ b') ≤ latticeDistance a a' + latticeDistance b b' := by
  have h := distance_inf_right b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [distance_triangle (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), distance_inf_right a a' b]

private theorem distance_eq_relative_of_le {a b : L} (h : b ≤ a) : latticeDistance a b = relativeLength a b := by
  rw [distance_eq_sum, relative_zero h, add_zero]

end LatticeDistance

-- Project 11 · P.M83716 · lines 31–123
theorem liftWordBounds : WordBoundInput := by
  intro _ len weightBounds thresholdBounds p _ ι _ _ dep n a e σ S K hK
  obtain ⟨hK0, hUpper, -⟩ := weightBounds p ι dep n a e σ S
  have hb : (1 : ℝ) ≤ Fintype.card (Coordinate dep) := by exact_mod_cast S.sizes.blocks
  have hσ : 0 < σ := by
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
    have ha : (3 : ℝ) ≤ a := S.sizes.tail.1
    have he : 0 < e := S.sizes.w938749.1
    refine lt_of_lt_of_le ?_ S.sizes.w865349
    have : (0 : ℝ) < Fintype.card (Coordinate dep) := by linarith
    have : (0 : ℝ) < n := by linarith
    have : (0 : ℝ) < a := by linarith
    positivity
  set P := boxParameters (Fintype.card (Coordinate dep)) n a e σ
  set b : ℝ := (Fintype.card (Coordinate dep) : ℝ)
  set η : ℝ := 1 / (4 * σ)
  set e₀ : ℝ := (18 / 5 * b + 3 / 4) / σ
  have hη : 0 ≤ η := by positivity
  have he₀ : 0 ≤ e₀ := by positivity
  have hJoin : ∀ U V, S.X.v129527 P ≤ U → S.X.v129527 P ≤ V → U ≤ S.X.M P → V ≤ S.X.M P →
      relativeLength (S.Z.L.lift (U ⊔ V)) (S.Z.L.lift U ⊔ S.Z.L.lift V) ≤ 2 * η :=
    fun U V hx hy hxUpper hyUpper =>
    ((len p (Coordinate dep) _ S.Ω S.Z.N _ η _ S.X.tow207321 P S.Z.G (coordinateWeight p) S.Z.L U V hxUpper).1
      (hK0.trans hx) (hK0.trans hy) hyUpper).2
  -- The error budget counts leaves, so the two child budgets add exactly.
  have key : ∀ x : Word (Constraint ι (ι → ℤ)), x.v783589 admissible →
      (S.X.v129527 P ≤ x.eval (originalAtom S.X.tow207321 P) ∧ x.eval (originalAtom S.X.tow207321 P) ≤ S.X.M P) ∧
      x.eval S.Z.v452872 ≤ S.Z.L.lift (x.eval (originalAtom S.X.tow207321 P)) ∧
      latticeDistance (S.Z.L.lift (x.eval (originalAtom S.X.tow207321 P))) (x.eval S.Z.v452872) + 2 * η ≤
        (e₀ + 2 * η) * leafCount x := by
    intro x hx
    induction x with
    | atom l =>
      have hl : S.X.v129527 P ≤ originalAtom S.X.tow207321 P l ∧ originalAtom S.X.tow207321 P l ≤ S.X.M P := by
        cases l <;> exact ⟨le_sup_right, sup_le inf_le_left hUpper⟩
      refine ⟨hl, ?_⟩
      cases l with
      | t z T θ =>
        obtain ⟨hle, hrel⟩ := thresholdBounds p ι dep n a e σ S z T θ hx
        refine ⟨hle, ?_⟩
        simp only [Word.eval, leafCount, Nat.cast_one, mul_one]
        rw [distance_eq_relative_of_le hle]
        linarith
      | c ω γ =>
        refine ⟨le_rfl, ?_⟩
        simp only [Word.eval, leafCount, Nat.cast_one, mul_one]
        rw [show S.Z.v452872 (.c ω γ) = S.Z.L.lift (originalAtom S.X.tow207321 P (.c ω γ)) from rfl,
          distance_eq_relative_of_le le_rfl, relative_zero le_rfl]
        linarith
    | sup x y ihx ihy =>
      obtain ⟨⟨hxLower, hxUpper⟩, hxLift, hxError⟩ := ihx hx.1
      obtain ⟨⟨hyLower, hyUpper⟩, hyLift, hyError⟩ := ihy hx.2
      have hmono : S.Z.L.lift (x.eval (originalAtom S.X.tow207321 P)) ⊔
          S.Z.L.lift (y.eval (originalAtom S.X.tow207321 P)) ≤
          S.Z.L.lift (x.eval (originalAtom S.X.tow207321 P) ⊔ y.eval (originalAtom S.X.tow207321 P)) :=
        sup_le (S.Z.L.mono le_sup_left) (S.Z.L.mono le_sup_right)
      refine ⟨⟨hxLower.trans le_sup_left, sup_le hxUpper hyUpper⟩, (sup_le_sup hxLift hyLift).trans hmono, ?_⟩
      have h₁ := hJoin _ _ hxLower hyLower hxUpper hyUpper
      rw [← distance_eq_relative_of_le hmono] at h₁
      have h₂ := distance_sup_le (S.Z.L.lift (x.eval (originalAtom S.X.tow207321 P))) (x.eval S.Z.v452872)
        (S.Z.L.lift (y.eval (originalAtom S.X.tow207321 P))) (y.eval S.Z.v452872)
      have h₃ := distance_triangle
        (S.Z.L.lift (x.eval (originalAtom S.X.tow207321 P) ⊔ y.eval (originalAtom S.X.tow207321 P)))
        (S.Z.L.lift (x.eval (originalAtom S.X.tow207321 P)) ⊔ S.Z.L.lift (y.eval (originalAtom S.X.tow207321 P)))
        (x.eval S.Z.v452872 ⊔ y.eval S.Z.v452872)
      simp only [Word.eval, leafCount, Nat.cast_add]
      linarith
    | inf x y ihx ihy =>
      obtain ⟨⟨hxLower, hxUpper⟩, hxLift, hxError⟩ := ihx hx.1
      obtain ⟨⟨hyLower, hyUpper⟩, hyLift, hyError⟩ := ihy hx.2
      have hinf := S.Z.L.lift_inf (x.eval (originalAtom S.X.tow207321 P)) (y.eval (originalAtom S.X.tow207321 P))
        (hK0.trans hyLower)
      refine ⟨⟨le_inf hxLower hyLower, inf_le_left.trans hxUpper⟩, ?_, ?_⟩
      · simp only [Word.eval]
        rw [hinf]
        exact inf_le_inf hxLift hyLift
      · have h₂ := distance_inf_le (S.Z.L.lift (x.eval (originalAtom S.X.tow207321 P))) (x.eval S.Z.v452872)
          (S.Z.L.lift (y.eval (originalAtom S.X.tow207321 P))) (y.eval S.Z.v452872)
        simp only [Word.eval, leafCount, Nat.cast_add]
        rw [hinf]
        linarith
  obtain ⟨hmem, hle, hd⟩ := key K hK
  refine ⟨hmem, hle, ?_⟩
  -- Absorb the reserve into the coefficient 5b/σ, using b ≥ 1.
  have hw : (e₀ + 2 * η) * leafCount K ≤ leafCount K * (5 * b / σ) := by
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h : (18 / 5 * b + 3 / 4) / σ + 2 * (1 / (4 * σ)) = (18 / 5 * b + 5 / 4) / σ := by
      field_simp
      ring
    simp only [e₀, η]
    rw [h]
    exact (div_le_div_iff_of_pos_right hσ).2 (by linarith)
  rw [← distance_eq_relative_of_le hle]
  linarith

end RationalAbcReading.Original
