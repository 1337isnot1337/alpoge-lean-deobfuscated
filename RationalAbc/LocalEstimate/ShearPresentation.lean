import RationalAbc.LocalEstimate.LocalShears
import Mathlib.Tactic.Group

/-!
# A presentation of SL₂ by the elementary shears

The matrices lower(a) and upper(b) generate SL₂ over a local ring.
Over a field take additive families u and v in a group and assume
the two Weyl conjugation laws and multiplicativity of the diagonal
words at nonzero parameters. The Bruhat cells give a candidate
depending on whether the lower-left entry vanishes. Check left
multiplication by an upper shear and by the Weyl element at one.
These generate, since conjugation recovers each lower shear.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Matrix
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame.Presentation

-- Project 11 · P.M01480 · lines 18–43
section
variable {A : Type} [CommRing A]
private theorem det_one (g : SpecialLinearGroup (Fin 2) A) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe
  rwa [det_fin_two] at h

private theorem ext_entries {g k : SpecialLinearGroup (Fin 2) A} (h00 : g 0 0 = k 0 0) (h01 : g 0 1 = k 0 1)
    (h10 : g 1 0 = k 1 0) (h11 : g 1 1 = k 1 1) : g = k := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private theorem mul_at (g k : SpecialLinearGroup (Fin 2) A) (i j : Fin 2) :
    (g * k) i j = g i 0 * k 0 j + g i 1 * k 1 j := by
  change (g.1 * k.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private theorem lower00 (α : A) : lower α 0 0 = 1 := rfl
private theorem lower01 (α : A) : lower α 0 1 = 0 := rfl
private theorem lower10 (α : A) : lower α 1 0 = α := rfl
private theorem lower11 (α : A) : lower α 1 1 = 1 := rfl
private theorem upper00 (β : A) : upper β 0 0 = 1 := rfl
private theorem upper01 (β : A) : upper β 0 1 = β := rfl
private theorem upper10 (β : A) : upper β 1 0 = 0 := rfl
private theorem upper11 (β : A) : upper β 1 1 = 1 := rfl
private theorem torus00 (t : Aˣ) : torus t 0 0 = (t⁻¹ : Aˣ) := rfl
private theorem torus01 (t : Aˣ) : torus t 0 1 = 0 := rfl
private theorem torus10 (t : Aˣ) : torus t 1 0 = 0 := rfl
private theorem torus11 (t : Aˣ) : torus t 1 1 = t := rfl

-- Project 11 · P.M01480 · lines 45–79. The pivot calculation
-- already powers shear_induction in LocalShears.
theorem shears_generate [IsLocalRing A] :
    Subgroup.closure (Set.range (lower (A := A)) ∪ Set.range upper) = ⊤ := by
  set H := Subgroup.closure (Set.range (lower (A := A)) ∪ Set.range upper)
  have hl : ∀ α : A, lower α ∈ H := fun α => Subgroup.subset_closure (Or.inl ⟨α, rfl⟩)
  have hu : ∀ β : A, upper β ∈ H := fun β => Subgroup.subset_closure (Or.inr ⟨β, rfl⟩)
  exact eq_top_iff.2 fun g _ => shear_induction (p := fun x => x ∈ H) hl hu (fun _ _ => H.mul_mem) g
end

attribute [local simp] lower00 lower01 lower10 lower11 upper00 upper01 upper10 upper11
  torus00 torus01 torus10 torus11

-- Project 11 · P.M01480 · lines 92–115
/-- For lower and upper matrices at t ≠ 0 this word has anti-diagonal
entries −t⁻¹ and t. The torus convention is diag(t⁻¹,t). -/
def weyl {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G := u t * v (-t⁻¹) * u t

section
variable {F : Type} [Field F]

private theorem weyl_entries {t : F} (ht : t ≠ 0) :
    weyl (lower (A := F)) upper t 0 0 = 0 ∧ weyl (lower (A := F)) upper t 0 1 = -t⁻¹ ∧
      weyl (lower (A := F)) upper t 1 0 = t ∧ weyl (lower (A := F)) upper t 1 1 = 0 := by
  simp only [weyl, mul_at, lower00, lower01, lower10, lower11, upper00, upper01,
    upper10, upper11]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem weyl_torus (t : Fˣ) :
    weyl (lower (A := F)) upper t * (weyl (lower (A := F)) upper 1)⁻¹ = torus t := by
  obtain ⟨t00, t01, t10, t11⟩ := weyl_entries t.ne_zero
  obtain ⟨unit00, unit01, unit10, unit11⟩ := weyl_entries (one_ne_zero (α := F))
  rw [mul_inv_eq_iff_eq_mul]
  apply ext_entries <;> simp [mul_at, t00, t01, t10, t11, unit00, unit01, unit10, unit11]

private theorem weyl_switch (a : F) :
    weyl (lower (A := F)) upper 1 * upper (-a) = lower a * weyl (lower (A := F)) upper 1 := by
  obtain ⟨unit00, unit01, unit10, unit11⟩ := weyl_entries (one_ne_zero (α := F))
  apply ext_entries <;> simp [mul_at, unit00, unit01, unit10, unit11]
end

-- Project 11 · P.M01480 · lines 117–130
structure Relations {F G : Type} [Field F] [Group G] (u v : F → G) : Prop where
  lower_add : ∀ a b, u (a + b) = u a * u b
  upper_add : ∀ a b, v (a + b) = v a * v b
  swap_lower : ∀ t ≠ 0, ∀ a, weyl u v t * u a = v (-a / t ^ 2) * weyl u v t
  swap_upper : ∀ t ≠ 0, ∀ b, weyl u v t * v b = u (-(t ^ 2 * b)) * weyl u v t
  torus_mul : ∀ s ≠ 0, ∀ t ≠ 0, weyl u v s * (weyl u v 1)⁻¹ * (weyl u v t * (weyl u v 1)⁻¹) =
    weyl u v (s * t) * (weyl u v 1)⁻¹

private def diagonalWord {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G := weyl u v t * (weyl u v 1)⁻¹

/-- Define the candidate separately on the triangular and open cells. -/
private def bruhat {F G : Type} [Field F] [Group G] (u v : F → G) (g : SpecialLinearGroup (Fin 2) F) : G :=
  open Classical in
  if g 1 0 = 0 then diagonalWord u v (g 1 1) * v (g 0 1 * g 1 1)
  else v (g 0 0 / g 1 0) * weyl u v (g 1 0) * v (g 1 1 / g 1 0)

namespace Relations
variable {F G : Type} [Field F] [Group G] {u v : F → G}

-- Project 11 · P.M01480 · lines 135–167
private theorem lower_zero (R : Relations u v) : u 0 = 1 := by
  have h := R.lower_add 0 0
  rwa [add_zero, left_eq_mul] at h

private theorem upper_zero (R : Relations u v) : v 0 = 1 := by
  have h := R.upper_add 0 0
  rwa [add_zero, left_eq_mul] at h

private theorem lower_neg (R : Relations u v) (a : F) : u (-a) = (u a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← R.lower_add, neg_add_cancel, R.lower_zero]

private theorem upper_neg (R : Relations u v) (a : F) : v (-a) = (v a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← R.upper_add, neg_add_cancel, R.upper_zero]

private theorem weyl_neg (R : Relations u v) (t : F) : weyl u v (-t) = (weyl u v t)⁻¹ := by
  simp only [weyl, inv_neg, R.lower_neg, R.upper_neg, _root_.mul_inv_rev, mul_assoc]

private theorem weyl_symmetric (R : Relations u v) {t : F} (ht : t ≠ 0) : weyl u v t = v (-t⁻¹) * u t * v (-t⁻¹) := by
  have h := R.swap_lower t ht t
  rw [show -t / t ^ 2 = -t⁻¹ by field_simp, mul_inv_eq_iff_eq_mul.symm] at h
  calc weyl u v t = weyl u v t * u t * (u t)⁻¹ := by group
    _ = v (-t⁻¹) * weyl u v t * (u t)⁻¹ := by rw [← h]; group
    _ = v (-t⁻¹) * u t * v (-t⁻¹) := by rw [weyl]; group

private theorem lower_word (R : Relations u v) {t : F} (ht : t ≠ 0) : u t = v t⁻¹ * weyl u v t * v t⁻¹ := by
  rw [R.weyl_symmetric ht, R.upper_neg]
  group

private theorem switch_lower (R : Relations u v) (a : F) : weyl u v 1 * u a = v (-a) * weyl u v 1 := by
  simpa using R.swap_lower 1 one_ne_zero a

private theorem switch_upper (R : Relations u v) (b : F) : weyl u v 1 * v b = u (-b) * weyl u v 1 := by
  simpa using R.swap_upper 1 one_ne_zero b

-- Project 11 · P.M01480 · lines 169–210
private theorem move_diagonal (R : Relations u v) {t : F} (ht : t ≠ 0) (β : F) :
    v β * diagonalWord u v t = diagonalWord u v t * v (β * t ^ 2) := by
  have h₁ := R.swap_lower t ht (-(β * t ^ 2))
  have h₂ := R.switch_lower (-(β * t ^ 2))
  rw [show - -(β * t ^ 2) / t ^ 2 = β by field_simp] at h₁
  rw [neg_neg] at h₂
  calc v β * diagonalWord u v t = weyl u v t * u (-(β * t ^ 2)) * (weyl u v 1)⁻¹ := by rw [h₁, diagonalWord, mul_assoc]
    _ = diagonalWord u v t * (weyl u v 1 * u (-(β * t ^ 2))) * (weyl u v 1)⁻¹ := by rw [diagonalWord]; group
    _ = diagonalWord u v t * v (β * t ^ 2) := by rw [h₂]; group

private theorem swap_diagonal (R : Relations u v) {t : F} (ht : t ≠ 0) :
    weyl u v 1 * diagonalWord u v t = weyl u v t⁻¹ := by
  have hu := R.switch_lower t
  have hv := R.switch_upper (-t⁻¹)
  rw [neg_neg] at hv
  rw [R.weyl_symmetric (inv_ne_zero ht), inv_inv, diagonalWord, ← mul_assoc, mul_inv_eq_iff_eq_mul]
  calc weyl u v 1 * weyl u v t = weyl u v 1 * u t * v (-t⁻¹) * u t := by simp only [weyl, mul_assoc]
    _ = v (-t) * (weyl u v 1 * v (-t⁻¹)) * u t := by rw [hu]; group
    _ = v (-t) * u t⁻¹ * (weyl u v 1 * u t) := by rw [hv]; group
    _ = v (-t) * u t⁻¹ * v (-t) * weyl u v 1 := by rw [hu]; group

private theorem weyl_diagonal (R : Relations u v) {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) :
    weyl u v s * diagonalWord u v t = weyl u v (s * t⁻¹) := by
  have h := R.torus_mul s hs t⁻¹ (inv_ne_zero ht)
  calc weyl u v s * diagonalWord u v t = weyl u v s * (weyl u v 1)⁻¹ * (weyl u v 1 * diagonalWord u v t) := by group
    _ = weyl u v s * (weyl u v 1)⁻¹ * (weyl u v t⁻¹ * (weyl u v 1)⁻¹) * weyl u v 1 := by
      rw [R.swap_diagonal ht]; group
    _ = weyl u v (s * t⁻¹) := by rw [h]; group

private theorem swap_weyl (R : Relations u v) {t : F} (ht : t ≠ 0) :
    weyl u v 1 * weyl u v t = diagonalWord u v (-t⁻¹) := by
  have hneg : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have minus : weyl u v (-1) = (weyl u v 1)⁻¹ := R.weyl_neg 1
  have fourth := R.torus_mul (-1) hneg (-1) hneg
  rw [minus, neg_mul_neg, one_mul, mul_inv_cancel] at fourth
  have times_neg := R.torus_mul t⁻¹ (inv_ne_zero ht) (-1) hneg
  rw [minus, mul_neg_one] at times_neg
  calc weyl u v 1 * weyl u v t = weyl u v 1 * diagonalWord u v t * weyl u v 1 * 1 := by rw [diagonalWord]; group
    _ = weyl u v t⁻¹ * weyl u v 1 *
        ((weyl u v 1)⁻¹ * (weyl u v 1)⁻¹ * ((weyl u v 1)⁻¹ * (weyl u v 1)⁻¹)) := by
      rw [R.swap_diagonal ht, fourth]
    _ = diagonalWord u v (-t⁻¹) := by rw [diagonalWord, ← times_neg]; group

-- Project 11 · P.M01480 · lines 212–229
private theorem closed_cell {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 = 0) :
    bruhat u v g = diagonalWord u v (g 1 1) * v (g 0 1 * g 1 1) := ite_eq_left h

private theorem open_cell {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 ≠ 0) :
    bruhat u v g = v (g 0 0 / g 1 0) * weyl u v (g 1 0) * v (g 1 1 / g 1 0) := ite_eq_right h

private theorem bruhat_upper (b : F) : bruhat u v (upper b) = v b := by
  rw [closed_cell (upper10 b)]
  simp [diagonalWord]

private theorem bruhat_one (R : Relations u v) : bruhat u v 1 = 1 := by
  have h : (1 : SpecialLinearGroup (Fin 2) F) = upper 0 := by apply ext_entries <;> simp
  rw [h, bruhat_upper, R.upper_zero]

private theorem bruhat_weyl (R : Relations u v) : bruhat u v (weyl lower upper 1) = weyl u v 1 := by
  obtain ⟨unit00, -, unit10, unit11⟩ := weyl_entries (one_ne_zero (α := F))
  rw [open_cell (by rw [unit10]; exact one_ne_zero), unit00, unit10, unit11]
  simp [R.upper_zero]

-- Project 11 · P.M01480 · lines 231–294
private theorem upper_left (R : Relations u v) (β : F) (g : SpecialLinearGroup (Fin 2) F) :
    bruhat u v (upper β * g) = v β * bruhat u v g := by
  have entry00 : (upper β * g) 0 0 = g 0 0 + β * g 1 0 := by simp [mul_at]
  have entry01 : (upper β * g) 0 1 = g 0 1 + β * g 1 1 := by simp [mul_at]
  have entry10 : (upper β * g) 1 0 = g 1 0 := by simp [mul_at]
  have entry11 : (upper β * g) 1 1 = g 1 1 := by simp [mul_at]
  by_cases hc : g 1 0 = 0
  · have hd : g 1 1 ≠ 0 := by
      intro hd
      simpa [hc, hd] using det_one g
    rw [closed_cell hc, closed_cell (entry10.trans hc), entry01, entry11, ← mul_assoc, R.move_diagonal hd, mul_assoc,
      ← R.upper_add]
    congr 2
    ring
  · rw [open_cell hc, open_cell (entry10 ▸ hc), entry00, entry10, entry11, ← mul_assoc, ← mul_assoc, ← R.upper_add]
    congr 3
    field_simp
    ring

private theorem weyl_left (R : Relations u v) (g : SpecialLinearGroup (Fin 2) F) :
    bruhat u v (weyl lower upper 1 * g) = weyl u v 1 * bruhat u v g := by
  obtain ⟨unit00, unit01, unit10, unit11⟩ := weyl_entries (one_ne_zero (α := F))
  set W : SpecialLinearGroup (Fin 2) F := weyl lower upper 1
  have entry00 : (W * g) 0 0 = -g 1 0 := by simp [mul_at, unit00, unit01]
  have entry01 : (W * g) 0 1 = -g 1 1 := by simp [mul_at, unit00, unit01]
  have entry10 : (W * g) 1 0 = g 0 0 := by simp [mul_at, unit10, unit11]
  have entry11 : (W * g) 1 1 = g 0 1 := by simp [mul_at, unit10, unit11]
  have det := det_one g
  by_cases hc : g 1 0 = 0
  ·
    have diag : g 0 0 * g 1 1 = 1 := by linear_combination det + g 0 1 * hc
    have hd : g 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one diag
    have ha : g 0 0 = (g 1 1)⁻¹ := eq_inv_of_mul_eq_one_left diag
    rw [closed_cell hc, open_cell (entry10 ▸ left_ne_zero_of_mul_eq_one diag), entry00, entry10, entry11, hc, neg_zero,
      zero_div, R.upper_zero, one_mul, ← mul_assoc, R.swap_diagonal hd, ha, div_inv_eq_mul]
  by_cases ha : g 0 0 = 0
  ·
    have hb : g 0 1 = -(g 1 0)⁻¹ := by
      field_simp
      linear_combination -det + g 1 1 * ha
    rw [open_cell hc, closed_cell (entry10.trans ha), entry01, entry11, ha, zero_div, R.upper_zero, one_mul, ← mul_assoc,
      R.swap_weyl hc, hb, neg_mul_neg, div_eq_mul_inv]
  ·
    have hs : -(g 0 0 / g 1 0) ≠ 0 := neg_ne_zero.2 (div_ne_zero ha hc)
    have ht : -(g 1 0)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hc)
    have hleft : (-(g 0 0 / g 1 0))⁻¹ = -g 1 0 / g 0 0 := by field_simp
    have hmid : -(g 0 0 / g 1 0) * (-(g 1 0)⁻¹)⁻¹ = g 0 0 := by field_simp
    have hright : -g 1 0 / g 0 0 * (-(g 1 0)⁻¹) ^ 2 + g 1 1 / g 1 0 = g 0 1 / g 0 0 := by
      field_simp
      linear_combination det
    rw [open_cell hc, open_cell (entry10 ▸ ha), entry00, entry10, entry11]
    symm
    calc weyl u v 1 * (v (g 0 0 / g 1 0) * weyl u v (g 1 0) * v (g 1 1 / g 1 0))
        = weyl u v 1 * v (g 0 0 / g 1 0) * weyl u v (g 1 0) * v (g 1 1 / g 1 0) := by group
      _ = u (-(g 0 0 / g 1 0)) * (weyl u v 1 * weyl u v (g 1 0)) * v (g 1 1 / g 1 0) := by
        rw [R.switch_upper]; group
      _ = v (-g 1 0 / g 0 0) * weyl u v (-(g 0 0 / g 1 0)) * (v (-g 1 0 / g 0 0) * diagonalWord u v (-(g 1 0)⁻¹)) *
          v (g 1 1 / g 1 0) := by
        rw [R.lower_word hs, R.swap_weyl hc, hleft]; group
      _ = v (-g 1 0 / g 0 0) * (weyl u v (-(g 0 0 / g 1 0)) * diagonalWord u v (-(g 1 0)⁻¹)) *
          (v (-g 1 0 / g 0 0 * (-(g 1 0)⁻¹) ^ 2) * v (g 1 1 / g 1 0)) := by
        rw [R.move_diagonal ht]; group
      _ = v (-g 1 0 / g 0 0) * weyl u v (g 0 0) * v (g 0 1 / g 0 0) := by
        rw [R.weyl_diagonal hs ht, hmid, ← R.upper_add, hright]

-- Project 11 · P.M01480 · lines 296–325
private def multipliers (R : Relations u v) : Subgroup (SpecialLinearGroup (Fin 2) F) where
  carrier := {x | ∀ g, bruhat u v (x * g) = bruhat u v x * bruhat u v g}
  one_mem' g := by rw [one_mul, R.bruhat_one, one_mul]
  mul_mem' {x y} hx hy g := by rw [mul_assoc, hx, hy, hx, mul_assoc]
  inv_mem' {x} hx g := by
    have h₁ := hx (x⁻¹ * g)
    have h₂ := hx x⁻¹
    rw [mul_inv_cancel_left] at h₁
    rw [mul_inv_cancel, R.bruhat_one] at h₂
    rw [h₁, ← mul_assoc, eq_inv_of_mul_eq_one_right h₂.symm, inv_mul_cancel, one_mul]

private theorem bruhat_mul (R : Relations u v) (x g : SpecialLinearGroup (Fin 2) F) :
    bruhat u v (x * g) = bruhat u v x * bruhat u v g := by
  have upper_mem : ∀ β : F, upper β ∈ R.multipliers := fun β g => by
    rw [R.upper_left, bruhat_upper]
  have weyl_mem : weyl lower upper (1 : F) ∈ R.multipliers := fun g => by
    rw [R.weyl_left, R.bruhat_weyl]
  have lower_mem : ∀ a : F, lower a ∈ R.multipliers := fun a => by
    rw [← R.multipliers.mul_mem_cancel_right weyl_mem, ← weyl_switch]
    exact R.multipliers.mul_mem weyl_mem (upper_mem _)
  have htop : ⊤ ≤ R.multipliers := by
    rw [← shears_generate, Subgroup.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
    exacts [lower_mem a, upper_mem b]
  exact htop (Subgroup.mem_top x) g

private theorem bruhat_lower (R : Relations u v) (a : F) : bruhat u v (lower a) = u a := by
  have h := congrArg (bruhat u v) (weyl_switch a)
  rw [R.bruhat_mul, R.bruhat_mul, R.bruhat_weyl, bruhat_upper, R.switch_upper, neg_neg] at h
  exact (mul_right_cancel h).symm
end Relations

-- Project 11 · P.M01480 · lines 328–336
/-- Additivity of the shears, the two interchange laws and multiplicativity
of the diagonal word suffice to construct a group homomorphism. -/
theorem exists_representation {F G : Type} [Field F] [Group G] (u v : F → G) (hu : ∀ a b, u (a + b) = u a * u b)
    (hv : ∀ a b, v (a + b) = v a * v b)
    (h₁ : ∀ t ≠ 0, ∀ a, weyl u v t * u a = v (-a / t ^ 2) * weyl u v t)
    (h₂ : ∀ t ≠ 0, ∀ b, weyl u v t * v b = u (-(t ^ 2 * b)) * weyl u v t)
    (h₃ : ∀ s ≠ 0, ∀ t ≠ 0, weyl u v s * (weyl u v 1)⁻¹ * (weyl u v t * (weyl u v 1)⁻¹) =
      weyl u v (s * t) * (weyl u v 1)⁻¹) :
    ∃ ρ : SpecialLinearGroup (Fin 2) F →* G, (∀ a, ρ (lower a) = u a) ∧ ∀ b, ρ (upper b) = v b :=
  have R : Relations u v := ⟨hu, hv, h₁, h₂, h₃⟩
  ⟨MonoidHom.mk' (bruhat u v) R.bruhat_mul, R.bruhat_lower, Relations.bruhat_upper⟩

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame.Presentation
