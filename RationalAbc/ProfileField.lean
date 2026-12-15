import RationalAbc.ProfileResponse

/-!
# Why only two directions survive

The response field is the box sum of a common term on two independent
directions and a finite family of extra terms. In the active range,
every extra term except the one at the evaluation direction vanishes.
As a result, we never need to reassociate a general finite box sum.

The separate geometric input is the representation of interpolation
by this field. The scalar laws of the polynomial problem are inputs
to ScalarResponse.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open MeasureTheory RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange

variable {p k : ℕ} {S Z : Type} [MetricSpace Z] [MetricCone Z]
  {γ : ℝ → ℝ≥0}

-- Project 11 · P.M06631 · lines 30–33
/-- The logarithmic measure only sees frequencies in [1,p). -/
theorem ProfileDirection.point_congr (D : ProfileDirection p Z)
    {a b : ℝ → ℝ≥0} (ha : ValidProfile p a) (hb : ValidProfile p b)
    (e : ∀ μ ∈ Set.Ico 1 (p : ℝ), a μ = b μ) : D.point a = D.point b := by
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [D.dist_sq ha hb]
  have support : ∀ᵐ μ ∂logMeasure p, μ ∈ Set.Ico 1 (p : ℝ) := by
    rw [logMeasure, ae_withDensity_iff (by fun_prop)]
    filter_upwards [ae_restrict_mem measurableSet_Ico] with μ hμ
    exact fun _ => hμ
  refine (integral_congr_ae ?_).trans (integral_zero ℝ ℝ)
  filter_upwards [support] with μ hμ
  simp [e μ hμ]

variable [HadamardSpace Z]

-- Project 11 · P.M28661 · line 28
-- Project 11 · P.M06631 · lines 161–164
/-- The fold order is fixed. Only the identity law for zero is needed. -/
private theorem fold_single (f : S → Z) (s : S) (hz : ∀ u, u ≠ s → f u = 0)
    (l : List S) (hd : l.Nodup) (hs : s ∈ l) : (l.map f).foldr (· ⊞₂ ·) 0 = f s := by
  have empty (r : List S) (h : s ∉ r) : (r.map f).foldr (· ⊞₂ ·) 0 = 0 := by
    induction r with
    | nil => rfl
    | cons u r ih =>
      simp only [List.mem_cons, not_or] at h
      rw [List.map_cons, List.foldr_cons, hz u (Ne.symm h.1), zero_box, ih h.2]
  induction l with
  | nil => simp at hs
  | cons u l ih =>
    obtain ⟨hu, hd⟩ := List.nodup_cons.mp hd
    rw [List.map_cons, List.foldr_cons]
    by_cases e : u = s
    · subst u
      rw [empty l hu, box_zero]
    · rw [hz u e, zero_box]
      exact ih hd ((List.mem_cons.mp hs).resolve_left (Ne.symm e))

namespace ScalarResponse

variable [Fintype S] (R : ScalarResponse k S) (D : S → ProfileDirection p Z) (s t : S)

-- Project 11 · P.M06631 · lines 116–117
-- Project 11 · P.M47207 · lines 93–95
-- Project 11 · P.M98009 · line 16
/-- Use the representation of the common term on the chosen two
directions. In the archive these are distinct projective points. -/
def responseField (γ : ℝ → ℝ≥0) : Z :=
  let a := rescaleProfile R.common γ
  ((D s).point a ⊞₂ (D t).point a) ⊞₂
    (((Finset.univ : Finset S).toList.map fun u => (D u).point (rescaleProfile (R.extra s u) γ)).foldr (· ⊞₂ ·) 0)

-- Project 11 · P.M06631 · lines 155–164
-- Project 11 · P.M68397 · lines 159–175
/-- Supply the unexpanded response field identity for the interpolant
as in P.M98009 lines 143–145. The condition on active frequencies
then determines both output profiles. -/
theorem split_of_field {z : Z} (hγ : ValidProfile p γ)
    (orth : ∀ {a b}, ValidProfile p a → ValidProfile p b → coneInner ((D s).point a) ((D t).point b) = 0)
    (field_eq : z = R.responseField D s t γ)
    (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = 0 ∨ 2 * μ ≤ k * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) :
    z = (D s).point (onProfile k γ) ⊞₂ (D t).point (offProfile γ) := by
  let a := rescaleProfile R.common γ
  let b := fun u => rescaleProfile (R.extra s u) γ
  have ha : ValidProfile p a := R.common_bound.valid hγ
  have hb (u) : ValidProfile p (b u) := (R.extra_bound s u).valid hγ
  have step := fun μ (hμ : μ ∈ Set.Ico 1 (p : ℝ)) => R.split_at s hμ.1 (h μ hμ)
  have vanish (u) (hu : u ≠ s) : (D u).point (b u) = 0 := by
    rw [← (D u).point_zero]
    exact (D u).point_congr (hb u) (ValidProfile.const 0) fun μ hμ => (step μ hμ).2.1 u hu
  have reduce : z = ((D s).point a ⊞₂ (D t).point a) ⊞₂ (D s).point (b s) := by
    rw [field_eq]
    exact congrArg (fun q => ((D s).point a ⊞₂ (D t).point a) ⊞₂ q)
      (fold_single (fun u => (D u).point (b u)) s vanish Finset.univ.toList
      (Finset.nodup_toList _) (by simp))
  have sum : ((D s).point a ⊞₂ (D t).point a) ⊞₂ ((D s).point (b s) ⊞₂ (0 : Z)) =
      ((D s).point a ⊞₂ (D s).point (b s)) ⊞₂ ((D t).point a ⊞₂ (0 : Z)) :=
    (D s).range_cone.product_box (D t).range_cone
      (by rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩; exact orth hu hv)
      ⟨a, ha, rfl⟩ ⟨b s, hb s, rfl⟩ ⟨a, ha, rfl⟩ (D t).range_cone.zero
  rw [box_zero, box_zero] at sum
  rw [reduce, sum, ← (D s).point_add ha (hb s)]
  exact congrArg₂ _ ((D s).point_congr (ha.add (hb s)) (hγ.on_profile k) fun μ hμ => (step μ hμ).2.2)
    ((D t).point_congr ha hγ.off_profile fun μ hμ => (step μ hμ).1)

end ScalarResponse

end RationalAbcReading.Preliminary.Exchange
