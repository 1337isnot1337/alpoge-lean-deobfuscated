import RationalAbc.LocalEstimate.RationalSections
import Mathlib.Data.Int.Interval
/-!
# Transferring a projected section through the rational frame

At a node the regular factor acts first and preserves the local lattice.
The torus diag(t⁻¹,t) then changes the exponent at weight i by −n(2i+1).
At infinity the corresponding shift is G(2i+1).

The correction used at the query can mix weights. The shifted span
records the cost of each weight separately. Raising a weight by l
only weakens the required level by 2Gl, so the correction preserves
this span. We assume a rational action compatible with specialization.

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M87624.
-/

open Polynomial Matrix TensorProduct
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame

variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W] {m : ℕ}

-- Project 11 · P.M28492 · lines 16–23, 53–54
structure ShearAction (K W : Type) [Field K] [AddCommGroup W] [Module K W] (n : ℕ) where
  π : ℤ → Module.End K W
  U : ℕ → Module.End K W
  V : ℕ → Module.End K W
  ρ : SpecialLinearGroup (Fin 2) K →* (Module.End K W)ˣ
  lower_sum : ∀ α, (ρ (lower α)).1 = ∑ l ∈ Finset.range (2 * n + 1), α ^ l • U l
  upper_sum : ∀ β, (ρ (upper β)).1 = ∑ l ∈ Finset.range (2 * n + 1), β ^ l • V l
  torus_sum : ∀ t : Kˣ, (ρ (torus t)).1 = ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : K) ^ (-2 * i - 1) • π i
def ShearAction.Stable {n : ℕ} (R : ShearAction K W n) (S : Submodule K W) : Prop :=
  ∀ l, (∀ x ∈ S, R.U l x ∈ S) ∧ ∀ x ∈ S, R.V l x ∈ S

-- Project 11 · P.M87624 · lines 12–22 appear in FrameRegularity.
-- Project 11 · P.M87624 · lines 24–37
/-- Rational extension of the field-valued action. Preservation of
regular sections and compatibility with specialization are explicit
requirements on the action. -/
structure RationalAction (K W : Type) [Field K] [AddCommGroup W] [Module K W] (m : ℕ) extends ShearAction K W m where
  idem : ∀ i, π i * π i = π i
  orthogonal : ∀ i j, i ≠ j → π i * π j = 0
  out : ∀ i ∉ Finset.Ico (-(m : ℤ)) m, π i = 0
  raise_weight : ∀ i (l : ℕ), π (i + l) * V l = V l * π i
  ϱ : SpecialLinearGroup (Fin 2) (RatFunc K) →* (Module.End (RatFunc K) (RatFunc K ⊗[K] W))ˣ
  constant_action : ∀ g, (ϱ (extendMatrix g)).1 = (ρ g).1.baseChange (RatFunc K)
  upper_action : ∀ β, (ϱ (upper β)).1 = ∑ l ∈ Finset.range (2 * m + 1), β ^ l • (V l).baseChange (RatFunc K)
  torus_action : ∀ t : (RatFunc K)ˣ, (ϱ (torus t)).1 =
    ∑ i ∈ Finset.Ico (-(m : ℤ)) m, (t : RatFunc K) ^ (-2 * i - 1) • (π i).baseChange (RatFunc K)
  preserve : ∀ s g, regularMatrix s g → ∀ S, toShearAction.Stable S → ∀ w ∈ regularVectors s S, (ϱ g).1 w ∈ regularVectors s S
  specialize_value : ∀ (c : K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) (g₀ : SpecialLinearGroup (Fin 2) K),
    (∀ i j, regularAt (c : OnePoint K) (g i j) ∧ g₀ i j = RatFunc.eval (RingHom.id K) c (g i j)) →
    ∀ w x, HasValue c w x → HasValue c ((ϱ g).1 w) ((ρ g₀).1 x)

-- Project 11 · P.M87624 · lines 39–59
namespace RationalAction
variable (R : RationalAction K W m)
abbrev weightProject (i : ℤ) : Module.End (RatFunc K) (RatFunc K ⊗[K] W) := (R.π i).baseChange (RatFunc K)

theorem act_mul (g g' : SpecialLinearGroup (Fin 2) (RatFunc K)) (w) :
    (R.ϱ (g * g')).1 w = (R.ϱ g).1 ((R.ϱ g').1 w) := by rw [map_mul]; rfl
theorem stable_top : R.toShearAction.Stable ⊤ := fun _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩
theorem weightProject_mul (i j : ℤ) (w) : R.weightProject i (R.weightProject j w) = if i = j then R.weightProject j w else 0 := by
  rw [← Module.End.mul_apply, ← LinearMap.baseChange_mul]
  split_ifs with h
  · rw [h, R.idem]
  · simp [R.orthogonal i j h]

theorem torus_on_weight (t : (RatFunc K)ˣ) {i : ℤ} {w} (h : R.weightProject i w = w) :
    (R.ϱ (torus t)).1 w = (t : RatFunc K) ^ (-2 * i - 1) • w := by
  by_cases hi : i ∈ Finset.Ico (-(m : ℤ)) m
  · rw [R.torus_action, LinearMap.sum_apply, Finset.sum_eq_single_of_mem i hi, LinearMap.smul_apply, h]
    intro j _ hj
    rw [← h, LinearMap.smul_apply, R.weightProject_mul, ite_eq_right hj, smul_zero]
  · obtain rfl : w = 0 := by rw [← h, weightProject, R.out i hi]; simp
    simp

-- Project 11 · P.M87624 · lines 61–77
-- Check a lattice generator at a node. The two powers of X − c
-- combine to give precisely the shifted exponent.
variable {R}
theorem regular_action {c : K} {z : ℤ → Submodule K W} (hz : ∀ a, R.toShearAction.Stable (z a)) {g}
    (hg : regularMatrix (c : OnePoint K) g) {w} (hw : w ∈ localLattice c z) : (R.ϱ g).1 w ∈ localLattice c z :=
  lattice_induction _ _ (fun a _ hr _ hx => lattice_regular a (R.preserve _ g hg _ (hz a) _ (regular_tensor hr hx))) hw

theorem local_correction {c : K} {z z' : ℤ → Submodule K W} {κ : SpecialLinearGroup (Fin 2) K} {n : ℕ}
    (hz : ∀ a i, ∀ x ∈ z a, (R.ρ κ).1 (R.π i x) ∈ z' (a + n * (2 * i + 1))) {w} (hw : w ∈ localLattice c z) :
    (R.ϱ (extendMatrix κ * torus (localPower c n))).1 w ∈ localLattice c z' := by
  refine lattice_induction _ _ (fun a r hr x hx => ?_) hw
  rw [R.act_mul, R.torus_action, R.constant_action, LinearMap.sum_apply, map_sum, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  have e : parameter c ^ (-a) * ((localPower c n : (RatFunc K)ˣ) : RatFunc K) ^ (-2 * i - 1) =
      parameter c ^ (-(a + n * (2 * i + 1))) := by
    rw [localPower, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ (parameter_ne_zero c)]
    congr 1; ring
  rw [LinearMap.smul_apply, map_smul, smul_smul, e, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
  exact lattice_generator _ hr (hz a i x hx)

-- Project 11 · P.M87624 · lines 79–95
/- On pure weight i, the change of the exponent at infinity cancels
the factor contributed by the diagonal of the frame. -/
variable {k : ℕ} {b : Fin k → K} {κ : Fin k → SpecialLinearGroup (Fin 2) K} {n : Fin k → ℕ} {G : ℕ}
  {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {z z' : Fin k → ℤ → Submodule K W}

theorem transfer_weight (hg : PrescribedFrame b κ n G g) (hs : ∀ v a, R.toShearAction.Stable (z v a))
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) {c i : ℤ} {w}
    (hw : SectionAt b z c w) (hi : R.weightProject i w = w) : SectionAt b z' (c + G * (2 * i + 1)) ((R.ϱ g).1 w) := by
  refine ⟨fun v => ?_, fun s h => R.preserve _ g (hg.off s h) _ R.stable_top _ (hw.off s h), ?_⟩
  · obtain ⟨r, hr, rfl⟩ := hg.node v
    rw [R.act_mul]
    exact local_correction (hz v) (regular_action (hs v) hr (hw.node v))
  · obtain ⟨r, hr, rfl⟩ := hg.infty
    have e : (RatFunc.X : RatFunc K) ^ (c + G * (2 * i + 1)) * ((powerAtInfinity K G : (RatFunc K)ˣ) : RatFunc K) ^ (-2 * i - 1) =
        RatFunc.X ^ c := by
      rw [powerAtInfinity, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ RatFunc.X_ne_zero]
      congr 1; ring
    rw [R.act_mul, R.torus_on_weight _ hi, ← map_smul, smul_smul, e]
    exact R.preserve _ r hr _ R.stable_top _ hw.infty

-- Project 11 · P.M87624 · lines 97–106
variable (R b z) in
def shiftedSpan (G : ℕ) (c : ℤ) : Submodule (RatFunc K) (RatFunc K ⊗[K] W) :=
  Submodule.span (RatFunc K) {w | ∃ i : ℤ, SectionAt b z (c - G * (2 * i + 1)) w ∧ R.weightProject i w = w}

theorem project_mem (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a) {c : ℤ} (i : ℤ) {w} (hw : w ∈ sectionSpan b z c) :
    R.weightProject i w ∈ R.shiftedSpan b z G (c + G * (2 * i + 1)) := by
  refine (Submodule.span_le (p := (R.shiftedSpan b z G _).comap (R.weightProject i))).2 (fun w hw => ?_) hw
  refine Submodule.subset_span ⟨i, ?_, by rw [R.weightProject_mul, ite_eq_left rfl]⟩
  rw [add_sub_cancel_right]
  exact SectionAt.map_levels hw _ fun v a => hπ v a i

-- Project 11 · P.M87624 · lines 108–124
/-- Diagonals scale each generator. The upper shear contributes only
terms raising the weight and never incurs a stricter level test. -/
theorem upper_preserves (hs : ∀ v a, R.toShearAction.Stable (z v a)) (t : (RatFunc K)ˣ) (β : RatFunc K) {c : ℤ} {w}
    (hw : w ∈ R.shiftedSpan b z G c) : (R.ϱ (torus t * upper β)).1 w ∈ R.shiftedSpan b z G c := by
  have hV (l : ℕ) : ∀ w ∈ R.shiftedSpan b z G c, (R.V l).baseChange (RatFunc K) w ∈ R.shiftedSpan b z G c := by
    refine (Submodule.span_le (p := (R.shiftedSpan b z G c).comap _)).2 ?_
    rintro w ⟨i, hw, hi⟩
    refine Submodule.subset_span ⟨i + l, (hw.map_levels _ fun v a => (hs v a l).2).weaken ?_, ?_⟩
    · have : (0 : ℤ) ≤ G * l := by positivity
      linarith
    · rw [← Module.End.mul_apply, ← LinearMap.baseChange_mul, R.raise_weight, LinearMap.baseChange_mul,
        Module.End.mul_apply, hi]
  have hd : ∀ w ∈ R.shiftedSpan b z G c, (R.ϱ (torus t)).1 w ∈ R.shiftedSpan b z G c := by
    refine (Submodule.span_le (p := (R.shiftedSpan b z G c).comap _)).2 ?_
    rintro w ⟨i, hw, hi⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, R.torus_on_weight t hi]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hw, hi⟩)
  rw [R.act_mul, R.upper_action, LinearMap.sum_apply]
  exact hd _ (sum_mem fun l _ => Submodule.smul_mem _ _ (hV l w hw))

-- Project 11 · P.M87624 · lines 126–137
theorem transfer_section (hg : PrescribedFrame b κ n G g) (hs : ∀ v a, R.toShearAction.Stable (z v a))
    (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a)
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) (t : (RatFunc K)ˣ)
    (β : RatFunc K) {c : ℤ} (i : ℤ) {w} (hw : w ∈ sectionSpan b z c) :
    (R.ϱ (g * (torus t * upper β))).1 (R.weightProject i w) ∈ sectionSpan b z' (c + G * (2 * i + 1)) := by
  rw [R.act_mul]
  refine (Submodule.span_le (p := (sectionSpan b z' _).comap (R.ϱ g).1)).2 ?_
    (upper_preserves hs t β (project_mem (G := G) hπ i hw))
  rintro u ⟨j, hu, hj⟩
  have := transfer_weight hg hs hz hu hj
  rw [sub_add_cancel] at this
  exact Submodule.subset_span this
end RationalAction

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame
