import RationalAbc.LocalEstimate.WordProjections

/-!
# The orbit of a word with fixed scalar labels

In P.M24690:16–45, a filtration lies over a family of block submodules
when cancellation on all assignments (ζ in the source) implies it on that filtration.
The test may first embed the valued space by any length-preserving map.
For an operator the corresponding conclusion is spectral commutation.

P.M99968:17–85 factors the orbit of the assigned zeroth line. A product
of torus ratios acts on the assignment to span(e₀ + u.erase 0), where u
sums the vectors with nonzero labels. If W contains every letter vector,
including inactive ones, wordOrbit_over uses these shifted lines for all
u ∈ W and the hyperplane of vectors with zeroth coordinate zero.
-/

noncomputable section
open Filter RationalAbcReading.Lifts
open MetricCone
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open ValuedSpace SlotTransport BlockSubmodule

namespace FrameSystem
variable {p m : ℕ} [Fact p.Prime] {Ω : ValuedSpace.{0} (PrimeFieldClosure p)}
    {κ : ℝ} (X : FrameSystem m Ω κ) {ι : Type}

-- P.M24690:16–23,30–45
section
def Over (𝒩 : Set (BlockSubmodule p m)) (x : Ω.UnitFiltration) : Prop :=
  ∀ (M : ValuedSpace.{0} (PrimeFieldClosure p)) (Φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel) (h : ValuedSpace.PreservesLength Φ) (n : OppositePair M),
    (∀ N ∈ 𝒩, n.CancelsOnSteps (mapHalf h (X.assign N))) → n.CancelsOnSteps (mapHalf h x)
def OperatorOver (𝒩 : Set (BlockSubmodule p m)) (φ : SpectralOperator Ω) : Prop :=
  ∀ (M : ValuedSpace.{0} (PrimeFieldClosure p)) (Φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel) (h : ValuedSpace.PreservesLength Φ) (n : OppositePair M),
    (∀ N ∈ 𝒩, n.CancelsOnSteps (mapHalf h (X.assign N))) → n.CommutesWith (SlotTransport.operators Φ φ)
variable {X} {𝒩 : Set (BlockSubmodule p m)} {x : Ω.UnitFiltration} {φ ψ : SpectralOperator Ω}
theorem Over.zeta {N : BlockSubmodule p m} (h : N ∈ 𝒩) : X.Over 𝒩 (X.assign N) := fun _ _ _ _ hn => hn N h
theorem Over.of_unitAction {u : (SpectralOperator Ω)ˣ} (hu : X.OperatorOver 𝒩 u.1) (h : X.Over 𝒩 x) : X.Over 𝒩 (unitAction u • x) :=
  fun M Φ l n hn => by
    rw [mapHalf_unitAction]
    exact OppositePair.CommutesWith.cancelsOnSteps_unitAction (hu M Φ l n hn) (h M Φ l n hn)
theorem OperatorOver.one : X.OperatorOver 𝒩 1 := fun M Φ l n _ f => by
  rw [map_one]
  exact Commute.one_right _
theorem OperatorOver.mul (h : X.OperatorOver 𝒩 φ) (h' : X.OperatorOver 𝒩 ψ) : X.OperatorOver 𝒩 (φ * ψ) := fun M Φ l n hn => by
  rw [map_mul]
  exact (h M Φ l n hn).mul (h' M Φ l n hn)
theorem OperatorOver.inv {u : (SpectralOperator Ω)ˣ} (h : X.OperatorOver 𝒩 u.1) : X.OperatorOver 𝒩 u⁻¹.1 :=
  fun M Φ l n hn => OppositePair.CommutesWith.units_inv (u := Units.map (SlotTransport.operators Φ).toMonoidHom u) (h M Φ l n hn)
theorem OperatorOver.spectralEval {N : OppositePair Ω} (h : X.Over 𝒩 N.up) (h' : X.Over 𝒩 N.down) (f : ℝ → PrimeFieldClosure p) : X.OperatorOver 𝒩 (N.spectralEval f) :=
  fun M Φ l n hn => by
    rw [N.map_spectralEval l]
    exact OppositePair.commutesWith_spectralEval (m := N.map l) (h M Φ l n hn) (h' M Φ l n hn) f
end

-- P.M92575:52–54 and P.M39982:20
theorem action_torus (g : BlockFrame p m) (N : OppositePair Ω) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    X.actionHom g * unitAction (N.torus p D t) =
      unitAction ((X.transport g N).torus p D t) * X.actionHom g := by
  rw [actionHom, lengthActionHom_mul_unitAction, N.map_torus (X.action.act.preservesLength g)] <;> rfl

theorem letterAt_zero (a : ℕ) (u : BlockVector p m) (D : ℕ) : X.letterAt a u D 0 = 1 :=
  dite_eq_left rfl

-- P.M99968:17–85
open Classical in
def torusPath (D : ℕ) : BlockVector p m → List (BlockVector p m × PrimeFieldClosure p) → (SpectralOperator Ω)ˣ
  | _, [] => 1
  | v, l :: w => if h : l.2 = 0 then torusPath D v w else
      ((X.linePair v).torus p D (Units.mk0 _ h))⁻¹ * (X.linePair (v + l.1)).torus p D (Units.mk0 _ h) * torusPath D (v + l.1) w
open Classical in
def activeSum (w : List (BlockVector p m × PrimeFieldClosure p)) : BlockVector p m := (w.map fun l => if l.2 = 0 then 0 else l.1).sum

theorem torusPath_skip (D : ℕ) (v : BlockVector p m) {l : BlockVector p m × PrimeFieldClosure p} (h : l.2 = 0) (w : List (BlockVector p m × PrimeFieldClosure p)) :
    X.torusPath D v (l :: w) = X.torusPath D v w := dite_eq_left h
theorem torusPath_cons (D : ℕ) (v : BlockVector p m) {l : BlockVector p m × PrimeFieldClosure p} (h : l.2 ≠ 0) (w : List (BlockVector p m × PrimeFieldClosure p)) :
    X.torusPath D v (l :: w) = ((X.linePair v).torus p D (Units.mk0 _ h))⁻¹ * (X.linePair (v + l.1)).torus p D (Units.mk0 _ h) *
      X.torusPath D (v + l.1) w := dite_eq_right h
private theorem activeSum_skip {l : BlockVector p m × PrimeFieldClosure p} (h : l.2 = 0) (w : List (BlockVector p m × PrimeFieldClosure p)) :
    activeSum (l :: w) = activeSum w := by simp [activeSum, h]
private theorem activeSum_cons {l : BlockVector p m × PrimeFieldClosure p} (h : l.2 ≠ 0) (w : List (BlockVector p m × PrimeFieldClosure p)) :
    activeSum (l :: w) = l.1 + activeSum w := by simp [activeSum, h]
private theorem wordOrbit_cons (D : ℕ) (l : BlockVector p m × PrimeFieldClosure p) (w : List (BlockVector p m × PrimeFieldClosure p)) :
    X.wordOrbit D (l :: w) = X.letterAt 0 l.1 D l.2 • X.wordOrbit D w := by
  rw [wordOrbit, wordOrbit, ← mul_smul, wordAction, wordAction, List.map_cons, List.prod_cons]

private theorem shear_letter (D : ℕ) (v w : BlockVector p m) {t : PrimeFieldClosure p} (h : t ≠ 0) : X.actionHom (BlockFrame.shear 0 v) * X.letterAt 0 w D t =
    unitAction (((X.linePair v).torus p D (Units.mk0 _ h))⁻¹ * (X.linePair (v + w)).torus p D (Units.mk0 _ h)) * X.actionHom (BlockFrame.shear 0 (v + w)) := by
  rw [letterAt, dite_eq_right h, ← map_inv ((X.coordinatePair 0).torus p D), ← mul_assoc, ← mul_assoc, X.action_torus,
    mul_assoc _ (X.actionHom (BlockFrame.shear 0 v)), ← map_mul X.actionHom, ← BlockFrame.shear_add, mul_assoc, X.action_torus, transport_shear, transport_shear, map_inv,
    map_mul unitAction, mul_assoc]

theorem shear_wordOrbit (D : ℕ) (v : BlockVector p m) (w : List (BlockVector p m × PrimeFieldClosure p)) :
    X.actionHom (BlockFrame.shear 0 v) • X.wordOrbit D w = unitAction (X.torusPath D v w) • (X.linePair (v + activeSum w)).up := by
  induction w generalizing v with
  | nil =>
    change X.actionHom (BlockFrame.shear 0 v) • (1 : valuePreservingAutos _) • X.assign (vectorSpan (basisVector 0)) = unitAction 1 • (X.linePair (v + 0)).up
    rw [one_smul, map_one, one_smul, add_zero, shear_line]
  | cons l w ih =>
    rw [wordOrbit_cons]
    by_cases h : l.2 = 0
    · rw [torusPath_skip X D v h, activeSum_skip h, h, letterAt_zero, one_smul, ih]
    · rw [torusPath_cons X D v h, activeSum_cons h, ← mul_smul, shear_letter X D v l.1 h, mul_smul, ih, ← mul_smul,
        ← map_mul, add_assoc]

theorem wordOrbit_eq (D : ℕ) (w : List (BlockVector p m × PrimeFieldClosure p)) :
    X.wordOrbit D w = unitAction (X.torusPath D 0 w) • (X.linePair (activeSum w)).up := by
  have h := X.shear_wordOrbit D 0 w
  rwa [BlockFrame.shear_zero, map_one, one_smul, zero_add] at h

private theorem activeSum_mem {W : BlockSubmodule p m} {w : List (BlockVector p m × PrimeFieldClosure p)} (h : ∀ l ∈ w, l.1 ∈ W) : activeSum w ∈ W := by
  refine list_sum_mem fun x hx => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [zero_mem _, h l hl]

private theorem torusPath_over {𝒩 : Set (BlockSubmodule p m)} {W : BlockSubmodule p m} (hW : ∀ u ∈ W, vectorSpan (basisVector 0 + u.erase 0) ∈ 𝒩)
    (hH : frameHyperplane 1 0 ∈ 𝒩) (D : ℕ) {w : List (BlockVector p m × PrimeFieldClosure p)} (h : ∀ l ∈ w, l.1 ∈ W) {v : BlockVector p m} (hv : v ∈ W) :
    X.OperatorOver 𝒩 (X.torusPath D v w).1 := by
  have overTorus : ∀ u ∈ W, ∀ t, X.OperatorOver 𝒩 ((X.linePair u).torus p D t).1 := fun u hu t =>
    OperatorOver.spectralEval (N := X.linePair u) (Over.zeta (hW u hu)) (Over.zeta hH) _
  induction w generalizing v with
  | nil => exact OperatorOver.one
  | cons l w ih =>
    have ih := @ih fun l hl => h l (List.mem_cons_of_mem _ hl)
    have hl := add_mem hv (h l List.mem_cons_self)
    by_cases h0 : l.2 = 0
    · rw [torusPath_skip X D v h0]; exact ih hv
    · rw [torusPath_cons X D v h0]; exact ((overTorus v hv _).inv.mul (overTorus _ hl _)).mul (ih hl)

theorem wordOrbit_over {𝒩 : Set (BlockSubmodule p m)} {W : BlockSubmodule p m} (hW : ∀ u ∈ W, vectorSpan (basisVector 0 + u.erase 0) ∈ 𝒩) (hH : frameHyperplane 1 0 ∈ 𝒩) (D : ℕ)
    {w : List (BlockVector p m × PrimeFieldClosure p)} (h : ∀ l ∈ w, l.1 ∈ W) : X.Over 𝒩 (X.wordOrbit D w) := by
  rw [wordOrbit_eq]
  exact Over.of_unitAction (torusPath_over X hW hH D h (zero_mem _)) (Over.zeta (hW _ (activeSum_mem h)))
end FrameSystem
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
