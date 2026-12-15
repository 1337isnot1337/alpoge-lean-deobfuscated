/- Reading edition
Shows that for a lattice of bounded submodules closed under joins, meets and tensor
shifts, the closure of the corresponding points is a closed convex set in the CAT(0)
space.
-/

module

public import P.Auxiliary.H.HeightFunctionsOnClosedSystems
public import P.Auxiliary.G.GroupActionsOnClosedTheories

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

theorem ValuedLattice.exists_val_sub_lt_of_isLUB {L : Type*} [Lattice L] [ValuedLattice L] {D : Set L} {x : L}
    (dir : DirectedOn (· ≤ ·) D) (ne : D.Nonempty) (h : IsLUB D x) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ∈ D, val x - val n < ε := by
  obtain ⟨b, hb, hBUpper⟩ :=
    exists_lub_directed dir ne ⟨val x, forall_mem_image.2 fun _ hn => val_mono (h.1 hn)⟩
  obtain rfl := hb.unique h
  obtain ⟨_, ⟨n, hn, rfl⟩, lt, -⟩ := hBUpper.exists_between (sub_lt_self (val b) hε)
  exact ⟨n, hn, by linarith⟩

namespace Closed2
variable {T : Closed2}

structure BoundedTensorSublattice (T : Closed2) (P : Set (T.Sub Unit)) : Prop where
  mem : ∀ n ∈ P, n ∈ T.L Unit
  bdd : ∀ n ∈ P, ∃ φ, T.Bounded2 n φ
  sup : ∀ n ∈ P, ∀ n' ∈ P, n ⊔ n' ∈ P
  inf : ∀ n ∈ P, ∀ n' ∈ P, n ⊓ n' ∈ P
  scale2 : ∀ n ∈ P, ∀ ϑ, T.scale2 ϑ n ∈ P
  ne : P.Nonempty

theorem origin_mem_lattice : T.o ∈ T.L Unit := pow_unit T.o ▸ T.base_mem_closed Unit
theorem origin_mem_C : T.o ∈ T.C Unit := T.closure3 Unit origin_mem_lattice

theorem Bounded2.mono {n : T.Sub Unit} {φ φ' : ℝ} (h : T.Bounded2 n φ) (le : φ ≤ φ') :
    T.Bounded2 n φ' :=
  ⟨(shift_antitone le origin_mem_C).trans h.1, h.2.trans (shift_antitone (neg_le_neg le) origin_mem_C)⟩

theorem rel_toReal_eq_volume_sub {ι : Type} [Fintype ι] {S S' : T.Sub ι} (hS : S ∈ T.L ι)
    (hS' : S' ∈ T.L ι) (h : S' ≤ S) :
    (T.rel S S').toReal = T.toMeasuredLattice.volume3 S - T.toMeasuredLattice.volume3 S' := by
  rw [MeasuredLattice.volume_sub_volume (N := T.toMeasuredLattice) (⟨S, hS⟩ : T.L ι) ⟨S', hS'⟩, T.rel_eq_zero_of_le h,
    ENNReal.toReal_zero, sub_zero]

theorem shifted_point_eq (s : ℝ) (x : T.X) : (x.shift s).pt.1 = T.scale2 (-s) x.pt.1 := by
  rw [T.tensorPowEqShift, neg_neg]; rfl

theorem GroupAction2.app_isLUB_eq {Γ : Type} [Group Γ] (a : T.GroupAction2 Γ) (g : Γ) {I ι : Type} [Fintype ι]
    {f : I → T.Sub ι} {n n' : T.Sub ι} (hf : ∀ i, f i ∈ T.C ι) (hn : n ∈ T.C ι) (hn' : n' ∈ T.C ι)
    (h : IsLUB (Set.range f) n) (h' : IsLUB (Set.range fun i => a.app g (f i)) n') :
    n' = a.app g n := by
  have hm := a.mem g⁻¹ n' hn'
  refine le_antisymm (h'.2 (forall_mem_range.2 fun i => (a.app_le_app_iff g (hf i) hn).2 (h.1 ⟨i, rfl⟩))) ?_
  have up : n ≤ a.app g⁻¹ n' := h.2 <| forall_mem_range.2 fun i => by
    rw [← a.app_le_app_iff g (hf i) hm, a.app_inv_app g hn']; exact h'.1 ⟨i, rfl⟩
  exact ((a.app_le_app_iff g hn hm).2 up).trans_eq (a.app_inv_app g hn')

namespace BoundedTensorSublattice
variable {P : Set (T.Sub Unit)} (h : T.BoundedTensorSublattice P)
include h

private theorem exists_point2 {n : T.Sub Unit} (hn : n ∈ P) : ∃ x : T.X, x.pt.1 = n :=
  let ⟨_, hb⟩ := h.bdd n hn
  exists_point_of_bounded (h.mem n hn) hb

theorem mem_closure_of_isLUB_below {x : T.X} {φ : ℝ} (hφ : x.pt.1 ≤ T.scale2 (-φ) T.o) (ne : ∃ n ∈ P, n ≤ x.pt.1)
    (lub : ∀ b : T.L Unit, (∀ n ∈ P, n ≤ x.pt.1 → n ≤ b.1) → x.pt ≤ b) :
    x ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨n₀, hn₀, hInitialWitness⟩ := ne
  obtain ⟨ψ, hψ⟩ := h.bdd n₀ hn₀
  set D : Set (T.L Unit) := {m | m.1 ∈ P ∧ m ≤ x.pt}
  have dir : DirectedOn (· ≤ ·) D := fun m hm m' hm' =>
    ⟨m ⊔ m', ⟨h.sup _ hm.1 _ hm'.1, sup_le hm.2 hm'.2⟩, le_sup_left, le_sup_right⟩
  have isLUB : IsLUB D x.pt := ⟨fun _ hm => hm.2, fun b hb =>
    lub b fun n hn le => hb (a := ⟨n, h.mem n hn⟩) ⟨hn, le⟩⟩
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have hR : 0 < |φ| + |ψ| + 1 := by positivity
  set R := |φ| + |ψ| + 1
  have bdd : ∀ z : T.X, n₀ ≤ z.pt.1 → z.pt.1 ≤ x.pt.1 → T.Bounded2 z.pt.1 R := fun z lo hi =>
    ⟨(hψ.mono (by linarith [le_abs_self ψ, abs_nonneg φ])).1.trans lo,
      (hi.trans hφ).trans (shift_antitone (by linarith [le_abs_self φ, abs_nonneg ψ]) origin_mem_C)⟩
  obtain ⟨m, hm, lt⟩ := ValuedLattice.exists_val_sub_lt_of_isLUB dir ⟨⟨n₀, h.mem n₀ hn₀⟩, hn₀, hInitialWitness⟩ isLUB
    (div_pos (pow_pos hε 2) (mul_pos four_pos hR))
  obtain ⟨y, hy⟩ := h.exists_point2 (h.sup _ hm.1 _ hn₀)
  have le : y.pt.1 ≤ x.pt.1 := hy ▸ sup_le hm.2 hInitialWitness
  have sq := dist_sq_le_of_bounded x y (bdd x hInitialWitness le_rfl) (bdd y (hy ▸ le_sup_right) le)
  rw [rel_toReal_eq_volume_sub x.pt.2 y.pt.2 le, T.rel_eq_zero_of_le le, ENNReal.toReal_zero, add_zero] at sq
  have my := ValuedLattice.val_mono (show m ≤ y.pt from show m.1 ≤ y.pt.1 from hy ▸ le_sup_left)
  change _ ≤ 4 * R * (val x.pt - val y.pt) at sq
  have e : 4 * R * (ε ^ 2 / (4 * R)) = ε ^ 2 := by field_simp
  refine ⟨y, show y.pt.1 ∈ P from hy ▸ h.sup _ hm.1 _ hn₀,
    (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ?_⟩
  nlinarith

theorem geodesic_mem_closure {x x' : T.X} (hx : x.pt.1 ∈ P) (hx' : x'.pt.1 ∈ P) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : interp x x' τ ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨φ, hφ⟩ := h.bdd _ hx
  obtain ⟨φ', hφ'⟩ := h.bdd _ hx'
  have lub := ImportedChain.isLUB_geodesic_pt x x' hτ
  have term : ∀ s, (ShiftValuedLattice.shift (τ * s) x.pt ⊓ ShiftValuedLattice.shift (-(1 - τ) * s) x'.pt).1 ∈ P :=
    fun s => h.inf _ (shifted_point_eq (τ * s) x ▸ h.scale2 _ hx _) _
      (shifted_point_eq (-(1 - τ) * s) x' ▸ h.scale2 _ hx' _)
  have down : ∀ (z : T.X) {s : ℝ}, s ≤ 0 → ShiftValuedLattice.shift s z.pt ≤ z.pt := fun z s hs =>
    (z.monotone_shift_pt hs).trans_eq (ShiftValuedLattice.shift_zero2 _)
  have up : (interp x x' τ).pt ≤ x.pt ⊔ x'.pt := lub.2 <| forall_mem_range.2 fun s => by
    rcases le_total 0 s with hs | hs
    · exact inf_le_right.trans ((down x' (by nlinarith [hτ.2])).trans le_sup_right)
    · exact inf_le_left.trans ((down x (by nlinarith [hτ.1])).trans le_sup_left)
  have hM : (interp x x' τ).pt.1 ≤ T.scale2 (-max φ φ') T.o :=
    (show _ ≤ x.pt.1 ⊔ x'.pt.1 from up).trans <|
      sup_le (hφ.mono (le_max_left _ _)).2 (hφ'.mono (le_max_right _ _)).2
  exact h.mem_closure_of_isLUB_below hM ⟨_, term 0, lub.1 ⟨0, rfl⟩⟩
    fun b hb => lub.2 (forall_mem_range.2 fun s => hb _ (term s) (lub.1 ⟨s, rfl⟩))

theorem boundedClosure_props : ClosedConvexSet (closure {x : T.X | x.pt.1 ∈ P}) where
  closed := isClosed_closure
  convex y hy y' hy' τ hτ := Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨z, hz, hDistYZ⟩ := Metric.mem_closure_iff.1 hy (ε / 3) (by positivity)
    obtain ⟨z', hz', hDistYPrimeZPrime⟩ := Metric.mem_closure_iff.1 hy' (ε / 3) (by positivity)
    obtain ⟨w, hw, hDistToW⟩ :=
      Metric.mem_closure_iff.1 (h.geodesic_mem_closure hz hz' hτ) (ε / 3) (by positivity)
    refine ⟨w, hw, (dist_triangle _ (interp z z' τ) _).trans_lt ?_⟩
    have := dist_geodesic_le y y' z z' hτ
    have a₁ := mul_le_mul_of_nonneg_left hDistYZ.le (sub_nonneg.2 hτ.2)
    have a₂ := mul_le_mul_of_nonneg_left hDistYPrimeZPrime.le hτ.1
    linarith
  ne := let ⟨y, hy⟩ := h.exists_point2 h.ne.some_mem
    ⟨y, subset_closure (show y.pt.1 ∈ P from hy ▸ h.ne.some_mem)⟩

theorem mem_closure_zero_degree_points {x : T.X} (hx : x ∈ closure {x : T.X | x.pt.1 ∈ P})
    (h0 : T.toMeasuredLattice.volume3 x.pt.1 = 0) :
    x ∈ closure {x' ∈ {x : T.X | x.pt.1 ∈ P} | T.toMeasuredLattice.volume3 x'.pt.1 = 0} := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨y, hy, lt⟩ := Metric.mem_closure_iff.1 hx ε hε
  have rank : ShiftValuedLattice.rank (T.L Unit) = 1 := Nat.cast_one
  have volume3 := ImportedChain.volume_shift2 (-y.volume3) y
  have sq := ImportedChain.dist_shift_sq (-y.volume3) y x
  rw [rank, mul_one, add_neg_cancel] at volume3
  rw [rank, show x.volume3 = 0 from h0, dist_comm, dist_comm y x] at sq
  refine ⟨y.shift (-y.volume3), ⟨(shifted_point_eq _ y ▸ h.scale2 _ hy _ :), volume3⟩, ?_⟩
  nlinarith [dist_nonneg (x := x) (y := y.shift (-y.volume3)), dist_nonneg (x := x) (y := y)]

end BoundedTensorSublattice

end Closed2
end AuxiliaryTheory
