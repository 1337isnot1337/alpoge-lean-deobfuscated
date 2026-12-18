/- Reading edition
Constructs bijective digit-compression and modular-shear equivalences on residue product
spaces, verifies integer-lift reduction identities, and bounds the carry-mismatch
probability when adding residue-valued random variables. One name misleads:
nondegenerate_update_unimodular shows the shear update preserves uniformity and involves
no unimodular matrix.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds
public import P.ZeroEstimates.R.ResidueSplitApproximation

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.ModularCoupling
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

def coordinateShearEquiv3 {ι D : Type} (q : ι → ℕ) (a b : ℕ) :
    ((∀ i : ι, ResidueVector D (q i)) × ((ι → ResidueVector D a) × (ι → ResidueVector D b))) ≃
      ((∀ i : ι, ResidueVector D (q i)) × ((ι → ResidueVector D a) × (ι → ResidueVector D b))) where
  toFun z := (fun i => z.1 i - fun j => (((z.2.1 i j).val : ℕ) : ZMod (q i)), z.2)
  invFun z := (fun i => z.1 i + fun j => (((z.2.1 i j).val : ℕ) : ZMod (q i)), z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

theorem nondegenerate_update_unimodular {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] {q : ι → ℕ}
    [∀ i, NeZero (q i)] {a b : ℕ} [NeZero a] [NeZero b] (X : ∀ i, SampleDomain → ResidueVector D (q i)) (Dg : ∀ i, SampleDomain → ResidueVector D a)
    (H : ∀ i, SampleDomain → ResidueVector D b)
    (h : Uniform2 (fun ω => ((fun i : ι => X i ω), (fun i : ι => Dg i ω), (fun i : ι => H i ω)))) :
    Uniform2 (pair2 (fun ω (i : ι) => X i ω - fun j => (((Dg i ω j).val : ℕ) : ZMod (q i)))
      (pair2 (fun ω (i : ι) => Dg i ω) (fun ω (i : ι) => H i ω))) :=
  Locality.nondegenerate_comp_equiv h (coordinateShearEquiv3 q a b)

def slotCompression (a b N : ℕ) (z : ZMod a × ZMod b) : ZMod N := (((z.1.val + a * z.2.val : ℕ)) : ZMod N)

theorem slot_compression_bijective {a b N : ℕ} [NeZero a] [NeZero b] (hN : N = a * b) : Function.Bijective (slotCompression a b N) := by
  subst hN
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hlt : ∀ z : ZMod a × ZMod b, z.1.val + a * z.2.val < a * b := by
    intro z
    have h1 := ZMod.val_lt z.1
    have h2 := ZMod.val_lt z.2
    calc z.1.val + a * z.2.val < a + a * z.2.val := by omega
      _ = a * (z.2.val + 1) := by ring
      _ ≤ a * b := Nat.mul_le_mul_left _ (by omega)
  have : NeZero (a * b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  have hinj : Function.Injective (slotCompression a b (a * b)) := by
    intro z z' h
    have h' : z.1.val + a * z.2.val = z'.1.val + a * z'.2.val := by
      have := congrArg ZMod.val h
      simp only [slotCompression, ZMod.val_natCast] at this
      rwa [Nat.mod_eq_of_lt (hlt z), Nat.mod_eq_of_lt (hlt z')] at this
    have hm := congrArg (· % a) h'
    have hd := congrArg (· / a) h'
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at hm
    simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at hd
    exact Prod.ext (ZMod.val_injective _ hm) (ZMod.val_injective _ hd)
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩
  simp [ZMod.card]

def mixedRadixEquiv2 {a b N : ℕ} [NeZero a] [NeZero b] (hN : N = a * b) : ZMod a × ZMod b ≃ ZMod N :=
  Equiv.ofBijective _ (slot_compression_bijective hN)

def compressSlotsEquiv {ι D : Type} (q : ι → ℕ) {a b N : ℕ} [NeZero a] [NeZero b] (hN : N = a * b) :
    ((∀ i : ι, ResidueVector D (q i)) × ((ι → ResidueVector D a) × (ι → ResidueVector D b))) ≃
      ((ι → ResidueVector D N) × (∀ i : ι, ResidueVector D (q i))) where
  toFun z := (fun i j => mixedRadixEquiv2 hN (z.2.1 i j, z.2.2 i j), z.1)
  invFun y := (y.2, (fun i j => ((mixedRadixEquiv2 hN).symm (y.1 i j)).1, fun i j => ((mixedRadixEquiv2 hN).symm (y.1 i j)).2))
  left_inv z := by ext <;> simp
  right_inv y := by ext <;> simp

def modularShiftSwapEquiv {ι D : Type} (q : ι → ℕ) (N : ℕ) :
    ((ι → ResidueVector D N) × (∀ i : ι, ResidueVector D (q i))) ≃ ((∀ i : ι, ResidueVector D (q i)) × (ι → ResidueVector D N)) where
  toFun y := (y.2, fun i j => y.1 i j + (((y.2 i j).val : ℕ) : ZMod N))
  invFun z := (fun i j => z.2 i j - (((z.1 i j).val : ℕ) : ZMod N), z.1)
  left_inv y := by ext <;> simp
  right_inv z := by ext <;> simp

theorem coord_reduce_integer_lift {O D : Type} [CommRing O] [Fintype D] (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (x : ResidueVector D q) (j : D) : coordReduce b q (lift2 b x) j = x j := by
  rw [ZeroEstimates.Field.coordReduce_integerLift b x]

theorem max_coord_abs_integer_lift_le2 {O D : Type} [CommRing O] [Fintype D] (b : Module.Basis D ℤ O) {n : ℕ} [NeZero n]
    (x : ResidueVector D n) : maxCoordAbs b (lift2 b x) ≤ n := by
  unfold maxCoordAbs
  refine Finset.sup_le fun j _ => ?_
  rw [ZeroEstimates.Field.repr_integerLift, Int.natAbs_natCast]
  exact (ZMod.val_lt (x j)).le

theorem prob_integer_lift_add_ne_le {O D : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O)
    {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {N : σ → ℕ} [∀ α, NeZero (N α)]
    {Y : SampleDomain → (α : σ) → ResidueVector D (N α)} {X' : SampleDomain → (α : σ) → ResidueVector D (q α)} (h : Uniform2 (pair2 Y X')) (α : σ) :
    prob (fun o => lift2 b (fun j => Y o α j + (((X' o α j).val : ℕ) : ZMod (N α))) ≠ lift2 b (Y o α) + lift2 b (X' o α)) ≤
      Fintype.card D * q α / N α := by
  obtain ⟨hYUniform, -, hPairIndep4⟩ := nondegenerate_pair_iff.1 h
  have hYCoordUniform : Uniform2 fun o => Y o α := ((nondegenerate_family_iff (E := fun α o => Y o α)).1 hYUniform).1 α
  have hIndepCoord : AuxiliaryTheory.PrimeCoordinates.Indep (fun o => Y o α) (fun o => lift2 b (X' o α)) :=
    hPairIndep4.mono (fun o o' e => congrFun e α) fun o o' e => by rw [e]
  have hw := ZeroEstimates.Field.prob_integerLift_shift_ne_le b hYCoordUniform hIndepCoord (B := q α) fun o => max_coord_abs_integer_lift_le2 b (X' o α)
  have e : ∀ o, shiftByElement b (Y o α) (lift2 b (X' o α)) = fun j => Y o α j + (((X' o α j).val : ℕ) : ZMod (N α)) := by
    intro o
    funext j
    simp [shiftByElement, coordReduce, ZeroEstimates.Field.repr_integerLift]
  simp only [e] at hw
  exact_mod_cast hw

theorem measure_mono7 {A B : SampleDomain → Prop} (h : ∀ o, A o → B o) : prob A ≤ prob B :=
  measureReal_mono (fun o ho => h o ho)

theorem measure_or_le_add4 {A B : SampleDomain → Prop} {a c : ℝ} (ha : prob A ≤ a) (hc : prob B ≤ c) :
    prob (fun o => A o ∨ B o) ≤ a + c := by
  have h : prob (fun o => A o ∨ B o) ≤ prob A + prob B := by
    simp only [prob, Set.setOf_or]
    exact measureReal_union_le _ _
  linarith

theorem zmod_val_cast_of_dvd {m N : ℕ} [NeZero N] (hm : m ∣ N) (n : ℕ) :
    ((((n : ZMod N).val : ℕ) : ℤ) : ZMod m) = (n : ZMod m) := by
  rw [Int.cast_natCast, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff']
  exact Nat.mod_mod_of_dvd n hm

end ZetaTheory.ZeroDensityData2.ModularCoupling

end
