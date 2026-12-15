/- Reading edition
Defines quotient-and-cell residue encodings of mixed-radix coordinate vectors and
identifies their equivalence kernels with middle-and-outer residue maps for ideal
quotients, Frobenius-twisted bases, and scalar modulus ideals.
-/

module
public import P.ZeroEstimates.M.MixedRadixResidueSplitting
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroEstimates.Field
open AuxiliaryTheory PrimeCoordinates

variable {O : Type} [CommRing O] [IsDomain O] {D : Type} [Fintype D] [DecidableEq D]
  {m0 M v₁ v' targetModulus q : ℕ} [NeZero m0] [NeZero M] [NeZero v₁] [NeZero v'] [NeZero targetModulus] [NeZero q]

private theorem div_mul_lt_of_lt_mul_mul (a : ℕ) (ha : a < m0 * M * v₁ * v') : a / (m0 * M) < v₁ * v' := by
  rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos (NeZero.pos m0) (NeZero.pos M))]
  calc a < m0 * M * v₁ * v' := ha
    _ = v₁ * v' * (m0 * M) := by ring

private theorem split_div_zmod_eq_iff (a b : ℕ) (ha : a < m0 * M * v₁ * v') (hb : b < m0 * M * v₁ * v') :
    (a % (m0 * M * v₁) / (m0 * M) = b % (m0 * M * v₁) / (m0 * M) ∧
      ((a / (m0 * M * v₁) : ℕ) : ZMod v') = ((b / (m0 * M * v₁) : ℕ) : ZMod v')) ↔
      ((a / (m0 * M) : ℕ) : ZMod (v₁ * v')) = ((b / (m0 * M) : ℕ) : ZMod (v₁ * v')) := by
  have h1 : 0 < v₁ := NeZero.pos v₁
  have hA := div_mul_lt_of_lt_mul_mul a ha
  have hB := div_mul_lt_of_lt_mul_mul b hb
  have hA' : a / (m0 * M) / v₁ < v' := by
    rw [Nat.div_lt_iff_lt_mul h1]
    calc a / (m0 * M) < v₁ * v' := hA
      _ = v' * v₁ := mul_comm _ _
  have hB' : b / (m0 * M) / v₁ < v' := by
    rw [Nat.div_lt_iff_lt_mul h1]
    calc b / (m0 * M) < v₁ * v' := hB
      _ = v' * v₁ := mul_comm _ _
  rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, ← Nat.div_div_eq_div_mul a (m0 * M) v₁,
    ← Nat.div_div_eq_div_mul b (m0 * M) v₁, ZMod.natCast_eq_natCast_iff', ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt hA', Nat.mod_eq_of_lt hB', Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB]
  constructor
  · rintro ⟨hm, hd⟩
    rw [← Nat.mod_add_div (a / (m0 * M)) v₁, ← Nat.mod_add_div (b / (m0 * M)) v₁, hm, hd]
  · intro h
    rw [h]
    exact ⟨rfl, rfl⟩

private theorem cellCode_low_high_eq_iff_outer_fst (x y : ResidueVector D (m0 * M * v₁ * v')) :
    (coordinateQuotient2 (m0 * M) (reduceCoords (m0 * M * v₁) x) = coordinateQuotient2 (m0 * M) (reduceCoords (m0 * M * v₁) y) ∧
      highResidues (m0 * M * v₁) v' x = highResidues (m0 * M * v₁) v' y) ↔
      (outerResidues m0 M (v₁ * v') x).1 = (outerResidues m0 M (v₁ * v') y).1 := by
  simp only [funext_iff, ← forall_and]
  refine forall_congr' fun j => ?_
  simp only [coordinateQuotient2, reduceCoords, highResidues, outerResidues, ZMod.val_natCast]
  exact split_div_zmod_eq_iff (x j).val (y j).val (ZMod.val_lt _) (ZMod.val_lt _)

private theorem cellCode_eq_iff_outer_fst (x y : ResidueVector D (m0 * M * v₁ * v')) :
    coordinateQuotient2 (m0 * M) x = coordinateQuotient2 (m0 * M) y ↔ (outerResidues m0 M (v₁ * v') x).1 = (outerResidues m0 M (v₁ * v') y).1 := by
  simp only [funext_iff, coordinateQuotient2, outerResidues]
  refine forall_congr' fun j => ?_
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (div_mul_lt_of_lt_mul_mul _ (ZMod.val_lt (x j))),
    Nat.mod_eq_of_lt (div_mul_lt_of_lt_mul_mul _ (ZMod.val_lt (y j)))]

private theorem lowResidues_val_cast_zmod (x : ResidueVector D (m0 * M * v₁ * v')) (j : D) :
    (((reduceCoords (m0 * M * v₁) x j).val : ℕ) : ZMod m0) = (((x j).val : ℕ) : ZMod m0) := by
  simp only [reduceCoords, ZMod.val_natCast]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ ⟨M * v₁, by ring⟩]

private theorem val_cast_zmod_eq_of_lift_sub_mem (c : Module.Basis D ℤ O) {q : ℕ} (z w : ResidueVector D q)
    (h : lift2 c z - lift2 c w ∈ Ideal.span {(m0 : O)}) (j : D) :
    (((z j).val : ℕ) : ZMod m0) = (((w j).val : ℕ) : ZMod m0) := by
  rw [← coordReduce_eq_zero_iff c m0] at h
  have hj := congrFun h j
  simp only [coordReduce, map_sub, Finsupp.coe_sub, Pi.sub_apply, repr_integerLift, Int.cast_sub, Int.cast_natCast,
    Pi.zero_apply, sub_eq_zero] at hj
  exact hj

private theorem mul_mem_mul_span_singleton_iff {I : Ideal O} {c t : O} (hc : c ≠ 0) :
    c * t ∈ I * Ideal.span {c} ↔ t ∈ I := by
  rw [Ideal.mem_mul_span_singleton]
  constructor
  · rintro ⟨z, hz, hMulEq⟩
    have hzt : z = t := mul_right_cancel₀ hc (by rw [hMulEq, mul_comm])
    exact hzt ▸ hz
  · intro ht
    exact ⟨t, ht, mul_comm _ _⟩

private theorem coordReduce_sub (b : Module.Basis D ℤ O) (q : ℕ) (s t : O) :
    coordReduce b q (s - t) = coordReduce b q s - coordReduce b q t := by
  simpa only [coordReduceHom_apply] using map_sub (coordReduceHom b q) s t

private theorem integerLift_map_ringEquiv (b b' : Module.Basis D ℤ O) (σ : O ≃+* O) (hb' : ∀ j, b' j = σ (b j)) {q : ℕ}
    (x : ResidueVector D q) : lift2 b' x = σ (lift2 b x) := by
  simp only [lift2, map_sum, map_zsmul, hb']

private theorem natCast_mul_mem_span_mul_iff [CharZero O] {N₀ : ℕ} (t : O) :
    (m0 : O) * t ∈ Ideal.span {((m0 * N₀ : ℕ) : O)} ↔ t ∈ Ideal.span {(N₀ : O)} := by
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton, Nat.cast_mul,
    mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 (NeZero.ne m0))]

private theorem span_nat_cast_mul_le {N₀ : ℕ} :
    Ideal.span {((m0 * N₀ : ℕ) : O)} ≤ Ideal.span {(m0 : O)} :=
  Ideal.span_singleton_le_span_singleton.2 ⟨N₀, by push_cast; ring⟩

private theorem ringEquiv_mem_span_natCast_iff (σ : O ≃+* O) (N₀ : ℕ) (t : O) :
    σ t ∈ Ideal.span {(N₀ : O)} ↔ t ∈ Ideal.span {(N₀ : O)} := by
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨σ.symm c, σ.injective ?_⟩
    rw [map_mul, map_natCast, RingEquiv.apply_symm_apply, hc]
  · rintro ⟨c, rfl⟩
    exact ⟨σ c, by rw [map_mul, map_natCast]⟩

def splitQuotientCode (b : Module.Basis D ℤ O) (𝔫 : Ideal O) (m0 M targetModulus v' : ℕ) {q : ℕ} (x : ResidueVector D q) :
    (O ⧸ 𝔫) × (D → ℕ) × (D → ZMod v') :=
  (Ideal.Quotient.mk 𝔫 (lift2 b (reduceCoords targetModulus x)), coordinateQuotient2 (m0 * M) (reduceCoords targetModulus x), highResidues targetModulus v' x)

def quotientCellCode (b' : Module.Basis D ℤ O) (𝔫 : Ideal O) (m0 M : ℕ) {q : ℕ} (x : ResidueVector D q) :
    (O ⧸ 𝔫) × (D → ℕ) :=
  (Ideal.Quotient.mk 𝔫 (lift2 b' x), coordinateQuotient2 (m0 * M) x)

section Map
variable {K : Type} [Field K]

theorem ker_splitQuotientCode_eq_ringHom (hA : targetModulus = m0 * M * v₁) (hq : q = targetModulus * v') (b : Module.Basis D ℤ O) (ι : O →+* K) (hι : ι (m0 : O) ≠ 0) {𝔫 : Ideal O}
    (hIdealEq11 : 𝔫 = RingHom.ker ι * Ideal.span {(m0 : O)}) :
    Setoid.ker (splitQuotientCode b 𝔫 m0 M targetModulus v') =
      Setoid.ker (fun x : ResidueVector D q => (ι (lift2 b (midResidues m0 M x)), outerResidues m0 M (v₁ * v') x)) := by
  subst hA
  subst hq
  subst hIdealEq11
  have hm : (m0 : O) ≠ 0 := fun h => hι (by rw [h, map_zero])
  have hle : RingHom.ker ι * Ideal.span {(m0 : O)} ≤ Ideal.span {(m0 : O)} := Ideal.mul_le_right
  have key : ∀ x y : ResidueVector D (m0 * M * v₁ * v'), outerResidues m0 M (v₁ * v') x = outerResidues m0 M (v₁ * v') y →
      (Ideal.Quotient.mk (RingHom.ker ι * Ideal.span {(m0 : O)}) (lift2 b (reduceCoords (m0 * M * v₁) x)) =
        Ideal.Quotient.mk (RingHom.ker ι * Ideal.span {(m0 : O)}) (lift2 b (reduceCoords (m0 * M * v₁) y)) ↔
        ι (lift2 b (midResidues m0 M x)) = ι (lift2 b (midResidues m0 M y))) := by
    intro x y hr
    rw [Ideal.Quotient.eq, integerLift_low_eq_mid_add_trunc (targetModulus := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b x, integerLift_low_eq_mid_add_trunc (targetModulus := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b y, hr, add_sub_add_right_eq_sub,
      ← mul_sub, mul_mem_mul_span_singleton_iff hm, RingHom.mem_ker, map_sub, sub_eq_zero]
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  simp only [splitQuotientCode, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hct⟩
    have hr : outerResidues m0 M (v₁ * v') x = outerResidues m0 M (v₁ * v') y := by
      refine Prod.ext ((cellCode_low_high_eq_iff_outer_fst x y).1 hct) (funext fun j => ?_)
      have hj := val_cast_zmod_eq_of_lift_sub_mem b _ _ (hle (Ideal.Quotient.eq.1 hc)) j
      rw [lowResidues_val_cast_zmod, lowResidues_val_cast_zmod] at hj
      exact hj
    exact ⟨(key x y hr).1 hc, hr⟩
  · rintro ⟨hi, hr⟩
    exact ⟨(key x y hr).2 hi, (cellCode_low_high_eq_iff_outer_fst x y).2 (congrArg Prod.fst hr)⟩

theorem ker_quotientCellCode_eq_ringHom_frob (hA : targetModulus = m0 * M * v₁) (hq : q = targetModulus * v') (b b' : Module.Basis D ℤ O) (σ : O ≃+* O) (hb' : ∀ j, b' j = σ (b j)) (ι : O →+* K)
    (hι : ι (m0 : O) ≠ 0) {P : ℕ} (hσ : ∀ a, ι (σ a) = ι a ^ P) {𝔫 : Ideal O}
    (hIdealEq11 : 𝔫 = RingHom.ker ι * Ideal.span {(m0 : O)}) :
    Setoid.ker (quotientCellCode b' 𝔫 m0 M) =
      Setoid.ker (fun x : ResidueVector D q => (ι (lift2 b (midResidues m0 M x)), outerResidues m0 M (v₁ * v') x)) := by
  subst hA
  subst hq
  subst hIdealEq11
  have hm : (m0 : O) ≠ 0 := fun h => hι (by rw [h, map_zero])
  have hle : RingHom.ker ι * Ideal.span {(m0 : O)} ≤ Ideal.span {(m0 : O)} := Ideal.mul_le_right
  have hP : P ≠ 0 := by
    rintro rfl
    have h0 := hσ 0
    simp at h0
  have key : ∀ x y : ResidueVector D (m0 * M * v₁ * v'), outerResidues m0 M (v₁ * v') x = outerResidues m0 M (v₁ * v') y →
      (Ideal.Quotient.mk (RingHom.ker ι * Ideal.span {(m0 : O)}) (lift2 b' x) =
        Ideal.Quotient.mk (RingHom.ker ι * Ideal.span {(m0 : O)}) (lift2 b' y) ↔
        ι (lift2 b (midResidues m0 M x)) = ι (lift2 b (midResidues m0 M y))) := by
    intro x y hr
    rw [Ideal.Quotient.eq, integerLift_map_ringEquiv b b' σ hb' x, integerLift_map_ringEquiv b b' σ hb' y, ← map_sub, integerLift_eq_mid_add_outer (targetModulus := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b x,
      integerLift_eq_mid_add_outer (targetModulus := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b y, hr, add_sub_add_right_eq_sub, ← mul_sub, map_mul, map_natCast,
      mul_mem_mul_span_singleton_iff hm, RingHom.mem_ker, hσ, pow_eq_zero_iff hP, map_sub, sub_eq_zero]
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  simp only [quotientCellCode, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hcell⟩
    have hr : outerResidues m0 M (v₁ * v') x = outerResidues m0 M (v₁ * v') y :=
      Prod.ext ((cellCode_eq_iff_outer_fst x y).1 hcell)
        (funext fun j => val_cast_zmod_eq_of_lift_sub_mem b' x y (hle (Ideal.Quotient.eq.1 hc)) j)
    exact ⟨(key x y hr).1 hc, hr⟩
  · rintro ⟨hi, hr⟩
    exact ⟨(key x y hr).2 hi, (cellCode_eq_iff_outer_fst x y).2 (congrArg Prod.fst hr)⟩

end Map

section Principal
variable [CharZero O]

theorem ker_splitQuotientCode_eq_coordReduce (hA : targetModulus = m0 * M * v₁) (hq : q = targetModulus * v') (b : Module.Basis D ℤ O) {N₀ : ℕ} (hN : N₀ ∣ M) {𝔫 : Ideal O}
    (hIdealEq11 : 𝔫 = Ideal.span {((m0 * N₀ : ℕ) : O)}) :
    Setoid.ker (splitQuotientCode b 𝔫 m0 M targetModulus v') =
      Setoid.ker (fun x : ResidueVector D q => (coordReduce b N₀ (lift2 b (midResidues m0 M x)), outerResidues m0 M (v₁ * v') x)) := by
  subst hA
  subst hq
  subst hIdealEq11
  have key : ∀ x y : ResidueVector D (m0 * M * v₁ * v'), outerResidues m0 M (v₁ * v') x = outerResidues m0 M (v₁ * v') y →
      (Ideal.Quotient.mk (Ideal.span {((m0 * N₀ : ℕ) : O)}) (lift2 b (reduceCoords (m0 * M * v₁) x)) =
        Ideal.Quotient.mk (Ideal.span {((m0 * N₀ : ℕ) : O)}) (lift2 b (reduceCoords (m0 * M * v₁) y)) ↔
        coordReduce b N₀ (lift2 b (midResidues m0 M x)) = coordReduce b N₀ (lift2 b (midResidues m0 M y))) := by
    intro x y hr
    rw [Ideal.Quotient.eq, integerLift_low_eq_mid_add_trunc (targetModulus := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b x, integerLift_low_eq_mid_add_trunc (targetModulus := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b y, hr, add_sub_add_right_eq_sub,
      ← mul_sub, natCast_mul_mem_span_mul_iff, ← coordReduce_eq_zero_iff b N₀, coordReduce_sub, sub_eq_zero]
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  simp only [splitQuotientCode, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hct⟩
    have hr : outerResidues m0 M (v₁ * v') x = outerResidues m0 M (v₁ * v') y := by
      refine Prod.ext ((cellCode_low_high_eq_iff_outer_fst x y).1 hct) (funext fun j => ?_)
      have hj := val_cast_zmod_eq_of_lift_sub_mem b _ _ (span_nat_cast_mul_le (Ideal.Quotient.eq.1 hc)) j
      rw [lowResidues_val_cast_zmod, lowResidues_val_cast_zmod] at hj
      exact hj
    exact ⟨(key x y hr).1 hc, hr⟩
  · rintro ⟨hi, hr⟩
    exact ⟨(key x y hr).2 hi, (cellCode_low_high_eq_iff_outer_fst x y).2 (congrArg Prod.fst hr)⟩

theorem ker_quotientCellCode_eq_coordReduce (hA : targetModulus = m0 * M * v₁) (hq : q = targetModulus * v') (b b' : Module.Basis D ℤ O) (σ : O ≃+* O) (hb' : ∀ j, b' j = σ (b j)) {N₀ : ℕ}
    (hN : N₀ ∣ M) {𝔫 : Ideal O} (hIdealEq11 : 𝔫 = Ideal.span {((m0 * N₀ : ℕ) : O)}) :
    Setoid.ker (quotientCellCode b' 𝔫 m0 M) =
      Setoid.ker (fun x : ResidueVector D q => (coordReduce b N₀ (lift2 b (midResidues m0 M x)), outerResidues m0 M (v₁ * v') x)) := by
  subst hA
  subst hq
  subst hIdealEq11
  have key : ∀ x y : ResidueVector D (m0 * M * v₁ * v'), outerResidues m0 M (v₁ * v') x = outerResidues m0 M (v₁ * v') y →
      (Ideal.Quotient.mk (Ideal.span {((m0 * N₀ : ℕ) : O)}) (lift2 b' x) =
        Ideal.Quotient.mk (Ideal.span {((m0 * N₀ : ℕ) : O)}) (lift2 b' y) ↔
        coordReduce b N₀ (lift2 b (midResidues m0 M x)) = coordReduce b N₀ (lift2 b (midResidues m0 M y))) := by
    intro x y hr
    rw [Ideal.Quotient.eq, integerLift_map_ringEquiv b b' σ hb' x, integerLift_map_ringEquiv b b' σ hb' y, ← map_sub, integerLift_eq_mid_add_outer (targetModulus := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b x,
      integerLift_eq_mid_add_outer (targetModulus := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b y, hr, add_sub_add_right_eq_sub, ← mul_sub, map_mul, map_natCast, natCast_mul_mem_span_mul_iff,
      ringEquiv_mem_span_natCast_iff, ← coordReduce_eq_zero_iff b N₀, coordReduce_sub, sub_eq_zero]
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  simp only [quotientCellCode, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hcell⟩
    have hr : outerResidues m0 M (v₁ * v') x = outerResidues m0 M (v₁ * v') y :=
      Prod.ext ((cellCode_eq_iff_outer_fst x y).1 hcell)
        (funext fun j => val_cast_zmod_eq_of_lift_sub_mem b' x y (span_nat_cast_mul_le (Ideal.Quotient.eq.1 hc)) j)
    exact ⟨(key x y hr).1 hc, hr⟩
  · rintro ⟨hi, hr⟩
    exact ⟨(key x y hr).2 hi, (cellCode_eq_iff_outer_fst x y).2 (congrArg Prod.fst hr)⟩

end Principal

end ZeroEstimates.Field
