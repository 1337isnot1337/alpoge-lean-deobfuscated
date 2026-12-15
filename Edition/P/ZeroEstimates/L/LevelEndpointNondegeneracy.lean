/- Reading edition
Combines modular digit packing, a surjective multiplication map and an invertible shear to
prove joint nondegeneracy of the translated endpoint variables.
-/

module
public import P.ZeroEstimates.L.LevelDataAndModularRecursions

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

namespace LevelData
variable (L : LevelData)

abbrev BaseResidue : Type := ZMod ((L.q₀ : ℕ) ^ L.b₀)
abbrev AuxResidue : Type := ZMod ((L.q₀ : ℕ) ^ L.b₁)
abbrev DigitSpace : Type := (k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))
abbrev AuxResidueFamily : Type := Fin L.N → L.AuxResidue × L.BaseResidue

def stepUnit : SampleDomain → L.DigitSpace := fun ω k => L.X k ω

def toAuxResidueFamily2 : SampleDomain → L.AuxResidueFamily := fun ω j => (L.modulus5 j ω, L.baseCondition3 j ω)

theorem nondegenerate_map_of_surjective {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] {E : SampleDomain → Γ}
    (h : Uniform2 E) (f : Γ →+ Δ) (hf : Function.Surjective f) : Uniform2 fun ω => f (E ω) :=
  Uniform2.comp h (uniform_fibers_surjective_add_hom f hf)

def dropX : L.DigitSpace × L.BaseResidue × L.AuxResidue × L.AuxResidueFamily →+ L.BaseResidue × L.AuxResidue × L.AuxResidueFamily := AddMonoidHom.snd _ _

def toC : L.DigitSpace × L.BaseResidue × L.AuxResidue × L.AuxResidueFamily →+ L.AuxResidueFamily :=
  (AddMonoidHom.snd L.AuxResidue L.AuxResidueFamily).comp ((AddMonoidHom.snd L.BaseResidue (L.AuxResidue × L.AuxResidueFamily)).comp L.dropX)

def toX : L.DigitSpace × L.BaseResidue × L.AuxResidue × L.AuxResidueFamily →+ L.DigitSpace := AddMonoidHom.fst _ _

theorem nondegenerate_pair_X_endpoints : Uniform2 (pair2 L.stepUnit L.toAuxResidueFamily2) :=
  nondegenerate_map_of_surjective L.exists_uniform_multiplier_of_lifts (L.toX.prod L.toC) (by rintro ⟨x, c⟩; exact ⟨(x, 0, 0, c), rfl⟩)

theorem nondegenerate_pair_X_Z : Uniform2 (pair2 L.stepUnit L.Z) :=
  nondegenerate_map_of_surjective L.exists_uniform_multiplier_of_lifts (L.toX.prod ((AddMonoidHom.fst L.BaseResidue (L.AuxResidue × L.AuxResidueFamily)).comp L.dropX))
    (by rintro ⟨x, z⟩; exact ⟨(x, z, 0, 0), rfl⟩)

theorem nondegenerate_triple_X_Zj_Rj {j : ℕ} (hj : j < L.N) : Uniform2 (pair2 (pair2 L.stepUnit (L.baseCondition3 j)) (L.modulus5 j)) := by
  let toJ : L.DigitSpace × L.BaseResidue × L.AuxResidue × L.AuxResidueFamily →+ L.AuxResidue × L.BaseResidue :=
    (Pi.evalAddMonoidHom (fun _ : Fin L.N => L.AuxResidue × L.BaseResidue) ⟨j, hj⟩).comp L.toC
  exact nondegenerate_map_of_surjective L.exists_uniform_multiplier_of_lifts ((L.toX.prod ((AddMonoidHom.snd L.AuxResidue L.BaseResidue).comp toJ)).prod
    ((AddMonoidHom.fst L.AuxResidue L.BaseResidue).comp toJ))
    (by rintro ⟨⟨x, z⟩, r⟩; exact ⟨(x, 0, 0, Pi.single ⟨j, hj⟩ (r, z)), by simp [toJ, toC, dropX, toX]⟩)

abbrev boundedStep_sum : ℕ := (L.q₀ : ℕ) ^ (2 * L.b - 1)
abbrev lowDigitModulus : ℕ := (L.q₀ : ℕ) ^ ((2 * L.b - 1) * L.n)
abbrev packedModulus : ℕ := (L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - L.n)

def ρ : ℤ := ∑ k ∈ Finset.range L.n, (L.boundedStep_sum : ℤ) ^ k

theorem toDigitSpace2 : (L.boundedStep_sum : ℤ) ^ L.n = (L.lowDigitModulus : ℤ) := by
  simp only [boundedStep_sum, lowDigitModulus]
  push_cast
  rw [← pow_mul]

theorem endpointModulus_eq_low_mul_B0 : L.packedModulus = L.lowDigitModulus * L.B₀ := by
  simp only [packedModulus, lowDigitModulus, B₀]
  rw [← pow_add]
  congr 1
  have h1 := L.hOneLeB10
  have h2 : L.n ≤ 2 * L.b * L.n := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.sub_mul, one_mul]
  omega

theorem endpointModulus_int_eq_low_mul_B0 : (L.packedModulus : ℤ) = (L.lowDigitModulus : ℤ) * (L.B₀ : ℤ) := by
  rw [L.endpointModulus_eq_low_mul_B0]
  push_cast
  ring

theorem lowDigitModulus_dvd_auxModulus : L.lowDigitModulus ∣ (L.q₀ : ℕ) ^ L.b₁ := by
  apply pow_dvd_pow
  have := L.hb1Large
  calc (2 * L.b - 1) * L.n ≤ 2 * L.b * L.n := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ ≤ L.b₁ := this

def packResidue (p : ZMod L.lowDigitModulus × ZMod ((L.q₀ : ℕ) ^ L.b₀)) : ZMod L.packedModulus :=
  ((p.1.val + L.lowDigitModulus * p.2.val : ℕ) : ZMod L.packedModulus)

theorem packed_val_lt_endpointModulus (p : ZMod L.lowDigitModulus × ZMod ((L.q₀ : ℕ) ^ L.b₀)) : p.1.val + L.lowDigitModulus * p.2.val < L.packedModulus := by
  rw [L.endpointModulus_eq_low_mul_B0]
  have h1 := ZMod.val_lt p.1
  have h2 := ZMod.val_lt p.2
  calc p.1.val + L.lowDigitModulus * p.2.val < L.lowDigitModulus + L.lowDigitModulus * p.2.val := by omega
    _ = L.lowDigitModulus * (p.2.val + 1) := by ring
    _ ≤ L.lowDigitModulus * L.B₀ := Nat.mul_le_mul_left _ h2

theorem packDigits_injective : Function.Injective L.packResidue := by
  intro p p' h
  have hValEq := congrArg ZMod.val h
  simp only [packResidue] at hValEq
  rw [ZMod.val_natCast_of_lt (L.packed_val_lt_endpointModulus p), ZMod.val_natCast_of_lt (L.packed_val_lt_endpointModulus p')] at hValEq
  have hpos : 0 < L.lowDigitModulus := Nat.pos_of_ne_zero (NeZero.ne _)
  have h1 : p.1.val = p'.1.val := by
    have := congrArg (· % L.lowDigitModulus) hValEq
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] using this
  have h2 : p.2.val = p'.2.val := by
    have := congrArg (· / L.lowDigitModulus) hValEq
    simpa [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (ZMod.val_lt _)] using this
  exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)

def packDigitsEquiv : ZMod L.lowDigitModulus × ZMod ((L.q₀ : ℕ) ^ L.b₀) ≃ ZMod L.packedModulus :=
  Equiv.ofBijective L.packResidue ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨L.packDigits_injective, by simp [ZMod.card, L.endpointModulus_eq_low_mul_B0, B₀]⟩)

def rhoReduction : L.AuxResidue →+ ZMod L.lowDigitModulus :=
  (AddMonoidHom.mulLeft (L.ρ : ZMod L.lowDigitModulus)).comp (ZMod.castHom L.lowDigitModulus_dvd_auxModulus (ZMod L.lowDigitModulus)).toAddMonoidHom

theorem rhoReduction_apply (r : L.AuxResidue) : L.rhoReduction r = ((L.ρ * (r.val : ℤ) : ℤ) : ZMod L.lowDigitModulus) := by
  show (L.ρ : ZMod L.lowDigitModulus) * (ZMod.castHom L.lowDigitModulus_dvd_auxModulus (ZMod L.lowDigitModulus)) r = _
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  simp only [Int.cast_mul, Int.cast_natCast]

theorem rho_isUnit : IsUnit (L.ρ : ZMod L.lowDigitModulus) := by
  rcases Nat.eq_zero_or_pos L.n with h | h
  · have h1 : L.lowDigitModulus = 1 := by simp [lowDigitModulus, h]
    haveI : Subsingleton (ZMod     L.lowDigitModulus) := by rw [h1]; infer_instance
    exact isUnit_of_subsingleton   _
  · obtain ⟨m, hm⟩ : ∃ m, L.n = m + 1 := ⟨L.n - 1, by omega⟩
    have hρ : (L.ρ : ZMod L.lowDigitModulus) =
        1 + (L.boundedStep_sum : ZMod L.lowDigitModulus) * ∑ k ∈ Finset.range m, (L.boundedStep_sum : ZMod L.lowDigitModulus) ^ k := by
      simp only [ρ]
      rw [show Finset.range L.n = Finset.range (m + 1) by rw [hm], Finset.sum_range_succ']
      push_cast
      rw [Finset.mul_sum]
      simp only [pow_succ, pow_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hρ]
    apply IsNilpotent.isUnit_one_add
    refine ⟨L.n, ?_⟩
    have hz : (L.boundedStep_sum : ZMod L.lowDigitModulus) ^ L.n = 0 := by
      have h2 : (L.boundedStep_sum : ℕ) ^ L.n = L.lowDigitModulus := by simp only [boundedStep_sum, lowDigitModulus, ← pow_mul]
      rw [← Nat.cast_pow, h2, ZMod.natCast_self]
    rw [mul_pow, hz, zero_mul]

theorem rhoReduction_surjective : Function.Surjective L.rhoReduction := by
  intro y
  obtain ⟨u, hu⟩ := L.rho_isUnit
  obtain ⟨r, hr⟩ := ZMod.ringHom_surjective (ZMod.castHom L.lowDigitModulus_dvd_auxModulus (ZMod L.lowDigitModulus)) (↑u⁻¹ * y)
  refine ⟨r, ?_⟩
  have : L.rhoReduction r = (L.ρ : ZMod L.lowDigitModulus) * ZMod.castHom L.lowDigitModulus_dvd_auxModulus (ZMod L.lowDigitModulus) r := rfl
  rw [this, hr, ← hu]
  simp

def residueShift (r : L.AuxResidue) : L.BaseResidue := ((L.ρ * (r.val : ℤ) / (L.lowDigitModulus : ℤ) : ℤ) : L.BaseResidue)

def residueShiftEquiv : L.AuxResidue × L.BaseResidue ≃ L.AuxResidue × L.BaseResidue where
  toFun p := (p.1, p.2 + L.residueShift p.1)
  invFun p := (p.1, p.2 - L.residueShift p.1)
  left_inv p := by simp
  right_inv p := by simp

theorem packDigits_rhoReduction_add_carry (r : L.AuxResidue) (z : L.BaseResidue) : L.packResidue (L.rhoReduction r, z + L.residueShift r) =
    ((L.ρ * (r.val : ℤ) + (L.boundedStep_sum : ℤ) ^ L.n * (z.val : ℤ) : ℤ) : ZMod L.packedModulus) := by
  set x := L.ρ * (r.val : ℤ) with hx
  have ha : ((L.rhoReduction r).val : ℤ) = x % L.lowDigitModulus := by rw [rhoReduction_apply, ZMod.val_intCast]
  have hc : ((L.residueShift r).val : ℤ) = x / L.lowDigitModulus % L.B₀ := by
    rw [residueShift, ZMod.val_intCast]
  have hz : (((z + L.residueShift r).val : ℕ) : ℤ) = ((z.val : ℤ) + x / L.lowDigitModulus) % L.B₀ := by
    rw [ZMod.val_add, Int.natCast_mod, Nat.cast_add, hc]
    show ((z.val : ℤ) + x / L.lowDigitModulus % L.B₀) % (L.B₀ : ℤ) = _
    rw [Int.add_emod_emod]
  have hr : L.packResidue (L.rhoReduction r, z + L.residueShift r) =
      ((((L.rhoReduction r).val : ℤ) + (L.lowDigitModulus : ℤ) * (((z + L.residueShift r).val : ℕ) : ℤ) : ℤ) : ZMod L.packedModulus) := by
    simp [packResidue]
  rw [hr, ha, hz, L.toDigitSpace2, ZMod.intCast_eq_intCast_iff_dvd_sub]
  refine ⟨((z.val : ℤ) + x / L.lowDigitModulus) / L.B₀, ?_⟩
  rw [L.endpointModulus_int_eq_low_mul_B0]
  have e1 := Int.emod_add_mul_ediv x (L.lowDigitModulus : ℤ)
  have e2 := Int.emod_add_mul_ediv ((z.val : ℤ) + x / L.lowDigitModulus) (L.B₀ : ℤ)
  linear_combination (-1 : ℤ) * e1 - (L.lowDigitModulus : ℤ) * e2

def auxPackedResidue : SampleDomain → (Fin L.N → ZMod L.packedModulus) :=
  fun ω j => ((L.ρ * lift2 (L.modulus5 j) ω + (L.boundedStep_sum : ℤ) ^ L.n * lift2 (L.baseCondition3 j) ω : ℤ) : ZMod L.packedModulus)

theorem endpointSums_determinedBy_pairs : determinedBy L.auxPackedResidue L.toAuxResidueFamily2 := by
  intro ω ω' h
  funext j
  have := congrFun h j
  simp only [toAuxResidueFamily2, Prod.mk.injEq] at this
  simp only [auxPackedResidue, lift2, this.1, this.2]

theorem nondegenerate_endpointSums (hC : Uniform2 L.toAuxResidueFamily2) : Uniform2 L.auxPackedResidue := by
  let coordEquiv := Equiv.piCongrRight fun _ : Fin L.N => L.residueShiftEquiv
  let h2 : L.AuxResidueFamily →+ (Fin L.N → ZMod L.lowDigitModulus × L.BaseResidue) :=
    Pi.addMonoidHom fun j => (L.rhoReduction.prodMap (AddMonoidHom.id L.BaseResidue)).comp
      (Pi.evalAddMonoidHom (fun _ : Fin L.N => L.AuxResidue × L.BaseResidue) j)
  have hSurjective : Function.Surjective h2 := by
    intro d
    refine ⟨fun j => ((L.rhoReduction_surjective (d j).1).choose, (d j).2), ?_⟩
    funext j
    show (L.rhoReduction (L.rhoReduction_surjective (d j).1).choose, (d j).2) = d j
    rw [(L.rhoReduction_surjective (d j).1).choose_spec]
  let piEquiv := Equiv.piCongrRight fun _ : Fin L.N => L.packDigitsEquiv
  have h1 := Locality.nondegenerate_comp_equiv hC coordEquiv
  have h3 := Locality.nondegenerate_comp_equiv (Uniform2.comp h1 (uniform_fibers_surjective_add_hom h2 hSurjective)) piEquiv
  convert h3 using 1
  funext ω j
  change _ = L.packResidue (L.rhoReduction (L.modulus5 j ω), L.baseCondition3 j ω + L.residueShift (L.modulus5 j ω))
  rw [L.packDigits_rhoReduction_add_carry]
  rfl

def unpackDigits (x : L.DigitSpace) : ℤ := (∑ k : Fin L.n, (L.s : ℤ) ^ (k : ℕ) * ((x k).val : ℤ)) / (L.q₀ : ℤ) ^ L.n

def packedResidue (j : ℕ) : SampleDomain → ZMod L.packedModulus :=
  fun ω => ((L.unpackDigits (L.stepUnit ω) + L.ρ * lift2 (L.modulus5 j) ω + (L.boundedStep_sum : ℤ) ^ L.n * lift2 (L.baseCondition3 j) ω : ℤ) : ZMod L.packedModulus)

theorem nondegenerate_frameVariables : Uniform2 (fun ω (j : Fin L.N) => L.packedResidue j ω) := by
  obtain ⟨-, hC, hi⟩ := nondegenerate_pair_iff.mp L.nondegenerate_pair_X_endpoints
  have hT := L.nondegenerate_endpointSums hC
  have hIndep : Indep L.auxPackedResidue L.stepUnit := hi.symm.mono L.endpointSums_determinedBy_pairs fun _ _ h => h
  have := (Indep.shearMatrix hT hIndep fun x => Equiv.addLeft fun _ : Fin L.N => ((L.unpackDigits x : ℤ) : ZMod L.packedModulus)).1
  convert this using 1
  funext ω j
  simp only [packedResidue, auxPackedResidue, Equiv.coe_addLeft, Pi.add_apply]
  push_cast
  ring

end LevelData
end ZeroEstimates
