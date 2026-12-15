/- Reading edition
Expands integer lifts in residue coordinates when p divides the modulus and constructs a
product decomposition exhibiting equally sized fibers over the residue quotient.
-/

module
public import P.ZeroEstimates.C.CoordinateReductionMod

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroEstimates.Field.IntegerLiftResidues
open AuxiliaryTheory ZeroEstimates.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem map_integerLift_eq_sum {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* algClosureZMod P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) (x : ResidueVector D N) :
    ι (lift2 b x) = ∑ c, ZMod.castHom hPN (algClosureZMod P) (x c) * ι (b c) := by
  simp only [lift2, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [zsmul_eq_mul, ZMod.castHom_apply, Int.cast_natCast, ZMod.natCast_val]

theorem map_integerLift_add {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* algClosureZMod P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) (x y : ResidueVector D N) :
    ι (lift2 b (x + y)) = ι (lift2 b x) + ι (lift2 b y) := by
  rw [map_integerLift_eq_sum b ι hPN, map_integerLift_eq_sum b ι hPN, map_integerLift_eq_sum b ι hPN, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Pi.add_apply, map_add, add_mul]

theorem map_integerLift_shiftByElement {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* algClosureZMod P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) (x : ResidueVector D N) (t : O) :
    ι (lift2 b (shiftByElement b x t)) = ι (lift2 b x) + ι t := by
  rw [shiftByElement, map_integerLift_add b ι hPN]
  congr 1
  rw [map_integerLift_eq_sum b ι hPN]
  conv_rhs => rw [← b.sum_repr t]
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [coordReduce, map_intCast, map_zsmul, zsmul_eq_mul, map_mul]

theorem quotient_integerLift_surjective {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* algClosureZMod P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) :
    Function.Surjective fun x : ResidueVector D N => Ideal.Quotient.mk (RingHom.ker ι) (lift2 b x) := by
  intro a
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨shiftByElement b 0 t, ?_⟩
  show Ideal.Quotient.mk _ (lift2 b (shiftByElement b 0 t)) = Ideal.Quotient.mk _ t
  rw [Ideal.Quotient.eq, RingHom.mem_ker, map_sub, map_integerLift_shiftByElement b ι hPN, sub_eq_zero]
  simp [lift2]

theorem exists_equiv_quotient_prod {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* algClosureZMod P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) :
    ∃ (R : Type) (_ : Fintype R) (e : ResidueVector D N ≃ (O ⧸ RingHom.ker ι) × R),
      ∀ x, (e x).1 = Ideal.Quotient.mk (RingHom.ker ι) (lift2 b x) := by
  classical
  let f : ResidueVector D N →+ O ⧸ RingHom.ker ι :=
    { toFun := fun x => Ideal.Quotient.mk (RingHom.ker ι) (lift2 b x)
      map_zero' := by simp [lift2]
      map_add' := fun x y => by
        show Ideal.Quotient.mk _ (lift2 b (x + y)) = Ideal.Quotient.mk _ (lift2 b x) + Ideal.Quotient.mk _ (lift2 b y)
        rw [← RingHom.map_add, Ideal.Quotient.eq, RingHom.mem_ker, map_sub, map_add,
          map_integerLift_add b ι hPN, sub_self] }
  have hf : Function.Surjective f := quotient_integerLift_surjective b ι hPN
  have hs : ∀ a, f (Function.surjInv hf a) = a := Function.surjInv_eq hf
  refine ⟨f.ker, Fintype.ofFinite _,
    { toFun := fun x => (f x, ⟨x - Function.surjInv hf (f x), by
          rw [AddMonoidHom.mem_ker, map_sub, hs, sub_self]⟩)
      invFun := fun p => Function.surjInv hf p.1 + p.2
      left_inv := fun x => by simp
      right_inv := fun p => by
        obtain ⟨a, r⟩ := p
        have h1 : f (Function.surjInv hf a + r) = a := by
          rw [map_add, hs, (AddMonoidHom.mem_ker).1 r.2, add_zero]
        refine Prod.ext h1 (Subtype.ext ?_)
        simp [h1] }, fun x => rfl⟩

end ZeroEstimates.Field.IntegerLiftResidues
