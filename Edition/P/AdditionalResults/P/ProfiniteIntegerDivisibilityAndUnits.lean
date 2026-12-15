/- Reading edition
Establishes torsion freeness, divisibility criteria, and a componentwise unit criterion
for the ring of compatible residue classes over all positive moduli.
-/

import P.AdditionalResults.P.PreliminaryMatrixHeightHypotheses

set_option autoImplicit false
noncomputable section

namespace TorsionPoints2.P.ProfiniteIntegers

theorem mem_profinite_iff {x : ∀ N : ℕ+, ZMod N} :
    x ∈ ProfiniteIntegers ↔ ∀ (N N' : ℕ+) (_ : (N : ℕ) ∣ N'), (ZMod.cast (x N') : ZMod N) = x N := by
  simp only [ProfiniteIntegers, Subring.mem_iInf, RingHom.mem_eqLocus, RingHom.comp_apply,
    Pi.evalRingHom_apply, ZMod.castHom_apply]

theorem co (x : ProfiniteIntegers) {N N' : ℕ+} (h : (N : ℕ) ∣ N') : (ZMod.cast (x.1 N') : ZMod N) = x.1 N :=
  mem_profinite_iff.1 x.2 N N' h

theorem cast_val_of_dvd (x : ProfiniteIntegers) {N N' : ℕ+} (h : (N : ℕ) ∣ N') : ((x.1 N').val : ZMod N) = x.1 N := by
  rw [← co x h, ZMod.cast_eq_val]

theorem one2 (x : ∀ N : ℕ+, ZMod N) :
    x ∈ ProfiniteIntegers ↔ ∀ (N N' : ℕ+) (m : ℤ), (N : ℕ) ∣ N' → x N' = m → x N = m := by
  rw [mem_profinite_iff]
  constructor
  · intro H N N' m h e
    rw [← H N N' h, e, ZMod.cast_intCast h]
  · intro H N N' h
    have e := H N N' ((x N').val : ℤ) h (by rw [Int.cast_natCast, ZMod.natCast_zmod_val])
    rw [e, Int.cast_natCast, ZMod.cast_eq_val]

theorem eq_zero_of_zsmul_eq_zero (m : ℤ) (x : ProfiniteIntegers) (hm : m ≠ 0) (hx : m • x = 0) : x = 0 := by
  apply Subtype.ext; funext N
  obtain ⟨N', hN'⟩ : ∃ N' : ℕ+, (N' : ℕ) = m.natAbs * N :=
    ⟨⟨m.natAbs * N, Nat.mul_pos (Int.natAbs_pos.2 hm) N.pos⟩, rfl⟩
  have hd : (N : ℕ) ∣ N' := hN' ▸ dvd_mul_left _ _
  have h0 : (m : ZMod N') * x.1 N' = 0 := by
    have := congrArg (fun y : ProfiniteIntegers => y.1 N') hx
    simpa [zsmul_eq_mul] using this
  have h1 : ((N' : ℕ) : ℤ) ∣ m * ((x.1 N').val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact h0
  have h2 : (N : ℕ) ∣ (x.1 N').val := by
    have h3 := Int.natAbs_dvd_natAbs.2 h1
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h3
    have h4 : m.natAbs * (N : ℕ) ∣ (N' : ℕ) := ⟨1, by rw [hN', mul_one]⟩
    exact Nat.dvd_of_mul_dvd_mul_left (Int.natAbs_pos.2 hm) (h4.trans h3)
  rw [← cast_val_of_dvd x hd, (ZMod.natCast_eq_zero_iff _ _).2 h2]
  rfl

def coordWeight (n : ℕ+) (x : ProfiniteIntegers) : ∀ N : ℕ+, ZMod N := fun N => (((x.1 (n * N)).val / n : ℕ) : ZMod N)

theorem residue_zero_iff_exists_nsmul (n : ℕ+) (x : ProfiniteIntegers) : x.1 n = 0 ↔ ∃ y : ProfiniteIntegers, x = (n : ℕ) • y := by
  constructor
  · intro h0
    have hd : ∀ N : ℕ+, (n : ℕ) ∣ (n * N : ℕ+) := fun N => by
      rw [PNat.mul_coe]; exact dvd_mul_right _ _
    have hN : ∀ N : ℕ+, (N : ℕ) ∣ (n * N : ℕ+) := fun N => by
      rw [PNat.mul_coe]; exact dvd_mul_left _ _
    have hDvd : ∀ N : ℕ+, (n : ℕ) ∣ (x.1 (n * N)).val := fun N => by
      rw [← ZMod.natCast_eq_zero_iff, cast_val_of_dvd x (hd N)]; exact h0
    have hf : coordWeight n x ∈ ProfiniteIntegers := by
      rw [mem_profinite_iff]; intro N N' h
      show (ZMod.cast ((((x.1 (n * N')).val / n : ℕ) : ZMod N')) : ZMod N) =
        (((x.1 (n * N)).val / n : ℕ) : ZMod N)
      rw [ZMod.cast_natCast h, ZMod.natCast_eq_natCast_iff]
      have hm : ((n * N : ℕ+) : ℕ) ∣ (n * N' : ℕ+) := by
        rw [PNat.mul_coe, PNat.mul_coe]; exact Nat.mul_dvd_mul_left _ h
      have e := (ZMod.natCast_eq_natCast_iff _ _ _).1 ((cast_val_of_dvd x hm).trans (ZMod.natCast_zmod_val _).symm)
      have e' : (n : ℕ) * ((x.1 (n * N')).val / n) ≡ (n : ℕ) * ((x.1 (n * N)).val / n)
          [MOD (n : ℕ) * N] := by
        rw [Nat.mul_div_cancel' (hDvd N'), Nat.mul_div_cancel' (hDvd N)]; exact e
      exact Nat.ModEq.mul_left_cancel' n.ne_zero e'
    refine ⟨⟨coordWeight n x, hf⟩, Subtype.ext (funext fun N => ?_)⟩
    show x.1 N = (n : ℕ) • (((x.1 (n * N)).val / n : ℕ) : ZMod N)
    rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' (hDvd N), cast_val_of_dvd x (hN N)]
  · rintro ⟨y, rfl⟩
    show (n : ℕ) • y.1 n = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem int_dvd_of_zsmul_eq_cast (a b : ℤ) (x : ProfiniteIntegers) (h : a • x = b) : a ∣ b := by
  have hN : ∀ N : ℕ+, (a : ZMod N) * x.1 N = b := fun N => by
    have := congrArg (fun y : ProfiniteIntegers => y.1 N) h
    simpa [zsmul_eq_mul] using this
  rcases eq_or_ne a 0 with rfl | ha
  · obtain ⟨N, hN'⟩ : ∃ N : ℕ+, (N : ℕ) = b.natAbs + 1 := ⟨⟨b.natAbs + 1, Nat.succ_pos _⟩, rfl⟩
    have e := hN N
    rw [Int.cast_zero, zero_mul, eq_comm, ZMod.intCast_zmod_eq_zero_iff_dvd, hN'] at e
    simp [Int.eq_zero_of_dvd_of_natAbs_lt_natAbs e (by rw [Int.natAbs_natCast]; omega)]
  · obtain ⟨N, hN'⟩ : ∃ N : ℕ+, (N : ℕ) = a.natAbs := ⟨⟨a.natAbs, Int.natAbs_pos.2 ha⟩, rfl⟩
    have e := hN N
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd a N).2 (by rw [hN']; exact Int.natAbs_dvd.2 dvd_rfl),
      zero_mul, eq_comm, ZMod.intCast_zmod_eq_zero_iff_dvd, hN'] at e
    exact Int.natAbs_dvd.1 e

theorem is_unit_of_componentwise_is_unit (x : ProfiniteIntegers) (hx : ∀ n, IsUnit (x.1 n)) : IsUnit x := by
  have hx' : ∀ n : ℕ+, ∃ v : (ZMod n)ˣ, (v : ZMod n) = x.1 n := hx
  choose u hu using hx'
  have hy : (fun N : ℕ+ => ((u N)⁻¹ : (ZMod N)ˣ).1) ∈ ProfiniteIntegers := by
    rw [mem_profinite_iff]; intro N N' h
    show (ZMod.cast ((u N')⁻¹ : (ZMod N')ˣ).1 : ZMod N) = ((u N)⁻¹ : (ZMod N)ˣ).1
    apply Units.eq_inv_of_mul_eq_one_left
    rw [hu N, ← co x h, ← hu N', ← ZMod.castHom_apply (h := h), ← ZMod.castHom_apply (h := h),
      ← map_mul, Units.mul_inv, map_one]
  exact isUnit_iff_exists_inv.2 ⟨⟨_, hy⟩, Subtype.ext (funext fun N => by
    show x.1 N * ((u N)⁻¹ : (ZMod N)ˣ).1 = 1
    rw [← hu N]; exact (u N).mul_inv)⟩

end TorsionPoints2.P.ProfiniteIntegers

theorem TorsionPoints2.P.base_input_of_profinite_integers : TorsionPoints2.ApproximationStatement := by
  unfold TorsionPoints2.ApproximationStatement
  exact ⟨TorsionPoints2.P.ProfiniteIntegers.one2, TorsionPoints2.P.ProfiniteIntegers.eq_zero_of_zsmul_eq_zero, fun n x => TorsionPoints2.P.ProfiniteIntegers.residue_zero_iff_exists_nsmul n x, TorsionPoints2.P.ProfiniteIntegers.int_dvd_of_zsmul_eq_cast, TorsionPoints2.P.ProfiniteIntegers.is_unit_of_componentwise_is_unit⟩
