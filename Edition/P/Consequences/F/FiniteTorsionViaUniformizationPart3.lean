/- Reading edition
Assuming the ℘-fiber description, shows the uniformizing map is lattice periodic and
deduces that the n-torsion points of a compatible complex curve form a finite set.
-/

module
public import P.Consequences.W.WeierstrassUniformizationHomPart3

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve WeierstrassCurve.Affine

private theorem weierstrassPoint_periodic (hF : WeierstrassPFiberDescription) {W : WeierstrassCurve ℂ}
    {L : PeriodPair} (hL : IsCompatiblePeriodPair W L) {z w : ℂ} (h : z - w ∈ L.lattice) :
    weierstrassPoint W L z = weierstrassPoint W L w := by
  have hzw := weierstrass_point_add hF hL w (z - w)
  rwa [show w + (z - w) = z by ring, (weierstrassPoint_eq_zero_iff hF hL _).2 h, add_zero] at hzw

theorem torsion_points_finite (hF : WeierstrassPFiberDescription) {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : IsCompatiblePeriodPair W L) {n : ℕ} (hn : 0 < n) :
    {P : W.toAffine.Point | n • P = 0}.Finite := by
  refine (Set.finite_range fun exists_fourth_roots : Fin n × Fin n =>
    weierstrassPoint W L (((exists_fourth_roots.1 : ℕ) : ℂ) * L.ω₁ / n + ((exists_fourth_roots.2 : ℕ) : ℂ) * L.ω₂ / n)).subset ?_
  intro P hP
  obtain ⟨z, rfl⟩ := weierstrassPoint_surjective hF hL P
  have hnz : (n : ℂ) * z ∈ L.lattice := by
    rw [← weierstrassPoint_eq_zero_iff hF hL, ← nsmul_eq_mul]
    have hMapEq12 := map_nsmul (weierstrassUniformizationHom hF hL) n z
    exact hMapEq12.trans hP
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hnz
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hNormSqC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have ha0 := Int.emod_nonneg a hn'
  have hNonneg6 := Int.emod_nonneg b hn'
  have hA7 := Int.emod_lt_of_pos a (by exact_mod_cast hn : (0 : ℤ) < n)
  have hb1 := Int.emod_lt_of_pos b (by exact_mod_cast hn : (0 : ℤ) < n)
  refine ⟨(⟨(a % n).toNat, by omega⟩, ⟨(b % n).toNat, by omega⟩), ?_⟩
  apply weierstrassPoint_periodic hF hL
  rw [PeriodPair.mem_lattice]
  refine ⟨-(a / n), -(b / n), ?_⟩
  have ha : (a : ℂ) = n * ((a / n : ℤ) : ℂ) + ((a % n : ℤ) : ℂ) := by
    have h := congrArg (Int.cast (R := ℂ)) (Int.emod_add_mul_ediv a n)
    push_cast at h
    linear_combination -h
  have hb : (b : ℂ) = n * ((b / n : ℤ) : ℂ) + ((b % n : ℤ) : ℂ) := by
    have h := congrArg (Int.cast (R := ℂ)) (Int.emod_add_mul_ediv b n)
    push_cast at h
    linear_combination -h
  have hca : (((a % n).toNat : ℕ) : ℂ) = ((a % n : ℤ) : ℂ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg ha0]
  have hcb : (((b % n).toNat : ℕ) : ℂ) = ((b % n : ℤ) : ℂ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hNonneg6]
  simp only [hca, hcb]
  push_cast
  rw [ha, hb] at hab
  field_simp
  linear_combination -hab

end ArithmeticResults
